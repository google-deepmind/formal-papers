module

public import PaperLib.Combinatorics.OrthogonalArray.Hadamard

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Row-Column Factorial Designs and the Binary Strength-Two Hadamard Conjecture

Canonical theory of row-column full-factorial designs and strength-`t` row-column factorial
designs $I_k(|R|, |C|, |\alpha|, t)$ on arbitrary finite run, column, and alphabet carriers
`(R C α : Type*) [Fintype R] [Fintype C] [Fintype α]`: cell fiber multiplicities without
`DecidableEq` constraints, multiplicative full-factorial balance and replication index,
row/column `IsStrengthOA t` conditions, coordinatewise isotopism and carrier transfer,
row-column transposition symmetry, and the binary strength-`2` Hadamard design conjecture of
F. Rahim and N. J. Cavenagh (*Linear Algebra Appl.* 667 (2023), 244–269), together with an
unconditional $I_2(4, 4, 2, 2)$ construction and factor-count sharpness at $I_1(8, 8, 2, 2)$ under
standard Lean axioms.

## Main declarations

- `OrthogonalArray.cellFiberCount`, `OrthogonalArray.sum_cellFiberCount`,
  `OrthogonalArray.IsRowColFactorialDesign`,
  `OrthogonalArray.IsRowColFactorialDesign.replicationIndex`,
  `OrthogonalArray.isRowColFactorialDesign_iff_exists_pos_forall_cellFiberCount_eq`,
  `OrthogonalArray.isRowColFactorialDesign_of_bijective`.
- `OrthogonalArray.IsRCFD`, `OrthogonalArray.IsRCFD.le_degree`, `OrthogonalArray.ExistsRCFD`,
  `OrthogonalArray.ExistsRCFD.le_degree`, `OrthogonalArray.existsRCFD_iff_of_card_eq`,
  `OrthogonalArray.IsRCFD.existsRCFD`, `OrthogonalArray.IsRCFD.existsRCFD_of_card_eq`.
- `OrthogonalArray.isRowColFactorialDesign_isotopism_iff_of_card_eq`,
  `OrthogonalArray.isRCFD_isotopism_iff_of_card_eq`, `OrthogonalArray.isRCFD_isotopism_iff`,
  `OrthogonalArray.isRCFD_map_equiv_iff`, `OrthogonalArray.IsRCFD.map_equiv`,
  `OrthogonalArray.rcfdTranspose`, `OrthogonalArray.isRCFD_rcfdTranspose_iff`,
  `OrthogonalArray.IsRCFD.transpose`, `OrthogonalArray.ExistsRCFD.symm`,
  `OrthogonalArray.existsRCFD_comm`.
- `OrthogonalArray.BinaryStrengthTwoHadamardConjecture`,
  `OrthogonalArray.BinaryStrengthTwoHadamardConjecture.existsRCFD`,
  `OrthogonalArray.existsRCFD_two_four_four_two_two`,
  `OrthogonalArray.not_existsRCFD_of_lt`,
  `OrthogonalArray.not_existsRCFD_one_eight_eight_two_two`.

## References

* Fahim Rahim, Nicholas J. Cavenagh, *Row-column factorial designs with strength at least 2*,
  arXiv:2207.02397 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace OrthogonalArray

/-! ### 1. Cell Fiber Multiplicities, Full-Factorial Designs, and `IsRCFD` -/

section FiberCount
variable {R C α : Type*} {k : ℕ}

/-- Cardinality of `{p : R × C // D p.1 p.2 = v}`, counting cells of `D` equal to `v`. -/
noncomputable def cellFiberCount (D : R → C → (Fin k → α)) (v : Fin k → α) : ℕ :=
  Nat.card {p : R × C // D p.1 p.2 = v}

lemma cellFiberCount_def (D : R → C → (Fin k → α)) (v : Fin k → α) :
    cellFiberCount D v = Nat.card {p : R × C // D p.1 p.2 = v} := by rfl

/-- Over `[Fintype R] [Fintype C] [DecidableEq α]`, `cellFiberCount` equals the `filter` card. -/
theorem cellFiberCount_eq_card_filter [Fintype R] [Fintype C] [DecidableEq α]
    (D : R → C → (Fin k → α)) (v : Fin k → α) :
    cellFiberCount D v = (Finset.univ.filter (fun p : R × C ↦ D p.1 p.2 = v)).card := by
  rw [cellFiberCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Pointwise congruence for `cellFiberCount`. -/
theorem cellFiberCount_congr {D₁ D₂ : R → C → (Fin k → α)} {v₁ v₂ : Fin k → α}
    (hD : ∀ i j, D₁ i j = D₂ i j) (hv : v₁ = v₂) :
    cellFiberCount D₁ v₁ = cellFiberCount D₂ v₂ := by
  subst hv; rw [cellFiberCount_def, cellFiberCount_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ by rw [hD p.1 p.2])

@[simp] theorem cellFiberCount_comp_row_equiv {R' : Type*}
    (D : R → C → (Fin k → α)) (σR : R' ≃ R) (v : Fin k → α) :
    cellFiberCount (fun i' j ↦ D (σR i') j) v = cellFiberCount D v := by
  rw [cellFiberCount_def, cellFiberCount_def]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodCongr σR (Equiv.refl C)) fun _ ↦ Iff.rfl)

@[simp] theorem cellFiberCount_comp_col_equiv {C' : Type*}
    (D : R → C → (Fin k → α)) (σC : C' ≃ C) (v : Fin k → α) :
    cellFiberCount (fun i j' ↦ D i (σC j')) v = cellFiberCount D v := by
  rw [cellFiberCount_def, cellFiberCount_def]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodCongr (Equiv.refl R) σC) fun _ ↦ Iff.rfl)

@[simp] theorem cellFiberCount_map_sym_equiv {α' : Type*}
    (D : R → C → (Fin k → α)) (π : Fin k → (α ≃ α')) (v : Fin k → α') :
    cellFiberCount (fun i j c ↦ π c (D i j c)) v =
      cellFiberCount D (fun c ↦ (π c).symm (v c)) := by
  rw [cellFiberCount_def, cellFiberCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ ?_)
  simp only [funext_iff]; exact forall_congr' fun c ↦ ((π c).eq_symm_apply).symm

/-- Reindexing levels globally by `π : α ≃ α'` pulls back the target vector along `π.symm`. -/
theorem cellFiberCount_map_equiv {α' : Type*}
    (D : R → C → (Fin k → α)) (π : α ≃ α') (v : Fin k → α') :
    cellFiberCount (fun i j c ↦ π (D i j c)) v = cellFiberCount D (π.symm ∘ v) :=
  cellFiberCount_map_sym_equiv D (fun _ ↦ π) v

@[simp] theorem cellFiberCount_comp_factor_equiv {k' : ℕ}
    (D : R → C → (Fin k → α)) (τ : Fin k' ≃ Fin k) (v : Fin k' → α) :
    cellFiberCount (fun i j c' ↦ D i j (τ c')) v = cellFiberCount D (v ∘ τ.symm) := by
  rw [cellFiberCount_def, cellFiberCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ ?_)
  simp only [funext_iff, Function.comp_apply]
  exact ⟨fun h c ↦ by simpa using h (τ.symm c), fun h c' ↦ by simpa using h (τ c')⟩

/-- Partitioning `R × C` by cell values sums all `cellFiberCount D v` to `|R| * |C|`. -/
@[simp] theorem sum_cellFiberCount [Fintype R] [Fintype C] [Fintype α]
    (D : R → C → (Fin k → α)) :
    ∑ v : Fin k → α, cellFiberCount D v = Fintype.card R * Fintype.card C := by
  classical
  let equiv : ((v : Fin k → α) × {p : R × C // D p.1 p.2 = v}) ≃ R × C :=
    { toFun := fun x ↦ x.2.val, invFun := fun p ↦ ⟨D p.1 p.2, ⟨p, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, hp⟩⟩ ↦ by subst hp; rfl, right_inv := fun _ ↦ rfl }
  have hcard : Fintype.card ((v : Fin k → α) × {p : R × C // D p.1 p.2 = v}) =
      Fintype.card R * Fintype.card C := by rw [Fintype.card_congr equiv, Fintype.card_prod]
  rw [← hcard, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [cellFiberCount_def, Nat.card_eq_fintype_card]

end FiberCount

section CorePredicates
variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α] {k : ℕ}

/-- `D : R → C → (Fin k → α)` is a row-column full-factorial design when `R`, `C`, `α` are
nonempty and every `v : Fin k → α` satisfies `cellFiberCount D v * |α| ^ k = |R| * |C|`. -/
def IsRowColFactorialDesign (D : R → C → (Fin k → α)) : Prop :=
  0 < Fintype.card R ∧ 0 < Fintype.card C ∧ 0 < Fintype.card α ∧
    ∀ v : Fin k → α, cellFiberCount D v * Fintype.card α ^ k = Fintype.card R * Fintype.card C

lemma isRowColFactorialDesign_def (D : R → C → (Fin k → α)) :
    IsRowColFactorialDesign D = (0 < Fintype.card R ∧ 0 < Fintype.card C ∧ 0 < Fintype.card α ∧
      ∀ v : Fin k → α, cellFiberCount D v * Fintype.card α ^ k =
        Fintype.card R * Fintype.card C) := by rfl

lemma isRowColFactorialDesign_iff {D : R → C → (Fin k → α)} :
    IsRowColFactorialDesign D ↔ 0 < Fintype.card R ∧ 0 < Fintype.card C ∧ 0 < Fintype.card α ∧
      ∀ v : Fin k → α, cellFiberCount D v * Fintype.card α ^ k =
        Fintype.card R * Fintype.card C := by rfl

/-- `D : R → C → (Fin k → α)` is a row-column factorial design of strength `t`
(type $I_k(|R|, |C|, |α|, t)$) when `D` is full-factorial and every row and column has
strength `t`. -/
def IsRCFD (t : ℕ) (D : R → C → (Fin k → α)) : Prop :=
  IsRowColFactorialDesign D ∧
    (∀ i : R, IsStrengthOA t (D i)) ∧ ∀ j : C, IsStrengthOA t (fun i ↦ D i j)

lemma isRCFD_def (t : ℕ) (D : R → C → (Fin k → α)) :
    IsRCFD t D = (IsRowColFactorialDesign D ∧
      (∀ i : R, IsStrengthOA t (D i)) ∧ ∀ j : C, IsStrengthOA t (fun i ↦ D i j)) := by
  rfl

lemma isRCFD_iff {t : ℕ} {D : R → C → (Fin k → α)} :
    IsRCFD t D ↔ IsRowColFactorialDesign D ∧
      (∀ i : R, IsStrengthOA t (D i)) ∧ ∀ j : C, IsStrengthOA t (fun i ↦ D i j) := by
  rfl

end CorePredicates

namespace IsRowColFactorialDesign
section Projections
variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α] {k : ℕ} {D : R → C → (Fin k → α)}

/-- Constructor for `IsRowColFactorialDesign`. -/
theorem mk (hR : 0 < Fintype.card R) (hC : 0 < Fintype.card C) (hα : 0 < Fintype.card α)
    (hcell : ∀ v : Fin k → α,
      cellFiberCount D v * Fintype.card α ^ k = Fintype.card R * Fintype.card C) :
    IsRowColFactorialDesign D := ⟨hR, hC, hα, hcell⟩

/-- A row-column full-factorial design has `0 < Fintype.card R`. -/
theorem card_rows_pos (h : IsRowColFactorialDesign D) : 0 < Fintype.card R := h.1

/-- A row-column full-factorial design has `0 < Fintype.card C`. -/
theorem card_cols_pos (h : IsRowColFactorialDesign D) : 0 < Fintype.card C := h.2.1

/-- A row-column full-factorial design has `0 < Fintype.card α`. -/
theorem card_levels_pos (h : IsRowColFactorialDesign D) : 0 < Fintype.card α := h.2.2.1

/-- Multiplicative cell balance `cellFiberCount D v * |α| ^ k = |R| * |C|`. -/
theorem cellFiberCount_mul_pow (h : IsRowColFactorialDesign D) (v : Fin k → α) :
    cellFiberCount D v * Fintype.card α ^ k = Fintype.card R * Fintype.card C := h.2.2.2 v

/-- In any row-column full-factorial design, `|α| ^ k` divides `|R| * |C|`. -/
theorem pow_dvd_mul (h : IsRowColFactorialDesign D) :
    Fintype.card α ^ k ∣ Fintype.card R * Fintype.card C := by
  obtain ⟨s₀⟩ := Fintype.card_pos_iff.mp h.card_levels_pos
  exact ⟨cellFiberCount D (fun _ ↦ s₀), by rw [mul_comm (Fintype.card α ^ k), h.2.2.2]⟩

/-- The replication index `(|R| * |C|) / |α| ^ k` of a row-column full-factorial design. -/
def replicationIndex : IsRowColFactorialDesign D → ℕ :=
  fun _ ↦ (Fintype.card R * Fintype.card C) / Fintype.card α ^ k

lemma replicationIndex_def (h : IsRowColFactorialDesign D) :
    h.replicationIndex = (Fintype.card R * Fintype.card C) / Fintype.card α ^ k := by rfl

@[simp, grind =] lemma replicationIndex_apply (h : IsRowColFactorialDesign D) :
    h.replicationIndex = (Fintype.card R * Fintype.card C) / Fintype.card α ^ k := by rfl

/-- The replication index of a row-column full-factorial design is strictly positive. -/
theorem replicationIndex_pos (h : IsRowColFactorialDesign D) : 0 < h.replicationIndex := by
  refine Nat.pos_of_ne_zero fun hzero ↦ ?_
  have hmul : h.replicationIndex * Fintype.card α ^ k = Fintype.card R * Fintype.card C :=
    Nat.div_mul_cancel h.pow_dvd_mul
  rw [hzero, zero_mul] at hmul; exact (Nat.mul_pos h.card_rows_pos h.card_cols_pos).ne hmul

/-- Every cell fiber of `D` has cardinality equal to `h.replicationIndex`. -/
theorem cellFiberCount_eq_replicationIndex (h : IsRowColFactorialDesign D) (v : Fin k → α) :
    cellFiberCount D v = h.replicationIndex :=
  Nat.eq_div_of_mul_eq_left (pow_ne_zero k h.card_levels_pos.ne') (h.cellFiberCount_mul_pow v)

end Projections
end IsRowColFactorialDesign

namespace IsRCFD
section Projections
variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α] {k t : ℕ} {D : R → C → (Fin k → α)}

/-- Constructor for `IsRCFD t D`. -/
theorem mk (hD : IsRowColFactorialDesign D) (hrow : ∀ i : R, IsStrengthOA t (D i))
    (hcol : ∀ j : C, IsStrengthOA t (fun i ↦ D i j)) : IsRCFD t D := ⟨hD, hrow, hcol⟩

/-- Underlying full-factorial balance of a row-column factorial design. -/
theorem isRowColFactorialDesign (h : IsRCFD t D) : IsRowColFactorialDesign D := h.1

/-- Every row `D i` of a strength-`t` design is a strength-`t` orthogonal array. -/
theorem row_oa (h : IsRCFD t D) (i : R) : IsStrengthOA t (D i) := h.2.1 i

/-- Every column `fun i ↦ D i j` of a strength-`t` design is a strength-`t` orthogonal array. -/
theorem col_oa (h : IsRCFD t D) (j : C) : IsStrengthOA t (fun i ↦ D i j) := h.2.2 j

/-- Strength `t` is bounded above by the degree `k` (`t ≤ k`). -/
theorem le_degree (h : IsRCFD t D) : t ≤ k := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp h.1.card_rows_pos; simpa using (h.row_oa i₀).le_card_cols

end Projections
end IsRCFD

/-- Parameter existence `ExistsRCFD k m n q t` on `Fin m → Fin n → Fin k → Fin q`. -/
def ExistsRCFD (k m n q t : ℕ) : Prop := ∃ D : Fin m → Fin n → Fin k → Fin q, IsRCFD t D

lemma existsRCFD_def (k m n q t : ℕ) :
    ExistsRCFD k m n q t = ∃ D : Fin m → Fin n → Fin k → Fin q, IsRCFD t D := by rfl

lemma existsRCFD_iff {k m n q t : ℕ} :
    ExistsRCFD k m n q t ↔ ∃ D : Fin m → Fin n → Fin k → Fin q, IsRCFD t D := by rfl

namespace ExistsRCFD

/-- `ExistsRCFD k m n q t` implies `0 < m`. -/
theorem pos_rows {k m n q t : ℕ} (h : ExistsRCFD k m n q t) : 0 < m := by
  obtain ⟨_, hD⟩ := existsRCFD_iff.mp h
  simpa using hD.isRowColFactorialDesign.card_rows_pos

/-- `ExistsRCFD k m n q t` implies `0 < n`. -/
theorem pos_cols {k m n q t : ℕ} (h : ExistsRCFD k m n q t) : 0 < n := by
  obtain ⟨_, hD⟩ := existsRCFD_iff.mp h
  simpa using hD.isRowColFactorialDesign.card_cols_pos

/-- `ExistsRCFD k m n q t` implies `0 < q`. -/
theorem pos_levels {k m n q t : ℕ} (h : ExistsRCFD k m n q t) : 0 < q := by
  obtain ⟨_, hD⟩ := existsRCFD_iff.mp h
  simpa using hD.isRowColFactorialDesign.card_levels_pos

/-- `ExistsRCFD k m n q t` implies `t ≤ k`. -/
theorem le_degree {k m n q t : ℕ} (h : ExistsRCFD k m n q t) : t ≤ k := by
  obtain ⟨_, hD⟩ := existsRCFD_iff.mp h
  exact hD.le_degree

/-- `ExistsRCFD k m n q t` implies `q ^ k ∣ m * n`. -/
theorem pow_dvd_mul {k m n q t : ℕ} (h : ExistsRCFD k m n q t) : q ^ k ∣ m * n := by
  obtain ⟨_, hD⟩ := existsRCFD_iff.mp h
  simpa using hD.isRowColFactorialDesign.pow_dvd_mul

end ExistsRCFD

/-! ### 2. Uniform-Multiplicity Characterizations, Isotopisms, Carrier Transfer, and Transpose -/

section FactorialCharacterizations
variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α] {k : ℕ} {D : R → C → (Fin k → α)}

/-- Characterization of `IsRowColFactorialDesign D` via a uniform positive cell multiplicity. -/
theorem isRowColFactorialDesign_iff_exists_pos_forall_cellFiberCount_eq :
    IsRowColFactorialDesign D ↔
      0 < Fintype.card α ∧ ∃ μ > 0, ∀ v : Fin k → α, cellFiberCount D v = μ := by
  refine ⟨fun h ↦ ⟨h.card_levels_pos, h.replicationIndex, h.replicationIndex_pos,
    h.cellFiberCount_eq_replicationIndex⟩, fun ⟨hα, μ, hμ, hconst⟩ ↦ ?_⟩
  have hsum : μ * Fintype.card α ^ k = Fintype.card R * Fintype.card C := by
    have hs := sum_cellFiberCount D
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul, mul_comm (Fintype.card α ^ k)] at hs; exact hs
  have hpos : 0 < Fintype.card R * Fintype.card C :=
    hsum ▸ Nat.mul_pos hμ (Nat.pos_of_ne_zero (pow_ne_zero k hα.ne'))
  exact isRowColFactorialDesign_iff.mpr
    ⟨Nat.pos_of_mul_pos_right hpos, Nat.pos_of_mul_pos_left hpos, hα,
      fun v ↦ (hconst v).symm ▸ hsum⟩

/-- Any array whose uncurried cell map `R × C → (Fin k → α)` is bijective over nonempty `α` is a
row-column full-factorial design of replication index `1`. -/
theorem isRowColFactorialDesign_of_bijective [Nonempty α]
    (hbij : Function.Bijective (fun p : R × C ↦ D p.1 p.2)) : IsRowColFactorialDesign D := by
  refine isRowColFactorialDesign_iff_exists_pos_forall_cellFiberCount_eq.mpr
    ⟨Fintype.card_pos, 1, zero_lt_one, fun v ↦ ?_⟩
  obtain ⟨p₀, hp₀, huniq⟩ := hbij.existsUnique v
  have hne : Nonempty {p : R × C // D p.1 p.2 = v} := ⟨⟨p₀, hp₀⟩⟩
  have hsub : Subsingleton {p : R × C // D p.1 p.2 = v} :=
    ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ Subtype.ext ((huniq p hp).trans (huniq q hq).symm)⟩
  rw [cellFiberCount_def, Nat.card_unique]

end FactorialCharacterizations

section EquivalenceInvariance
variable {R R' C C' α α' : Type*} [Fintype R] [Fintype R'] [Fintype C] [Fintype C']
  [Fintype α] [Fintype α'] {k t : ℕ} {D : R → C → (Fin k → α)}

/-- Full coordinatewise isotopism invariance of `IsRowColFactorialDesign` when `|α'| = |α|`. -/
theorem isRowColFactorialDesign_isotopism_iff_of_card_eq (σR : R' ≃ R) (σC : C' ≃ C)
    (π : Fin k → (α ≃ α')) (τ : Fin k ≃ Fin k) (hα : Fintype.card α' = Fintype.card α) :
    IsRowColFactorialDesign (fun i' j' c ↦ π c (D (σR i') (σC j') (τ c))) ↔
      IsRowColFactorialDesign D := by
  have hR := Fintype.card_congr σR; have hC := Fintype.card_congr σC
  simp only [isRowColFactorialDesign_iff, hR, hC, hα, cellFiberCount_map_sym_equiv,
    cellFiberCount_comp_row_equiv (fun i j' c ↦ D i (σC j') (τ c)),
    cellFiberCount_comp_col_equiv (fun i j c ↦ D i j (τ c)), cellFiberCount_comp_factor_equiv]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h v; let v' : Fin k → α' := fun c ↦ π c (v (τ c))
    have hv' : ((fun c ↦ (π c).symm (v' c)) ∘ τ.symm) = v := by
      ext c; simp only [Function.comp_apply, v', Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    simpa [hv'] using h v'
  · exact fun h v' ↦ h ((fun c ↦ (π c).symm (v' c)) ∘ τ.symm)

/-- Global equivalence invariance of `IsRowColFactorialDesign` under `(σR, σC, π, τ)`. -/
theorem isRowColFactorialDesign_map_equiv_iff (σR : R' ≃ R) (σC : C' ≃ C) (π : α ≃ α')
    (τ : Fin k ≃ Fin k) :
    IsRowColFactorialDesign (fun i' j' c ↦ π (D (σR i') (σC j') (τ c))) ↔
      IsRowColFactorialDesign D :=
  isRowColFactorialDesign_isotopism_iff_of_card_eq σR σC (fun _ ↦ π) τ (Fintype.card_congr π).symm

/-- Full coordinatewise isotopism invariance of `IsRCFD t` when `|α'| = |α|`. -/
theorem isRCFD_isotopism_iff_of_card_eq (σR : R' ≃ R) (σC : C' ≃ C) (π : Fin k → (α ≃ α'))
    (τ : Fin k ≃ Fin k) (hα : Fintype.card α' = Fintype.card α) :
    IsRCFD t (fun i' j' c ↦ π c (D (σR i') (σC j') (τ c))) ↔ IsRCFD t D := by
  simp only [isRCFD_iff]
  refine and_congr (isRowColFactorialDesign_isotopism_iff_of_card_eq σR σC π τ hα)
    (and_congr ?_ ?_)
  · refine ⟨fun h i ↦ (isStrengthOA_isotopism_iff_of_card_eq σC τ π hα).mp ?_,
      fun h i' ↦ (isStrengthOA_isotopism_iff_of_card_eq σC τ π hα).mpr (h (σR i'))⟩
    simpa [σR.apply_symm_apply] using h (σR.symm i)
  · refine ⟨fun h j ↦ (isStrengthOA_isotopism_iff_of_card_eq σR τ π hα).mp ?_,
      fun h j' ↦ (isStrengthOA_isotopism_iff_of_card_eq σR τ π hα).mpr (h (σC j'))⟩
    simpa [σC.apply_symm_apply] using h (σC.symm j)

/-- Coordinatewise isotopism invariance of `IsRCFD t` for `[NeZero k]`. -/
theorem isRCFD_isotopism_iff [NeZero k] (σR : R' ≃ R) (σC : C' ≃ C) (π : Fin k → (α ≃ α'))
    (τ : Fin k ≃ Fin k) :
    IsRCFD t (fun i' j' c ↦ π c (D (σR i') (σC j') (τ c))) ↔ IsRCFD t D :=
  isRCFD_isotopism_iff_of_card_eq σR σC π τ (Fintype.card_congr (π 0)).symm

/-- Global equivalence invariance of `IsRCFD t` under `(σR, σC, π, τ)`. -/
theorem isRCFD_map_equiv_iff (σR : R' ≃ R) (σC : C' ≃ C) (π : α ≃ α') (τ : Fin k ≃ Fin k) :
    IsRCFD t (fun i' j' c ↦ π (D (σR i') (σC j') (τ c))) ↔ IsRCFD t D :=
  isRCFD_isotopism_iff_of_card_eq σR σC (fun _ ↦ π) τ (Fintype.card_congr π).symm

/-- Forward transport of `IsRCFD t` along row, column, global level, and factor equivalences. -/
theorem IsRCFD.map_equiv (h : IsRCFD t D) (σR : R' ≃ R) (σC : C' ≃ C) (π : α ≃ α')
    (τ : Fin k ≃ Fin k) : IsRCFD t (fun i' j' c ↦ π (D (σR i') (σC j') (τ c))) :=
  (isRCFD_map_equiv_iff σR σC π τ).mpr h

/-- Coordinatewise level-permutation invariance of `IsRowColFactorialDesign`. -/
theorem isRowColFactorialDesign_isotopism_perm_iff (σR : R' ≃ R) (σC : C' ≃ C)
    (π : Fin k → Equiv.Perm α) (τ : Fin k ≃ Fin k) :
    IsRowColFactorialDesign (fun i' j' c ↦ π c (D (σR i') (σC j') (τ c))) ↔
      IsRowColFactorialDesign D := isRowColFactorialDesign_isotopism_iff_of_card_eq σR σC π τ rfl

/-- Coordinatewise level-permutation invariance of `IsRCFD t`. -/
theorem isRCFD_isotopism_perm_iff (σR : R' ≃ R) (σC : C' ≃ C) (π : Fin k → Equiv.Perm α)
    (τ : Fin k ≃ Fin k) :
    IsRCFD t (fun i' j' c ↦ π c (D (σR i') (σC j') (τ c))) ↔ IsRCFD t D :=
  isRCFD_isotopism_iff_of_card_eq σR σC π τ rfl

/-- Reindexing rows by `σR : R' ≃ R` preserves `IsRCFD t`. -/
theorem isRCFD_comp_row_equiv_iff (σR : R' ≃ R) :
    IsRCFD t (fun i' j ↦ D (σR i') j) ↔ IsRCFD t D :=
  isRCFD_map_equiv_iff σR (Equiv.refl C) (Equiv.refl α) (Equiv.refl (Fin k))

/-- Reindexing columns by `σC : C' ≃ C` preserves `IsRCFD t`. -/
theorem isRCFD_comp_col_equiv_iff (σC : C' ≃ C) :
    IsRCFD t (fun i j' ↦ D i (σC j')) ↔ IsRCFD t D :=
  isRCFD_map_equiv_iff (Equiv.refl R) σC (Equiv.refl α) (Equiv.refl (Fin k))

/-- Relabelling levels globally by `π : α ≃ α'` preserves `IsRCFD t`. -/
theorem isRCFD_comp_sym_equiv_iff (π : α ≃ α') :
    IsRCFD t (fun i j c ↦ π (D i j c)) ↔ IsRCFD t D :=
  isRCFD_map_equiv_iff (Equiv.refl R) (Equiv.refl C) π (Equiv.refl (Fin k))

/-- Coordinatewise level relabelling `π : Fin k → (α ≃ α')` preserves `IsRCFD t` (`[NeZero k]`). -/
theorem isRCFD_map_sym_equiv_iff [NeZero k] (π : Fin k → (α ≃ α')) :
    IsRCFD t (fun i j c ↦ π c (D i j c)) ↔ IsRCFD t D :=
  isRCFD_isotopism_iff (Equiv.refl R) (Equiv.refl C) π (Equiv.refl (Fin k))

/-- Permuting factor coordinates by `τ : Fin k ≃ Fin k` preserves `IsRCFD t`. -/
theorem isRCFD_comp_factor_equiv_iff (τ : Fin k ≃ Fin k) :
    IsRCFD t (fun i j c ↦ D i j (τ c)) ↔ IsRCFD t D :=
  isRCFD_map_equiv_iff (Equiv.refl R) (Equiv.refl C) (Equiv.refl α) τ

end EquivalenceInvariance

section CarrierEquiv
variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α]

/-- Carrier equivalence for `ExistsRCFD k m n q t` when `|R| = m`, `|C| = n`, `|α| = q`. -/
theorem existsRCFD_iff_of_card_eq {k m n q t : ℕ}
    (hR : Fintype.card R = m) (hC : Fintype.card C = n) (hα : Fintype.card α = q) :
    ExistsRCFD k m n q t ↔ ∃ D : R → C → (Fin k → α), IsRCFD t D := by
  subst hR hC hα
  let eR := (Fintype.equivFin R).symm; let eC := (Fintype.equivFin C).symm
  let eα := Fintype.equivFin α
  simp only [existsRCFD_iff]
  exact ⟨fun ⟨B, hB⟩ ↦ ⟨fun i j c ↦ eα.symm (B (eR.symm i) (eC.symm j) c),
      hB.map_equiv eR.symm eC.symm eα.symm (Equiv.refl (Fin k))⟩,
    fun ⟨D, hD⟩ ↦ ⟨fun i j c ↦ eα (D (eR i) (eC j) c),
      hD.map_equiv eR eC eα (Equiv.refl (Fin k))⟩⟩

/-- Any `IsRCFD t D` witnesses `ExistsRCFD k |R| |C| |α| t`. -/
theorem IsRCFD.existsRCFD {k t : ℕ} {D : R → C → (Fin k → α)} (h : IsRCFD t D) :
    ExistsRCFD k (Fintype.card R) (Fintype.card C) (Fintype.card α) t :=
  (existsRCFD_iff_of_card_eq rfl rfl rfl).mpr ⟨D, h⟩

/-- Any `IsRCFD t D` with `|R| = m`, `|C| = n`, `|α| = q` witnesses `ExistsRCFD k m n q t`. -/
theorem IsRCFD.existsRCFD_of_card_eq {k m n q t : ℕ} {D : R → C → (Fin k → α)} (h : IsRCFD t D)
    (hR : Fintype.card R = m) (hC : Fintype.card C = n) (hα : Fintype.card α = q) :
    ExistsRCFD k m n q t := (existsRCFD_iff_of_card_eq hR hC hα).mpr ⟨D, h⟩

end CarrierEquiv

section Transpose
variable {R C β α : Type*} {k : ℕ}

/-- Transpose `rcfdTranspose D : C → R → β` swapping rows and columns of `D`. -/
def rcfdTranspose (D : R → C → β) : C → R → β := fun j i ↦ D i j

lemma rcfdTranspose_def (D : R → C → β) : rcfdTranspose D = fun j i ↦ D i j := by rfl

@[simp, grind =] lemma rcfdTranspose_apply (D : R → C → β) (j : C) (i : R) :
    rcfdTranspose D j i = D i j := by rfl

@[simp] lemma rcfdTranspose_rcfdTranspose (D : R → C → β) :
    rcfdTranspose (rcfdTranspose D) = D := by rfl

@[simp] theorem cellFiberCount_rcfdTranspose (D : R → C → (Fin k → α)) (v : Fin k → α) :
    cellFiberCount (rcfdTranspose D) v = cellFiberCount D v := by
  rw [cellFiberCount_def, cellFiberCount_def]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodComm C R) fun _ ↦ Iff.rfl)

end Transpose

section TransposeInvariance
variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α] {k t : ℕ}

/-- Transposing an array preserves `IsRowColFactorialDesign`. -/
theorem isRowColFactorialDesign_rcfdTranspose_iff {D : R → C → (Fin k → α)} :
    IsRowColFactorialDesign (rcfdTranspose D) ↔ IsRowColFactorialDesign D := by
  simp only [isRowColFactorialDesign_iff, cellFiberCount_rcfdTranspose,
    mul_comm (Fintype.card C) (Fintype.card R)]; tauto

/-- Transposing an array preserves `IsRCFD t`. -/
theorem isRCFD_rcfdTranspose_iff {D : R → C → (Fin k → α)} :
    IsRCFD t (rcfdTranspose D) ↔ IsRCFD t D := by
  simp only [isRCFD_iff, isRowColFactorialDesign_rcfdTranspose_iff, rcfdTranspose_apply]
  exact and_congr_right fun _ ↦ and_comm

/-- Transposing a strength-`t` row-column factorial design yields a strength-`t` design. -/
theorem IsRCFD.transpose {D : R → C → (Fin k → α)} (h : IsRCFD t D) :
    IsRCFD t (rcfdTranspose D) :=
  isRCFD_rcfdTranspose_iff.mpr h

end TransposeInvariance

/-- Row-column symmetry of `ExistsRCFD`: `ExistsRCFD k m n q t → ExistsRCFD k n m q t`. -/
theorem ExistsRCFD.symm {k m n q t : ℕ} (h : ExistsRCFD k m n q t) : ExistsRCFD k n m q t := by
  obtain ⟨D, hD⟩ := existsRCFD_iff.mp h
  exact existsRCFD_iff.mpr ⟨rcfdTranspose D, hD.transpose⟩

/-- `ExistsRCFD k m n q t` is symmetric in `m` and `n`. -/
theorem existsRCFD_comm {k m n q t : ℕ} : ExistsRCFD k m n q t ↔ ExistsRCFD k n m q t :=
  ⟨ExistsRCFD.symm, ExistsRCFD.symm⟩

/-! ### 3. Binary Strength-Two Hadamard Conjecture, Base Construction, and Sharpness -/

/-- **Binary Strength-Two Hadamard RCFD Conjecture** (F. Rahim and N. J. Cavenagh,
*Linear Algebra Appl.* 667 (2023), 244–269, Conjecture 2): for every `1 ≤ m ≤ n` and `2 ≤ k`,
whenever a Hadamard matrix of order `4 * m` exists, `2 ^ k ∣ 16 * m * n`, `k ≤ 4 * m - 1`, and
`¬ (m = 1 ∧ Odd n)`, a binary strength-`2` row-column factorial design of type
$I_k(4m, 4n, 2, 2)$ exists (`ExistsRCFD k (4 * m) (4 * n) 2 2`). -/
def BinaryStrengthTwoHadamardConjecture : Prop :=
  ∀ m n k : ℕ, 1 ≤ m → m ≤ n → 2 ≤ k → Matrix.ExistsHadamardMatrix (4 * m) →
    2 ^ k ∣ 16 * m * n → k ≤ 4 * m - 1 → ¬ (m = 1 ∧ Odd n) →
    ExistsRCFD k (4 * m) (4 * n) 2 2

/-- Unapplied definitional equation for `BinaryStrengthTwoHadamardConjecture`. -/
lemma binaryStrengthTwoHadamardConjecture_def :
    BinaryStrengthTwoHadamardConjecture =
      (∀ m n k : ℕ, 1 ≤ m → m ≤ n → 2 ≤ k → Matrix.ExistsHadamardMatrix (4 * m) →
        2 ^ k ∣ 16 * m * n → k ≤ 4 * m - 1 → ¬ (m = 1 ∧ Odd n) →
        ExistsRCFD k (4 * m) (4 * n) 2 2) := by rfl

/-- Rewriting equivalence for `BinaryStrengthTwoHadamardConjecture`. -/
lemma binaryStrengthTwoHadamardConjecture_iff :
    BinaryStrengthTwoHadamardConjecture ↔
      ∀ m n k : ℕ, 1 ≤ m → m ≤ n → 2 ≤ k → Matrix.ExistsHadamardMatrix (4 * m) →
        2 ^ k ∣ 16 * m * n → k ≤ 4 * m - 1 → ¬ (m = 1 ∧ Odd n) →
        ExistsRCFD k (4 * m) (4 * n) 2 2 := by rfl

/-- Parameter existence consequence of `BinaryStrengthTwoHadamardConjecture`. -/
theorem BinaryStrengthTwoHadamardConjecture.existsRCFD
    (hConj : BinaryStrengthTwoHadamardConjecture) {m n k : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hk2 : 2 ≤ k) (hH : Matrix.ExistsHadamardMatrix (4 * m))
    (hdvd : 2 ^ k ∣ 16 * m * n) (hk4m : k ≤ 4 * m - 1) (hne : ¬ (m = 1 ∧ Odd n)) :
    ExistsRCFD k (4 * m) (4 * n) 2 2 :=
  binaryStrengthTwoHadamardConjecture_iff.mp hConj m n k hm1 hmn hk2 hH hdvd hk4m hne

private lemma isStrengthOA_two_fin4 {A : Fin 4 → Fin 2 → Fin 2}
    (hinj : ∀ c₁ c₂ : Fin 2, c₁ ≠ c₂ → Function.Injective (fun i : Fin 4 ↦ (A i c₁, A i c₂))) :
    IsStrengthOA 2 A := by
  refine isStrengthOA_iff.mpr ⟨by decide, by decide, by decide, fun e w ↦ ?_⟩
  have hbij : Function.Bijective (fun i : Fin 4 ↦ (A i (e 0), A i (e 1))) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj (e 0) (e 1) (e.injective.ne (by decide)), by decide⟩
  obtain ⟨i₀, hi₀, huniq⟩ := hbij.existsUnique (w 0, w 1)
  have hne : Nonempty {i : Fin 4 // ∀ j : Fin 2, A i (e j) = w j} :=
    ⟨⟨i₀, Fin.forall_fin_two.mpr (Prod.mk.inj hi₀)⟩⟩
  have hsub : Subsingleton {i : Fin 4 // ∀ j : Fin 2, A i (e j) = w j} :=
    ⟨fun ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ ↦ Subtype.ext <|
      (huniq i₁ (Prod.ext (h₁ 0) (h₁ 1))).trans (huniq i₂ (Prod.ext (h₂ 0) (h₂ 1))).symm⟩
  rw [subtupleFiberCount_def, Nat.card_unique]; decide

/-- Unconditional base-case design `ExistsRCFD 2 4 4 2 2` ($I_2(4, 4, 2, 2)$), realized directly
over `Fin 4` and `Fin 2`. -/
theorem existsRCFD_two_four_four_two_two : ExistsRCFD 2 4 4 2 2 := by
  let D : Fin 4 → Fin 4 → Fin 2 → Fin 2 := fun i j c ↦
    if c = 0 then ⟨(i.val / 2 + j.val / 2) % 2, Nat.mod_lt _ (by decide)⟩
    else ⟨(i.val % 2 + j.val % 2) % 2, Nat.mod_lt _ (by decide)⟩
  have hFF : IsRowColFactorialDesign D := by
    refine isRowColFactorialDesign_iff.mpr ⟨by decide, by decide, by decide, fun v ↦ ?_⟩
    rw [cellFiberCount_eq_card_filter]; simp only [Fintype.card_fin]
    have hcongr : (Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ D p.1 p.2 = v)).card =
        (Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦
          D p.1 p.2 0 = v 0 ∧ D p.1 p.2 1 = v 1)).card := by
      congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff,
        Fin.forall_fin_two]
    have hcnt : ∀ a b : Fin 2, (Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦
        D p.1 p.2 0 = a ∧ D p.1 p.2 1 = b)).card * 2 ^ 2 = 4 * 4 := by decide
    rw [hcongr]; exact hcnt (v 0) (v 1)
  have hrow : ∀ i : Fin 4, IsStrengthOA 2 (D i) := fun i ↦
    isStrengthOA_two_fin4 fun c₁ c₂ hne ↦ by
      fin_cases i <;> fin_cases c₁ <;> fin_cases c₂
      all_goals first | exact (hne rfl).elim | decide
  have hcol : ∀ j : Fin 4, IsStrengthOA 2 (fun i ↦ D i j) := fun j ↦
    isStrengthOA_two_fin4 fun c₁ c₂ hne ↦ by
      fin_cases j <;> fin_cases c₁ <;> fin_cases c₂
      all_goals first | exact (hne rfl).elim | decide
  exact existsRCFD_iff.mpr ⟨D, isRCFD_iff.mpr ⟨hFF, hrow, hcol⟩⟩

/-- No strength-`t` row-column factorial design exists when `k < t`. -/
theorem not_existsRCFD_of_lt {k m n q t : ℕ} (h : k < t) : ¬ ExistsRCFD k m n q t :=
  fun hex ↦ Nat.not_lt.mpr hex.le_degree h

/-- Boundary sharpness of `2 ≤ k` in `BinaryStrengthTwoHadamardConjecture`: no strength-`2`
row-column factorial design exists with only `1` factor (`¬ ExistsRCFD 1 8 8 2 2`). -/
theorem not_existsRCFD_one_eight_eight_two_two : ¬ ExistsRCFD 1 8 8 2 2 :=
  not_existsRCFD_of_lt (by decide)

end OrthogonalArray

end
