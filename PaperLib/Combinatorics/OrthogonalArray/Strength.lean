module

public import PaperLib.Combinatorics.LatinSquare.Orthogonality
public import PaperLib.Combinatorics.OrthogonalArray.Basic

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Orthogonal Arrays, Closure Operations, Bush Products, and MOLS Bridges

Foundational combinatorics of orthogonal arrays on finite run, factor, and alphabet carriers
`(R C α : Type*) [Fintype R] [Fintype C] [Fintype α]`: subtuple fiber counts without `DecidableEq`
constraints, multiplicative balance and divisibility (`IsStrengthOA`), bridge equivalences with
fixed-index subset-fiber orthogonal arrays (`IsOrthogonalArray`), isotopism and additive-group
translation invariance, column projection, downward strength reduction, vertical concatenation,
Bush's Kronecker product, full-factorial / trivial-alphabet / mutually orthogonal Latin-square
constructions, and non-degenerate `Fin 4 → Fin 3 → Fin 2` witnesses.

## Main declarations

- `OrthogonalArray.subtupleFiberCount`, `OrthogonalArray.sum_subtupleFiberCount`,
  `IsStrengthOA`, `IsStrengthOA.index`, `ExistsOA`, `existsOA_iff_of_card_eq`,
  `isStrengthOA_iff_exists_pos_forall_subtupleFiberCount_eq`.
- `IsStrengthOA.isOrthogonalArray`, `IsOrthogonalArray.isStrengthOA`,
  `isStrengthOA_iff_exists_isOrthogonalArray`, `isStrengthOA_iff_isOrthogonalArray_of_card_eq`.
- `isStrengthOA_isotopism_iff_of_card_eq`, `isStrengthOA_isotopism_iff`,
  `isStrengthOA_isotopism_perm_iff`, `isStrengthOA_map_equiv_iff`,
  `isStrengthOA_add_right_iff`, `isStrengthOA_add_left_iff`.
- `IsStrengthOA.comp_col`, `ExistsOA.mono_degree`, `IsStrengthOA.mono`,
  `ExistsOA.mono_strength`, `isStrengthOA_zero_iff`,
  `IsStrengthOA.card_filter_col_mul_eq`, `IsStrengthOA.card_filter_pair_mul_eq`,
  `IsStrengthOA.card_filter_triple_mul_eq`.
- `IsStrengthOA.sumElim`, `ExistsOA.add_rows`, `ExistsOA.mul_rows`, `ExistsOA.rows_mul`,
  `OrthogonalArray.bushProd`, `IsStrengthOA.bushProd`, `ExistsOA.mul`.
- `OrthogonalArray.fullFactorialArray`, `OrthogonalArray.isStrengthOA_fullFactorialArray`,
  `existsOA_pow_self`, `isStrengthOA_of_card_sym_eq_one`, `existsOA_levels_one`,
  `OrthogonalArray.molsArray`, `OrthogonalArray.isStrengthOA_molsArray`,
  `LatinSquare.AreMutuallyOrthogonal.existsOA`, `existsOA_sq_succ_of_field`,
  `OrthogonalArray.evenParityOAFinFour`, `OrthogonalArray.repeatedRowArrayFinFour`,
  `exists_isStrengthOA_two_and_not_finFour`.

## References

* Fahim Rahim, Nicholas J. Cavenagh, *Row-column factorial designs with strength at least 2*,
  arXiv:2207.02397 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Subtuple fiber multiplicities -/

namespace OrthogonalArray

/-- Cardinality of `{i : R // ∀ j : Fin t, A i (e j) = w j}` in `A : R → C → α`. -/
noncomputable def subtupleFiberCount {R C α : Type*} {t : ℕ}
    (A : R → C → α) (e : Fin t ↪ C) (w : Fin t → α) : ℕ :=
  Nat.card {i : R // ∀ j : Fin t, A i (e j) = w j}

lemma subtupleFiberCount_def {R C α : Type*} {t : ℕ}
    (A : R → C → α) (e : Fin t ↪ C) (w : Fin t → α) :
    subtupleFiberCount A e w = Nat.card {i : R // ∀ j : Fin t, A i (e j) = w j} := rfl

/-- Over `[Fintype R] [DecidableEq α]`, `subtupleFiberCount` equals the `Finset.filter` card. -/
theorem subtupleFiberCount_eq_card_filter {R C α : Type*} [Fintype R] [DecidableEq α] {t : ℕ}
    (A : R → C → α) (e : Fin t ↪ C) (w : Fin t → α) :
    subtupleFiberCount A e w =
      (Finset.univ.filter (fun i : R ↦ ∀ j : Fin t, A i (e j) = w j)).card := by
  rw [subtupleFiberCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Congruence for `subtupleFiberCount` when arrays and target words agree on selected columns. -/
theorem subtupleFiberCount_congr {R C₁ C₂ α : Type*} {t : ℕ}
    {A₁ : R → C₁ → α} {A₂ : R → C₂ → α} {e₁ : Fin t ↪ C₁} {e₂ : Fin t ↪ C₂} {w₁ w₂ : Fin t → α}
    (hA : ∀ i j, A₁ i (e₁ j) = A₂ i (e₂ j)) (hw : ∀ j, w₁ j = w₂ j) :
    subtupleFiberCount A₁ e₁ w₁ = subtupleFiberCount A₂ e₂ w₂ := by
  rw [subtupleFiberCount_def, subtupleFiberCount_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun i ↦
    forall_congr' fun j ↦ by rw [hA i j, hw j])

@[simp] theorem subtupleFiberCount_zero {R C α : Type*} [Fintype R]
    (A : R → C → α) (e : Fin 0 ↪ C) (w : Fin 0 → α) :
    subtupleFiberCount A e w = Fintype.card R := by
  rw [subtupleFiberCount_def, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨Subtype.val, fun i ↦ ⟨i, fun j ↦ Fin.elim0 j⟩,
    fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem subtupleFiberCount_comp_row_equiv {R R' C α : Type*} {t : ℕ}
    (A : R → C → α) (σR : R' ≃ R) (e : Fin t ↪ C) (w : Fin t → α) :
    subtupleFiberCount (fun i' c ↦ A (σR i') c) e w = subtupleFiberCount A e w := by
  rw [subtupleFiberCount_def, subtupleFiberCount_def]
  exact Nat.card_congr (Equiv.subtypeEquiv σR fun _ ↦ Iff.rfl)

@[simp] theorem subtupleFiberCount_comp_col_embedding {R C C' α : Type*} {t : ℕ}
    (A : R → C → α) (f : C' ↪ C) (e : Fin t ↪ C') (w : Fin t → α) :
    subtupleFiberCount (fun i c' ↦ A i (f c')) e w = subtupleFiberCount A (e.trans f) w := rfl

@[simp] theorem subtupleFiberCount_comp_col_equiv {R C C' α : Type*} {t : ℕ}
    (A : R → C → α) (σC : C' ≃ C) (e : Fin t ↪ C') (w : Fin t → α) :
    subtupleFiberCount (fun i c' ↦ A i (σC c')) e w =
      subtupleFiberCount A (e.trans σC.toEmbedding) w := rfl

@[simp] theorem subtupleFiberCount_map_sym_equiv {R C α α' : Type*} {t : ℕ}
    (A : R → C → α) (π : C → (α ≃ α')) (e : Fin t ↪ C) (w : Fin t → α') :
    subtupleFiberCount (fun i c ↦ π c (A i c)) e w =
      subtupleFiberCount A e (fun j ↦ (π (e j)).symm (w j)) := by
  rw [subtupleFiberCount_def, subtupleFiberCount_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun i ↦
    forall_congr' fun j ↦ ((π (e j)).eq_symm_apply).symm)

/-- Reindexing the alphabet by a global equivalence `π : α ≃ α'` pulls back the target word. -/
theorem subtupleFiberCount_map_equiv {R C α α' : Type*} {t : ℕ}
    (A : R → C → α) (π : α ≃ α') (e : Fin t ↪ C) (w : Fin t → α') :
    subtupleFiberCount (fun i c ↦ π (A i c)) e w =
      subtupleFiberCount A e (fun j ↦ π.symm (w j)) :=
  subtupleFiberCount_map_sym_equiv A (fun _ ↦ π) e w

/-- Under a full isotopism `(σR, σC, π)`, `subtupleFiberCount` pulls back along `σC` and `π`. -/
theorem subtupleFiberCount_isotopism {R R' C C' α α' : Type*} {t : ℕ}
    (A : R → C → α) (σR : R' ≃ R) (σC : C' ≃ C) (π : C' → (α ≃ α'))
    (e : Fin t ↪ C') (w : Fin t → α') :
    subtupleFiberCount (fun i' c' ↦ π c' (A (σR i') (σC c'))) e w =
      subtupleFiberCount A (e.trans σC.toEmbedding) (fun j ↦ (π (e j)).symm (w j)) := by
  rw [subtupleFiberCount_map_sym_equiv, subtupleFiberCount_comp_row_equiv (fun i c' ↦ A i (σC c')),
    subtupleFiberCount_comp_col_equiv]

@[simp] theorem subtupleFiberCount_reindex {R C α : Type*} {t t' : ℕ}
    (A : R → C → α) (τ : Fin t' ≃ Fin t) (e : Fin t ↪ C) (w : Fin t' → α) :
    subtupleFiberCount A (τ.toEmbedding.trans e) w = subtupleFiberCount A e (w ∘ τ.symm) := by
  rw [subtupleFiberCount_def, subtupleFiberCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ ⟨fun h j ↦ ?_, fun h j' ↦ ?_⟩)
  · simpa using h (τ.symm j)
  · simpa using h (τ j')

/-- Partitioning `R` into the fibers of `i ↦ (j ↦ A i (e j))` sums all fiber counts to `|R|`. -/
theorem sum_subtupleFiberCount {R C α : Type*} [Fintype R] [Fintype α] {t : ℕ}
    (A : R → C → α) (e : Fin t ↪ C) :
    ∑ w : Fin t → α, subtupleFiberCount A e w = Fintype.card R := by
  classical
  let equiv : ((w : Fin t → α) × {i : R // ∀ j : Fin t, A i (e j) = w j}) ≃ R :=
    { toFun := fun x ↦ x.2.val
      invFun := fun i ↦ ⟨fun j ↦ A i (e j), ⟨i, fun _ ↦ rfl⟩⟩
      left_inv := fun ⟨w, ⟨i, hi⟩⟩ ↦ by obtain rfl : w = fun j ↦ A i (e j) := (funext hi).symm; rfl
      right_inv := fun _ ↦ rfl }
  have hcard : Fintype.card ((w : Fin t → α) × {i : R // ∀ j : Fin t, A i (e j) = w j}) =
      Fintype.card R := Fintype.card_congr equiv
  rw [← hcard, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [subtupleFiberCount_def, Nat.card_eq_fintype_card]

/-! ### Core predicate `IsStrengthOA`, index, and `ExistsOA` -/

section CorePredicates
variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α]

/-- An array `A : R → C → α` is an orthogonal array of strength `t` when `0 < |R|`, `0 < |α|`,
`t ≤ |C|`, and `subtupleFiberCount A e w * Fintype.card α ^ t = Fintype.card R` for all `e, w`. -/
def IsStrengthOA (t : ℕ) (A : R → C → α) : Prop :=
  0 < Fintype.card R ∧ 0 < Fintype.card α ∧ t ≤ Fintype.card C ∧
    ∀ (e : Fin t ↪ C) (w : Fin t → α),
      OrthogonalArray.subtupleFiberCount A e w * Fintype.card α ^ t = Fintype.card R

lemma isStrengthOA_def (t : ℕ) (A : R → C → α) :
    IsStrengthOA t A =
      (0 < Fintype.card R ∧ 0 < Fintype.card α ∧ t ≤ Fintype.card C ∧
        ∀ (e : Fin t ↪ C) (w : Fin t → α),
          OrthogonalArray.subtupleFiberCount A e w * Fintype.card α ^ t = Fintype.card R) := rfl

@[simp, grind =] lemma isStrengthOA_iff {t : ℕ} {A : R → C → α} :
    IsStrengthOA t A ↔
      0 < Fintype.card R ∧ 0 < Fintype.card α ∧ t ≤ Fintype.card C ∧
        ∀ (e : Fin t ↪ C) (w : Fin t → α),
          OrthogonalArray.subtupleFiberCount A e w * Fintype.card α ^ t = Fintype.card R := Iff.rfl

end CorePredicates

namespace IsStrengthOA
section Projections
variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α] {t : ℕ} {A : R → C → α}

/-- An orthogonal array has a positive number of runs (`0 < Fintype.card R`). -/
theorem card_rows_pos (h : IsStrengthOA t A) : 0 < Fintype.card R := h.1

/-- An orthogonal array has a positive alphabet cardinality (`0 < Fintype.card α`). -/
theorem card_sym_pos (h : IsStrengthOA t A) : 0 < Fintype.card α := h.2.1

/-- The strength `t` of an orthogonal array is at most `Fintype.card C`. -/
theorem le_card_cols (h : IsStrengthOA t A) : t ≤ Fintype.card C := h.2.2.1

/-- Multiplicative fiber balance `subtupleFiberCount A e w * |α| ^ t = |R|`. -/
theorem subtupleFiberCount_mul_pow (h : IsStrengthOA t A) (e : Fin t ↪ C) (w : Fin t → α) :
    OrthogonalArray.subtupleFiberCount A e w * Fintype.card α ^ t = Fintype.card R := h.2.2.2 e w

/-- The run index type `R` of an orthogonal array is nonempty. -/
theorem nonempty_rows (h : IsStrengthOA t A) : Nonempty R :=
  Fintype.card_pos_iff.mp h.card_rows_pos

/-- The symbol alphabet `α` of an orthogonal array is nonempty. -/
theorem nonempty_sym (h : IsStrengthOA t A) : Nonempty α :=
  Fintype.card_pos_iff.mp h.card_sym_pos

/-- Any orthogonal array of strength `t` admits at least one `t`-column embedding `Fin t ↪ C`. -/
theorem nonempty_embedding (h : IsStrengthOA t A) : Nonempty (Fin t ↪ C) :=
  ⟨(Fin.castLEEmb h.le_card_cols).trans (Fintype.equivFin C).symm.toEmbedding⟩

/-- In an orthogonal array of strength `t`, `Fintype.card α ^ t` divides `Fintype.card R`. -/
theorem dvd_card_rows (h : IsStrengthOA t A) : Fintype.card α ^ t ∣ Fintype.card R := by
  obtain ⟨e⟩ := h.nonempty_embedding; obtain ⟨s₀⟩ := h.nonempty_sym
  exact ⟨OrthogonalArray.subtupleFiberCount A e (fun _ ↦ s₀),
    by rw [mul_comm, h.subtupleFiberCount_mul_pow]⟩

/-- The multiplicity index `μ = Fintype.card R / Fintype.card α ^ t` of an orthogonal array. -/
def index : IsStrengthOA t A → ℕ := fun _ ↦ Fintype.card R / Fintype.card α ^ t

lemma index_def (h : IsStrengthOA t A) : h.index = Fintype.card R / Fintype.card α ^ t := rfl

/-- The index `h.index` satisfies `h.index * Fintype.card α ^ t = Fintype.card R`. -/
theorem index_mul_pow_eq_card (h : IsStrengthOA t A) :
    h.index * Fintype.card α ^ t = Fintype.card R := Nat.div_mul_cancel h.dvd_card_rows

/-- The index of an orthogonal array is strictly positive (`0 < h.index`). -/
theorem index_pos (h : IsStrengthOA t A) : 0 < h.index := by
  refine Nat.pos_of_ne_zero fun hzero ↦ ?_
  have hcard := h.index_mul_pow_eq_card
  rw [hzero, zero_mul] at hcard; exact h.card_rows_pos.ne hcard

/-- Every `t`-tuple fiber has cardinality `Fintype.card R / Fintype.card α ^ t`. -/
theorem subtupleFiberCount_eq_div (h : IsStrengthOA t A) (e : Fin t ↪ C) (w : Fin t → α) :
    OrthogonalArray.subtupleFiberCount A e w = Fintype.card R / Fintype.card α ^ t :=
  Nat.eq_div_of_mul_eq_left (pow_ne_zero t h.card_sym_pos.ne') (h.subtupleFiberCount_mul_pow e w)

/-- Every `t`-tuple fiber of an orthogonal array has cardinality equal to `h.index`. -/
theorem subtupleFiberCount_eq_index (h : IsStrengthOA t A) (e : Fin t ↪ C) (w : Fin t → α) :
    OrthogonalArray.subtupleFiberCount A e w = h.index := h.subtupleFiberCount_eq_div e w

/-- Every `t`-tuple fiber of an orthogonal array is nonempty (`0 < subtupleFiberCount A e w`). -/
theorem subtupleFiberCount_pos (h : IsStrengthOA t A) (e : Fin t ↪ C) (w : Fin t → α) :
    0 < OrthogonalArray.subtupleFiberCount A e w :=
  (h.subtupleFiberCount_eq_index e w).symm ▸ h.index_pos

/-- Every `t`-column projection `i ↦ (j ↦ A i (e j))` of an orthogonal array is surjective. -/
theorem surjective_subtuple (h : IsStrengthOA t A) (e : Fin t ↪ C) :
    Function.Surjective (fun i : R ↦ fun j : Fin t ↦ A i (e j)) := fun w ↦ by
  have hpos := h.subtupleFiberCount_pos e w
  rw [OrthogonalArray.subtupleFiberCount_def, Nat.card_pos_iff] at hpos
  obtain ⟨⟨i, hi⟩, _⟩ := hpos; exact ⟨i, funext hi⟩

end Projections
end IsStrengthOA

section UniformMultiplicity
variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α] {t : ℕ} {A : R → C → α}

/-- Uniform-multiplicity characterization of strength-`t` orthogonal arrays. -/
theorem isStrengthOA_iff_exists_pos_forall_subtupleFiberCount_eq :
    IsStrengthOA t A ↔
      0 < Fintype.card α ∧ t ≤ Fintype.card C ∧
        ∃ μ > 0, ∀ (e : Fin t ↪ C) (w : Fin t → α),
          OrthogonalArray.subtupleFiberCount A e w = μ := by
  refine ⟨fun h ↦ ⟨h.card_sym_pos, h.le_card_cols, h.index, h.index_pos,
    h.subtupleFiberCount_eq_index⟩, ?_⟩
  rintro ⟨hα, ht, μ, hμ, hconst⟩
  let e₀ : Fin t ↪ C := (Fin.castLEEmb ht).trans (Fintype.equivFin C).symm.toEmbedding
  have hcard_eq : ∀ e : Fin t ↪ C, μ * Fintype.card α ^ t = Fintype.card R := fun e ↦ by
    rw [← OrthogonalArray.sum_subtupleFiberCount A e]; simp [hconst e, mul_comm]
  have hpow : 0 < Fintype.card α ^ t := Nat.pos_of_ne_zero (pow_ne_zero t hα.ne')
  exact ⟨hcard_eq e₀ ▸ Nat.mul_pos hμ hpow, hα, ht, fun e w ↦ (hconst e w).symm ▸ hcard_eq e⟩

/-- When `t ≤ |C|` and all `t`-tuple fibers of `A` have multiplicity `μ`, `|R| = μ * |α| ^ t`. -/
theorem card_rows_eq_mul_pow_of_forall_subtupleFiberCount_eq {μ : ℕ} (ht : t ≤ Fintype.card C)
    (hconst : ∀ (e : Fin t ↪ C) (w : Fin t → α), OrthogonalArray.subtupleFiberCount A e w = μ) :
    Fintype.card R = μ * Fintype.card α ^ t := by
  let e₀ : Fin t ↪ C := (Fin.castLEEmb ht).trans (Fintype.equivFin C).symm.toEmbedding
  rw [← OrthogonalArray.sum_subtupleFiberCount A e₀]; simp [hconst e₀, mul_comm]

end UniformMultiplicity

/-! ### Bridge with fixed-index subset-fiber orthogonal arrays (`IsOrthogonalArray`) -/

section BasicBridge

/-- Any `IsStrengthOA t A` satisfies the fixed-index subset predicate
`IsOrthogonalArray A t h.index`. -/
theorem IsStrengthOA.isOrthogonalArray {R C α : Type*} [Fintype R] [Fintype C] [Fintype α]
    [DecidableEq α] {t : ℕ} {A : R → C → α} (h : IsStrengthOA t A) :
    IsOrthogonalArray A t h.index := by
  classical
  intro S hS w
  let eS : Fin t ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  let e : Fin t ↪ C := ⟨fun j ↦ (eS j).val, fun j₁ j₂ hj ↦ eS.injective (Subtype.ext hj)⟩
  let w' : Fin t → α := fun j ↦ w (eS j)
  have hidx := h.subtupleFiberCount_eq_index e w'
  rw [subtupleFiberCount_eq_card_filter] at hidx
  have hfilter :
      (Finset.univ.filter fun i : R ↦ (fun c : S ↦ A i c) = w) =
        Finset.univ.filter (fun i : R ↦ ∀ j : Fin t, A i (e j) = w' j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Subtype.forall]
    refine ⟨fun hi j ↦ hi (eS j).val (eS j).property, fun hi c hc ↦ ?_⟩
    obtain ⟨j, hj⟩ := eS.surjective ⟨c, hc⟩
    have hc_eq : e j = c := congrArg Subtype.val hj
    have hw_eq : w' j = w ⟨c, hc⟩ := congrArg w hj
    simpa [hc_eq, hw_eq] using hi j
  rw [hfilter, hidx]

/-- Any fixed-index `IsOrthogonalArray A t lam` with `0 < |R|`, `0 < |α|`, and `t ≤ |C|` satisfies
`IsStrengthOA t A`. -/
theorem IsOrthogonalArray.isStrengthOA {R C α : Type*} [Fintype R] [Fintype C] [Fintype α]
    [DecidableEq α] {t lam : ℕ} {A : R → C → α}
    (hR : 0 < Fintype.card R) (hα : 0 < Fintype.card α) (ht : t ≤ Fintype.card C)
    (h : IsOrthogonalArray A t lam) : IsStrengthOA t A := by
  classical
  refine ⟨hR, hα, ht, fun e w ↦ ?_⟩
  let S : Finset C := Finset.univ.map e
  have hS : S.card = t := by simp [S]
  let eS : Fin t ≃ S :=
    { toFun := fun j ↦ ⟨e j, Finset.mem_map_of_mem e (Finset.mem_univ j)⟩
      invFun := fun c ↦ Classical.choose (Finset.mem_map.mp c.property)
      left_inv := fun j ↦ e.injective
        (Classical.choose_spec
          (Finset.mem_map.mp (Finset.mem_map_of_mem e (Finset.mem_univ j)))).2
      right_inv := fun c ↦ Subtype.ext
        (Classical.choose_spec (Finset.mem_map.mp c.property)).2 }
  let w' : S → α := fun c ↦ w (eS.symm c)
  have hsub := h.card_filter_eq hS w'
  have hfilter :
      (Finset.univ.filter fun i : R ↦ (fun c : S ↦ A i c) = w') =
        Finset.univ.filter (fun i : R ↦ ∀ j : Fin t, A i (e j) = w j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Subtype.forall]
    refine ⟨fun hi j ↦ ?_, fun hi c hc ↦ ?_⟩
    · have hj := hi (e j) (Finset.mem_map_of_mem e (Finset.mem_univ j))
      have heS : eS.symm ⟨e j, Finset.mem_map_of_mem e (Finset.mem_univ j)⟩ = j :=
        eS.symm_apply_apply j
      simpa [w', heS] using hj
    · obtain ⟨j, hj⟩ := eS.surjective ⟨c, hc⟩
      have hc_eq : e j = c := congrArg Subtype.val hj
      have hw_eq : w' ⟨c, hc⟩ = w j := by simp [w', ← hj]
      simpa [hc_eq, hw_eq] using hi j
  rw [subtupleFiberCount_eq_card_filter, ← hfilter, hsub, ← h.card_rows_eq ht]

/-- Equivalence between `IsStrengthOA t A` and non-degenerate fixed-index `IsOrthogonalArray`. -/
theorem isStrengthOA_iff_exists_isOrthogonalArray {R C α : Type*}
    [Fintype R] [Fintype C] [Fintype α] [DecidableEq α]
    {t : ℕ} {A : R → C → α} :
    IsStrengthOA t A ↔
      0 < Fintype.card R ∧ 0 < Fintype.card α ∧ t ≤ Fintype.card C ∧
        ∃ lam : ℕ, IsOrthogonalArray A t lam :=
  ⟨fun h ↦ ⟨h.card_rows_pos, h.card_sym_pos, h.le_card_cols, h.index, h.isOrthogonalArray⟩,
    fun ⟨hR, hα, ht, _, h⟩ ↦ h.isStrengthOA hR hα ht⟩

/-- Equivalence between `IsStrengthOA t A` and `IsOrthogonalArray A t lam` under
`|R| = lam * |α| ^ t`. -/
theorem isStrengthOA_iff_isOrthogonalArray_of_card_eq {R C α : Type*}
    [Fintype R] [Fintype C] [Fintype α] [DecidableEq α]
    {t lam : ℕ} {A : R → C → α}
    (hR : 0 < Fintype.card R) (hα : 0 < Fintype.card α) (ht : t ≤ Fintype.card C)
    (hcard : Fintype.card R = lam * Fintype.card α ^ t) :
    IsStrengthOA t A ↔ IsOrthogonalArray A t lam := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isStrengthOA hR hα ht⟩
  have hpow : 0 < Fintype.card α ^ t := Nat.pos_of_ne_zero (pow_ne_zero t hα.ne')
  have hidx : h.index = lam := Nat.eq_of_mul_eq_mul_right hpow
    (h.index_mul_pow_eq_card.trans hcard)
  exact hidx ▸ h.isOrthogonalArray

end BasicBridge

/-- Parameter existence `ExistsOA N k q t` on `Fin N → Fin k → Fin q`. -/
def ExistsOA (N k q t : ℕ) : Prop := ∃ A : Fin N → Fin k → Fin q, IsStrengthOA t A

lemma existsOA_def (N k q t : ℕ) :
    ExistsOA N k q t = ∃ A : Fin N → Fin k → Fin q, IsStrengthOA t A := rfl

@[simp, grind =] lemma existsOA_iff {N k q t : ℕ} :
    ExistsOA N k q t ↔ ∃ A : Fin N → Fin k → Fin q, IsStrengthOA t A := Iff.rfl

namespace ExistsOA
/-- `ExistsOA N k q t` implies `0 < N`. -/
theorem pos_left {N k q t : ℕ} (h : ExistsOA N k q t) : 0 < N := by
  obtain ⟨_, hA⟩ := h; simpa using hA.card_rows_pos

/-- `ExistsOA N k q t` implies `0 < q`. -/
theorem pos_levels {N k q t : ℕ} (h : ExistsOA N k q t) : 0 < q := by
  obtain ⟨_, hA⟩ := h; simpa using hA.card_sym_pos

/-- `ExistsOA N k q t` implies `t ≤ k`. -/
theorem le_degree {N k q t : ℕ} (h : ExistsOA N k q t) : t ≤ k := by
  obtain ⟨_, hA⟩ := h; simpa using hA.le_card_cols

/-- `ExistsOA N k q t` implies `q ^ t ∣ N`. -/
theorem pow_dvd {N k q t : ℕ} (h : ExistsOA N k q t) : q ^ t ∣ N := by
  obtain ⟨_, hA⟩ := h; simpa using hA.dvd_card_rows
end ExistsOA

/-! ### Isotopism invariance, group translations, and general carrier equivalence -/

section Isotopism
variable {R R' C C' α α' : Type*} [Fintype R] [Fintype R'] [Fintype C] [Fintype C']
  [Fintype α] [Fintype α'] {t : ℕ} {A : R → C → α}

/-- Isotopism invariance under `σR`, `σC`, and `π : C' → (α ≃ α')` when `|α'| = |α|`. -/
theorem isStrengthOA_isotopism_iff_of_card_eq
    (σR : R' ≃ R) (σC : C' ≃ C) (π : C' → (α ≃ α')) (hα : Fintype.card α' = Fintype.card α) :
    IsStrengthOA t (fun i' c' ↦ π c' (A (σR i') (σC c'))) ↔ IsStrengthOA t A := by
  have hR : Fintype.card R' = Fintype.card R := Fintype.card_congr σR
  have hC : Fintype.card C' = Fintype.card C := Fintype.card_congr σC
  simp only [isStrengthOA_iff, hR, hC, hα, OrthogonalArray.subtupleFiberCount_isotopism]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h e w
    let e' : Fin t ↪ C' := e.trans σC.symm.toEmbedding
    have he' : e'.trans σC.toEmbedding = e := by ext j; exact σC.apply_symm_apply (e j)
    let w' : Fin t → α' := fun j ↦ π (e' j) (w j)
    have hw' : (fun j ↦ (π (e' j)).symm (w' j)) = w := by
      ext j; exact (π (e' j)).symm_apply_apply (w j)
    simpa [he', hw'] using h e' w'
  · exact fun h e' w' ↦ h (e'.trans σC.toEmbedding) (fun j ↦ (π (e' j)).symm (w' j))

/-- Isotopism invariance under `σR`, `σC`, and `π : C' → (α ≃ α')` on a nonempty factor set `C'`. -/
theorem isStrengthOA_isotopism_iff [Nonempty C']
    (σR : R' ≃ R) (σC : C' ≃ C) (π : C' → (α ≃ α')) :
    IsStrengthOA t (fun i' c' ↦ π c' (A (σR i') (σC c'))) ↔ IsStrengthOA t A := by
  obtain ⟨c₀⟩ := ‹Nonempty C'›
  exact isStrengthOA_isotopism_iff_of_card_eq σR σC π (Fintype.card_congr (π c₀)).symm

/-- Isotopism invariance at positive strength `t ≠ 0` under `σR`, `σC`, and `π : C' → (α ≃ α')`. -/
theorem isStrengthOA_isotopism_iff_of_ne_zero (ht : t ≠ 0)
    (σR : R' ≃ R) (σC : C' ≃ C) (π : C' → (α ≃ α')) :
    IsStrengthOA t (fun i' c' ↦ π c' (A (σR i') (σC c'))) ↔ IsStrengthOA t A := by
  rcases isEmpty_or_nonempty C' with hEmpty | hNonempty
  · have hC' : Fintype.card C' = 0 := Fintype.card_eq_zero
    have hC : Fintype.card C = 0 := (Fintype.card_congr σC).symm.trans hC'
    exact ⟨fun h ↦ (ht (Nat.eq_zero_of_le_zero (hC' ▸ h.le_card_cols))).elim,
      fun h ↦ (ht (Nat.eq_zero_of_le_zero (hC ▸ h.le_card_cols))).elim⟩
  · exact isStrengthOA_isotopism_iff σR σC π

/-- Isotopism invariance under `σR`, `σC`, and a single global symbol bijection `π : α ≃ α'`. -/
theorem isStrengthOA_map_equiv_iff (σR : R' ≃ R) (σC : C' ≃ C) (π : α ≃ α') :
    IsStrengthOA t (fun i' c' ↦ π (A (σR i') (σC c'))) ↔ IsStrengthOA t A :=
  isStrengthOA_isotopism_iff_of_card_eq σR σC (fun _ ↦ π) (Fintype.card_congr π).symm

/-- Forward transport of `IsStrengthOA t` along row, column, and global symbol equivalences. -/
theorem IsStrengthOA.map_equiv (h : IsStrengthOA t A)
    (σR : R' ≃ R) (σC : C' ≃ C) (π : α ≃ α') :
    IsStrengthOA t (fun i' c' ↦ π (A (σR i') (σC c'))) :=
  (isStrengthOA_map_equiv_iff σR σC π).mpr h
end Isotopism

/-- Isotopism invariance under `σR`, `σC`, and columnwise permutations `π : C' → Equiv.Perm α`. -/
theorem isStrengthOA_isotopism_perm_iff
    {R R' C C' α : Type*} [Fintype R] [Fintype R'] [Fintype C] [Fintype C'] [Fintype α]
    {t : ℕ} {A : R → C → α} (σR : R' ≃ R) (σC : C' ≃ C) (π : C' → Equiv.Perm α) :
    IsStrengthOA t (fun i' c' ↦ π c' (A (σR i') (σC c'))) ↔ IsStrengthOA t A :=
  isStrengthOA_isotopism_iff_of_card_eq σR σC π rfl

/-- Reindexing rows by `σR : R' ≃ R` preserves `IsStrengthOA t`. -/
theorem isStrengthOA_comp_row_equiv_iff
    {R R' C α : Type*} [Fintype R] [Fintype R'] [Fintype C] [Fintype α]
    {t : ℕ} {A : R → C → α} (σR : R' ≃ R) :
    IsStrengthOA t (fun i' c ↦ A (σR i') c) ↔ IsStrengthOA t A :=
  isStrengthOA_map_equiv_iff σR (Equiv.refl C) (Equiv.refl α)

/-- Reindexing columns by `σC : C' ≃ C` preserves `IsStrengthOA t`. -/
theorem isStrengthOA_comp_col_equiv_iff
    {R C C' α : Type*} [Fintype R] [Fintype C] [Fintype C'] [Fintype α]
    {t : ℕ} {A : R → C → α} (σC : C' ≃ C) :
    IsStrengthOA t (fun i c' ↦ A i (σC c')) ↔ IsStrengthOA t A :=
  isStrengthOA_map_equiv_iff (Equiv.refl R) σC (Equiv.refl α)

/-- Mapping all entries by `π : α ≃ α'` preserves `IsStrengthOA t`. -/
theorem isStrengthOA_comp_sym_equiv_iff
    {R C α α' : Type*} [Fintype R] [Fintype C] [Fintype α] [Fintype α']
    {t : ℕ} {A : R → C → α} (π : α ≃ α') :
    IsStrengthOA t (fun i c ↦ π (A i c)) ↔ IsStrengthOA t A :=
  isStrengthOA_map_equiv_iff (Equiv.refl R) (Equiv.refl C) π

section IsotopismGroup
variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α] [AddGroup α] {t : ℕ} {A : R → C → α}
/-- Right columnwise translation `(i, c) ↦ A i c + v c` preserves `IsStrengthOA t`. -/
theorem isStrengthOA_add_right_iff (v : C → α) :
    IsStrengthOA t (fun i c ↦ A i c + v c) ↔ IsStrengthOA t A :=
  isStrengthOA_isotopism_perm_iff (Equiv.refl R) (Equiv.refl C) (fun c ↦ Equiv.addRight (v c))

/-- Left columnwise translation `(i, c) ↦ v c + A i c` preserves `IsStrengthOA t`. -/
theorem isStrengthOA_add_left_iff (v : C → α) :
    IsStrengthOA t (fun i c ↦ v c + A i c) ↔ IsStrengthOA t A :=
  isStrengthOA_isotopism_perm_iff (Equiv.refl R) (Equiv.refl C) (fun c ↦ Equiv.addLeft (v c))

/-- Forward right columnwise translation of an orthogonal array over an additive group `α`. -/
theorem IsStrengthOA.add_right (h : IsStrengthOA t A) (v : C → α) :
    IsStrengthOA t (fun i c ↦ A i c + v c) := (isStrengthOA_add_right_iff v).mpr h

/-- Forward left columnwise translation of an orthogonal array over an additive group `α`. -/
theorem IsStrengthOA.add_left (h : IsStrengthOA t A) (v : C → α) :
    IsStrengthOA t (fun i c ↦ v c + A i c) := (isStrengthOA_add_left_iff v).mpr h
end IsotopismGroup

section CarrierEquiv
variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α]
/-- Equivalence between `ExistsOA N k q t` and existence on carriers of cardinalities `N, k, q`. -/
theorem existsOA_iff_of_card_eq {N k q t : ℕ}
    (hR : Fintype.card R = N) (hC : Fintype.card C = k) (hα : Fintype.card α = q) :
    ExistsOA N k q t ↔ ∃ A : R → C → α, IsStrengthOA t A := by
  subst hR hC hα
  let eR : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
  let eC : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  exact ⟨fun ⟨B, hB⟩ ↦ ⟨fun i c ↦ eα.symm (B (eR.symm i) (eC.symm c)),
      hB.map_equiv eR.symm eC.symm eα.symm⟩,
    fun ⟨A, hA⟩ ↦ ⟨fun i c ↦ eα (A (eR i) (eC c)), hA.map_equiv eR eC eα⟩⟩

/-- Any orthogonal array `A : R → C → α` of strength `t` witnesses `ExistsOA |R| |C| |α| t`. -/
theorem IsStrengthOA.existsOA {t : ℕ} {A : R → C → α} (h : IsStrengthOA t A) :
    ExistsOA (Fintype.card R) (Fintype.card C) (Fintype.card α) t :=
  (existsOA_iff_of_card_eq rfl rfl rfl).mpr ⟨A, h⟩

/-- Any orthogonal array `A` of strength `t` with cardinalities `N, k, q` witnesses `ExistsOA`. -/
theorem IsStrengthOA.existsOA_of_card_eq {N k q t : ℕ} {A : R → C → α}
    (h : IsStrengthOA t A)
    (hR : Fintype.card R = N) (hC : Fintype.card C = k) (hα : Fintype.card α = q) :
    ExistsOA N k q t := (existsOA_iff_of_card_eq hR hC hα).mpr ⟨A, h⟩
end CarrierEquiv

/-! ### Column projection, downward strength reduction, and low-strength fiber equations -/

/-- Column projection (factor deletion) along `f : C' ↪ C` with `t ≤ Fintype.card C'`. -/
theorem IsStrengthOA.comp_col
    {R C C' α : Type*} [Fintype R] [Fintype C] [Fintype C'] [Fintype α]
    {t : ℕ} {A : R → C → α} (h : IsStrengthOA t A) (f : C' ↪ C) (ht : t ≤ Fintype.card C') :
    IsStrengthOA t (fun i c' ↦ A i (f c')) :=
  ⟨h.card_rows_pos, h.card_sym_pos, ht, fun e' w ↦ by
    rw [OrthogonalArray.subtupleFiberCount_comp_col_embedding]
    exact h.subtupleFiberCount_mul_pow (e'.trans f) w⟩

/-- Deleting factors in `ExistsOA`: `t ≤ k' → k' ≤ k → ExistsOA N k q t → ExistsOA N k' q t`. -/
theorem ExistsOA.mono_degree {N k k' q t : ℕ} (ht : t ≤ k') (hk : k' ≤ k)
    (h : ExistsOA N k q t) : ExistsOA N k' q t := by
  obtain ⟨A, hA⟩ := h
  exact ⟨fun i c' ↦ A i (Fin.castLEEmb hk c'), hA.comp_col (Fin.castLEEmb hk) (by simpa using ht)⟩

section StrengthMono
variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α]

/-- One-step strength reduction: every orthogonal array of strength `t + 1` has strength `t`. -/
theorem IsStrengthOA.of_succ {t : ℕ} {A : R → C → α}
    (h : IsStrengthOA (t + 1) A) : IsStrengthOA t A := by
  classical
  refine ⟨h.card_rows_pos, h.card_sym_pos, Nat.le_of_succ_le h.le_card_cols, fun e w ↦ ?_⟩
  have hlt : (Finset.univ.map e).card < (Finset.univ : Finset C).card := by
    simpa using Nat.lt_of_succ_le h.le_card_cols
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hne : ∀ j : Fin t, e j ≠ c₀ := fun j hj ↦
    hc₀ (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, hj⟩)
  let e' : Fin (t + 1) ↪ C := ⟨Fin.cons (α := fun _ ↦ C) c₀ e, by
    intro x y; refine Fin.cases ?_ ?_ x <;> refine Fin.cases ?_ ?_ y
    exacts [fun _ ↦ rfl, fun j hj ↦ (hne j hj.symm).elim, fun i hi ↦ (hne i hi).elim,
      fun i j hij ↦ congrArg Fin.succ (e.injective hij)]⟩
  let extWord : α → Fin (t + 1) → α := fun s ↦ Fin.cons (α := fun _ ↦ α) s w
  let splitEquiv :
      {i : R // ∀ j : Fin t, A i (e j) = w j} ≃
        (s : α) × {i : R // ∀ k : Fin (t + 1), A i (e' k) = extWord s k} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨A i c₀, ⟨i, fun k ↦ by
        refine Fin.cases ?_ ?_ k
        · rfl
        · exact fun j ↦ hi j⟩⟩
      invFun := fun ⟨_, ⟨i, hi⟩⟩ ↦ ⟨i, fun j ↦ hi j.succ⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨s, ⟨i, hi⟩⟩ ↦ by have hs : A i c₀ = s := hi 0; cases hs; rfl }
  have hsum : OrthogonalArray.subtupleFiberCount A e w =
      ∑ s : α, OrthogonalArray.subtupleFiberCount A e' (extWord s) := by
    rw [OrthogonalArray.subtupleFiberCount_def, Nat.card_eq_fintype_card,
      Fintype.card_congr splitEquiv, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [OrthogonalArray.subtupleFiberCount_def, Nat.card_eq_fintype_card]
  have hconst : ∑ s : α, OrthogonalArray.subtupleFiberCount A e' (extWord s) =
      Fintype.card α * h.index := by simp [h.subtupleFiberCount_eq_index]
  rw [hsum, hconst]
  calc
    (Fintype.card α * h.index) * Fintype.card α ^ t
      = h.index * Fintype.card α ^ (t + 1) := by ring
    _ = Fintype.card R := h.index_mul_pow_eq_card

/-- Downward strength reduction: `t' ≤ t` preserves `IsStrengthOA` from `t` to `t'`. -/
theorem IsStrengthOA.mono {t t' : ℕ} {A : R → C → α}
    (h : IsStrengthOA t A) (ht' : t' ≤ t) : IsStrengthOA t' A := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht'; subst hd; clear ht'
  induction d with | zero => exact h | succ _ ih => exact ih h.of_succ

/-- Under strength reduction from `t` to `t' ≤ t`, the index multiplies by `|α| ^ (t - t')`. -/
theorem IsStrengthOA.index_mono {t t' : ℕ} {A : R → C → α}
    (h : IsStrengthOA t A) (ht' : t' ≤ t) :
    (h.mono ht').index = h.index * Fintype.card α ^ (t - t') := by
  have hpow : 0 < Fintype.card α ^ t' := Nat.pos_of_ne_zero (pow_ne_zero t' h.card_sym_pos.ne')
  refine Nat.eq_of_mul_eq_mul_right hpow ?_
  rw [(h.mono ht').index_mul_pow_eq_card, mul_assoc, ← pow_add, Nat.sub_add_cancel ht',
    h.index_mul_pow_eq_card]

/-- Strength-`0` characterization: `IsStrengthOA 0 A` holds iff `0 < |R| ∧ 0 < |α|`. -/
theorem isStrengthOA_zero_iff {A : R → C → α} :
    IsStrengthOA 0 A ↔ 0 < Fintype.card R ∧ 0 < Fintype.card α := by
  simp [isStrengthOA_iff]

end StrengthMono

/-- Monotonicity of `ExistsOA` in strength: `t' ≤ t → ExistsOA N k q t → ExistsOA N k q t'`. -/
theorem ExistsOA.mono_strength {N k q t t' : ℕ} (ht' : t' ≤ t) (h : ExistsOA N k q t) :
    ExistsOA N k q t' := by obtain ⟨A, hA⟩ := h; exact ⟨A, hA.mono ht'⟩

/-- Characterization of `ExistsOA N k q 0` by `0 < N ∧ 0 < q`. -/
theorem existsOA_zero_iff {N k q : ℕ} : ExistsOA N k q 0 ↔ 0 < N ∧ 0 < q :=
  ⟨fun h ↦ ⟨h.pos_left, h.pos_levels⟩, fun ⟨hN, hq⟩ ↦
    ⟨fun _ _ ↦ ⟨0, hq⟩, isStrengthOA_zero_iff.mpr ⟨by simpa using hN, by simpa using hq⟩⟩⟩

section LowStrengthFibers
variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α] [DecidableEq α] {A : R → C → α}

/-- Single-column fiber balance at strength `1` over a decidable alphabet `α`. -/
theorem IsStrengthOA.card_filter_col_mul_eq (h : IsStrengthOA 1 A) (c : C) (s : α) :
    (Finset.univ.filter (fun i : R ↦ A i c = s)).card * Fintype.card α = Fintype.card R := by
  let e : Fin 1 ↪ C := ⟨fun _ ↦ c, fun x y _ ↦ Subsingleton.elim x y⟩
  have hsub := h.subtupleFiberCount_mul_pow e (fun _ ↦ s)
  rw [OrthogonalArray.subtupleFiberCount_eq_card_filter, pow_one] at hsub
  have hfin : (Finset.univ.filter (fun i : R ↦ ∀ j : Fin 1, A i (e j) = s)).card =
      (Finset.univ.filter (fun i : R ↦ A i c = s)).card := by
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_one]; rfl
  rwa [hfin] at hsub

/-- Two-column fiber balance at strength `2` for distinct columns `c₁ ≠ c₂`. -/
theorem IsStrengthOA.card_filter_pair_mul_eq
    (h : IsStrengthOA 2 A) {c₁ c₂ : C} (hne : c₁ ≠ c₂) (s₁ s₂ : α) :
    (Finset.univ.filter (fun i : R ↦ A i c₁ = s₁ ∧ A i c₂ = s₂)).card *
        Fintype.card α ^ 2 = Fintype.card R := by
  let e : Fin 2 ↪ C := ⟨![c₁, c₂], fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all⟩
  have hsub := h.subtupleFiberCount_mul_pow e ![s₁, s₂]
  rw [OrthogonalArray.subtupleFiberCount_eq_card_filter] at hsub
  have hfin :
      (Finset.univ.filter (fun i : R ↦ ∀ j : Fin 2, A i (e j) = (![s₁, s₂] : Fin 2 → α) j)).card =
        (Finset.univ.filter (fun i : R ↦ A i c₁ = s₁ ∧ A i c₂ = s₂)).card := by
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_two]; rfl
  rwa [hfin] at hsub

/-- Three-column fiber balance at strength `3` for pairwise distinct columns `c₁, c₂, c₃`. -/
theorem IsStrengthOA.card_filter_triple_mul_eq (h : IsStrengthOA 3 A) {c₁ c₂ c₃ : C}
    (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃) (s₁ s₂ s₃ : α) :
    (Finset.univ.filter (fun i : R ↦ A i c₁ = s₁ ∧ A i c₂ = s₂ ∧ A i c₃ = s₃)).card *
        Fintype.card α ^ 3 = Fintype.card R := by
  let e : Fin 3 ↪ C := ⟨![c₁, c₂, c₃], fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all⟩
  have hsub := h.subtupleFiberCount_mul_pow e ![s₁, s₂, s₃]
  rw [OrthogonalArray.subtupleFiberCount_eq_card_filter] at hsub
  have hfin :
      (Finset.univ.filter
        (fun i : R ↦ ∀ j : Fin 3, A i (e j) = (![s₁, s₂, s₃] : Fin 3 → α) j)).card =
        (Finset.univ.filter (fun i : R ↦ A i c₁ = s₁ ∧ A i c₂ = s₂ ∧ A i c₃ = s₃)).card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]; rfl
  rwa [hfin] at hsub

end LowStrengthFibers

/-! ### Vertical row concatenation and Bush's Kronecker product -/

@[simp] theorem subtupleFiberCount_sumElim {R₁ R₂ C α : Type*} [Finite R₁] [Finite R₂] {t : ℕ}
    (A₁ : R₁ → C → α) (A₂ : R₂ → C → α) (e : Fin t ↪ C) (w : Fin t → α) :
    subtupleFiberCount (Sum.elim A₁ A₂) e w =
      subtupleFiberCount A₁ e w + subtupleFiberCount A₂ e w := by
  rw [subtupleFiberCount_def, subtupleFiberCount_def, subtupleFiberCount_def, ← Nat.card_sum]
  exact Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | Sum.inl i₁ => Sum.inl ⟨i₁, hx⟩ | Sum.inr i₂ => Sum.inr ⟨i₂, hx⟩
      invFun := Sum.elim (fun ⟨i₁, hi₁⟩ ↦ ⟨Sum.inl i₁, hi₁⟩) (fun ⟨i₂, hi₂⟩ ↦ ⟨Sum.inr i₂, hi₂⟩)
      left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Bush's Kronecker product `bushProd A₁ A₂ : (R₁ × R₂) → C → (α₁ × α₂)`. -/
def bushProd {R₁ R₂ C α₁ α₂ : Type*} (A₁ : R₁ → C → α₁) (A₂ : R₂ → C → α₂) :
    R₁ × R₂ → C → α₁ × α₂ := fun p c ↦ (A₁ p.1 c, A₂ p.2 c)

lemma bushProd_def {R₁ R₂ C α₁ α₂ : Type*} (A₁ : R₁ → C → α₁) (A₂ : R₂ → C → α₂) :
    bushProd A₁ A₂ = fun p c ↦ (A₁ p.1 c, A₂ p.2 c) := rfl

@[simp, grind =] lemma bushProd_apply {R₁ R₂ C α₁ α₂ : Type*}
    (A₁ : R₁ → C → α₁) (A₂ : R₂ → C → α₂) (p : R₁ × R₂) (c : C) :
    bushProd A₁ A₂ p c = (A₁ p.1 c, A₂ p.2 c) := rfl

@[simp] theorem subtupleFiberCount_bushProd {R₁ R₂ C α₁ α₂ : Type*} {t : ℕ}
    (A₁ : R₁ → C → α₁) (A₂ : R₂ → C → α₂) (e : Fin t ↪ C) (w : Fin t → α₁ × α₂) :
    subtupleFiberCount (bushProd A₁ A₂) e w =
      subtupleFiberCount A₁ e (Prod.fst ∘ w) * subtupleFiberCount A₂ e (Prod.snd ∘ w) := by
  rw [subtupleFiberCount_def, subtupleFiberCount_def, subtupleFiberCount_def, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun ⟨p, hp⟩ ↦
        (⟨p.1, fun j ↦ congrArg Prod.fst (hp j)⟩, ⟨p.2, fun j ↦ congrArg Prod.snd (hp j)⟩)
      invFun := fun ⟨⟨i₁, h₁⟩, ⟨i₂, h₂⟩⟩ ↦ ⟨(i₁, i₂), fun j ↦ Prod.ext (h₁ j) (h₂ j)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }

section SumClosure
variable {R₁ R₂ C α : Type*} [Fintype R₁] [Fintype R₂] [Fintype C] [Fintype α]
  {t : ℕ} {A₁ : R₁ → C → α} {A₂ : R₂ → C → α}

/-- Vertical row concatenation `Sum.elim A₁ A₂ : R₁ ⊕ R₂ → C → α` preserves strength `t`. -/
theorem IsStrengthOA.sumElim (h₁ : IsStrengthOA t A₁) (h₂ : IsStrengthOA t A₂) :
    IsStrengthOA t (Sum.elim A₁ A₂) :=
  ⟨by rw [Fintype.card_sum]; exact Nat.add_pos_left h₁.card_rows_pos _,
    h₁.card_sym_pos, h₁.le_card_cols, fun e w ↦ by
      rw [OrthogonalArray.subtupleFiberCount_sumElim, add_mul, h₁.subtupleFiberCount_mul_pow,
        h₂.subtupleFiberCount_mul_pow, Fintype.card_sum]⟩

/-- The index of `Sum.elim A₁ A₂` equals `h₁.index + h₂.index`. -/
theorem IsStrengthOA.index_sumElim
    (h₁ : IsStrengthOA t A₁) (h₂ : IsStrengthOA t A₂) :
    (h₁.sumElim h₂).index = h₁.index + h₂.index := by
  have hpow : 0 < Fintype.card α ^ t := Nat.pos_of_ne_zero (pow_ne_zero t h₁.card_sym_pos.ne')
  refine Nat.eq_of_mul_eq_mul_right hpow ?_
  rw [(h₁.sumElim h₂).index_mul_pow_eq_card, add_mul, h₁.index_mul_pow_eq_card,
    h₂.index_mul_pow_eq_card, Fintype.card_sum]

end SumClosure

/-- Adding run sizes in `ExistsOA`: `ExistsOA N₁ k q t` and `ExistsOA N₂ k q t` give `N₁ + N₂`. -/
theorem ExistsOA.add_rows {N₁ N₂ k q t : ℕ}
    (h₁ : ExistsOA N₁ k q t) (h₂ : ExistsOA N₂ k q t) : ExistsOA (N₁ + N₂) k q t := by
  obtain ⟨A₁, hA₁⟩ := h₁; obtain ⟨A₂, hA₂⟩ := h₂
  exact (hA₁.sumElim hA₂).existsOA_of_card_eq (by simp) (by simp) (by simp)

/-- Left scalar run multiples in `ExistsOA` for `1 ≤ m`. -/
theorem ExistsOA.mul_rows {m N k q t : ℕ} (hm : 1 ≤ m) (h : ExistsOA N k q t) :
    ExistsOA (m * N) k q t := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm; subst hd; clear hm
  induction d with
  | zero => simpa using h
  | succ d ih => exact (show (1 + (d + 1)) * N = (1 + d) * N + N by ring) ▸ ih.add_rows h

/-- Right scalar run multiples in `ExistsOA` for `1 ≤ m`. -/
theorem ExistsOA.rows_mul {m N k q t : ℕ} (hm : 1 ≤ m) (h : ExistsOA N k q t) :
    ExistsOA (N * m) k q t := mul_comm N m ▸ h.mul_rows hm

section BushClosure
variable {R₁ R₂ C α₁ α₂ : Type*} [Fintype R₁] [Fintype R₂] [Fintype C] [Fintype α₁] [Fintype α₂]
  {t : ℕ} {A₁ : R₁ → C → α₁} {A₂ : R₂ → C → α₂}

/-- Bush's product theorem: `bushProd A₁ A₂` has strength `t` whenever `A₁` and `A₂` do. -/
theorem IsStrengthOA.bushProd (h₁ : IsStrengthOA t A₁) (h₂ : IsStrengthOA t A₂) :
    IsStrengthOA t (OrthogonalArray.bushProd A₁ A₂) := by
  refine ⟨?_, ?_, h₁.le_card_cols, fun e w ↦ ?_⟩
  · rw [Fintype.card_prod]; exact Nat.mul_pos h₁.card_rows_pos h₂.card_rows_pos
  · rw [Fintype.card_prod]; exact Nat.mul_pos h₁.card_sym_pos h₂.card_sym_pos
  · rw [OrthogonalArray.subtupleFiberCount_bushProd, Fintype.card_prod, Fintype.card_prod, mul_pow]
    calc
      (OrthogonalArray.subtupleFiberCount A₁ e (Prod.fst ∘ w) *
          OrthogonalArray.subtupleFiberCount A₂ e (Prod.snd ∘ w)) *
          (Fintype.card α₁ ^ t * Fintype.card α₂ ^ t)
        = (OrthogonalArray.subtupleFiberCount A₁ e (Prod.fst ∘ w) * Fintype.card α₁ ^ t) *
            (OrthogonalArray.subtupleFiberCount A₂ e (Prod.snd ∘ w) * Fintype.card α₂ ^ t) := by
          ring
      _ = Fintype.card R₁ * Fintype.card R₂ := by
          rw [h₁.subtupleFiberCount_mul_pow, h₂.subtupleFiberCount_mul_pow]

/-- The index of `bushProd A₁ A₂` equals `h₁.index * h₂.index`. -/
theorem IsStrengthOA.index_bushProd
    (h₁ : IsStrengthOA t A₁) (h₂ : IsStrengthOA t A₂) :
    (h₁.bushProd h₂).index = h₁.index * h₂.index := by
  have hpow : 0 < Fintype.card (α₁ × α₂) ^ t :=
    Nat.pos_of_ne_zero (pow_ne_zero t (h₁.bushProd h₂).card_sym_pos.ne')
  refine Nat.eq_of_mul_eq_mul_right hpow ?_
  rw [(h₁.bushProd h₂).index_mul_pow_eq_card, Fintype.card_prod, Fintype.card_prod, mul_pow]
  calc
    Fintype.card R₁ * Fintype.card R₂
      = (h₁.index * Fintype.card α₁ ^ t) * (h₂.index * Fintype.card α₂ ^ t) := by
        rw [h₁.index_mul_pow_eq_card, h₂.index_mul_pow_eq_card]
    _ = h₁.index * h₂.index * (Fintype.card α₁ ^ t * Fintype.card α₂ ^ t) := by ring

end BushClosure

/-- Bush's parameter multiplication rule for `ExistsOA`. -/
theorem ExistsOA.mul {N₁ N₂ k q₁ q₂ t : ℕ}
    (h₁ : ExistsOA N₁ k q₁ t) (h₂ : ExistsOA N₂ k q₂ t) : ExistsOA (N₁ * N₂) k (q₁ * q₂) t := by
  obtain ⟨A₁, hA₁⟩ := h₁; obtain ⟨A₂, hA₂⟩ := h₂
  exact (hA₁.bushProd hA₂).existsOA_of_card_eq (by simp) (by simp) (by simp)

/-! ### Canonical constructions: full-factorial, trivial-alphabet, and MOLS arrays -/

/-- The full-factorial evaluation array `(C → α) → C → α`, `(x, c) ↦ x c`. -/
def fullFactorialArray (C α : Type*) : (C → α) → C → α := fun x c ↦ x c

lemma fullFactorialArray_def (C α : Type*) : fullFactorialArray C α = fun x c ↦ x c := rfl

@[simp, grind =] lemma fullFactorialArray_apply {C α : Type*} (x : C → α) (c : C) :
    fullFactorialArray C α x c = x c := rfl

/-- For finite `C` and finite nonempty `α`, `fullFactorialArray C α` has full strength `|C|`. -/
theorem isStrengthOA_fullFactorialArray (C α : Type*) [Fintype C] [Fintype α]
    [Fintype (C → α)] [Nonempty α] :
    IsStrengthOA (Fintype.card C) (fullFactorialArray C α) := by
  have hcard : Fintype.card (C → α) = Fintype.card α ^ Fintype.card C := by
    rw [Fintype.card_congr (Equiv.arrowCongr (Fintype.equivFin C) (Equiv.refl α)),
      Fintype.card_fun, Fintype.card_fin]
  refine ⟨Fintype.card_pos, Fintype.card_pos, le_rfl, fun e w ↦ ?_⟩
  let σ : Fin (Fintype.card C) ≃ C := Equiv.ofBijective e
    ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, Fintype.card_fin _⟩)
  have hne : Nonempty {x : C → α // ∀ j : Fin (Fintype.card C),
      fullFactorialArray C α x (e j) = w j} :=
    ⟨⟨fun c ↦ w (σ.symm c), fun j ↦ congrArg w (σ.symm_apply_apply j)⟩⟩
  have hsub : Subsingleton {x : C → α // ∀ j : Fin (Fintype.card C),
      fullFactorialArray C α x (e j) = w j} :=
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <| funext fun c ↦ by
      have hx' : x (σ (σ.symm c)) = w (σ.symm c) := hx (σ.symm c)
      have hy' : y (σ (σ.symm c)) = w (σ.symm c) := hy (σ.symm c)
      rw [σ.apply_symm_apply] at hx' hy'; exact hx'.trans hy'.symm⟩
  rw [subtupleFiberCount_def, Nat.card_unique, one_mul, hcard]

/-- For any `t ≤ |C|` and nonempty finite `α`, `fullFactorialArray C α` has strength `t`. -/
theorem isStrengthOA_fullFactorialArray_of_le (C α : Type*) [Fintype C] [Fintype α]
    [Fintype (C → α)] [Nonempty α] {t : ℕ} (ht : t ≤ Fintype.card C) :
    IsStrengthOA t (fullFactorialArray C α) :=
  (isStrengthOA_fullFactorialArray C α).mono ht

/-- The strength-`2`, index-`1` array `(α × α) → (Fin 2 ⊕ ι) → α` associated with a Latin-square
family `L : ι → LatinSquare α`. -/
def molsArray {ι α : Type*} (L : ι → LatinSquare α) (p : α × α) (c : Fin 2 ⊕ ι) : α :=
  match c with | Sum.inl 0 => p.1 | Sum.inl 1 => p.2 | Sum.inr s => L s p.1 p.2

lemma molsArray_def {ι α : Type*} (L : ι → LatinSquare α) (p : α × α) (c : Fin 2 ⊕ ι) :
    molsArray L p c =
      match c with | Sum.inl 0 => p.1 | Sum.inl 1 => p.2 | Sum.inr s => L s p.1 p.2 := rfl

@[simp, grind =] lemma molsArray_inl_zero {ι α : Type*} (L : ι → LatinSquare α) (p : α × α) :
    molsArray L p (Sum.inl 0) = p.1 := rfl

@[simp, grind =] lemma molsArray_inl_one {ι α : Type*} (L : ι → LatinSquare α) (p : α × α) :
    molsArray L p (Sum.inl 1) = p.2 := rfl

@[simp, grind =] lemma molsArray_inr {ι α : Type*} (L : ι → LatinSquare α) (p : α × α) (s : ι) :
    molsArray L p (Sum.inr s) = L s p.1 p.2 := rfl

/-- Distinct columns `c₀ ≠ c₁` of `molsArray L` for mutually orthogonal `L` give a bijection on
`α × α`. -/
theorem bijective_pair_molsArray {ι α : Type*} {L : ι → LatinSquare α}
    (hL : LatinSquare.AreMutuallyOrthogonal L) {c₀ c₁ : Fin 2 ⊕ ι} (hne : c₀ ≠ c₁) :
    Function.Bijective (fun p : α × α ↦ (molsArray L p c₀, molsArray L p c₁)) := by
  have hrow : ∀ s : ι, Function.Bijective (fun p : α × α ↦ (p.1, L s p.1 p.2)) := fun s ↦
    Function.bijective_iff_has_inverse.mpr ⟨fun q ↦ (q.1, (L s).ldiv q.1 q.2),
      fun ⟨x, y⟩ ↦ Prod.ext rfl ((L s).ldiv_apply x y),
      fun ⟨u, v⟩ ↦ Prod.ext rfl ((L s).apply_ldiv u v)⟩
  have hcol : ∀ s : ι, Function.Bijective (fun p : α × α ↦ (p.2, L s p.1 p.2)) := fun s ↦
    Function.bijective_iff_has_inverse.mpr ⟨fun q ↦ ((L s).rdiv q.2 q.1, q.1),
      fun ⟨x, y⟩ ↦ Prod.ext ((L s).rdiv_apply x y) rfl,
      fun ⟨u, v⟩ ↦ Prod.ext rfl ((L s).apply_rdiv v u)⟩
  rcases c₀ with a | s <;> rcases c₁ with b | s'
  · fin_cases a <;> fin_cases b
    exacts [(hne rfl).elim, Function.bijective_id, (Equiv.prodComm α α).bijective, (hne rfl).elim]
  · fin_cases a; exacts [hrow s', hcol s']
  · fin_cases b
    exacts [(Equiv.prodComm α α).bijective.comp (hrow s),
      (Equiv.prodComm α α).bijective.comp (hcol s)]
  · exact hL fun hs ↦ hne (congrArg Sum.inr hs)

/-- Any MOLS family `L : ι → LatinSquare α` on nonempty `α` induces a strength-`2` OA. -/
theorem isStrengthOA_molsArray {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    {L : ι → LatinSquare α} (hL : LatinSquare.AreMutuallyOrthogonal L) :
    IsStrengthOA 2 (molsArray L) := by
  refine ⟨Fintype.card_pos, Fintype.card_pos, by simp, fun e w ↦ ?_⟩
  have hbij := bijective_pair_molsArray hL (e.injective.ne (by decide : (0 : Fin 2) ≠ 1))
  obtain ⟨p₀, hp₀, huniq⟩ := hbij.existsUnique (w 0, w 1)
  have hne : Nonempty {p : α × α // ∀ j : Fin 2, molsArray L p (e j) = w j} :=
    ⟨⟨p₀, Fin.forall_fin_two.mpr (Prod.mk.inj hp₀)⟩⟩
  have hsub : Subsingleton {p : α × α // ∀ j : Fin 2, molsArray L p (e j) = w j} :=
    ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ Subtype.ext <|
      (huniq p (Prod.ext (hp 0) (hp 1))).trans (huniq q (Prod.ext (hq 0) (hq 1))).symm⟩
  rw [subtupleFiberCount_def, Nat.card_unique, one_mul, sq, Fintype.card_prod]

/-- The orthogonal array `molsArray L` of a MOLS family has index `1`. -/
theorem index_molsArray {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    {L : ι → LatinSquare α} (hL : LatinSquare.AreMutuallyOrthogonal L) :
    (isStrengthOA_molsArray hL).index = 1 := by
  rw [IsStrengthOA.index_def, Fintype.card_prod, ← sq]
  exact Nat.div_self (Nat.pos_of_ne_zero (pow_ne_zero 2 Fintype.card_ne_zero))

section CanonicalExistence
/-- Full-factorial parameter existence: `0 < q → t ≤ k → ExistsOA (q ^ k) k q t`. -/
theorem existsOA_pow_self {k q t : ℕ} (hq : 0 < q) (ht : t ≤ k) : ExistsOA (q ^ k) k q t := by
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  exact (isStrengthOA_fullFactorialArray_of_le (Fin k) (Fin q)
    (by simpa using ht)).existsOA_of_card_eq (by simp) (by simp) (by simp)

/-- Over a `1`-symbol alphabet (`|α| = 1`), every array with `0 < |R|` and `t ≤ |C|` is an OA. -/
theorem isStrengthOA_of_card_sym_eq_one
    {R C α : Type*} [Fintype R] [Fintype C] [Fintype α] {t : ℕ} {A : R → C → α}
    (hR : 0 < Fintype.card R) (hα : Fintype.card α = 1) (ht : t ≤ Fintype.card C) :
    IsStrengthOA t A := by
  have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hα.le
  refine ⟨hR, by omega, ht, fun e w ↦ ?_⟩
  have heq : subtupleFiberCount A e w = Fintype.card R := by
    rw [subtupleFiberCount_def, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨Subtype.val, fun i ↦ ⟨i, fun _ ↦ Subsingleton.elim _ _⟩,
      fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [heq, hα, one_pow, mul_one]

/-- Over `[Unique α]` and `[Nonempty R]`, every array with `t ≤ Fintype.card C` has strength `t`. -/
theorem isStrengthOA_of_unique
    {R C α : Type*} [Fintype R] [Nonempty R] [Fintype C] [Fintype α] [Unique α]
    {t : ℕ} (A : R → C → α) (ht : t ≤ Fintype.card C) : IsStrengthOA t A :=
  isStrengthOA_of_card_sym_eq_one Fintype.card_pos Fintype.card_unique ht

/-- Trivial-alphabet parameter existence: `0 < N → t ≤ k → ExistsOA N k 1 t`. -/
theorem existsOA_levels_one {N k t : ℕ} (hN : 0 < N) (ht : t ≤ k) : ExistsOA N k 1 t :=
  ⟨fun _ _ ↦ 0, isStrengthOA_of_card_sym_eq_one (by simpa using hN) (by simp)
    (by simpa using ht)⟩
end CanonicalExistence
end OrthogonalArray

/-- An `ι`-indexed MOLS family on `[Nonempty α]` with `|ι| = m` and `|α| = q` yields
`ExistsOA (q ^ 2) (m + 2) q 2`. -/
theorem LatinSquare.AreMutuallyOrthogonal.existsOA
    {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α] {L : ι → LatinSquare α}
    (hL : LatinSquare.AreMutuallyOrthogonal L) {m q : ℕ}
    (hm : Fintype.card ι = m) (hq : Fintype.card α = q) :
    OrthogonalArray.ExistsOA (q ^ 2) (m + 2) q 2 :=
  (OrthogonalArray.isStrengthOA_molsArray hL).existsOA_of_card_eq
    (by rw [Fintype.card_prod, hq, sq])
    (by rw [Fintype.card_sum, Fintype.card_fin, hm, add_comm]) hq

namespace OrthogonalArray
/-- `m` MOLS on `Fin q` (`0 < q`) give `ExistsOA (q ^ 2) (m + 2) q 2`. -/
theorem existsOA_sq_add_two_of_areMutuallyOrthogonal
    {m q : ℕ} (hq : 0 < q) {L : Fin m → LatinSquare (Fin q)}
    (hL : LatinSquare.AreMutuallyOrthogonal L) : ExistsOA (q ^ 2) (m + 2) q 2 := by
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  exact hL.existsOA (Fintype.card_fin m) (Fintype.card_fin q)

/-- Every finite field `K` of cardinality `q = |K|` admits `ExistsOA (q ^ 2) (q + 1) q 2`. -/
theorem existsOA_sq_succ_of_field (K : Type*) [Field K] [Fintype K] :
    ExistsOA (Fintype.card K ^ 2) (Fintype.card K + 1) (Fintype.card K) 2 := by
  classical
  have hcard : Fintype.card Kˣ + 2 = Fintype.card K + 1 := by
    have hu := Fintype.card_eq_card_units_add_one K; omega
  rw [← hcard]; exact (LatinSquare.areMutuallyOrthogonal_linearField K).existsOA rfl rfl

/-! ### Concrete positive and negative benchmark witnesses on `Fin 4 → Fin 3 → Fin 2` -/

/-- The `4 × 3` binary even-parity array on `Fin 4 → Fin 3 → Fin 2`. -/
def evenParityOAFinFour (i : Fin 4) : Fin 3 → Fin 2
  | 0 => ⟨i.val / 2, by omega⟩
  | 1 => ⟨i.val % 2, by omega⟩
  | 2 => ⟨i.val / 2, by omega⟩ + ⟨i.val % 2, by omega⟩

lemma evenParityOAFinFour_def (i : Fin 4) (c : Fin 3) :
    evenParityOAFinFour i c = match c with
      | 0 => ⟨i.val / 2, by omega⟩ | 1 => ⟨i.val % 2, by omega⟩
      | 2 => ⟨i.val / 2, by omega⟩ + ⟨i.val % 2, by omega⟩ := rfl

/-- `evenParityOAFinFour` is a strength-`2` orthogonal array on `Fin 4 → Fin 3 → Fin 2`. -/
theorem isStrengthOA_evenParityOAFinFour : IsStrengthOA 2 evenParityOAFinFour := by
  let L : Unit → LatinSquare (Fin 2) := fun _ ↦ LatinSquare.add (Fin 2)
  have hL : LatinSquare.AreMutuallyOrthogonal L := fun _ _ hne ↦ (hne rfl).elim
  let σR : Fin 4 ≃ Fin 2 × Fin 2 :=
    { toFun := fun i ↦ (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
      invFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl }
  let σC : Fin 3 ≃ Fin 2 ⊕ Unit :=
    { toFun := fun | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr ()
      invFun := fun | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr () => 2
      left_inv := fun c ↦ by fin_cases c <;> rfl
      right_inv := fun x ↦ by
        rcases x with a | ⟨⟩
        · fin_cases a <;> rfl
        · rfl }
  have hEq : evenParityOAFinFour = fun i c ↦ molsArray L (σR i) (σC c) := by
    ext i c; fin_cases i <;> fin_cases c <;> rfl
  rw [hEq]; exact (isStrengthOA_molsArray hL).map_equiv σR σC (Equiv.refl (Fin 2))

/-- `evenParityOAFinFour` is not a strength-`3` orthogonal array (`8 ∤ 4`). -/
theorem not_isStrengthOA_three_evenParityOAFinFour :
    ¬ IsStrengthOA 3 evenParityOAFinFour := fun h ↦ by
  have hdvd : (2 : ℕ) ^ 3 ∣ 4 := by simpa using h.dvd_card_rows
  omega

/-- The repeated-row binary array on `Fin 4 → Fin 3 → Fin 2` (strength `1`, not strength `2`). -/
def repeatedRowArrayFinFour : Fin 4 → Fin 3 → Fin 2 := fun i _ ↦ ⟨i.val / 2, by omega⟩

lemma repeatedRowArrayFinFour_def (i : Fin 4) (c : Fin 3) :
    repeatedRowArrayFinFour i c = ⟨i.val / 2, by omega⟩ := rfl

/-- `repeatedRowArrayFinFour` is a strength-`1` orthogonal array. -/
theorem isStrengthOA_one_repeatedRowArrayFinFour :
    IsStrengthOA 1 repeatedRowArrayFinFour := by
  refine ⟨by decide, by decide, by decide, fun e w ↦ ?_⟩
  rw [subtupleFiberCount_eq_card_filter]
  have hfin :
      (Finset.univ.filter (fun i : Fin 4 ↦ ∀ j : Fin 1, repeatedRowArrayFinFour i (e j) = w j)) =
        Finset.univ.filter (fun i : Fin 4 ↦ (⟨i.val / 2, by omega⟩ : Fin 2) = w 0) := by
    ext i; simp [Fin.forall_fin_one, repeatedRowArrayFinFour_def]
  rw [hfin]; generalize w 0 = b; fin_cases b <;> decide

/-- `repeatedRowArrayFinFour` is not a strength-`2` orthogonal array. -/
theorem not_isStrengthOA_two_repeatedRowArrayFinFour :
    ¬ IsStrengthOA 2 repeatedRowArrayFinFour := fun h ↦ by
  have hpair := h.card_filter_pair_mul_eq (c₁ := 0) (c₂ := 1) (by decide) 0 1
  have hempty : (Finset.univ.filter (fun i : Fin 4 ↦
      repeatedRowArrayFinFour i 0 = 0 ∧ repeatedRowArrayFinFour i 1 = 1)).card = 0 := by decide
  rw [hempty, zero_mul] at hpair; exact absurd hpair (by decide)

/-- Positive and negative benchmark witnesses for `IsStrengthOA 2` on `Fin 4 → Fin 3 → Fin 2`
separating strength `2` from strength `1`. -/
theorem exists_isStrengthOA_two_and_not_finFour :
    (∃ A : Fin 4 → Fin 3 → Fin 2, IsStrengthOA 2 A) ∧
      ∃ A : Fin 4 → Fin 3 → Fin 2, IsStrengthOA 1 A ∧ ¬ IsStrengthOA 2 A :=
  ⟨⟨evenParityOAFinFour, isStrengthOA_evenParityOAFinFour⟩,
    ⟨repeatedRowArrayFinFour, isStrengthOA_one_repeatedRowArrayFinFour,
      not_isStrengthOA_two_repeatedRowArrayFinFour⟩⟩

end OrthogonalArray
