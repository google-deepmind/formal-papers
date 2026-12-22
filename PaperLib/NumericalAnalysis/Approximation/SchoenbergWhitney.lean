module

public import PaperLib.NumericalAnalysis.Approximation.BSplineInsertion
public import PaperLib.NumericalAnalysis.Approximation.BSplineSupport

import PaperLib.Analysis.TotalPositivity.Basic

/-!
# Bidiagonal Knot Insertion and Clamped Schoenberg–Whitney Collocation

Finite `0`-based single-knot insertion (`BSpline.insertFinKnot`), lower-bidiagonal Böhm refinement
matrices (`BSpline.finBoehmMatrix`), iterated subsequence transition matrices, vanishing-block
singularity of violated collocation submatrices, total nonnegativity and exact interlacing
positivity of rectangular collocation minors, and the square Schoenberg–Whitney collocation theorem
with cubic positive and interior-break sharpness witnesses.

## Main declarations

* `BSpline.insertFinKnot`, `BSpline.toZKnot_insertFinKnot`,
  `BSpline.IsClampedFinKnot.insertFinKnot`, `BSpline.finKnotMult_insertFinKnot`,
  `BSpline.finBoehmWeight`, `BSpline.finBoehmMatrix`,
  `BSpline.finClampedBasis_eq_sum_finBoehmMatrix`, `BSpline.det_submatrix_finBoehmMatrix`,
  `BSpline.exists_finBoehmTransitionMatrix`,
  `BSpline.finCollocationMatrix_eq_mul_of_isClampedSubseq`,
  `BSpline.finClampedSplineSpace_le_of_isClampedSubseq`
* `BSpline.det_submatrix_finCollocationMatrix_eq_zero_of_first_ne`,
  `BSpline.det_submatrix_finCollocationMatrix_eq_zero_of_last_ne`,
  `BSpline.det_submatrix_finCollocationMatrix_eq_zero_of_le_knot`,
  `BSpline.det_submatrix_finCollocationMatrix_eq_zero_of_knot_le`
* `BSpline.det_submatrix_finCollocationMatrix_nonneg`,
  `BSpline.det_submatrix_finCollocationMatrix_pos_iff`,
  `BSpline.det_finCollocationMatrix_pos_of_schoenbergWhitney`,
  `BSpline.det_finCollocationMatrix_ne_zero_iff_schoenbergWhitney`,
  `BSpline.isUnit_finCollocationMatrix_iff_schoenbergWhitney`,
  `BSpline.det_finCollocationMatrix_ne_zero_iff_pos_diag`,
  `BSpline.isUnit_finCollocationMatrix_iff_pos_diag`,
  `BSpline.exists_cubic_clamped_schoenbergWhitney_witness`,
  `BSpline.exists_singular_finCollocationMatrix_of_eq_knot`,
  `BSpline.exists_mult_gt_pos_det_without_strict_interlacing`

## References

* Shutao Tang, Zixuan Zhao, *A note on the rectangular Schoenberg-Whitney theorem for clamped
  B-splines*, arXiv:2610.24425 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BSpline

/-! ### 1. Finite `0`-Based Single-Knot Insertion and Lower-Bidiagonal Böhm Matrix -/

/-- Insert a real knot `z` at index `k + 1` into a finite knot vector `u : Fin (m + p + 2) → ℝ`,
keeping indices `≤ k` unchanged and shifting indices `> k + 1` down by `1`. -/
def insertFinKnot {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (k : ℕ) (z : ℝ)
    (j : Fin (m + 1 + p + 2)) : ℝ :=
  if j.val ≤ k then extendFinSeq u j.val else if j.val = k + 1 then z else u ⟨j.val - 1, by omega⟩

theorem insertFinKnot_def {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (k : ℕ) (z : ℝ) :
    insertFinKnot u k z = fun j ↦
      if j.val ≤ k then extendFinSeq u j.val
      else if j.val = k + 1 then z else u ⟨j.val - 1, by omega⟩ := rfl

@[simp, grind =] theorem insertFinKnot_apply {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (k : ℕ) (z : ℝ)
    (j : Fin (m + 1 + p + 2)) : insertFinKnot u k z j =
      if j.val ≤ k then extendFinSeq u j.val
      else if j.val = k + 1 then z else u ⟨j.val - 1, by omega⟩ := rfl

/-- Evaluation of `BSpline.insertFinKnot` for indices `j.1 ≤ k` inside `Fin (m + p + 2)`. -/
theorem insertFinKnot_of_le {p m : ℕ} (u : Fin (m + p + 2) → ℝ) {k : ℕ} (z : ℝ)
    {j : Fin (m + 1 + p + 2)} (hjk : j.val ≤ k) (hj : j.val < m + p + 2) :
    insertFinKnot u k z j = u ⟨j.val, hj⟩ := by
  rw [insertFinKnot_apply, ite_eq_left hjk, extendFinSeq_of_lt u hj]

/-- Evaluation of `BSpline.insertFinKnot` at the newly inserted index `k + 1`. -/
theorem insertFinKnot_eq_inserted {p m : ℕ} (u : Fin (m + p + 2) → ℝ) {k : ℕ} (z : ℝ)
    {j : Fin (m + 1 + p + 2)} (hj : j.val = k + 1) : insertFinKnot u k z j = z := by
  rw [insertFinKnot_apply, ite_eq_right (by omega), ite_eq_left hj]

/-- Evaluation of `BSpline.insertFinKnot` above the inserted index (`k + 1 < j.1`). -/
theorem insertFinKnot_of_gt {p m : ℕ} (u : Fin (m + p + 2) → ℝ) {k : ℕ} (z : ℝ)
    {j : Fin (m + 1 + p + 2)} (hj : k + 1 < j.val) :
    insertFinKnot u k z j = u ⟨j.val - 1, by omega⟩ := by
  rw [insertFinKnot_apply, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Bridge between `BSpline.insertFinKnot` and `BSpline.insertKnot` via `BSpline.toZKnot`**:
for `k + 1 < m + p + 2`, inserting `z` at `k + 1` in `u` corresponds under `toZKnot` to inserting
`z` after `(k : ℤ) - (p : ℤ)` in `toZKnot u`. -/
theorem toZKnot_insertFinKnot {p m : ℕ} (u : Fin (m + p + 2) → ℝ) {k : ℕ} (z : ℝ)
    (hk : k + 1 < m + p + 2) :
    toZKnot (insertFinKnot u k z) = insertKnot (toZKnot u) ((k : ℤ) - (p : ℤ)) z := by
  ext r; rw [toZKnot_eq_extendFinSeq, insertKnot_apply]
  rcases le_or_gt (r + (p : ℤ)) 0 with h0 | hpos
  · have hnat : (r + (p : ℤ)).toNat = 0 := Int.toNat_of_nonpos h0
    rw [hnat, extendFinSeq_of_lt _ (by omega), insertFinKnot_apply, ite_eq_left (by simp),
      ite_eq_left (by omega), toZKnot_eq_extendFinSeq, hnat]
  · let n : ℕ := (r + (p : ℤ)).toNat
    have hn_eq : (r + (p : ℤ)).toNat = n := rfl
    have hr_eq : r = (n : ℤ) - (p : ℤ) := by omega
    rw [hn_eq]; by_cases hn_lt : n < m + 1 + p + 2
    · rw [extendFinSeq_of_lt _ hn_lt]; rcases lt_trichotomy n (k + 1) with h1 | h2 | h3
      · rw [insertFinKnot_apply, ite_eq_left (by dsimp; omega), ite_eq_left (by omega), hr_eq,
          toZKnot_natCast_sub_p]
      · rw [insertFinKnot_eq_inserted u z h2, ite_eq_right (by omega), ite_eq_left (by omega)]
      · have hr1 : r - 1 = (((n - 1 : ℕ) : ℤ) - (p : ℤ)) := by omega
        rw [insertFinKnot_of_gt u z h3, ite_eq_right (by omega), ite_eq_right (by omega), hr1,
          toZKnot_natCast_sub_p, extendFinSeq_of_lt u (by omega)]
    · have hgt_last : k + 1 < (Fin.last (m + 1 + p + 1)).val := by simp; omega
      have hr_gt : ¬ r ≤ (k : ℤ) - (p : ℤ) := by omega
      have hr_ne : r ≠ (k : ℤ) - (p : ℤ) + 1 := by omega
      have hr1 : r - 1 = (((n - 1 : ℕ) : ℤ) - (p : ℤ)) := by omega
      rw [extendFinSeq_of_ge _ (by omega), insertFinKnot_of_gt u z hgt_last, ite_eq_right hr_gt,
        ite_eq_right hr_ne, hr1, toZKnot_natCast_sub_p, extendFinSeq_of_ge u (by omega)]
      congr 1; ext; simp; omega

private lemma toZKnot_sub_p_le_iff {p m : ℕ} (u : Fin (m + p + 2) → ℝ) {k : ℕ}
    (hk : k < m + p + 2) (z : ℝ) : toZKnot u ((k : ℤ) - (p : ℤ)) ≤ z ↔ u ⟨k, hk⟩ ≤ z := by
  rw [toZKnot_natCast_sub_p, extendFinSeq_of_lt u hk]

private lemma le_toZKnot_sub_p_add_one_iff {p m : ℕ} (u : Fin (m + p + 2) → ℝ) {k : ℕ}
    (hk : k + 1 < m + p + 2) (z : ℝ) :
    z ≤ toZKnot u ((k : ℤ) - (p : ℤ) + 1) ↔ z ≤ u ⟨k + 1, hk⟩ := by
  rw [show (k : ℤ) - (p : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) - (p : ℤ) by omega,
    toZKnot_natCast_sub_p, extendFinSeq_of_lt u hk]

/-- **Clamped knot preservation under `BSpline.insertFinKnot`**: inserting `z ∈ Set.Ioo a b` with
`u k ≤ z ≤ u (k + 1)` at `p ≤ k ≤ m` preserves `IsClampedFinKnot` on `[a, b]`. -/
theorem IsClampedFinKnot.insertFinKnot {p m : ℕ} {u : Fin (m + p + 2) → ℝ} {a b : ℝ}
    (hu : IsClampedFinKnot u a b) {k : ℕ} {z : ℝ} (hpk : p ≤ k) (hkm : k ≤ m)
    (hleft : u ⟨k, by omega⟩ ≤ z) (hright : z ≤ u ⟨k + 1, by omega⟩) (haz : a < z) (hzb : z < b) :
    IsClampedFinKnot (BSpline.insertFinKnot u k z) a b := by
  rw [← isClampedKnotVector_toZKnot_iff, toZKnot_insertFinKnot u z (by omega)]
  exact isClampedKnotVector_insertKnot (isClampedKnotVector_toZKnot_iff.mpr hu) z
    (by omega) (by omega) ((toZKnot_sub_p_le_iff u (by omega) z).mpr hleft)
    ((le_toZKnot_sub_p_add_one_iff u (by omega) z).mpr hright) haz hzb

/-- **Multiplicity formula for `BSpline.insertFinKnot`**: for `k < m + p + 2`, inserting `z`
increments `finKnotMult` at `z` by `1` and leaves all other multiplicities unchanged. -/
theorem finKnotMult_insertFinKnot {p m : ℕ} (u : Fin (m + p + 2) → ℝ) {k : ℕ} (z : ℝ)
    (hk : k < m + p + 2) (τ : ℝ) :
    finKnotMult (insertFinKnot u k z) τ = finKnotMult u τ + if z = τ then 1 else 0 := by
  let j₀ : Fin (m + 1 + p + 2) := ⟨k + 1, by omega⟩
  let f : Fin (m + p + 2) → Fin (m + 1 + p + 2) := fun i ↦
    if i.val ≤ k then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
    dsimp [f] at h; split_ifs at h <;> first
      | exact Fin.ext (Fin.mk.inj h) | (exfalso; have := Fin.mk.inj h; omega)
      | exact Fin.ext (by have := Fin.mk.inj h; omega)
  have hf_ne : ∀ i, f i ≠ j₀ := fun i h ↦ by
    dsimp [f, j₀] at h; split_ifs at h <;> (have := Fin.mk.inj h; omega)
  have hf_val : ∀ i, insertFinKnot u k z (f i) = u i := fun i ↦ by
    by_cases hi : i.val ≤ k
    · rw [show f i = ⟨i.val, by omega⟩ by dsimp [f]; rw [ite_eq_left hi],
        insertFinKnot_of_le u z hi i.isLt]
    · rw [show f i = ⟨i.val + 1, by omega⟩ by dsimp [f]; rw [ite_eq_right hi],
        insertFinKnot_of_gt u z (by dsimp; omega)]; congr 1
  let emb : Fin (m + p + 2) ↪ Fin (m + 1 + p + 2) := ⟨f, hf_inj⟩
  have huniv : (Finset.univ : Finset (Fin (m + 1 + p + 2))) = insert j₀ (Finset.univ.map emb) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
    rcases lt_trichotomy j.val (k + 1) with hlt | heq | hgt
    · exact Or.inr ⟨⟨j.val, by omega⟩, by change f _ = j; dsimp [f]; rw [ite_eq_left (by omega)]⟩
    · exact Or.inl (Fin.ext heq)
    · exact Or.inr ⟨⟨j.val - 1, by omega⟩, by
        change f _ = j; dsimp [f]; rw [ite_eq_right (by omega)]; ext; dsimp; omega⟩
  have hj0_notMem : j₀ ∉ Finset.univ.map emb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]; exact hf_ne
  rw [finKnotMult_apply, finKnotMult_apply, huniv, Finset.filter_insert,
    show insertFinKnot u k z j₀ = z from insertFinKnot_eq_inserted u z rfl]
  have hmap : ((Finset.univ.map emb).filter fun j ↦ insertFinKnot u k z j = τ).card =
      (Finset.univ.filter fun i ↦ u i = τ).card := by
    rw [Finset.filter_map, Finset.card_map]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    change insertFinKnot u k z (f i) = τ ↔ u i = τ; rw [hf_val]
  split_ifs
  · rw [Finset.card_insert_of_notMem (fun h ↦ hj0_notMem (Finset.mem_of_mem_filter _ h)), hmap]
  · rw [hmap, add_zero]

/-- `0`-based Böhm convex-combination weight `α̃_q` for inserting `z` after index `k` into a
degree-`p` knot vector `u : Fin (m + p + 2) → ℝ`. -/
noncomputable def finBoehmWeight {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (k : ℕ) (z : ℝ) (q : ℕ) :
    ℝ :=
  if q + p ≤ k then 1
  else if q ≤ k then (z - extendFinSeq u q) / (extendFinSeq u (q + p) - extendFinSeq u q) else 0

theorem finBoehmWeight_def {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (k : ℕ) (z : ℝ) (q : ℕ) :
    finBoehmWeight u k z q =
      if q + p ≤ k then 1
      else if q ≤ k then (z - extendFinSeq u q) / (extendFinSeq u (q + p) - extendFinSeq u q)
      else 0 := rfl

/-- Bridge from `BSpline.finBoehmWeight` to `BSpline.boehmWeight` via `BSpline.toZKnot`. -/
theorem finBoehmWeight_eq_boehmWeight {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (k : ℕ) (z : ℝ)
    (q : ℕ) : finBoehmWeight u k z q =
      boehmWeight (toZKnot u) p ((k : ℤ) - (p : ℤ)) z (1 - (p : ℤ) + (q : ℤ)) := by
  rw [finBoehmWeight_def, boehmWeight_apply, boehmRatio_apply,
    show 1 - (p : ℤ) + (q : ℤ) - 1 = (q : ℤ) - (p : ℤ) by omega,
    show 1 - (p : ℤ) + (q : ℤ) + (p : ℤ) - 1 = ((q + p : ℕ) : ℤ) - (p : ℤ) by omega,
    toZKnot_natCast_sub_p, toZKnot_natCast_sub_p]
  split_ifs <;> first | rfl | omega

/-- Lower-bidiagonal `(m + 2) × (m + 1)` Böhm refinement matrix `B` with diagonal entries
`B_{q,q} = α̃_q` and subdiagonal entries `B_{q+1,q} = 1 - α̃_{q+1}`. -/
noncomputable def finBoehmMatrix {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (k : ℕ) (z : ℝ) :
    Matrix (Fin (m + 2)) (Fin (m + 1)) ℝ :=
  Matrix.of fun ℓ q ↦
    if ℓ.val = q.val then finBoehmWeight u k z q.val
    else if ℓ.val = q.val + 1 then 1 - finBoehmWeight u k z (q.val + 1) else 0

theorem finBoehmMatrix_def {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (k : ℕ) (z : ℝ) :
    finBoehmMatrix u k z = Matrix.of fun ℓ q ↦
      if ℓ.val = q.val then finBoehmWeight u k z q.val
      else if ℓ.val = q.val + 1 then 1 - finBoehmWeight u k z (q.val + 1) else 0 := rfl

@[simp, grind =] theorem finBoehmMatrix_apply {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (k : ℕ) (z : ℝ)
    (ℓ : Fin (m + 2)) (q : Fin (m + 1)) : finBoehmMatrix u k z ℓ q =
      if ℓ.val = q.val then finBoehmWeight u k z q.val
      else if ℓ.val = q.val + 1 then 1 - finBoehmWeight u k z (q.val + 1) else 0 := rfl

section FinBoehmBounds
variable {p m : ℕ} {u : Fin (m + p + 2) → ℝ}

/-- Nonnegativity `0 ≤ finBoehmWeight u k z q` when `u` is monotone and `u k ≤ z ≤ u (k + 1)`. -/
theorem finBoehmWeight_nonneg (hu : Monotone u) {k : ℕ} (hk : k + 1 < m + p + 2) {z : ℝ}
    (hleft : u ⟨k, by omega⟩ ≤ z) (hright : z ≤ u ⟨k + 1, hk⟩) (q : ℕ) :
    0 ≤ finBoehmWeight u k z q := by
  rw [finBoehmWeight_eq_boehmWeight]
  exact boehmWeight_nonneg (monotone_toZKnot_iff.mpr hu) p ((k : ℤ) - (p : ℤ)) z
    ((toZKnot_sub_p_le_iff u (by omega) z).mpr hleft)
    ((le_toZKnot_sub_p_add_one_iff u hk z).mpr hright) _

/-- Upper bound `finBoehmWeight u k z q ≤ 1` when `u` is monotone and `u k ≤ z ≤ u (k + 1)`. -/
theorem finBoehmWeight_le_one (hu : Monotone u) {k : ℕ} (hk : k + 1 < m + p + 2) {z : ℝ}
    (hleft : u ⟨k, by omega⟩ ≤ z) (hright : z ≤ u ⟨k + 1, hk⟩) (q : ℕ) :
    finBoehmWeight u k z q ≤ 1 := by
  rw [finBoehmWeight_eq_boehmWeight]
  exact boehmWeight_le_one (monotone_toZKnot_iff.mpr hu) p ((k : ℤ) - (p : ℤ)) z
    ((toZKnot_sub_p_le_iff u (by omega) z).mpr hleft)
    ((le_toZKnot_sub_p_add_one_iff u hk z).mpr hright) _

/-- Entrywise nonnegativity of `BSpline.finBoehmMatrix` for monotone `u` and `u k ≤ z ≤ u (k + 1)`.
-/
theorem finBoehmMatrix_nonneg (hu : Monotone u) {k : ℕ} (hk : k + 1 < m + p + 2) {z : ℝ}
    (hleft : u ⟨k, by omega⟩ ≤ z) (hright : z ≤ u ⟨k + 1, hk⟩) (ℓ : Fin (m + 2)) (q : Fin (m + 1)) :
    0 ≤ finBoehmMatrix u k z ℓ q := by
  rw [finBoehmMatrix_apply]; split_ifs
  · exact finBoehmWeight_nonneg hu hk hleft hright q.val
  · exact sub_nonneg.mpr (finBoehmWeight_le_one hu hk hleft hright (q.val + 1))
  · exact le_rfl

end FinBoehmBounds

/-- **Global Böhm basis refinement identity for `BSpline.finClampedBasis`**: inserting an interior
knot `z ∈ Set.Ioo a b` with `u k ≤ z ≤ u (k + 1)` (`p ≤ k ≤ m`) expands every clamped basis
function globally on `ℝ` via `BSpline.finBoehmMatrix`. -/
theorem finClampedBasis_eq_sum_finBoehmMatrix {p m : ℕ} {u : Fin (m + p + 2) → ℝ} {a b : ℝ}
    (hu : IsClampedFinKnot u a b) {k : ℕ} {z : ℝ} (hpk : p ≤ k) (hkm : k ≤ m)
    (hleft : u ⟨k, by omega⟩ ≤ z) (hright : z ≤ u ⟨k + 1, by omega⟩) (haz : a < z) (hzb : z < b)
    (q : Fin (m + 1)) (x : ℝ) :
    finClampedBasis u q x =
      ∑ ℓ : Fin (m + 2), finBoehmMatrix u k z ℓ q * finClampedBasis (insertFinKnot u k z) ℓ x := by
  have hu' := hu.insertFinKnot hpk hkm hleft hright haz hzb
  let ℓ₀ : Fin (m + 2) := ⟨q.val, by omega⟩
  let ℓ₁ : Fin (m + 2) := ⟨q.val + 1, by omega⟩
  have hne01 : ℓ₀ ≠ ℓ₁ := fun h ↦ by have := Fin.mk.inj h; omega
  have hsum : ∑ ℓ : Fin (m + 2),
        finBoehmMatrix u k z ℓ q * finClampedBasis (insertFinKnot u k z) ℓ x =
      finBoehmWeight u k z q.val * finClampedBasis (insertFinKnot u k z) ℓ₀ x +
        (1 - finBoehmWeight u k z (q.val + 1)) * finClampedBasis (insertFinKnot u k z) ℓ₁ x := by
    rw [← Finset.sum_subset (s₁ := {ℓ₀, ℓ₁}) (Finset.subset_univ _), Finset.sum_pair hne01]
    · simp [ℓ₀, ℓ₁]
    · intro ℓ _ hnot; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [show ℓ.val ≠ q.val from fun h ↦ hnot.1 (Fin.ext h),
        show ℓ.val ≠ q.val + 1 from fun h ↦ hnot.2 (Fin.ext h)]
  rw [hsum]; rcases lt_trichotomy x b with hlt | rfl | hgt
  · rw [finClampedBasis_eq_basis_of_lt hu q hlt, finClampedBasis_eq_basis_of_lt hu' ℓ₀ hlt,
      finClampedBasis_eq_basis_of_lt hu' ℓ₁ hlt, ← zBasis_toZKnot_eq_basis,
      ← zBasis_toZKnot_eq_basis, ← zBasis_toZKnot_eq_basis,
      toZKnot_insertFinKnot u z (by omega), finBoehmWeight_eq_boehmWeight,
      finBoehmWeight_eq_boehmWeight]
    simpa [ℓ₀, ℓ₁, add_assoc] using zBasis_eq_boehm_comb (monotone_toZKnot_iff.mpr hu.monotone)
      ((toZKnot_sub_p_le_iff u (by omega) z).mpr hleft)
      ((le_toZKnot_sub_p_add_one_iff u (by omega) z).mpr hright) p (1 - (p : ℤ) + (q.val : ℤ)) x
  · rw [finClampedBasis_right hu q, finClampedBasis_right hu' ℓ₀, finClampedBasis_right hu' ℓ₁]
    have h0_ne : ℓ₀ ≠ Fin.last (m + 1) := fun h ↦ by
      have := congr_arg Fin.val h; dsimp [ℓ₀] at this; omega
    rw [ite_eq_right h0_ne, mul_zero, zero_add]
    by_cases hqm : q = Fin.last m
    · subst hqm
      have hw : finBoehmWeight u k z (m + 1) = 0 := by
        rw [finBoehmWeight_def, ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [show ℓ₁ = Fin.last (m + 1) from Fin.ext (by simp [ℓ₁]), hw]
    · have hqm_val : q.val ≠ m := fun h ↦ hqm (Fin.ext (by simpa using h))
      have h1_ne : ℓ₁ ≠ Fin.last (m + 1) := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [ℓ₁] at this; omega
      simp [hqm, h1_ne]
  · have hnot : x ∉ Set.Icc a b := fun hx ↦ not_lt_of_ge hx.2 hgt
    rw [finClampedBasis_eq_zero_of_notMem_Icc hu q hnot,
      finClampedBasis_eq_zero_of_notMem_Icc hu' ℓ₀ hnot,
      finClampedBasis_eq_zero_of_notMem_Icc hu' ℓ₁ hnot, mul_zero, mul_zero, add_zero]

private lemma strictMono_val_le {n₁ n₂ : ℕ} {g : Fin n₁ → Fin n₂} (hg : StrictMono g) :
    ∀ c : Fin n₁, c.val ≤ (g c).val
  | ⟨0, _⟩ => Nat.zero_le _
  | ⟨c + 1, hc⟩ => by
    have hprev : c ≤ (g ⟨c, by omega⟩).val := strictMono_val_le hg ⟨c, by omega⟩
    have hlt : (g ⟨c, by omega⟩).val < (g ⟨c + 1, hc⟩).val := hg (Fin.lt_def.mpr (by dsimp; omega))
    dsimp; omega

private lemma strictMono_perm_eq_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : StrictMono σ) :
    σ = 1 := by
  have hsymm : StrictMono σ.symm := fun a b hab ↦ hσ.lt_iff_lt.mp (by simpa using hab)
  ext c; exact le_antisymm (by simpa using strictMono_val_le hsymm (σ c)) (strictMono_val_le hσ c)

/-- **Bidiagonal minor determinant formula for `BSpline.finBoehmMatrix`**: for strictly increasing
column indices `i : Fin (s + 1) → Fin (m + 1)` and row indices `j : Fin (s + 1) → Fin (m + 2)`,
the minor determinant equals the diagonal product `∏ c, B_{j_c, i_c}` (hence vanishes unless
`(j c).1 ∈ {(i c).1, (i c).1 + 1}` for every `c`). -/
theorem det_submatrix_finBoehmMatrix {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (k : ℕ) (z : ℝ)
    {i : Fin (s + 1) → Fin (m + 1)} {j : Fin (s + 1) → Fin (m + 2)}
    (hi : StrictMono i) (hj : StrictMono j) :
    ((finBoehmMatrix u k z).submatrix j i).det =
      ∏ c : Fin (s + 1), finBoehmMatrix u k z (j c) (i c) := by
  rw [Matrix.det_apply, Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ1
    suffices hprod :
        (∏ c : Fin (s + 1), ((finBoehmMatrix u k z).submatrix j i) (σ c) c) = 0 by
      rw [hprod, smul_zero]
    by_contra hprod_ne
    have hband : ∀ c : Fin (s + 1), (i c).val ≤ (j (σ c)).val ∧ (j (σ c)).val ≤ (i c).val + 1 :=
        fun c ↦ by
      have hfactor : finBoehmMatrix u k z (j (σ c)) (i c) ≠ 0 := fun hc0 ↦
        hprod_ne (Finset.prod_eq_zero (Finset.mem_univ c) (by simpa using hc0))
      rw [finBoehmMatrix_apply] at hfactor
      split_ifs at hfactor <;> [omega; omega; exact absurd rfl hfactor]
    have hσ_mono : StrictMono σ := fun c₁ c₂ hc ↦ by
      have hi12 : (i c₁).val + 1 ≤ (i c₂).val := Fin.lt_def.mp (hi hc)
      have hj_le : (j (σ c₁)).val ≤ (j (σ c₂)).val := (hband c₁).2.trans (hi12.trans (hband c₂).1)
      have hj_ne : j (σ c₁) ≠ j (σ c₂) := fun heq ↦ hc.ne (σ.injective (hj.injective heq))
      exact hj.lt_iff_lt.mp (lt_of_le_of_ne (Fin.le_def.mpr hj_le) hj_ne)
    exact hσ1 (strictMono_perm_eq_one hσ_mono)
  · simp

/-- Vanishing specialization of `BSpline.det_submatrix_finBoehmMatrix` when some index `c` violates
`(j c).1 = (i c).1 ∨ (j c).1 = (i c).1 + 1`. -/
theorem det_submatrix_finBoehmMatrix_eq_zero {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (k : ℕ)
    (z : ℝ) {i : Fin (s + 1) → Fin (m + 1)} {j : Fin (s + 1) → Fin (m + 2)}
    (hi : StrictMono i) (hj : StrictMono j)
    (hnot : ¬ ∀ c : Fin (s + 1), (j c).val = (i c).val ∨ (j c).val = (i c).val + 1) :
    ((finBoehmMatrix u k z).submatrix j i).det = 0 := by
  push Not at hnot; obtain ⟨c, hc1, hc2⟩ := hnot
  rw [det_submatrix_finBoehmMatrix u k z hi hj]
  exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc1, hc2])

/-- Nonnegativity of every minor determinant of `BSpline.finBoehmMatrix`. -/
theorem det_submatrix_finBoehmMatrix_nonneg {p m s : ℕ} {u : Fin (m + p + 2) → ℝ}
    (hu : Monotone u) {k : ℕ} (hk : k + 1 < m + p + 2) {z : ℝ}
    (hleft : u ⟨k, by omega⟩ ≤ z) (hright : z ≤ u ⟨k + 1, hk⟩)
    {i : Fin (s + 1) → Fin (m + 1)} {j : Fin (s + 1) → Fin (m + 2)}
    (hi : StrictMono i) (hj : StrictMono j) :
    0 ≤ ((finBoehmMatrix u k z).submatrix j i).det := by
  rw [det_submatrix_finBoehmMatrix u k z hi hj]
  exact Finset.prod_nonneg fun c _ ↦ finBoehmMatrix_nonneg hu hk hleft hright (j c) (i c)

private lemma exists_omitted_interior_of_lt {p s q : ℕ} {v : Fin (s + p + 2) → ℝ}
    {u : Fin (q + 1 + p + 2) → ℝ} {a b : ℝ} (hu : IsClampedFinKnot u a b)
    (hv : IsClampedSubseq v u a b) (hsq : s < q + 1) :
    ∃ r₀ : Fin (q + 1 + p + 2), p + 1 ≤ r₀.val ∧ r₀.val ≤ q + 1 ∧
      ∃ f : Fin (s + p + 2) → Fin (q + 1 + p + 2), StrictMono f ∧ v = u ∘ f ∧ ∀ i, f i ≠ r₀ := by
  obtain ⟨f, hf, hvu⟩ := hv.2
  have hnot_surj : ¬ Function.Surjective f := fun hsurj ↦ by
    have hle := Fintype.card_le_of_surjective f hsurj; simp only [Fintype.card_fin] at hle; omega
  rw [Function.Surjective] at hnot_surj; push Not at hnot_surj; obtain ⟨r₀, hr₀⟩ := hnot_surj
  have hr₀_gt : p + 1 ≤ r₀.val := by
    by_contra hlt
    have heq := strictMono_comp_eq_left_of_clamped hu (fun k hk' ↦ hv.1.left_eq hk') hf hvu
      (k := ⟨r₀.val, by omega⟩) (by dsimp; omega)
    exact hr₀ ⟨r₀.val, by omega⟩ (Fin.ext heq)
  have hr₀_le : r₀.val ≤ q + 1 := by
    by_contra hgt
    have heq := strictMono_comp_eq_right_of_clamped hu (fun k hk' ↦ hv.1.right_eq hk') hf hvu
      (by omega : r₀.val - (q + 2) ≤ p)
    exact hr₀ ⟨s + 1 + (r₀.val - (q + 2)), by omega⟩ (Fin.ext (by omega))
  exact ⟨r₀, hr₀_gt, hr₀_le, f, hf, hvu, hr₀⟩

private lemma exists_single_deletion_of_lt {p s q : ℕ} {v : Fin (s + p + 2) → ℝ}
    {u : Fin (q + 1 + p + 2) → ℝ} {a b : ℝ} (hu : IsClampedFinKnot u a b)
    (hv : IsClampedSubseq v u a b) (hsq : s < q + 1) :
    ∃ (k : Fin (q + 1)) (u' : Fin (q + p + 2) → ℝ),
      p ≤ k.val ∧ u = insertFinKnot u' k.val (u ⟨k.val + 1, by omega⟩) ∧
      IsClampedFinKnot u' a b ∧ IsClampedSubseq v u' a b ∧
      u' ⟨k.val, by omega⟩ ≤ u ⟨k.val + 1, by omega⟩ ∧
      u ⟨k.val + 1, by omega⟩ ≤ u' ⟨k.val + 1, by omega⟩ ∧
      u ⟨k.val + 1, by omega⟩ ∈ Set.Ioo a b := by
  have hps : p ≤ s := hv.1.le_degree
  obtain ⟨r₀, hr₀_lo, hr₀_hi, f, hf, hvu, hne⟩ := exists_omitted_interior_of_lt hu hv hsq
  let k : ℕ := r₀.val - 1
  let u' : Fin (q + p + 2) → ℝ := fun j ↦
    if j.val ≤ k then u ⟨j.val, by omega⟩ else u ⟨j.val + 1, by omega⟩
  have hu_eq : u = insertFinKnot u' k (u r₀) := by
    ext j; rcases lt_trichotomy j.val (k + 1) with hlt | heq | hgt
    · rw [insertFinKnot_of_le u' _ (by omega) (by omega)]; dsimp [u']; rw [ite_eq_left (by omega)]
    · rw [insertFinKnot_eq_inserted u' _ heq]; congr 1; ext; omega
    · rw [insertFinKnot_of_gt u' _ hgt]; dsimp [u']; rw [ite_eq_right (by omega)]
      congr 1; ext; dsimp; omega
  have hu'_mono : Monotone u' := fun i j hij ↦ by
    dsimp [u']; split_ifs
    · exact hu.monotone (Fin.le_def.mpr hij)
    · exact hu.monotone (Fin.le_def.mpr (by dsimp; omega))
    · omega
    · exact hu.monotone (Fin.le_def.mpr (by dsimp; have := Fin.le_def.mp hij; omega))
  have hu' : IsClampedFinKnot u' a b :=
    ⟨hu'_mono, fun j hj ↦ by dsimp [u']; rw [ite_eq_left (by omega)]; exact hu.left_eq hj,
      by dsimp [u']; split_ifs <;> [exact hu.lt_first_interior;
        exact hu.lt_first_interior.trans_le (hu.monotone (Fin.le_def.mpr (by dsimp; omega)))],
      by dsimp [u']; split_ifs <;> [exact (hu.monotone (Fin.le_def.mpr
        (by dsimp; omega))).trans_lt hu.last_interior_lt; exact hu.last_interior_lt],
      fun j hj ↦ by dsimp [u']; rw [ite_eq_right (by omega)]; exact hu.right_eq (by dsimp; omega)⟩
  let f' : Fin (s + p + 2) → Fin (q + p + 2) := fun i ↦
    if hfi : (f i).val ≤ k then ⟨(f i).val, by omega⟩
    else ⟨(f i).val - 1, by have := (f i).isLt; omega⟩
  have hf' : StrictMono f' := fun i₁ i₂ h12 ↦ by
    have hlt : (f i₁).val < (f i₂).val := hf h12
    have hne1 : (f i₁).val ≠ k + 1 := fun h ↦ hne i₁ (Fin.ext (by omega))
    have hne2 : (f i₂).val ≠ k + 1 := fun h ↦ hne i₂ (Fin.ext (by omega))
    dsimp [f']; split_ifs <;> (rw [Fin.lt_def]; dsimp; omega)
  have hvu' : v = u' ∘ f' := funext fun i ↦ by
    have hne_i : (f i).val ≠ k + 1 := fun h ↦ hne i (Fin.ext (by omega))
    rw [hvu, Function.comp_apply, Function.comp_apply]; by_cases hfi : (f i).val ≤ k
    · rw [show f' i = ⟨(f i).val, by omega⟩ from dite_eq_left hfi]; dsimp [u']; rw [ite_eq_left hfi]
    · rw [show f' i = ⟨(f i).val - 1, by have := (f i).isLt; omega⟩ from dite_eq_right hfi]
      dsimp [u']; rw [ite_eq_right (by omega)]; congr 1; ext; dsimp; omega
  have hr₀_eq : r₀ = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
  refine ⟨⟨k, by omega⟩, u', by dsimp [k]; omega, ?_, hu', ⟨hv.1, ⟨f', hf', hvu'⟩⟩, ?_, ?_, ?_⟩
  · simpa [← hr₀_eq] using hu_eq
  · dsimp [u']; rw [ite_eq_left le_rfl]; exact hu.monotone (Fin.le_def.mpr (by dsimp; omega))
  · dsimp [u']; rw [ite_eq_right (by omega)]; exact hu.monotone (Fin.le_def.mpr (by dsimp; omega))
  · simpa [← hr₀_eq] using hu.mem_Ioo_of_interior hr₀_lo hr₀_hi

section ClampedSubseqTransition
variable {p s m : ℕ} {v : Fin (s + p + 2) → ℝ} {u : Fin (m + p + 2) → ℝ} {a b : ℝ}

/-- **Iterated Böhm transition matrix for clamped occurrence subsequences**: if `v` is a clamped
occurrence subsequence of `u` on `[a, b]`, there exists an entrywise nonnegative matrix
`C : Matrix (Fin (m + 1)) (Fin (s + 1)) ℝ` expanding `finClampedBasis v` in `finClampedBasis u`. -/
theorem exists_finBoehmTransitionMatrix (hu : IsClampedFinKnot u a b)
    (hv : IsClampedSubseq v u a b) :
    ∃ C : Matrix (Fin (m + 1)) (Fin (s + 1)) ℝ, (∀ ℓ i, 0 ≤ C ℓ i) ∧
      ∀ (i : Fin (s + 1)) (x : ℝ),
        finClampedBasis v i x = ∑ ℓ : Fin (m + 1), C ℓ i * finClampedBasis u ℓ x := by
  have hsm : s ≤ m := by
    obtain ⟨f₀, hf₀, _⟩ := hv.2
    have hle := Fintype.card_le_of_injective f₀ hf₀.injective
    simp only [Fintype.card_fin] at hle; omega
  suffices hgen : ∀ d : ℕ, ∀ {m : ℕ}, m = s + d → ∀ {u : Fin (m + p + 2) → ℝ},
      IsClampedFinKnot u a b → IsClampedSubseq v u a b →
      ∃ C : Matrix (Fin (m + 1)) (Fin (s + 1)) ℝ, (∀ ℓ i, 0 ≤ C ℓ i) ∧
        ∀ (i : Fin (s + 1)) (x : ℝ),
          finClampedBasis v i x = ∑ ℓ : Fin (m + 1), C ℓ i * finClampedBasis u ℓ x from
    hgen (m - s) (by omega) hu hv
  intro d; induction d with
  | zero =>
    intro m hm u hu hv; have hms : m = s := by omega
    subst hms; obtain ⟨f₀, hf₀, hvu₀⟩ := hv.2
    let e₀ : Equiv.Perm (Fin (m + p + 2)) :=
      Equiv.ofBijective f₀ ⟨hf₀.injective, Finite.surjective_of_injective hf₀.injective⟩
    have he₀ : e₀ = 1 := strictMono_perm_eq_one hf₀
    have hvu_eq : v = u := funext fun r ↦ by
      have hfr : f₀ r = r := congr_arg (fun g : Equiv.Perm _ ↦ g r) he₀
      rw [hvu₀, Function.comp_apply, hfr]
    subst hvu_eq
    refine ⟨1, fun ℓ i ↦ by simp [Matrix.one_apply]; split_ifs <;> norm_num, fun i x ↦ ?_⟩
    rw [Finset.sum_eq_single i] <;>
      [simp; (intro ℓ _ hℓ; rw [Matrix.one_apply, ite_eq_right hℓ, zero_mul]); simp]
  | succ d ih =>
    intro m hm u hu hv
    let q : ℕ := s + d
    have hmq : m = q + 1 := by omega
    subst hmq
    obtain ⟨k, u', hpk, hu_eq, hu', hv', hleft, hright, hz_mem⟩ :=
      exists_single_deletion_of_lt hu hv (by omega)
    obtain ⟨C', hC'_nn, hC'_eq⟩ := ih rfl hu' hv'
    let z : ℝ := u ⟨k.val + 1, by omega⟩
    let B : Matrix (Fin (q + 2)) (Fin (q + 1)) ℝ := finBoehmMatrix u' k.val z
    refine ⟨B * C', fun ℓ i ↦ ?_, fun i x ↦ ?_⟩
    · rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun r _ ↦
        mul_nonneg (finBoehmMatrix_nonneg hu'.monotone (by omega) hleft hright ℓ r) (hC'_nn r i)
    · rw [hC'_eq i x, show ∑ r : Fin (q + 1), C' r i * finClampedBasis u' r x =
          ∑ r : Fin (q + 1), C' r i * ∑ ℓ : Fin (q + 2), B ℓ r * finClampedBasis u ℓ x from
        Finset.sum_congr rfl fun r _ ↦ by
          conv_lhs => rw [finClampedBasis_eq_sum_finBoehmMatrix hu' hpk (Nat.lt_succ_iff.mp k.isLt)
            hleft hright hz_mem.1 hz_mem.2 r x]
          congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [← hu_eq]]
      simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← Finset.sum_mul, Matrix.mul_apply]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- **Collocation matrix factorization for clamped occurrence subsequences**: if `v` is a clamped
occurrence subsequence of `u` on `[a, b]`, then
`finCollocationMatrix v t = finCollocationMatrix u t * C` for an entrywise nonnegative transition
matrix `C`. -/
theorem finCollocationMatrix_eq_mul_of_isClampedSubseq {r : ℕ} (hu : IsClampedFinKnot u a b)
    (hv : IsClampedSubseq v u a b) (t : Fin (r + 1) → ℝ) :
    ∃ C : Matrix (Fin (m + 1)) (Fin (s + 1)) ℝ,
      (∀ ℓ i, 0 ≤ C ℓ i) ∧ finCollocationMatrix v t = finCollocationMatrix u t * C := by
  obtain ⟨C, hC_nn, hC_eq⟩ := exists_finBoehmTransitionMatrix hu hv
  refine ⟨C, hC_nn, Matrix.ext fun j i ↦ ?_⟩
  rw [finCollocationMatrix_apply, hC_eq i (t j), Matrix.mul_apply]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [finCollocationMatrix_apply, mul_comm]

/-- **Spline subspace nesting for clamped occurrence subsequences**: if `v` is a clamped occurrence
subsequence of `u` on `[a, b]`, then `finClampedSplineSpace v ≤ finClampedSplineSpace u`. -/
theorem finClampedSplineSpace_le_of_isClampedSubseq (hu : IsClampedFinKnot u a b)
    (hv : IsClampedSubseq v u a b) : finClampedSplineSpace v ≤ finClampedSplineSpace u := by
  obtain ⟨C, _, hC_eq⟩ := exists_finBoehmTransitionMatrix hu hv
  rw [finClampedSplineSpace_def, Submodule.span_le]; rintro _ ⟨i, rfl⟩
  rw [show finClampedBasis v i = ∑ ℓ : Fin (m + 1), C ℓ i • finClampedBasis u ℓ from
    funext fun x ↦ by simp [hC_eq i x]]
  exact Submodule.sum_mem _ fun ℓ _ ↦
    Submodule.smul_mem _ _ (finClampedBasis_mem_finClampedSplineSpace u ℓ)

end ClampedSubseqTransition

/-! ### 2. Block-Rank Singularity of Violated Collocation Submatrices -/

private lemma det_eq_zero_of_card_lt {s : ℕ} {M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ}
    (R C : Finset (Fin (s + 1))) (hssub : R ⊂ C)
    (hblock : ∀ r c : Fin (s + 1), r ∉ R → c ∈ C → M r c = 0) : M.det = 0 := by
  rw [Matrix.det_apply]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices hprod : (∏ c : Fin (s + 1), M (σ c) c) = 0 by rw [hprod, smul_zero]
  have hcard : R.card < (C.image σ).card := by
    rw [Finset.card_image_of_injective _ σ.injective]; exact Finset.card_lt_card hssub
  have hnot_sub : ¬ C.image σ ⊆ R := fun hsub ↦ not_le_of_gt hcard (Finset.card_le_card hsub)
  rw [Finset.subset_iff] at hnot_sub; push Not at hnot_sub
  obtain ⟨_, hc_img, hnot_R⟩ := hnot_sub
  obtain ⟨c, hc_C, rfl⟩ := Finset.mem_image.mp hc_img
  exact Finset.prod_eq_zero (Finset.mem_univ c) (hblock (σ c) c hnot_R hc_C)

section BlockSingularity
variable {p m s : ℕ} {u : Fin (m + p + 2) → ℝ} {a b : ℝ} {t : Fin (s + 1) → ℝ}
  {i : Fin (s + 1) → Fin (m + 1)}

/-- Left-boundary singularity: if `t 0 = a` and `i 0 ≠ 0` (`StrictMono i`), row `0` of
`(finCollocationMatrix u t).submatrix id i` vanishes and its determinant is `0`. -/
theorem det_submatrix_finCollocationMatrix_eq_zero_of_first_ne (hu : IsClampedFinKnot u a b)
    (ht0 : t 0 = a) (hi : StrictMono i) (hi0 : i 0 ≠ 0) :
    ((finCollocationMatrix u t).submatrix id i).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero 0 fun c ↦ ?_
  have hic_ne : i c ≠ 0 :=
    ne_of_gt ((Fin.pos_iff_ne_zero.mpr hi0).trans_le (hi.monotone (Fin.zero_le c)))
  simp [ht0, finClampedBasis_left hu (i c), hic_ne]

/-- Right-boundary singularity: if `t (Fin.last s) = b` and `i (Fin.last s) ≠ Fin.last m`
(`StrictMono i`), the last row of `(finCollocationMatrix u t).submatrix id i` vanishes and its
determinant is `0`. -/
theorem det_submatrix_finCollocationMatrix_eq_zero_of_last_ne (hu : IsClampedFinKnot u a b)
    (hts : t (Fin.last s) = b) (hi : StrictMono i) (his : i (Fin.last s) ≠ Fin.last m) :
    ((finCollocationMatrix u t).submatrix id i).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last s) fun c ↦ ?_
  have hic_lt : i c < Fin.last m :=
    (hi.monotone (Fin.le_last c)).trans_lt (lt_of_le_of_ne (Fin.le_last _) his)
  simp [hts, finClampedBasis_right hu (i c), hic_lt.ne]

/-- **Upper-right block singularity**: under `1 ≤ p`, `IsClampedFinKnot u a b`,
`HasInteriorMultLe u a b p`, and `a = t 0 < ... < t s = b`, if some interior index `k` (`1 ≤ k < s`)
satisfies `t k ≤ u (i k)`, then `((finCollocationMatrix u t).submatrix id i).det = 0`. -/
theorem det_submatrix_finCollocationMatrix_eq_zero_of_le_knot (hp : 1 ≤ p)
    (hu : IsClampedFinKnot u a b) (hmult : HasInteriorMultLe u a b p) (ht_mono : StrictMono t)
    (ht0 : t 0 = a) (hts : t (Fin.last s) = b) (hi : StrictMono i)
    {k : Fin (s + 1)} (hk1 : 1 ≤ k.val) (hks : k.val < s) (htk : t k ≤ u ⟨(i k).val, by omega⟩) :
    ((finCollocationMatrix u t).submatrix id i).det = 0 := by
  refine det_eq_zero_of_card_lt (Finset.univ.filter fun r ↦ k < r)
    (Finset.univ.filter fun c ↦ k ≤ c)
    (Finset.ssubset_iff_of_subset
      (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.le⟩) |>.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, by simp⟩) fun r c hr hc ↦ ?_
  have hrk : r ≤ k := le_of_not_gt fun hgt ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
  have hkc : k ≤ c := (Finset.mem_filter.mp hc).2
  simp only [Matrix.submatrix_apply, id_eq, finCollocationMatrix_apply]
  rcases eq_or_lt_of_le (Fin.zero_le r) with rfl | hr0
  · have hc1 : 1 ≤ (i c).val := hk1.trans ((Fin.le_def.mp hkc).trans (strictMono_val_le hi c))
    rw [ht0, finClampedBasis_left hu (i c),
      ite_eq_right (fun h ↦ by rw [h, Fin.val_zero] at hc1; omega)]
  · have htr_gt : a < t r := ht0 ▸ ht_mono hr0
    have htr_lt : t r < b :=
      (ht_mono.monotone hrk).trans_lt (hts ▸ ht_mono (Fin.lt_def.mpr (by simpa using hks)))
    have htr_le : t r ≤ u ⟨(i c).val, by omega⟩ :=
      (ht_mono.monotone hrk).trans (htk.trans (hu.monotone (Fin.le_def.mpr (hi.monotone hkc))))
    have hnot_pos : ¬ 0 < finClampedBasis u (i c) (t r) := by
      rw [finClampedBasis_pos_iff_of_mem_Ioo hu hp hmult ⟨htr_gt, htr_lt⟩ (i c)]
      exact fun h ↦ not_lt_of_ge htr_le h.1
    exact le_antisymm (le_of_not_gt hnot_pos) (finClampedBasis_nonneg hu (i c) (t r))

/-- **Lower-left block singularity**: under `IsClampedFinKnot u a b` and `t 0 < ... < t s = b`, if
some index `k` (`k < s`) satisfies `u (i k + p + 1) ≤ t k`, then
`((finCollocationMatrix u t).submatrix id i).det = 0`. -/
theorem det_submatrix_finCollocationMatrix_eq_zero_of_knot_le (hu : IsClampedFinKnot u a b)
    (ht_mono : StrictMono t) (hts : t (Fin.last s) = b) (hi : StrictMono i)
    {k : Fin (s + 1)} (hks : k.val < s) (htk : u ⟨(i k).val + p + 1, by omega⟩ ≤ t k) :
    ((finCollocationMatrix u t).submatrix id i).det = 0 := by
  refine det_eq_zero_of_card_lt (Finset.univ.filter fun r ↦ r < k)
    (Finset.univ.filter fun c ↦ c ≤ k)
    (Finset.ssubset_iff_of_subset
      (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.le⟩) |>.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, by simp⟩) fun r c hr hc ↦ ?_
  have hkr : k ≤ r := le_of_not_gt fun hlt ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  have hck : c ≤ k := (Finset.mem_filter.mp hc).2
  simp only [Matrix.submatrix_apply, id_eq, finCollocationMatrix_apply]
  rcases eq_or_lt_of_le (Fin.le_last r) with rfl | hrl
  · have hcl : c < Fin.last s := lt_of_le_of_lt hck (Fin.lt_def.mpr (by simpa using hks))
    have hic_lt : (i c).val < m :=
      (Fin.lt_def.mp (hi hcl)).trans_le (Nat.lt_succ_iff.mp (i (Fin.last s)).isLt)
    rw [hts, finClampedBasis_right hu (i c),
      ite_eq_right (fun h ↦ by rw [h, Fin.val_last] at hic_lt; omega)]
  · have hik : (i c).val ≤ (i k).val := hi.monotone hck
    exact finClampedBasis_eq_zero_of_right_le hu (i c)
      ((hu.monotone (Fin.le_def.mpr (by dsimp; omega))).trans (htk.trans (ht_mono.monotone hkr)))
      (hts ▸ ht_mono hrl)

end BlockSingularity

/-! ### 3. Clamped Minor Positivity and Square Schoenberg–Whitney Theorem -/

private noncomputable def multDeficiency (p : ℕ) {m s : ℕ} (u : Fin (m + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) : ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin (s + 1) ↦ 1 ≤ r.val ∧ r.val < s), (p - finKnotMult u (t r))

private lemma multDeficiency_def (p : ℕ) {m s : ℕ} (u : Fin (m + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) : multDeficiency p u t =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (s + 1) ↦ 1 ≤ r.val ∧ r.val < s),
        (p - finKnotMult u (t r)) := rfl

private lemma finBoehmMatrix_diag_pos_of_lt {p m : ℕ} {u : Fin (m + p + 2) → ℝ}
    (hu : Monotone u) {k : ℕ} (hk : k + 1 < m + p + 2) {z : ℝ}
    (hright : z < u ⟨k + 1, hk⟩) (q : Fin (m + 1)) (hqz : u ⟨q.val, by omega⟩ < z) :
    0 < finBoehmMatrix u k z ⟨q.val, by omega⟩ q := by
  rw [finBoehmMatrix_apply, ite_eq_left rfl, finBoehmWeight_def]; split_ifs with hqp hqk
  · exact zero_lt_one
  · rw [extendFinSeq_of_lt u (by omega), extendFinSeq_of_lt u (by omega)]
    have hlt_u : u ⟨k + 1, hk⟩ ≤ u ⟨q.val + p, by omega⟩ := hu (Fin.le_def.mpr (by dsimp; omega))
    exact div_pos (sub_pos.mpr hqz) (sub_pos.mpr (hqz.trans (hright.trans_le hlt_u)))
  · exfalso; linarith [hu (Fin.le_def.mpr (by dsimp; omega) : ⟨k + 1, hk⟩ ≤ ⟨q.val, by omega⟩)]

private lemma finBoehmMatrix_subdiag_pos_of_lt {p m : ℕ} {u : Fin (m + p + 2) → ℝ}
    (hu : Monotone u) {k : ℕ} (hk : k < m + p + 2) {z : ℝ}
    (hleft : u ⟨k, hk⟩ ≤ z) (q : Fin (m + 1)) (hzq : z < u ⟨q.val + p + 1, by omega⟩) :
    0 < finBoehmMatrix u k z ⟨q.val + 1, by omega⟩ q := by
  have hk_lt : k < q.val + p + 1 := hu.reflect_lt (hleft.trans_lt hzq)
  rw [finBoehmMatrix_apply, ite_eq_right (by dsimp; omega), ite_eq_left rfl, finBoehmWeight_def,
    ite_eq_right (by omega)]; split_ifs with hqk
  · rw [extendFinSeq_of_lt u (by omega), show q.val + 1 + p = q.val + p + 1 by omega,
      extendFinSeq_of_lt u (by omega)]
    have hu_le : u ⟨q.val + 1, by omega⟩ ≤ z := (hu (Fin.le_def.mpr (by dsimp; omega))).trans hleft
    exact sub_pos.mpr ((div_lt_one (sub_pos.mpr (hu_le.trans_lt hzq))).mpr (sub_lt_sub_right hzq _))
  · norm_num

section MinorPositivityHelpers
variable {p m s : ℕ} {u : Fin (m + p + 2) → ℝ} {a b : ℝ} {t : Fin (s + 1) → ℝ}
  {i : Fin (s + 1) → Fin (m + 1)}

private lemma det_submatrix_eq_zero_of_not_interlacing (hp : 1 ≤ p) (hu : IsClampedFinKnot u a b)
    (hmult : HasInteriorMultLe u a b p) (ht_mono : StrictMono t) (ht0 : t 0 = a)
    (hts : t (Fin.last s) = b) (hi : StrictMono i)
    (hnot : ¬ (i 0 = 0 ∧ i (Fin.last s) = Fin.last m ∧
      ∀ k : Fin (s + 1), 1 ≤ k.val → k.val < s →
        u ⟨(i k).val, by omega⟩ < t k ∧ t k < u ⟨(i k).val + p + 1, by omega⟩)) :
    ((finCollocationMatrix u t).submatrix id i).det = 0 := by
  by_cases hi0 : i 0 = 0
  · by_cases his : i (Fin.last s) = Fin.last m
    · have hnot_int : ¬ ∀ k : Fin (s + 1), 1 ≤ k.val → k.val < s →
          u ⟨(i k).val, by omega⟩ < t k ∧ t k < u ⟨(i k).val + p + 1, by omega⟩ :=
        fun hint ↦ hnot ⟨hi0, his, hint⟩
      push Not at hnot_int; obtain ⟨k, hk1, hks, hfail⟩ := hnot_int
      by_cases hleft : u ⟨(i k).val, by omega⟩ < t k
      · exact det_submatrix_finCollocationMatrix_eq_zero_of_knot_le hu ht_mono hts hi hks
          (hfail hleft)
      · exact det_submatrix_finCollocationMatrix_eq_zero_of_le_knot hp hu hmult ht_mono ht0 hts
          hi hk1 hks (le_of_not_gt hleft)
    · exact det_submatrix_finCollocationMatrix_eq_zero_of_last_ne hu hts hi his
  · exact det_submatrix_finCollocationMatrix_eq_zero_of_first_ne hu ht0 hi hi0

private lemma det_submatrix_pos_of_deficiency_zero (hp : 1 ≤ p) (hu : IsClampedFinKnot u a b)
    (hmult : HasInteriorMultLe u a b p) (ht_mono : StrictMono t) (ht0 : t 0 = a)
    (hts : t (Fin.last s) = b) (hD : multDeficiency p u t = 0) (hi : StrictMono i) (hi0 : i 0 = 0)
    (his : i (Fin.last s) = Fin.last m)
    (hint : ∀ r : Fin (s + 1), 1 ≤ r.val → r.val < s →
      u ⟨(i r).val, by omega⟩ < t r ∧ t r < u ⟨(i r).val + p + 1, by omega⟩) :
    0 < ((finCollocationMatrix u t).submatrix id i).det := by
  let M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := (finCollocationMatrix u t).submatrix id i
  have hdiag_pos : ∀ r : Fin (s + 1), 0 < M r r := fun r ↦ by
    simp only [M, Matrix.submatrix_apply, id_eq, finCollocationMatrix_apply]
    rcases eq_or_lt_of_le (Fin.zero_le r) with rfl | hr0
    · rw [ht0, hi0, finClampedBasis_left hu 0, ite_eq_left rfl]; exact zero_lt_one
    · rcases eq_or_lt_of_le (Fin.le_last r) with rfl | hrl
      · rw [hts, his, finClampedBasis_right hu (Fin.last m), ite_eq_left rfl]; exact zero_lt_one
      · exact (finClampedBasis_pos_iff_of_mem_Ioo hu hp hmult
          ⟨ht0 ▸ ht_mono hr0, hts ▸ ht_mono hrl⟩ (i r)).mpr
          (hint r (Fin.lt_def.mp hr0) (by simpa using Fin.lt_def.mp hrl))
  have hoff : ∀ r c : Fin (s + 1), r ≠ c → M r c = 0 := fun r c hne ↦ by
    simp only [M, Matrix.submatrix_apply, id_eq, finCollocationMatrix_apply]
    rcases eq_or_lt_of_le (Fin.zero_le r) with rfl | hr0
    · rw [ht0, finClampedBasis_left hu (i c),
        ite_eq_right (by rw [← hi0]; exact fun h ↦ hne (hi.injective h.symm))]
    · rcases eq_or_lt_of_le (Fin.le_last r) with rfl | hrl
      · rw [hts, finClampedBasis_right hu (i c),
          ite_eq_right (by rw [← his]; exact fun h ↦ hne (hi.injective h.symm))]
      · have hr1 : 1 ≤ r.val := Fin.lt_def.mp hr0
        have hrs : r.val < s := by simpa using Fin.lt_def.mp hrl
        have htr_mem : t r ∈ Set.Ioo a b := ⟨ht0 ▸ ht_mono hr0, hts ▸ ht_mono hrl⟩
        have hmult_eq : p ≤ finKnotMult u (t r) := by
          have hzero := Finset.sum_eq_zero_iff.mp hD r
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1, hrs⟩); omega
        by_contra hmc_ne
        have hmc_pos : 0 < finClampedBasis u (i c) (t r) :=
          lt_of_le_of_ne (finClampedBasis_nonneg hu (i c) (t r)) (Ne.symm hmc_ne)
        have hc_int := (finClampedBasis_pos_iff_of_mem_Ioo hu hp hmult htr_mem (i c)).mp hmc_pos
        have hr_int := hint r hr1 hrs
        let lo : ℕ := max (i r).val (i c).val
        let hi_idx : ℕ := min (i r).val (i c).val + p + 1
        have hcard_le : (Finset.univ.filter fun q : Fin (m + p + 2) ↦ u q = t r).card ≤
            (Finset.Ioo lo hi_idx).card := by
          refine Finset.card_le_card_of_injOn Fin.val (fun q hq ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
          have hq_eq : u q = t r := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
          have hq_gt_r : (i r).val < q.val := hu.monotone.reflect_lt (hq_eq ▸ hr_int.1)
          have hq_gt_c : (i c).val < q.val := hu.monotone.reflect_lt (hq_eq ▸ hc_int.1)
          have hq_lt_r : q.val < (i r).val + p + 1 := hu.monotone.reflect_lt (hq_eq.symm ▸ hr_int.2)
          have hq_lt_c : q.val < (i c).val + p + 1 := hu.monotone.reflect_lt (hq_eq.symm ▸ hc_int.2)
          have hq_lt_hi : q.val < hi_idx := by
            dsimp [hi_idx]; rcases le_total (i r).val (i c).val with hle | hle <;>
              [rw [min_eq_left hle]; rw [min_eq_right hle]] <;> assumption
          exact Finset.mem_coe.mpr (Finset.mem_Ioo.mpr ⟨max_lt hq_gt_r hq_gt_c, hq_lt_hi⟩)
        have hne_val : (i r).val ≠ (i c).val := fun h ↦ hne (hi.injective (Fin.ext h))
        rw [Nat.card_Ioo] at hcard_le; rw [finKnotMult_apply] at hmult_eq
        rcases lt_or_gt_of_ne hne_val with hlt_rc | hgt_rc
        · have hlo : lo = (i c).val := max_eq_right hlt_rc.le
          have hhi : hi_idx = (i r).val + p + 1 := by dsimp [hi_idx]; rw [min_eq_left hlt_rc.le]
          omega
        · have hlo : lo = (i r).val := max_eq_left hgt_rc.le
          have hhi : hi_idx = (i c).val + p + 1 := by dsimp [hi_idx]; rw [min_eq_right hgt_rc.le]
          omega
  have hM_eq : M = Matrix.diagonal (fun r ↦ M r r) := Matrix.ext fun r c ↦ by
    by_cases hrc : r = c <;> [simp [hrc]; rw [hoff r c hrc, Matrix.diagonal_apply_ne _ hrc]]
  change 0 < M.det; rw [hM_eq, Matrix.det_diagonal]; exact Finset.prod_pos fun r _ ↦ hdiag_pos r

private lemma exists_insertion_data_of_deficiency_succ {D : ℕ} (hu : IsClampedFinKnot u a b)
    (hmult : HasInteriorMultLe u a b p) (ht_mono : StrictMono t) (ht0 : t 0 = a)
    (hts : t (Fin.last s) = b) (hD : multDeficiency p u t = D + 1) :
    ∃ (r₀ : Fin (s + 1)) (k : Fin (m + 1)),
      1 ≤ r₀.val ∧ r₀.val < s ∧ t r₀ ∈ Set.Ioo a b ∧ p ≤ k.val ∧
      u ⟨k.val, by omega⟩ ≤ t r₀ ∧ t r₀ < u ⟨k.val + 1, by omega⟩ ∧
      (∀ q : Fin (m + p + 2), u q ≤ t r₀ → q.val ≤ k.val) ∧
      IsClampedFinKnot (insertFinKnot u k.val (t r₀)) a b ∧
      HasInteriorMultLe (insertFinKnot u k.val (t r₀)) a b p ∧
      multDeficiency p (insertFinKnot u k.val (t r₀)) t = D := by
  have hpm : p ≤ m := hu.le_degree
  obtain ⟨r₀, hr₀_mem, hr₀_ne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (hD.trans_ne (Nat.succ_ne_zero D))
  obtain ⟨hr₀_lo, hr₀_hi⟩ := (Finset.mem_filter.mp hr₀_mem).2
  have hz_mem : t r₀ ∈ Set.Ioo a b := ⟨ht0 ▸ ht_mono (Fin.lt_def.mpr (by dsimp; omega)),
    hts ▸ ht_mono (Fin.lt_def.mpr (by simpa using hr₀_hi))⟩
  have hz_mult_lt : finKnotMult u (t r₀) < p := by omega
  let S_le : Finset (Fin (m + p + 2)) := Finset.univ.filter fun q ↦ u q ≤ t r₀
  have hp_mem : (⟨p, by omega⟩ : Fin (m + p + 2)) ∈ S_le :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hu.left_eq le_rfl).trans_lt hz_mem.1 |>.le⟩
  let kFin : Fin (m + p + 2) := S_le.max' ⟨_, hp_mem⟩
  let k : ℕ := kFin.val
  have hpk : p ≤ k := Fin.le_def.mp (Finset.le_max' S_le ⟨p, by omega⟩ hp_mem)
  have hkm : k ≤ m := by
    by_contra hgt; have hb_eq : u kFin = b := hu.right_eq (by change m + 1 ≤ k; omega)
    linarith [hz_mem.2, (Finset.mem_filter.mp (Finset.max'_mem S_le ⟨_, hp_mem⟩)).2]
  have hleft : u ⟨k, by omega⟩ ≤ t r₀ :=
    (Finset.mem_filter.mp (Finset.max'_mem S_le ⟨_, hp_mem⟩)).2
  have hright : t r₀ < u ⟨k + 1, by omega⟩ := by
    by_contra hle; push Not at hle
    have := Fin.le_def.mp (Finset.le_max' S_le ⟨k + 1, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
    dsimp [k] at this; omega
  have hmax : ∀ q : Fin (m + p + 2), u q ≤ t r₀ → q.val ≤ k := fun q hq ↦
    Fin.le_def.mp (Finset.le_max' S_le q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩))
  have hu' := hu.insertFinKnot hpk hkm hleft hright.le hz_mem.1 hz_mem.2
  have hmult' : HasInteriorMultLe (insertFinKnot u k (t r₀)) a b p := fun τ hτ ↦ by
    rw [finKnotMult_insertFinKnot u (t r₀) (by omega) τ]
    split_ifs with hzt <;> [(subst hzt; omega); (rw [add_zero]; exact hmult τ hτ)]
  have hD' : multDeficiency p (insertFinKnot u k (t r₀)) t = D := by
    have hsum_eq : multDeficiency p u t =
        multDeficiency p (insertFinKnot u k (t r₀)) t + 1 := by
      rw [multDeficiency_def, multDeficiency_def, ← Finset.add_sum_erase _ _ hr₀_mem,
        ← Finset.add_sum_erase _ (fun r ↦ p - finKnotMult (insertFinKnot u k (t r₀)) (t r))
          hr₀_mem]
      have hsame : ∑ r ∈ (Finset.univ.filter fun r : Fin (s + 1) ↦ 1 ≤ r.val ∧ r.val < s).erase r₀,
            (p - finKnotMult u (t r)) =
          ∑ r ∈ (Finset.univ.filter fun r : Fin (s + 1) ↦ 1 ≤ r.val ∧ r.val < s).erase r₀,
            (p - finKnotMult (insertFinKnot u k (t r₀)) (t r)) :=
        Finset.sum_congr rfl fun r hr ↦ by
          have hne_r : t r₀ ≠ t r := fun h ↦ (Finset.mem_erase.mp hr).1 (ht_mono.injective h).symm
          rw [finKnotMult_insertFinKnot u (t r₀) (by omega) (t r), ite_eq_right hne_r, add_zero]
      have hr₀_term : p - finKnotMult u (t r₀) =
          p - finKnotMult (insertFinKnot u k (t r₀)) (t r₀) + 1 := by
        rw [finKnotMult_insertFinKnot u (t r₀) (by omega) (t r₀), ite_eq_left rfl]; omega
      rw [hsame, hr₀_term]; omega
    omega
  exact ⟨r₀, ⟨k, by omega⟩, hr₀_lo, hr₀_hi, hz_mem, hpk, hleft, hright, hmax, hu', hmult', hD'⟩

private lemma exists_mid_refinement_index (hp : 1 ≤ p) (hu : IsClampedFinKnot u a b)
    (hmult : HasInteriorMultLe u a b p) {k : ℕ} {z : ℝ} (hpk : p ≤ k) (hkm : k ≤ m)
    (hleft : u ⟨k, by omega⟩ ≤ z) (hright : z ≤ u ⟨k + 1, by omega⟩) (hz_mem : z ∈ Set.Ioo a b)
    (q : Fin (m + 1)) (hq_pos : u ⟨q.val, by omega⟩ < z ∧ z < u ⟨q.val + p + 1, by omega⟩) :
    ∃ ℓ_mid : Fin (m + 2), (ℓ_mid.val = q.val ∨ ℓ_mid.val = q.val + 1) ∧
      0 < finBoehmMatrix u k z ℓ_mid q ∧ 0 < finClampedBasis (insertFinKnot u k z) ℓ_mid z := by
  let u' : Fin (m + 1 + p + 2) → ℝ := insertFinKnot u k z
  let B : Matrix (Fin (m + 2)) (Fin (m + 1)) ℝ := finBoehmMatrix u k z
  let ℓ₀ : Fin (m + 2) := ⟨q.val, by omega⟩
  let ℓ₁ : Fin (m + 2) := ⟨q.val + 1, by omega⟩
  have hne01 : ℓ₀ ≠ ℓ₁ := fun h ↦ by have := Fin.mk.inj h; omega
  have hcomb : finClampedBasis u q z =
      B ℓ₀ q * finClampedBasis u' ℓ₀ z + B ℓ₁ q * finClampedBasis u' ℓ₁ z := by
    rw [finClampedBasis_eq_sum_finBoehmMatrix hu hpk hkm hleft hright hz_mem.1 hz_mem.2 q z,
      ← Finset.sum_subset (s₁ := {ℓ₀, ℓ₁}) (Finset.subset_univ _), Finset.sum_pair hne01]
    intro ℓ _ hnot; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp [show ℓ.val ≠ q.val from fun h ↦ hnot.1 (Fin.ext h),
      show ℓ.val ≠ q.val + 1 from fun h ↦ hnot.2 (Fin.ext h)]
  have hsum_pos : 0 < B ℓ₀ q * finClampedBasis u' ℓ₀ z + B ℓ₁ q * finClampedBasis u' ℓ₁ z :=
    hcomb ▸ (finClampedBasis_pos_iff_of_mem_Ioo hu hp hmult hz_mem q).mpr hq_pos
  have hu' := hu.insertFinKnot hpk hkm hleft hright hz_mem.1 hz_mem.2
  have hnn0 := finBoehmMatrix_nonneg hu.monotone (by omega) hleft hright ℓ₀ q
  have hnn1 := finBoehmMatrix_nonneg hu.monotone (by omega) hleft hright ℓ₁ q
  have hb0 := finClampedBasis_nonneg hu' ℓ₀ z
  have hb1 := finClampedBasis_nonneg hu' ℓ₁ z
  by_cases hp0 : 0 < B ℓ₀ q * finClampedBasis u' ℓ₀ z
  · exact ⟨ℓ₀, Or.inl rfl, pos_of_mul_pos_left hp0 hb0, pos_of_mul_pos_right hp0 hnn0⟩
  · have hp1 : 0 < B ℓ₁ q * finClampedBasis u' ℓ₁ z := by linarith
    exact ⟨ℓ₁, Or.inr rfl, pos_of_mul_pos_left hp1 hb1, pos_of_mul_pos_right hp1 hnn1⟩

private lemma exists_refined_interlacing_tuple (hp : 1 ≤ p) (hu : IsClampedFinKnot u a b)
    (hmult : HasInteriorMultLe u a b p) (ht_mono : StrictMono t)
    {r₀ : Fin (s + 1)} {k : ℕ} (hr₀_lo : 1 ≤ r₀.val) (hr₀_hi : r₀.val < s)
    (hz_mem : t r₀ ∈ Set.Ioo a b) (hpk : p ≤ k) (hkm : k ≤ m)
    (hleft : u ⟨k, by omega⟩ ≤ t r₀) (hright : t r₀ < u ⟨k + 1, by omega⟩)
    (hmax : ∀ q : Fin (m + p + 2), u q ≤ t r₀ → q.val ≤ k)
    (hu' : IsClampedFinKnot (insertFinKnot u k (t r₀)) a b)
    (hmult' : HasInteriorMultLe (insertFinKnot u k (t r₀)) a b p)
    (hi : StrictMono i) (hi0 : i 0 = 0) (his : i (Fin.last s) = Fin.last m)
    (hint : ∀ r : Fin (s + 1), 1 ≤ r.val → r.val < s →
      u ⟨(i r).val, by omega⟩ < t r ∧ t r < u ⟨(i r).val + p + 1, by omega⟩) :
    ∃ j : Fin (s + 1) → Fin (m + 2),
      StrictMono j ∧ j 0 = 0 ∧ j (Fin.last s) = Fin.last (m + 1) ∧
      (∀ c : Fin (s + 1), 0 < finBoehmMatrix u k (t r₀) (j c) (i c)) ∧
      (∀ c : Fin (s + 1), 1 ≤ c.val → c.val < s →
        insertFinKnot u k (t r₀) ⟨(j c).val, by omega⟩ < t c ∧
        t c < insertFinKnot u k (t r₀) ⟨(j c).val + p + 1, by omega⟩) := by
  let z : ℝ := t r₀
  obtain ⟨ℓ_mid, hℓ_mid_val, hB_mid, hbasis_mid⟩ := exists_mid_refinement_index hp hu hmult hpk hkm
    hleft hright.le hz_mem (i r₀) (hint r₀ hr₀_lo hr₀_hi)
  let j : Fin (s + 1) → Fin (m + 2) := fun c ↦
    if c < r₀ then ⟨(i c).val, by omega⟩ else if c = r₀ then ℓ_mid else ⟨(i c).val + 1, by omega⟩
  have hj_mono : StrictMono j := fun c₁ c₂ hc ↦ by
    have hic : (i c₁).val < (i c₂).val := hi hc
    rcases lt_trichotomy c₁ r₀ with l1 | e1 | g1 <;> rcases lt_trichotomy c₂ r₀ with l2 | e2 | g2
    · dsimp [j]; rw [ite_eq_left l1, ite_eq_left l2]; exact Fin.lt_def.mpr hic
    · dsimp [j]; rw [ite_eq_left l1, ite_eq_right (not_lt.mpr e2.ge), ite_eq_left e2]
      subst e2; rw [Fin.lt_def]; dsimp; omega
    · dsimp [j]; rw [ite_eq_left l1, ite_eq_right (not_lt_of_gt g2), ite_eq_right g2.ne']
      exact Fin.lt_def.mpr (by dsimp; omega)
    · exact absurd (e1 ▸ l2) (not_lt_of_gt hc)
    · exact absurd (e1.trans e2.symm) hc.ne
    · dsimp [j]; rw [ite_eq_right (not_lt.mpr e1.ge), ite_eq_left e1,
        ite_eq_right (not_lt_of_gt g2), ite_eq_right g2.ne']
      subst e1; rw [Fin.lt_def]; dsimp; omega
    · exact absurd l2 (not_lt_of_gt (g1.trans hc))
    · exact absurd (e2 ▸ g1) (not_lt_of_gt hc)
    · dsimp [j]; rw [ite_eq_right (not_lt_of_gt g1), ite_eq_right g1.ne',
        ite_eq_right (not_lt_of_gt g2), ite_eq_right g2.ne']; exact Fin.lt_def.mpr (by dsimp; omega)
  have hj0 : j 0 = 0 := by
    dsimp [j]; rw [ite_eq_left (Fin.lt_def.mpr (by dsimp; omega) : (0 : Fin (s + 1)) < r₀)]
    ext; simp [hi0]
  have hjs : j (Fin.last s) = Fin.last (m + 1) := by
    have hr₀_lt : r₀ < Fin.last s := Fin.lt_def.mpr (by simpa using hr₀_hi)
    dsimp [j]; rw [ite_eq_right (not_lt_of_gt hr₀_lt), ite_eq_right hr₀_lt.ne']; ext; simp [his]
  refine ⟨j, hj_mono, hj0, hjs, fun c ↦ ?_, fun c hc1 hcs ↦ ?_⟩
  · rcases lt_trichotomy c r₀ with hlt | heq | hgt
    · rcases eq_or_lt_of_le (Fin.zero_le c) with rfl | hc0
      · rw [hj0, hi0, finBoehmMatrix_apply, ite_eq_left (by simp), finBoehmWeight_def,
          ite_eq_left (by simp [hpk])]; exact zero_lt_one
      · rw [show j c = ⟨(i c).val, by omega⟩ by dsimp [j]; rw [ite_eq_left hlt]]
        exact finBoehmMatrix_diag_pos_of_lt hu.monotone (by omega) hright (i c)
          (((hint c (Fin.lt_def.mp hc0) (lt_trans (Fin.lt_def.mp hlt) hr₀_hi)).1).trans
            (ht_mono hlt))
    · subst heq
      rwa [show j c = ℓ_mid by dsimp [j]; rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]]
    · rcases eq_or_lt_of_le (Fin.le_last c) with rfl | hcl
      · rw [hjs, his, finBoehmMatrix_apply, ite_eq_right (by simp), ite_eq_left (by simp),
          finBoehmWeight_def, ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
        norm_num
      · rw [show j c = ⟨(i c).val + 1, by omega⟩ by
          dsimp [j]; rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_right hgt.ne']]
        exact finBoehmMatrix_subdiag_pos_of_lt hu.monotone (by omega) hleft (i c)
          ((ht_mono hgt).trans (hint c (hr₀_lo.trans (Fin.lt_def.mp hgt).le)
            (by simpa using Fin.lt_def.mp hcl)).2)
  · rcases lt_trichotomy c r₀ with hlt | heq | hgt
    · have hjc : (j c).val = (i c).val := by dsimp [j]; rw [ite_eq_left hlt]
      have htc_lt_z : t c < z := ht_mono hlt
      have hc_int := hint c hc1 hcs
      have hic_le_k : (i c).val ≤ k := hmax ⟨(i c).val, by omega⟩ (hc_int.1.trans htc_lt_z).le
      refine ⟨?_, ?_⟩
      · rw [insertFinKnot_of_le u z (by dsimp; omega) (by dsimp; omega)]
        convert hc_int.1 using 2; exact Fin.ext hjc
      · rcases lt_trichotomy ((i c).val + p + 1) (k + 1) with h1 | h2 | h3
        · rw [insertFinKnot_of_le u z (by dsimp; omega) (by dsimp; omega)]
          convert hc_int.2 using 2; ext; dsimp; omega
        · rw [insertFinKnot_eq_inserted u z (by dsimp; omega)]; exact htc_lt_z
        · rw [insertFinKnot_of_gt u z (by dsimp; omega)]
          exact htc_lt_z.trans (hright.trans_le (hu.monotone (Fin.le_def.mpr (by dsimp; omega))))
    · subst heq
      have hjc : j c = ℓ_mid := by dsimp [j]; rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      have hmid := (finClampedBasis_pos_iff_of_mem_Ioo hu' hp hmult' hz_mem ℓ_mid).mp hbasis_mid
      exact ⟨by convert hmid.1 using 2; ext; dsimp; rw [hjc],
        by convert hmid.2 using 2; ext; dsimp; rw [hjc]⟩
    · have hjc : (j c).val = (i c).val + 1 := by
        dsimp [j]; rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_right hgt.ne']
      have hz_lt_tc : z < t c := ht_mono hgt
      have hc_int := hint c hc1 hcs
      have hk_lt_icp : k < (i c).val + p + 1 :=
        hu.monotone.reflect_lt (hleft.trans_lt (hz_lt_tc.trans hc_int.2))
      refine ⟨?_, ?_⟩
      · rcases lt_trichotomy ((i c).val + 1) (k + 1) with h1 | h2 | h3
        · rw [insertFinKnot_of_le u z (by dsimp; omega) (by dsimp; omega)]
          exact ((hu.monotone (Fin.le_def.mpr (by dsimp; omega))).trans hleft).trans_lt hz_lt_tc
        · rw [insertFinKnot_eq_inserted u z (by dsimp; omega)]; exact hz_lt_tc
        · rw [insertFinKnot_of_gt u z (by dsimp; omega)]
          convert hc_int.1 using 2; ext; dsimp; omega
      · rw [insertFinKnot_of_gt u z (by dsimp; omega)]
        convert hc_int.2 using 2; ext; dsimp; omega

end MinorPositivityHelpers

private lemma det_submatrix_pos_step {p s D : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    {t : Fin (s + 1) → ℝ} (ht_mono : StrictMono t) (ht0 : t 0 = a) (hts : t (Fin.last s) = b)
    (ih : ∀ {m' : ℕ} {u' : Fin (m' + p + 2) → ℝ}, IsClampedFinKnot u' a b →
      HasInteriorMultLe u' a b p → multDeficiency p u' t = D →
      ∀ {j : Fin (s + 1) → Fin (m' + 1)}, StrictMono j → j 0 = 0 →
        j (Fin.last s) = Fin.last m' →
        (∀ r : Fin (s + 1), 1 ≤ r.val → r.val < s →
          u' ⟨(j r).val, by omega⟩ < t r ∧ t r < u' ⟨(j r).val + p + 1, by omega⟩) →
        0 < ((finCollocationMatrix u' t).submatrix id j).det)
    {m : ℕ} {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u a b)
    (hmult : HasInteriorMultLe u a b p) (hD : multDeficiency p u t = D + 1)
    {i : Fin (s + 1) → Fin (m + 1)} (hi : StrictMono i) (hi0 : i 0 = 0)
    (his : i (Fin.last s) = Fin.last m)
    (hint : ∀ r : Fin (s + 1), 1 ≤ r.val → r.val < s →
      u ⟨(i r).val, by omega⟩ < t r ∧ t r < u ⟨(i r).val + p + 1, by omega⟩) :
    0 < ((finCollocationMatrix u t).submatrix id i).det := by
  obtain ⟨r₀, kFin, hr₀_lo, hr₀_hi, hz_mem, hpk, hleft, hright, hmax, hu', hmult', hD'⟩ :=
    exists_insertion_data_of_deficiency_succ hu hmult ht_mono ht0 hts hD
  let k : ℕ := kFin.val
  have hkm : k ≤ m := Nat.lt_succ_iff.mp kFin.isLt
  obtain ⟨j, hj_mono, hj0, hjs, hj_B_pos, hj_int⟩ :=
    exists_refined_interlacing_tuple hp hu hmult ht_mono hr₀_lo hr₀_hi hz_mem hpk hkm hleft
      hright hmax hu' hmult' hi hi0 his hint
  let A : Matrix (Fin (s + 1)) (Fin (m + 2)) ℝ :=
    finCollocationMatrix (insertFinKnot u k (t r₀)) t
  let B : Matrix (Fin (m + 2)) (Fin (m + 1)) ℝ := finBoehmMatrix u k (t r₀)
  have hfac : finCollocationMatrix u t = A * B := Matrix.ext fun r q ↦ by
    rw [finCollocationMatrix_apply,
      finClampedBasis_eq_sum_finBoehmMatrix hu hpk hkm hleft hright.le hz_mem.1 hz_mem.2 q (t r),
      Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hfac, Matrix.det_submatrix_mul_eq_sum_powersetCard]
  have hterm_nn : ∀ S : {S : Finset (Fin (m + 2)) // S.card = s + 1},
      0 ≤ (A.submatrix id (S.val.orderEmbOfFin S.property)).det *
        (B.submatrix (S.val.orderEmbOfFin S.property) i).det := fun S ↦ by
    let j' : Fin (s + 1) → Fin (m + 2) := S.val.orderEmbOfFin S.property
    have hj' : StrictMono j' := (S.val.orderEmbOfFin S.property).strictMono
    have hB_nn := det_submatrix_finBoehmMatrix_nonneg hu.monotone (by omega) hleft hright.le hi hj'
    have hA_nn : 0 ≤ (A.submatrix id j').det := by
      by_cases hj'_int : j' 0 = 0 ∧ j' (Fin.last s) = Fin.last (m + 1) ∧
          ∀ r : Fin (s + 1), 1 ≤ r.val → r.val < s →
            insertFinKnot u k (t r₀) ⟨(j' r).val, by omega⟩ < t r ∧
            t r < insertFinKnot u k (t r₀) ⟨(j' r).val + p + 1, by omega⟩
      · exact (ih hu' hmult' hD' hj' hj'_int.1 hj'_int.2.1 hj'_int.2.2).le
      · rw [det_submatrix_eq_zero_of_not_interlacing hp hu' hmult' ht_mono ht0 hts hj' hj'_int]
    exact mul_nonneg hA_nn hB_nn
  let S₀ : {S : Finset (Fin (m + 2)) // S.card = s + 1} :=
    ⟨Finset.univ.image j,
      by rw [Finset.card_image_of_injective _ hj_mono.injective, Finset.card_fin]⟩
  have hemb_eq : (S₀.val.orderEmbOfFin S₀.property : Fin (s + 1) → Fin (m + 2)) = j :=
    (S₀.val.orderEmbOfFin S₀.property).strictMono.eq_of_range_eq hj_mono
      (by rw [Finset.range_orderEmbOfFin]; ext x; simp [S₀])
  have hS₀_pos : 0 < (A.submatrix id (S₀.val.orderEmbOfFin S₀.property)).det *
      (B.submatrix (S₀.val.orderEmbOfFin S₀.property) i).det := by
    rw [hemb_eq]; refine mul_pos (ih hu' hmult' hD' hj_mono hj0 hjs hj_int) ?_
    rw [det_submatrix_finBoehmMatrix u k (t r₀) hi hj_mono]
    exact Finset.prod_pos fun c _ ↦ hj_B_pos c
  exact lt_of_lt_of_le hS₀_pos (Finset.single_le_sum (fun S _ ↦ hterm_nn S) (Finset.mem_univ S₀))

section RectangularSchoenbergWhitney
variable {p m s : ℕ} {u : Fin (m + p + 2) → ℝ} {a b : ℝ} {t : Fin (s + 1) → ℝ}
  {i : Fin (s + 1) → Fin (m + 1)}

/-- **Clamped B-spline collocation minor strict positivity under interlacing**: for `1 ≤ p`, a
clamped knot vector `u` on `[a, b]` with interior multiplicities `≤ p`, strictly increasing sites
`a = t 0 < ... < t s = b`, and strictly increasing basis indices `i` with `i 0 = 0`,
`i s = m`, and `u (i k) < t k < u (i k + p + 1)` (`1 ≤ k < s`), the `(s + 1) × (s + 1)` collocation
minor is strictly positive. -/
theorem det_submatrix_finCollocationMatrix_pos_of_interlacing (hp : 1 ≤ p)
    (hu : IsClampedFinKnot u a b) (hmult : HasInteriorMultLe u a b p) (ht_mono : StrictMono t)
    (ht0 : t 0 = a) (hts : t (Fin.last s) = b) (hi : StrictMono i) (hi0 : i 0 = 0)
    (his : i (Fin.last s) = Fin.last m)
    (hint : ∀ k : Fin (s + 1), 1 ≤ k.val → k.val < s →
      u ⟨(i k).val, by omega⟩ < t k ∧ t k < u ⟨(i k).val + p + 1, by omega⟩) :
    0 < ((finCollocationMatrix u t).submatrix id i).det := by
  suffices hgen : ∀ D : ℕ, ∀ {m : ℕ} {u : Fin (m + p + 2) → ℝ},
      IsClampedFinKnot u a b → HasInteriorMultLe u a b p → multDeficiency p u t = D →
      ∀ {i : Fin (s + 1) → Fin (m + 1)}, StrictMono i → i 0 = 0 →
        i (Fin.last s) = Fin.last m →
        (∀ k : Fin (s + 1), 1 ≤ k.val → k.val < s →
          u ⟨(i k).val, by omega⟩ < t k ∧ t k < u ⟨(i k).val + p + 1, by omega⟩) →
        0 < ((finCollocationMatrix u t).submatrix id i).det from
    hgen (multDeficiency p u t) hu hmult rfl hi hi0 his hint
  intro D; induction D with
  | zero =>
    intro m u hu hmult hD i hi hi0 his hint
    exact det_submatrix_pos_of_deficiency_zero hp hu hmult ht_mono ht0 hts hD hi hi0 his hint
  | succ D ih =>
    intro m u hu hmult hD i hi hi0 his hint
    exact det_submatrix_pos_step hp ht_mono ht0 hts ih hu hmult hD hi hi0 his hint

/-- **Total nonnegativity of clamped B-spline collocation minors**: every maximal minor of
`finCollocationMatrix u t` with strictly increasing column indices is nonnegative. -/
theorem det_submatrix_finCollocationMatrix_nonneg (hp : 1 ≤ p) (hu : IsClampedFinKnot u a b)
    (hmult : HasInteriorMultLe u a b p) (ht_mono : StrictMono t) (ht0 : t 0 = a)
    (hts : t (Fin.last s) = b) (hi : StrictMono i) :
    0 ≤ ((finCollocationMatrix u t).submatrix id i).det := by
  by_cases hint : i 0 = 0 ∧ i (Fin.last s) = Fin.last m ∧
      ∀ k : Fin (s + 1), 1 ≤ k.val → k.val < s →
        u ⟨(i k).val, by omega⟩ < t k ∧ t k < u ⟨(i k).val + p + 1, by omega⟩
  · exact (det_submatrix_finCollocationMatrix_pos_of_interlacing hp hu hmult ht_mono ht0 hts hi
      hint.1 hint.2.1 hint.2.2).le
  · rw [det_submatrix_eq_zero_of_not_interlacing hp hu hmult ht_mono ht0 hts hi hint]

/-- **Exact Schoenberg–Whitney positivity characterization for rectangular collocation minors**:
`0 < ((finCollocationMatrix u t).submatrix id i).det` holds iff `i 0 = 0`, `i s = m`, and
`u (i k) < t k < u (i k + p + 1)` for every `1 ≤ k < s`. -/
theorem det_submatrix_finCollocationMatrix_pos_iff (hp : 1 ≤ p) (hu : IsClampedFinKnot u a b)
    (hmult : HasInteriorMultLe u a b p) (ht_mono : StrictMono t) (ht0 : t 0 = a)
    (hts : t (Fin.last s) = b) (hi : StrictMono i) :
    0 < ((finCollocationMatrix u t).submatrix id i).det ↔
      i 0 = 0 ∧ i (Fin.last s) = Fin.last m ∧
      ∀ k : Fin (s + 1), 1 ≤ k.val → k.val < s →
        u ⟨(i k).val, by omega⟩ < t k ∧ t k < u ⟨(i k).val + p + 1, by omega⟩ :=
  ⟨fun hpos ↦ by
    by_contra hnot
    exact hpos.ne' (det_submatrix_eq_zero_of_not_interlacing hp hu hmult ht_mono ht0 hts hi hnot),
   fun h ↦ det_submatrix_finCollocationMatrix_pos_of_interlacing hp hu hmult ht_mono ht0 hts hi
    h.1 h.2.1 h.2.2⟩

end RectangularSchoenbergWhitney

section SquareSchoenbergWhitney
variable {p s : ℕ} {u : Fin (s + p + 2) → ℝ} {a b : ℝ} {t : Fin (s + 1) → ℝ}

/-- Determinant nonnegativity `0 ≤ (finCollocationMatrix u t).det` for square clamped collocation.
-/
theorem det_finCollocationMatrix_nonneg (hp : 1 ≤ p) (hu : IsClampedFinKnot u a b)
    (hmult : HasInteriorMultLe u a b p) (ht_mono : StrictMono t) (ht0 : t 0 = a)
    (hts : t (Fin.last s) = b) : 0 ≤ (finCollocationMatrix u t).det := by
  simpa using det_submatrix_finCollocationMatrix_nonneg hp hu hmult ht_mono ht0 hts strictMono_id

/-- **Square Schoenberg–Whitney strict determinant positivity**: when `u_i < t_i < u_{i+p+1}` for
all `1 ≤ i < s`, `0 < (finCollocationMatrix u t).det`. -/
theorem det_finCollocationMatrix_pos_of_schoenbergWhitney (hp : 1 ≤ p)
    (hu : IsClampedFinKnot u a b) (hmult : HasInteriorMultLe u a b p) (ht_mono : StrictMono t)
    (ht0 : t 0 = a) (hts : t (Fin.last s) = b)
    (hsw : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val < s →
      u ⟨i.val, by omega⟩ < t i ∧ t i < u ⟨i.val + p + 1, by omega⟩) :
    0 < (finCollocationMatrix u t).det := by
  simpa using det_submatrix_finCollocationMatrix_pos_of_interlacing hp hu hmult ht_mono ht0 hts
    strictMono_id rfl rfl hsw

/-- **Square Schoenberg–Whitney determinant criterion**: `(finCollocationMatrix u t).det ≠ 0` iff
`u_i < t_i < u_{i+p+1}` for every interior index `1 ≤ i < s`. -/
theorem det_finCollocationMatrix_ne_zero_iff_schoenbergWhitney (hp : 1 ≤ p)
    (hu : IsClampedFinKnot u a b) (hmult : HasInteriorMultLe u a b p) (ht_mono : StrictMono t)
    (ht0 : t 0 = a) (hts : t (Fin.last s) = b) :
    (finCollocationMatrix u t).det ≠ 0 ↔
      ∀ i : Fin (s + 1), 1 ≤ i.val → i.val < s →
        u ⟨i.val, by omega⟩ < t i ∧ t i < u ⟨i.val + p + 1, by omega⟩ := by
  have hnn := det_finCollocationMatrix_nonneg hp hu hmult ht_mono ht0 hts
  have hpos_iff := det_submatrix_finCollocationMatrix_pos_iff hp hu hmult ht_mono ht0 hts
    (i := id) strictMono_id
  simp only [Matrix.submatrix_id_id, id_eq, true_and] at hpos_iff
  exact ⟨fun hne ↦ hpos_iff.mp (lt_of_le_of_ne hnn hne.symm), fun hsw ↦ (hpos_iff.mpr hsw).ne'⟩

/-- **Square Schoenberg–Whitney nonsingularity theorem**: `IsUnit (finCollocationMatrix u t)` iff
`u_i < t_i < u_{i+p+1}` for every interior index `1 ≤ i < s`. -/
theorem isUnit_finCollocationMatrix_iff_schoenbergWhitney (hp : 1 ≤ p)
    (hu : IsClampedFinKnot u a b) (hmult : HasInteriorMultLe u a b p) (ht_mono : StrictMono t)
    (ht0 : t 0 = a) (hts : t (Fin.last s) = b) :
    IsUnit (finCollocationMatrix u t) ↔
      ∀ i : Fin (s + 1), 1 ≤ i.val → i.val < s →
        u ⟨i.val, by omega⟩ < t i ∧ t i < u ⟨i.val + p + 1, by omega⟩ := by
  rw [(finCollocationMatrix u t).isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_finCollocationMatrix_ne_zero_iff_schoenbergWhitney hp hu hmult ht_mono ht0 hts

/-- **Diagonal positivity criterion for clamped collocation**: `(finCollocationMatrix u t).det ≠ 0`
iff every diagonal entry `finClampedBasis u i (t i)` (`i : Fin (s + 1)`) is strictly positive. -/
theorem det_finCollocationMatrix_ne_zero_iff_pos_diag (hp : 1 ≤ p)
    (hu : IsClampedFinKnot u a b) (hmult : HasInteriorMultLe u a b p) (ht_mono : StrictMono t)
    (ht0 : t 0 = a) (hts : t (Fin.last s) = b) :
    (finCollocationMatrix u t).det ≠ 0 ↔ ∀ i : Fin (s + 1), 0 < finClampedBasis u i (t i) := by
  rw [det_finCollocationMatrix_ne_zero_iff_schoenbergWhitney hp hu hmult ht_mono ht0 hts]
  refine ⟨fun hsw i ↦ ?_, fun hdiag i hi1 his ↦ ?_⟩
  · rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hi0
    · rw [ht0, finClampedBasis_left hu 0, ite_eq_left rfl]; exact zero_lt_one
    · rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hil
      · rw [hts, finClampedBasis_right hu (Fin.last s), ite_eq_left rfl]; exact zero_lt_one
      · exact (finClampedBasis_pos_iff_of_mem_Ioo hu hp hmult
          ⟨ht0 ▸ ht_mono hi0, hts ▸ ht_mono hil⟩ i).mpr
          (hsw i (Fin.lt_def.mp hi0) (by simpa using Fin.lt_def.mp hil))
  · exact (finClampedBasis_pos_iff_of_mem_Ioo hu hp hmult
      ⟨ht0 ▸ ht_mono (Fin.lt_def.mpr hi1), hts ▸ ht_mono (Fin.lt_def.mpr (by simpa using his))⟩
      i).mp (hdiag i)

/-- **Nonsingularity via positive diagonal for clamped collocation**:
`IsUnit (finCollocationMatrix u t)` iff `0 < finClampedBasis u i (t i)` for all `i : Fin (s + 1)`.
-/
theorem isUnit_finCollocationMatrix_iff_pos_diag (hp : 1 ≤ p)
    (hu : IsClampedFinKnot u a b) (hmult : HasInteriorMultLe u a b p) (ht_mono : StrictMono t)
    (ht0 : t 0 = a) (hts : t (Fin.last s) = b) :
    IsUnit (finCollocationMatrix u t) ↔ ∀ i : Fin (s + 1), 0 < finClampedBasis u i (t i) := by
  rw [(finCollocationMatrix u t).isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_finCollocationMatrix_ne_zero_iff_pos_diag hp hu hmult ht_mono ht0 hts

end SquareSchoenbergWhitney

/-! ### 4. Explicit Positive and Sharpness Witnesses -/

private lemma isClampedFinKnot_lin_six {u : Fin 6 → ℝ} (h0 : u 0 = 0) (h1 : u 1 = 0)
    (h2 : 0 < u 2) (h23 : u 2 ≤ u 3) (h3 : u 3 < 1) (h4 : u 4 = 1) (h5 : u 5 = 1) :
    IsClampedFinKnot (p := 1) (m := 3) u 0 1 :=
  ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith,
    fun k hk ↦ by fin_cases k <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Fin.reduceFinMk] at hk ⊢ <;> first | exact h0 | exact h1 | omega,
    by simpa using h2, by simpa using h3,
    fun k hk ↦ by fin_cases k <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Fin.reduceFinMk] at hk ⊢ <;> first | exact h4 | exact h5 | omega⟩

/-- **Cubic (`p = 3`) clamped Schoenberg–Whitney positive witness** on `[0, 1]`: for `s = 4`,
`u = ![0, 0, 0, 0, 1/2, 1, 1, 1, 1]`, and `t = ![0, 1/4, 1/2, 3/4, 1]`, `finCollocationMatrix u t`
has strictly positive determinant. -/
theorem exists_cubic_clamped_schoenbergWhitney_witness :
    ∃ (u : Fin (4 + 3 + 2) → ℝ) (t : Fin (4 + 1) → ℝ),
      IsClampedFinKnot (p := 3) (m := 4) u 0 1 ∧ HasInteriorMultLe u 0 1 3 ∧
      StrictMono t ∧ t 0 = 0 ∧ t (Fin.last 4) = 1 ∧
      (∀ i : Fin 5, 1 ≤ i.val → i.val < 4 →
        u ⟨i.val, by omega⟩ < t i ∧ t i < u ⟨i.val + 4, by omega⟩) ∧
      0 < (finCollocationMatrix (p := 3) (m := 4) u t).det := by
  let u : Fin 9 → ℝ := ![0, 0, 0, 0, 1 / 2, 1, 1, 1, 1]
  let t : Fin 5 → ℝ := ![0, 1 / 4, 1 / 2, 3 / 4, 1]
  have hu : IsClampedFinKnot (p := 3) (m := 4) u 0 1 :=
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [u] at hij ⊢ <;> norm_num,
      fun k hk ↦ by fin_cases k <;> simp [u] at hk ⊢, by norm_num [u], by norm_num [u],
      fun k hk ↦ by fin_cases k <;> simp [u] at hk ⊢⟩
  have hmult : HasInteriorMultLe u 0 1 3 := fun τ hτ ↦ by
    have hsub : (Finset.univ.filter fun k : Fin 9 ↦ u k = τ) ⊆ {4} := fun k hk ↦ by
      have hk' := (Finset.mem_filter.mp hk).2
      fin_cases k <;> simp [u] at hk' ⊢ <;> linarith [hτ.1, hτ.2]
    exact (Finset.card_le_card hsub).trans (by decide)
  have ht_mono : StrictMono t :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢ <;> norm_num
  have hsw : ∀ i : Fin 5, 1 ≤ i.val → i.val < 4 →
      u ⟨i.val, by omega⟩ < t i ∧ t i < u ⟨i.val + 4, by omega⟩ :=
    fun i hi1 hi4 ↦ by fin_cases i <;> simp [u, t] at hi1 hi4 ⊢ <;> norm_num
  exact ⟨u, t, hu, hmult, ht_mono, rfl, rfl, hsw,
    det_finCollocationMatrix_pos_of_schoenbergWhitney (by decide) hu hmult ht_mono rfl rfl hsw⟩

/-- **Sharpness witness for strict interior inequality**: for `p = 1, s = 3`,
`u = ![0, 0, 1/3, 2/3, 1, 1]`, and `t = ![0, 1/6, 1/3, 1]`, the interior site `t 2 = u 2 = 1/3`
causes `(finCollocationMatrix u t).det = 0`. -/
theorem exists_singular_finCollocationMatrix_of_eq_knot :
    ∃ (u : Fin (3 + 1 + 2) → ℝ) (t : Fin (3 + 1) → ℝ),
      IsClampedFinKnot (p := 1) (m := 3) u 0 1 ∧ HasInteriorMultLe u 0 1 1 ∧
      StrictMono t ∧ t 0 = 0 ∧ t (Fin.last 3) = 1 ∧
      t 2 = u 2 ∧ (finCollocationMatrix (p := 1) (m := 3) u t).det = 0 := by
  let u : Fin 6 → ℝ := ![0, 0, 1 / 3, 2 / 3, 1, 1]
  let t : Fin 4 → ℝ := ![0, 1 / 6, 1 / 3, 1]
  have hu : IsClampedFinKnot (p := 1) (m := 3) u 0 1 :=
    isClampedFinKnot_lin_six rfl rfl (by norm_num [u]) (by norm_num [u]) (by norm_num [u]) rfl rfl
  have hmult : HasInteriorMultLe u 0 1 1 := fun τ hτ ↦ by
    by_cases h13 : τ = 1 / 3
    · subst h13
      have hsub : (Finset.univ.filter fun k : Fin 6 ↦ u k = (1 / 3 : ℝ)) ⊆ {2} := fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).2; fin_cases k <;> norm_num [u] at hk'; simp
      exact (Finset.card_le_card hsub).trans_eq rfl
    · have hsub : (Finset.univ.filter fun k : Fin 6 ↦ u k = τ) ⊆ {3} := fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).2
        fin_cases k <;> [(dsimp [u] at hk'; linarith [hτ.1]); (dsimp [u] at hk'; linarith [hτ.1]);
          (dsimp [u] at hk'; exact absurd hk'.symm h13); simp;
          (dsimp [u] at hk'; linarith [hτ.2]); (dsimp [u] at hk'; linarith [hτ.2])]
      exact (Finset.card_le_card hsub).trans_eq rfl
  have ht_mono : StrictMono t :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢ <;> norm_num
  have hdet0 : (finCollocationMatrix (p := 1) (m := 3) u t).det = 0 := by
    simpa using det_submatrix_finCollocationMatrix_eq_zero_of_le_knot (p := 1) (m := 3) (s := 3)
      le_rfl hu hmult ht_mono rfl rfl strictMono_id (k := 2) (by decide) (by decide)
      (by norm_num [u, t])
  exact ⟨u, t, hu, hmult, ht_mono, rfl, rfl, by norm_num [u, t], hdet0⟩

/-- **Multiplicity-`(p + 1)` interior-break sharpness witness**: for `p = 1, s = 3`,
`u = ![0, 0, 1/2, 1/2, 1, 1]` (violating `HasInteriorMultLe u 0 1 1`), and
`t = ![0, 1/4, 1/2, 1]`, the strict left inequality `u 2 < t 2` fails (`t 2 = u 2 = 1/2`), yet
`(finCollocationMatrix u t).det = 1 / 2 > 0`. -/
theorem exists_mult_gt_pos_det_without_strict_interlacing :
    ∃ (u : Fin (3 + 1 + 2) → ℝ) (t : Fin (3 + 1) → ℝ),
      IsClampedFinKnot (p := 1) (m := 3) u 0 1 ∧ ¬ HasInteriorMultLe u 0 1 1 ∧
      StrictMono t ∧ t 0 = 0 ∧ t (Fin.last 3) = 1 ∧
      ¬ (u 2 < t 2) ∧ (finCollocationMatrix (p := 1) (m := 3) u t).det = 1 / 2 := by
  let u : Fin 6 → ℝ := ![0, 0, 1 / 2, 1 / 2, 1, 1]
  let t : Fin 4 → ℝ := ![0, 1 / 4, 1 / 2, 1]
  have hu : IsClampedFinKnot (p := 1) (m := 3) u 0 1 :=
    isClampedFinKnot_lin_six rfl rfl (by norm_num [u]) (by norm_num [u]) (by norm_num [u]) rfl rfl
  have hnot_mult : ¬ HasInteriorMultLe u 0 1 1 := fun hmult ↦ by
    have hcard : (Finset.univ.filter fun k : Fin 6 ↦ u k = (1 / 2 : ℝ)) = {2, 3} := by
      ext k; fin_cases k <;> simp [u]
    have hle := hmult (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [finKnotMult_apply, hcard] at hle; exact absurd hle (by decide)
  have ht_mono : StrictMono t :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢ <;> norm_num
  let A : Matrix (Fin 4) (Fin 4) ℝ := finCollocationMatrix (p := 1) (m := 3) u t
  have htri : A.IsLowerTriangular := fun r c hlt ↦ by
    have hrc : r < c := hlt; change finClampedBasis (p := 1) (m := 3) u c (t r) = 0
    fin_cases r <;> fin_cases c <;> dsimp at hrc ⊢ <;> try exact absurd hrc (by decide)
    · rw [show t 0 = 0 from rfl, finClampedBasis_left hu 1]; simp
    · rw [show t 0 = 0 from rfl, finClampedBasis_left hu 2]; simp
    · rw [show t 0 = 0 from rfl, finClampedBasis_left hu 3]; simp
    · exact finClampedBasis_eq_zero_of_lt_left (a := 0) (b := 1) hu 2
        (by norm_num [u, t]) (by norm_num [t])
    · exact finClampedBasis_eq_zero_of_lt_left (a := 0) (b := 1) hu 3
        (by norm_num [u, t]) (by norm_num [t])
    · rw [finClampedBasis_eq_basis_of_lt hu 3 (by norm_num [t]),
        show (3 : Fin 4).val = 3 from rfl, basis_succ_apply, basis_zero_apply]; norm_num [u, t]
  have h00 : A 0 0 = 1 := by
    change finClampedBasis (p := 1) (m := 3) u 0 (t 0) = 1
    rw [show t 0 = 0 from rfl, finClampedBasis_left hu 0]; simp
  have h11 : A 1 1 = 1 / 2 := by
    change finClampedBasis (p := 1) (m := 3) u 1 (t 1) = 1 / 2
    rw [finClampedBasis_eq_basis_of_lt hu 1 (by norm_num [t]), Fin.val_one, basis_succ_apply,
      basis_zero_apply]; norm_num [u, t]
  have h22 : A 2 2 = 1 := by
    change finClampedBasis (p := 1) (m := 3) u 2 (t 2) = 1
    rw [finClampedBasis_eq_basis_of_lt hu 2 (by norm_num [t]), Fin.val_two, basis_succ_apply,
      basis_zero_apply]; norm_num [u, t]
  have h33 : A 3 3 = 1 := by
    change finClampedBasis (p := 1) (m := 3) u 3 (t 3) = 1
    rw [show t 3 = 1 from rfl, finClampedBasis_right hu 3]; simp [Fin.last]
  exact ⟨u, t, hu, hnot_mult, ht_mono, rfl, rfl, by norm_num [u, t], by
    rw [Matrix.det_of_isLowerTriangular A htri, Fin.prod_univ_four, h00, h11, h22, h33]; norm_num⟩

end BSpline

end
