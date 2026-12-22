module

public import PaperLib.Combinatorics.OrigamiFlatFold.SingleVertex
public import PaperLib.Combinatorics.OrigamiFlatFold.StampGrid
public import PaperLib.Combinatorics.Grid.ThreeColoringHeight
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Miura-Ori Flat-Foldability, Face-Flip Dynamics, and Height-Function Isomorphism

Local flat-foldability of Miura-ori degree-4 vertices with alternating complementary sector
angles, angle-invariance and the 4-cycle integer sign characterization on rectangular grids,
single-face flip operations and the Miura-ori flip graph, the Ginepro--Hull bijection to
origin-normalized rectangular-grid height functions, the flip-graph isomorphism onto
`Combinatorics.Grid.heightFlipGraph` and `Combinatorics.Grid.recoloringQuotientGraph` for
`2 ≤ m ∧ 2 ≤ n` or `m * n ≤ 2`, connectedness and exact shortest-path median-dispersion metric,
and the non-isomorphic `1 × 3` strip counterexample.

All results hold under standard Lean axioms.

## References

* Chakshu Gupta, *Height functions on the $m \times n$ Miura-ori flip graph: degree sequence and
  diameter*, arXiv:2606.22614 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace OrigamiFlatFold

/-! ### Section 1: Miura-ori vertex angles and local flat-foldability -/

section VertexAngles

/-- The alternating degree-4 sector angle sequence at row `r` of a Miura-ori pattern:
`![α₂, α₁, α₁, α₂]` for even `r` and `![α₁, α₂, α₂, α₁]` for odd `r`. -/
def miuraVertexAngles {R : Type*} (r : ℕ) (α₁ α₂ : R) : Fin (2 * 2) → R :=
  if r % 2 = 0 then ![α₂, α₁, α₁, α₂] else ![α₁, α₂, α₂, α₁]

/-- Definitional expansion of `miuraVertexAngles`. -/
lemma miuraVertexAngles_def {R : Type*} (r : ℕ) (α₁ α₂ : R) :
    miuraVertexAngles r α₁ α₂ =
      if r % 2 = 0 then ![α₂, α₁, α₁, α₂] else ![α₁, α₂, α₂, α₁] := by rfl

/-- Pointwise evaluation of `miuraVertexAngles`. -/
@[simp, grind =] lemma miuraVertexAngles_apply {R : Type*} (r : ℕ) (α₁ α₂ : R)
    (i : Fin (2 * 2)) :
    miuraVertexAngles r α₁ α₂ i =
      if r % 2 = 0 then ![α₂, α₁, α₁, α₂] i else ![α₁, α₂, α₂, α₁] i := by
  rw [miuraVertexAngles_def]; split_ifs <;> rfl

/-- `miuraVertexAngles` is positive whenever both `α₁` and `α₂` are positive. -/
theorem isPositiveAngleSeq_miuraVertexAngles {R : Type*} [Zero R] [LT R] (r : ℕ)
    {α₁ α₂ : R} (h₁ : 0 < α₁) (h₂ : 0 < α₂) :
    IsPositiveAngleSeq (miuraVertexAngles r α₁ α₂) := by
  intro i; rw [miuraVertexAngles_apply]; split_ifs <;> fin_cases i <;> assumption

/-- `miuraVertexAngles` satisfies the Kawasaki--Justin condition for all `α₁, α₂`. -/
theorem satisfiesKawasaki_miuraVertexAngles {R : Type*} [AddCommGroup R] (r : ℕ)
    (α₁ α₂ : R) :
    SatisfiesKawasaki (miuraVertexAngles r α₁ α₂) := by
  rw [satisfiesKawasaki_iff, alternatingAngleSum_def, Fin.sum_univ_four]
  by_cases h : r % 2 = 0 <;> simp only [miuraVertexAngles_apply, h, ↓reduceIte]
  · change (-1 : ℤ) ^ 0 • α₂ + (-1 : ℤ) ^ 1 • α₁ + (-1 : ℤ) ^ 2 • α₁ +
      (-1 : ℤ) ^ 3 • α₂ = 0
    simp
  · change (-1 : ℤ) ^ 0 • α₁ + (-1 : ℤ) ^ 1 • α₂ + (-1 : ℤ) ^ 2 • α₂ +
      (-1 : ℤ) ^ 3 • α₁ = 0
    simp

/-- Real Euclidean Miura-ori vertex angle sequence with acute angle `θ` and supplement
`Real.pi - θ`. -/
noncomputable def miuraRealVertexAngles (r : ℕ) (θ : ℝ) : Fin (2 * 2) → ℝ :=
  miuraVertexAngles r θ (Real.pi - θ)

/-- Definitional expansion of `miuraRealVertexAngles`. -/
lemma miuraRealVertexAngles_def (r : ℕ) (θ : ℝ) :
    miuraRealVertexAngles r θ = miuraVertexAngles r θ (Real.pi - θ) := by rfl

/-- Pointwise evaluation of `miuraRealVertexAngles`. -/
@[simp, grind =] lemma miuraRealVertexAngles_apply (r : ℕ) (θ : ℝ) (i : Fin (2 * 2)) :
    miuraRealVertexAngles r θ i =
      if r % 2 = 0 then ![Real.pi - θ, θ, θ, Real.pi - θ] i
      else ![θ, Real.pi - θ, Real.pi - θ, θ] i := by
  rw [miuraRealVertexAngles_def, miuraVertexAngles_apply]

/-- `miuraRealVertexAngles` is positive for `0 < θ` and `θ < Real.pi / 2`. -/
theorem isPositiveAngleSeq_miuraRealVertexAngles (r : ℕ) {θ : ℝ}
    (hθ₁ : 0 < θ) (hθ₂ : θ < Real.pi / 2) :
    IsPositiveAngleSeq (miuraRealVertexAngles r θ) := by
  have hpi : 0 < Real.pi - θ := by linarith [Real.pi_pos]
  simpa only [miuraRealVertexAngles_def] using isPositiveAngleSeq_miuraVertexAngles r hθ₁ hpi

/-- `miuraRealVertexAngles` satisfies Kawasaki--Justin for every `θ : ℝ`. -/
theorem satisfiesKawasaki_miuraRealVertexAngles (r : ℕ) (θ : ℝ) :
    SatisfiesKawasaki (miuraRealVertexAngles r θ) := by
  simpa only [miuraRealVertexAngles_def] using
    satisfiesKawasaki_miuraVertexAngles r θ (Real.pi - θ)

end VertexAngles

section LocalFlatFoldable

private def miuraEvenLayerCond (g : MVAssignment (Fin 4)) (σ : Equiv.Perm (Fin 4)) : Prop :=
  (∀ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) * (g i).toInt = 1 ↔
    σ (cyclicPred (by omega : 0 < 2 * 2) i) < σ i) ∧
  ¬ (min (σ 1) (σ 2) < σ 0 ∧ σ 0 < max (σ 1) (σ 2)) ∧
  ¬ (min (σ 1) (σ 2) < σ 3 ∧ σ 3 < max (σ 1) (σ 2)) ∧
  ¬ IntervalsCross (σ 0) (σ 1) (σ 2) (σ 3)

private instance instDecidableMiuraEvenLayerCond (g : MVAssignment (Fin 4))
    (σ : Equiv.Perm (Fin 4)) : Decidable (miuraEvenLayerCond g σ) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private lemma isFlatVertexLayering_miuraEven_iff {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    (g : MVAssignment (Fin 4)) (σ : Equiv.Perm (Fin 4)) :
    IsFlatVertexLayering (by omega : 0 < 2) ![α₂, α₁, α₁, α₂] g σ ↔
      miuraEvenLayerCond g σ := by
  have hp0 : foldedCreasePos ![α₂, α₁, α₁, α₂] ⟨0, by decide⟩ = 0 :=
    foldedCreasePos_zero (by omega) _
  have hp1 : foldedCreasePos ![α₂, α₁, α₁, α₂] ⟨1, by decide⟩ = α₂ := by
    have h := foldedCreasePos_add_one ![α₂, α₁, α₁, α₂] (i := ⟨0, by decide⟩) (by decide)
    change foldedCreasePos ![α₂, α₁, α₁, α₂] ⟨1, by decide⟩ =
      foldedCreasePos ![α₂, α₁, α₁, α₂] ⟨0, by decide⟩ + (-1 : ℤ) ^ 0 • α₂ at h
    rw [hp0, pow_zero, one_zsmul, zero_add] at h; exact h
  have hp2 : foldedCreasePos ![α₂, α₁, α₁, α₂] ⟨2, by decide⟩ = α₂ - α₁ := by
    have h := foldedCreasePos_add_one ![α₂, α₁, α₁, α₂] (i := ⟨1, by decide⟩) (by decide)
    change foldedCreasePos ![α₂, α₁, α₁, α₂] ⟨2, by decide⟩ =
      foldedCreasePos ![α₂, α₁, α₁, α₂] ⟨1, by decide⟩ + (-1 : ℤ) ^ 1 • α₁ at h
    rw [hp1, pow_one, neg_one_zsmul, ← sub_eq_add_neg] at h; exact h
  have hp3 : foldedCreasePos ![α₂, α₁, α₁, α₂] ⟨3, by decide⟩ = α₂ := by
    have h := foldedCreasePos_add_one ![α₂, α₁, α₁, α₂] (i := ⟨2, by decide⟩) (by decide)
    change foldedCreasePos ![α₂, α₁, α₁, α₂] ⟨3, by decide⟩ =
      foldedCreasePos ![α₂, α₁, α₁, α₂] ⟨2, by decide⟩ + (-1 : ℤ) ^ 2 • α₁ at h
    rw [hp2, show (-1 : ℤ) ^ 2 = 1 by decide, one_zsmul, sub_add_cancel] at h; exact h
  have hα₂ : 0 < α₂ := lt_trans h1 h2
  have hsub : 0 < α₂ - α₁ := sub_pos.mpr h2
  have hsub_lt : α₂ - α₁ < α₂ := sub_lt_self α₂ h1
  have hs0 : cyclicSucc (by omega : 0 < 2 * 2) ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
  have hs1 : cyclicSucc (by omega : 0 < 2 * 2) ⟨1, by decide⟩ = ⟨2, by decide⟩ := by decide
  have hs2 : cyclicSucc (by omega : 0 < 2 * 2) ⟨2, by decide⟩ = ⟨3, by decide⟩ := by decide
  have hs3 : cyclicSucc (by omega : 0 < 2 * 2) ⟨3, by decide⟩ = ⟨0, by decide⟩ := by decide
  have hr1 : cyclicPred (by omega : 0 < 2 * 2) ⟨1, by decide⟩ = ⟨0, by decide⟩ := by decide
  have hr2 : cyclicPred (by omega : 0 < 2 * 2) ⟨2, by decide⟩ = ⟨1, by decide⟩ := by decide
  have hr3 : cyclicPred (by omega : 0 < 2 * 2) ⟨3, by decide⟩ = ⟨2, by decide⟩ := by decide
  rw [isFlatVertexLayering_def]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨hnp, hnc⟩
    refine ⟨?_, ?_, ?_⟩
    · have h := hnp ⟨2, by decide⟩ ⟨0, by decide⟩
      rw [hs0, hr2, hp0, hp1, hp2, min_eq_left hα₂.le, max_eq_right hα₂.le] at h
      exact h ⟨hsub, hsub_lt⟩
    · have h := hnp ⟨2, by decide⟩ ⟨3, by decide⟩
      rw [hs3, hr2, hp0, hp2, hp3, min_eq_right hα₂.le, max_eq_left hα₂.le] at h
      exact h ⟨hsub, hsub_lt⟩
    · have h := hnc ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by rw [hp1, hp3])
      rwa [hr1, hr3] at h
  · rintro ⟨h20, h23, h13⟩
    refine ⟨fun i j hij ↦ ?_, fun i j heven hij ↦ ?_⟩
    · fin_cases j
      · rw [hs0, hp0, hp1, min_eq_left hα₂.le, max_eq_right hα₂.le] at hij
        fin_cases i
        · rw [hp0] at hij; exact False.elim (lt_irrefl _ hij.1)
        · rw [hp1] at hij; exact False.elim (lt_irrefl _ hij.2)
        · rw [hr2]; exact h20
        · rw [hp3] at hij; exact False.elim (lt_irrefl _ hij.2)
      · rw [hs1, hp1, hp2, min_eq_right hsub_lt.le, max_eq_left hsub_lt.le] at hij
        fin_cases i
        · rw [hp0] at hij; exact False.elim (not_lt_of_gt hsub hij.1)
        · rw [hp1] at hij; exact False.elim (lt_irrefl _ hij.2)
        · rw [hp2] at hij; exact False.elim (lt_irrefl _ hij.1)
        · rw [hp3] at hij; exact False.elim (lt_irrefl _ hij.2)
      · rw [hs2, hp2, hp3, min_eq_left hsub_lt.le, max_eq_right hsub_lt.le] at hij
        fin_cases i
        · rw [hp0] at hij; exact False.elim (not_lt_of_gt hsub hij.1)
        · rw [hp1] at hij; exact False.elim (lt_irrefl _ hij.2)
        · rw [hp2] at hij; exact False.elim (lt_irrefl _ hij.1)
        · rw [hp3] at hij; exact False.elim (lt_irrefl _ hij.2)
      · rw [hs3, hp3, hp0, min_eq_right hα₂.le, max_eq_left hα₂.le] at hij
        fin_cases i
        · rw [hp0] at hij; exact False.elim (lt_irrefl _ hij.1)
        · rw [hp1] at hij; exact False.elim (lt_irrefl _ hij.2)
        · rw [hr2]; exact h23
        · rw [hp3] at hij; exact False.elim (lt_irrefl _ hij.2)
    · fin_cases i <;> fin_cases j
      all_goals first
        | exact not_intervalsCross_self _ _
        | exact absurd heven (by decide)
        | (rw [hr1, hr3]; exact h13)
        | (rw [hr3, hr1]; exact fun h ↦ h13 (intervalsCross_symm h))
        | (rw [hp0, hp2] at hij; exact False.elim (ne_of_lt hsub hij))
        | (rw [hp2, hp0] at hij; exact False.elim (ne_of_lt hsub hij.symm))

private lemma exists_miuraEvenLayerCond_iff (g : MVAssignment (Fin 4)) :
    (∃ σ : Equiv.Perm (Fin 4), miuraEvenLayerCond g σ) ↔
      (g.SatisfiesMaekawa ∧ (g 0).toInt = (g 1).toInt + (g 2).toInt + (g 3).toInt) := by
  rw [MVAssignment.satisfiesMaekawa_fin_four_iff_prod_toInt_eq_neg_one, Fin.prod_univ_four]
  cases hg0 : g 0 <;> cases hg1 : g 1 <;> cases hg2 : g 2 <;> cases hg3 : g 3 <;>
    have hfun : g = ![g 0, g 1, g 2, g 3] := by ext i; fin_cases i <;> rfl
  all_goals rw [hfun, hg0, hg1, hg2, hg3]; decide

/-- Local flat-foldability of an even-row Miura-ori vertex (`![α₂, α₁, α₁, α₂]`,
`0 < α₁ < α₂`) is independent of `(R, α₁, α₂)` and holds iff `g` satisfies Maekawa--Justin
with `(g 0).toInt = (g 1).toInt + (g 2).toInt + (g 3).toInt`. -/
theorem isFoldableFlatVertex_miuraEven_iff {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    (g : MVAssignment (Fin 4)) :
    IsFoldableFlatVertex (by omega : 0 < 2) ![α₂, α₁, α₁, α₂] g ↔
      g.SatisfiesMaekawa ∧ (g 0).toInt = (g 1).toInt + (g 2).toInt + (g 3).toInt := by
  rw [isFoldableFlatVertex_def]
  exact (exists_congr fun σ ↦ isFlatVertexLayering_miuraEven_iff h1 h2 g σ).trans
    (exists_miuraEvenLayerCond_iff g)

/-- Local flat-foldability of an odd-row Miura-ori vertex (`![α₁, α₂, α₂, α₁]`,
`0 < α₁ < α₂`) holds iff `g` satisfies Maekawa--Justin with
`(g 2).toInt = (g 0).toInt + (g 1).toInt + (g 3).toInt`. -/
theorem isFoldableFlatVertex_miuraOdd_iff {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    (g : MVAssignment (Fin 4)) :
    IsFoldableFlatVertex (by omega : 0 < 2) ![α₁, α₂, α₂, α₁] g ↔
      g.SatisfiesMaekawa ∧ (g 2).toInt = (g 0).toInt + (g 1).toInt + (g 3).toInt := by
  have hsh : shiftAngles (by omega : 0 < 2) 2 ![α₂, α₁, α₁, α₂] = ![α₁, α₂, α₂, α₁] := by
    ext i; fin_cases i <;> rfl
  have hK : SatisfiesKawasaki (![α₂, α₁, α₁, α₂] : Fin 4 → R) := by
    simpa [miuraVertexAngles_def] using satisfiesKawasaki_miuraVertexAngles 0 α₁ α₂
  let g' := shiftMV (by omega : 0 < 2) 2 g
  have hgg' : shiftMV (by omega : 0 < 2) 2 g' = g := by ext i; fin_cases i <;> rfl
  have hfold : IsFoldableFlatVertex (by omega : 0 < 2) ![α₁, α₂, α₂, α₁] g ↔
      IsFoldableFlatVertex (by omega : 0 < 2) ![α₂, α₁, α₁, α₂] g' := by
    conv_lhs => rw [← hsh, ← hgg']
    exact isFoldableFlatVertex_shift_iff (by omega : 0 < 2) 2 hK g'
  rw [hfold, isFoldableFlatVertex_miuraEven_iff h1 h2 g']
  have hM : g'.SatisfiesMaekawa ↔ g.SatisfiesMaekawa := by
    simp only [MVAssignment.satisfiesMaekawa_iff, g', mvDiff_shiftMV]
  have h0 : (g' 0).toInt = (g 2).toInt := rfl
  have h1' : (g' 1).toInt = (g 3).toInt := rfl
  have h2' : (g' 2).toInt = (g 0).toInt := rfl
  have h3 : (g' 3).toInt = (g 1).toInt := rfl
  rw [hM, h0, h1', h2', h3]
  refine and_congr Iff.rfl ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- An MV assignment on `StampCrease m n` is locally flat-foldable as a Miura-ori pattern with
angles `(α₁, α₂)` if every interior vertex `(r, c)` is flat-foldable on
`miuraVertexAngles r.1 α₁ α₂`. -/
def IsLocallyFlatFoldableMiuraOri {R : Type*} [AddCommGroup R] [LinearOrder R] {m n : ℕ}
    (α₁ α₂ : R) (f : MVAssignment (StampCrease m n)) : Prop :=
  ∀ (r : Fin (m - 1)) (c : Fin (n - 1)),
    IsFoldableFlatVertex (by omega : 0 < 2) (miuraVertexAngles r.val α₁ α₂) (stampVertexMV f r c)

/-- Definitional expansion of `IsLocallyFlatFoldableMiuraOri`. -/
lemma isLocallyFlatFoldableMiuraOri_def {R : Type*} [AddCommGroup R] [LinearOrder R] {m n : ℕ}
    (α₁ α₂ : R) (f : MVAssignment (StampCrease m n)) :
    IsLocallyFlatFoldableMiuraOri α₁ α₂ f ↔
      ∀ (r : Fin (m - 1)) (c : Fin (n - 1)),
        IsFoldableFlatVertex (by omega : 0 < 2) (miuraVertexAngles r.val α₁ α₂)
          (stampVertexMV f r c) := by rfl

/-- Characterization of `IsLocallyFlatFoldableMiuraOri`. -/
@[simp, grind =] lemma isLocallyFlatFoldableMiuraOri_iff {R : Type*} [AddCommGroup R]
    [LinearOrder R] {m n : ℕ} (α₁ α₂ : R) (f : MVAssignment (StampCrease m n)) :
    IsLocallyFlatFoldableMiuraOri α₁ α₂ f ↔
      ∀ (r : Fin (m - 1)) (c : Fin (n - 1)),
        IsFoldableFlatVertex (by omega : 0 < 2) (miuraVertexAngles r.val α₁ α₂)
          (stampVertexMV f r c) := by rfl

/-- Decidability of `IsLocallyFlatFoldableMiuraOri`. -/
instance instDecidablePredIsLocallyFlatFoldableMiuraOri {R : Type*} [AddCommGroup R]
    [LinearOrder R] (α₁ α₂ : R) (m n : ℕ) :
    DecidablePred (IsLocallyFlatFoldableMiuraOri (R := R) (m := m) (n := n) α₁ α₂) := fun f ↦
  inferInstanceAs (Decidable (∀ (r : Fin (m - 1)) (c : Fin (n - 1)),
    IsFoldableFlatVertex (by omega : 0 < 2) (miuraVertexAngles r.val α₁ α₂) (stampVertexMV f r c)))

/-- Four-cycle integer-sign characterization of `IsLocallyFlatFoldableMiuraOri` for `0 < α₁ < α₂`:
every interior vertex `(r, c)` satisfies Maekawa--Justin and the alternating 4-cycle equation
`s₀ - s₁ - s₂ - s₃ = 0` (even `r`) or `-s₀ - s₁ + s₂ - s₃ = 0` (odd `r`). -/
theorem isLocallyFlatFoldableMiuraOri_iff_cycle_eq {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) {m n : ℕ}
    (f : MVAssignment (StampCrease m n)) :
    IsLocallyFlatFoldableMiuraOri α₁ α₂ f ↔
      ∀ (r : Fin (m - 1)) (c : Fin (n - 1)),
        (stampVertexMV f r c).SatisfiesMaekawa ∧
          if r.val % 2 = 0 then
            (f (.horiz r ⟨c.val, by omega⟩)).toInt - (f (.vert ⟨r.val, by omega⟩ c)).toInt -
              (f (.horiz r ⟨c.val + 1, by omega⟩)).toInt -
              (f (.vert ⟨r.val + 1, by omega⟩ c)).toInt = 0
          else
            -(f (.horiz r ⟨c.val, by omega⟩)).toInt - (f (.vert ⟨r.val, by omega⟩ c)).toInt +
              (f (.horiz r ⟨c.val + 1, by omega⟩)).toInt -
              (f (.vert ⟨r.val + 1, by omega⟩ c)).toInt = 0 := by
  rw [isLocallyFlatFoldableMiuraOri_iff]
  refine forall₂_congr fun r c ↦ ?_
  by_cases hr : r.val % 2 = 0
  · have hα : miuraVertexAngles r.val α₁ α₂ = ![α₂, α₁, α₁, α₂] := by ext i; simp [hr]
    rw [hα, isFoldableFlatVertex_miuraEven_iff h1 h2]
    simp only [hr, ↓reduceIte, stampVertexMV_zero, stampVertexMV_one, stampVertexMV_two,
      stampVertexMV_three]
    constructor <;> rintro ⟨hM, heq⟩ <;> exact ⟨hM, by omega⟩
  · have hα : miuraVertexAngles r.val α₁ α₂ = ![α₁, α₂, α₂, α₁] := by ext i; simp [hr]
    rw [hα, isFoldableFlatVertex_miuraOdd_iff h1 h2]
    simp only [hr, ↓reduceIte, stampVertexMV_zero, stampVertexMV_one, stampVertexMV_two,
      stampVertexMV_three]
    constructor <;> rintro ⟨hM, heq⟩ <;> exact ⟨hM, by omega⟩

private lemma satisfiesMaekawa_of_cycle_eq (g : MVAssignment (Fin 4))
    (h : (g 0).toInt = (g 1).toInt + (g 2).toInt + (g 3).toInt ∨
      (g 2).toInt = (g 0).toInt + (g 1).toInt + (g 3).toInt) :
    g.SatisfiesMaekawa := by
  rw [MVAssignment.satisfiesMaekawa_iff, MVAssignment.mvDiff_eq_sum_toInt, Fin.sum_univ_four]
  cases hg0 : g 0 <;> cases hg1 : g 1 <;> cases hg2 : g 2 <;> cases hg3 : g 3 <;>
    simp only [hg0, hg1, hg2, hg3, CreaseSign.toInt_mountain, CreaseSign.toInt_valley] at h ⊢ <;>
    omega

/-- Local flat-foldability of a Miura-ori MV assignment is invariant across all ordered abelian
groups `R, S` and acute/obtuse angle pairs `0 < α₁ < α₂`, `0 < β₁ < β₂`. -/
theorem isLocallyFlatFoldableMiuraOri_congr_angles {R S : Type*}
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    [AddCommGroup S] [LinearOrder S] [IsOrderedAddMonoid S]
    {α₁ α₂ : R} (hα₁ : 0 < α₁) (hα₂ : α₁ < α₂)
    {β₁ β₂ : S} (hβ₁ : 0 < β₁) (hβ₂ : β₁ < β₂)
    {m n : ℕ} (f : MVAssignment (StampCrease m n)) :
    IsLocallyFlatFoldableMiuraOri α₁ α₂ f ↔ IsLocallyFlatFoldableMiuraOri β₁ β₂ f := by
  rw [isLocallyFlatFoldableMiuraOri_iff_cycle_eq hα₁ hα₂,
    isLocallyFlatFoldableMiuraOri_iff_cycle_eq hβ₁ hβ₂]

/-- Real-angle specialization of `isLocallyFlatFoldableMiuraOri_congr_angles` for `(θ, π - θ)`
with `0 < θ < π / 2`. -/
theorem isLocallyFlatFoldableMiuraOri_congr_real_angles {R : Type*}
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) {θ : ℝ} (hθ₁ : 0 < θ) (hθ₂ : θ < Real.pi / 2)
    {m n : ℕ} (f : MVAssignment (StampCrease m n)) :
    IsLocallyFlatFoldableMiuraOri θ (Real.pi - θ) f ↔
      IsLocallyFlatFoldableMiuraOri α₁ α₂ f :=
  isLocallyFlatFoldableMiuraOri_congr_angles hθ₁ (by linarith) h1 h2 f

end LocalFlatFoldable

/-! ### Section 2: Miura-ori face flips and the Miura-ori flip graph -/

section FaceFlips

/-- A crease `e : StampCrease m n` is incident to face `v : Fin m × Fin n` if `v` is one of the
two faces sharing `e`. -/
def IsIncidentCrease {m n : ℕ} (v : Fin m × Fin n) : StampCrease m n → Prop
  | .horiz r c => (r.val = v.1.val ∨ r.val + 1 = v.1.val) ∧ c = v.2
  | .vert r c => r = v.1 ∧ (c.val = v.2.val ∨ c.val + 1 = v.2.val)

/-- Definitional expansion of `IsIncidentCrease`. -/
lemma isIncidentCrease_def {m n : ℕ} (v : Fin m × Fin n) (e : StampCrease m n) :
    IsIncidentCrease v e = match e with
      | .horiz r c => (r.val = v.1.val ∨ r.val + 1 = v.1.val) ∧ c = v.2
      | .vert r c => r = v.1 ∧ (c.val = v.2.val ∨ c.val + 1 = v.2.val) := by
  cases e <;> rfl

/-- Decidability of `IsIncidentCrease`. -/
instance instDecidableIsIncidentCrease {m n : ℕ} (v : Fin m × Fin n) (e : StampCrease m n) :
    Decidable (IsIncidentCrease v e) :=
  match e with
  | .horiz r c => inferInstanceAs (Decidable ((r.val = v.1.val ∨ r.val + 1 = v.1.val) ∧ c = v.2))
  | .vert r c => inferInstanceAs (Decidable (r = v.1 ∧ (c.val = v.2.val ∨ c.val + 1 = v.2.val)))

/-- Horizontal-crease characterization of `IsIncidentCrease`. -/
@[simp, grind =] lemma isIncidentCrease_horiz_iff {m n : ℕ} (v : Fin m × Fin n)
    (r : Fin (m - 1)) (c : Fin n) :
    IsIncidentCrease v (.horiz r c) ↔ (r.val = v.1.val ∨ r.val + 1 = v.1.val) ∧ c = v.2 := by rfl

/-- Vertical-crease characterization of `IsIncidentCrease`. -/
@[simp, grind =] lemma isIncidentCrease_vert_iff {m n : ℕ} (v : Fin m × Fin n)
    (r : Fin m) (c : Fin (n - 1)) :
    IsIncidentCrease v (.vert r c) ↔ r = v.1 ∧ (c.val = v.2.val ∨ c.val + 1 = v.2.val) := by rfl

/-- Flip all creases of `f` incident to the face `v : Fin m × Fin n`. -/
def miuraOriFlipAt {m n : ℕ} (v : Fin m × Fin n) (f : MVAssignment (StampCrease m n)) :
    MVAssignment (StampCrease m n) :=
  fun e ↦ if IsIncidentCrease v e then (f e).flip else f e

/-- Definitional expansion of `miuraOriFlipAt`. -/
lemma miuraOriFlipAt_def {m n : ℕ} (v : Fin m × Fin n) (f : MVAssignment (StampCrease m n)) :
    miuraOriFlipAt v f = fun e ↦ if IsIncidentCrease v e then (f e).flip else f e := by rfl

/-- Pointwise evaluation of `miuraOriFlipAt`. -/
@[simp, grind =] lemma miuraOriFlipAt_apply {m n : ℕ} (v : Fin m × Fin n)
    (f : MVAssignment (StampCrease m n)) (e : StampCrease m n) :
    miuraOriFlipAt v f e = if IsIncidentCrease v e then (f e).flip else f e := by rfl

/-- `miuraOriFlipAt v` is an involution on MV assignments. -/
theorem miuraOriFlipAt_involutive {m n : ℕ} (v : Fin m × Fin n) :
    Function.Involutive (miuraOriFlipAt (m := m) (n := n) v) := fun f ↦ by
  ext e; by_cases h : IsIncidentCrease v e <;> simp [miuraOriFlipAt_apply, h]

/-- Applying `miuraOriFlipAt v` twice returns the original MV assignment. -/
@[simp] lemma miuraOriFlipAt_miuraOriFlipAt {m n : ℕ} (v : Fin m × Fin n)
    (f : MVAssignment (StampCrease m n)) :
    miuraOriFlipAt v (miuraOriFlipAt v f) = f :=
  miuraOriFlipAt_involutive v f

/-- The Miura-ori flip graph on locally flat-foldable MV assignments on an `m × n` grid: two
distinct assignments are adjacent iff they differ by flipping all creases around one face `v`. -/
def miuraOrigamiFlipGraph {R : Type*} [AddCommGroup R] [LinearOrder R] (α₁ α₂ : R) (m n : ℕ) :
    SimpleGraph
      {f : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ f} where
  Adj f₁ f₂ := f₁ ≠ f₂ ∧ ∃ v : Fin m × Fin n, f₂.val = miuraOriFlipAt v f₁.val
  symm := ⟨fun _ _ ⟨hne, v, hv⟩ ↦ ⟨hne.symm, v, by rw [hv, miuraOriFlipAt_miuraOriFlipAt]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `miuraOrigamiFlipGraph`. -/
lemma miuraOrigamiFlipGraph_def {R : Type*} [AddCommGroup R] [LinearOrder R] (α₁ α₂ : R)
    (m n : ℕ) :
    (miuraOrigamiFlipGraph α₁ α₂ m n).Adj =
      fun f₁ f₂ ↦ f₁ ≠ f₂ ∧ ∃ v : Fin m × Fin n, f₂.val = miuraOriFlipAt v f₁.val := by rfl

/-- Adjacency characterization for `miuraOrigamiFlipGraph`. -/
@[simp, grind =] lemma miuraOrigamiFlipGraph_adj {R : Type*} [AddCommGroup R] [LinearOrder R]
    (α₁ α₂ : R) (m n : ℕ)
    (f₁ f₂ : {f : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ f}) :
    (miuraOrigamiFlipGraph α₁ α₂ m n).Adj f₁ f₂ ↔
      f₁ ≠ f₂ ∧ ∃ v : Fin m × Fin n, f₂.val = miuraOriFlipAt v f₁.val := by rfl

/-- Decidability of adjacency in `miuraOrigamiFlipGraph`. -/
instance instDecidableRelMiuraOrigamiFlipGraphAdj {R : Type*} [AddCommGroup R] [LinearOrder R]
    (α₁ α₂ : R) (m n : ℕ) : DecidableRel (miuraOrigamiFlipGraph α₁ α₂ m n).Adj :=
  fun f₁ f₂ ↦ decidable_of_iff
    (f₁ ≠ f₂ ∧ ∃ v : Fin m × Fin n, f₂.val = miuraOriFlipAt v f₁.val)
    (miuraOrigamiFlipGraph_adj α₁ α₂ m n f₁ f₂).symm

end FaceFlips

/-! ### Section 3: The Ginepro--Hull height-function bijection -/

section HeightBijection

open Combinatorics.Grid

/-- Map an origin-normalized grid height function `h : RectGridHeightFn m n` to its Miura-ori
mountain--valley assignment. -/
def heightFnToMiuraMV {m n : ℕ} (h : RectGridHeightFn m n) : MVAssignment (StampCrease m n)
  | .horiz r c =>
      if h (⟨r.val + 1, by omega⟩, c) - h (⟨r.val, by omega⟩, c) = 1 then .mountain else .valley
  | .vert r c =>
      if (-1 : ℤ) ^ r.val * (h (r, ⟨c.val + 1, by omega⟩) - h (r, ⟨c.val, by omega⟩)) = 1
      then .mountain else .valley

private lemma height_adj_horiz {m n : ℕ} (h : RectGridHeightFn m n)
    (r : Fin (m - 1)) (c : Fin n) :
    (h (⟨r.val + 1, by omega⟩, c) - h (⟨r.val, by omega⟩, c)).natAbs = 1 :=
  isHeightFn_iff.mp h.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))

private lemma height_adj_vert {m n : ℕ} (h : RectGridHeightFn m n)
    (r : Fin m) (c : Fin (n - 1)) :
    (h (r, ⟨c.val + 1, by omega⟩) - h (r, ⟨c.val, by omega⟩)).natAbs = 1 :=
  isHeightFn_iff.mp h.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))

/-- Integer sign of `heightFnToMiuraMV h` on a horizontal crease equals the vertical height
step. -/
theorem heightFnToMiuraMV_toInt_horiz {m n : ℕ} (h : RectGridHeightFn m n)
    (r : Fin (m - 1)) (c : Fin n) :
    (heightFnToMiuraMV h (.horiz r c)).toInt =
      h (⟨r.val + 1, by omega⟩, c) - h (⟨r.val, by omega⟩, c) := by
  have habs := height_adj_horiz h r c
  dsimp only [heightFnToMiuraMV]
  split_ifs with h1
  · exact h1.symm
  · rw [CreaseSign.toInt_valley]; omega

/-- Integer sign of `heightFnToMiuraMV h` on a vertical crease equals `(-1)^r` times the
horizontal height step. -/
theorem heightFnToMiuraMV_toInt_vert {m n : ℕ} (h : RectGridHeightFn m n)
    (r : Fin m) (c : Fin (n - 1)) :
    (heightFnToMiuraMV h (.vert r c)).toInt =
      (-1 : ℤ) ^ r.val * (h (r, ⟨c.val + 1, by omega⟩) - h (r, ⟨c.val, by omega⟩)) := by
  have habs := height_adj_vert h r c
  dsimp only [heightFnToMiuraMV]
  rcases Nat.even_or_odd r.val with hr | hr <;> split_ifs with h1
  · exact h1.symm
  · rw [hr.neg_one_pow, one_mul] at h1 ⊢; rw [CreaseSign.toInt_valley]; omega
  · exact h1.symm
  · rw [hr.neg_one_pow] at h1 ⊢; rw [CreaseSign.toInt_valley]; omega

/-- Every `heightFnToMiuraMV h` is locally flat-foldable as a Miura-ori pattern whenever
`0 < α₁ < α₂`. -/
theorem isLocallyFlatFoldableMiuraOri_heightFnToMiuraMV {R : Type*}
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) {m n : ℕ} (h : RectGridHeightFn m n) :
    IsLocallyFlatFoldableMiuraOri α₁ α₂ (heightFnToMiuraMV h) := by
  rw [isLocallyFlatFoldableMiuraOri_iff_cycle_eq h1 h2]
  intro r c
  have hs0 := heightFnToMiuraMV_toInt_horiz h r ⟨c.val, by omega⟩
  have hs1 := heightFnToMiuraMV_toInt_vert h ⟨r.val, by omega⟩ c
  have hs2 := heightFnToMiuraMV_toInt_horiz h r ⟨c.val + 1, by omega⟩
  have hs3 := heightFnToMiuraMV_toInt_vert h ⟨r.val + 1, by omega⟩ c
  dsimp only at hs0 hs1 hs2 hs3
  by_cases hr : r.val % 2 = 0
  · have hpow0 : (-1 : ℤ) ^ r.val = 1 := (Nat.even_iff.mpr hr).neg_one_pow
    have hpow1 : (-1 : ℤ) ^ (r.val + 1) = -1 := (Nat.even_iff.mpr hr).add_one.neg_one_pow
    have hcyc : (heightFnToMiuraMV h (.horiz r ⟨c.val, by omega⟩)).toInt -
        (heightFnToMiuraMV h (.vert ⟨r.val, by omega⟩ c)).toInt -
        (heightFnToMiuraMV h (.horiz r ⟨c.val + 1, by omega⟩)).toInt -
        (heightFnToMiuraMV h (.vert ⟨r.val + 1, by omega⟩ c)).toInt = 0 := by
      rw [hs0, hs1, hs2, hs3, hpow0, hpow1]; ring
    refine ⟨satisfiesMaekawa_of_cycle_eq _ (Or.inl ?_), ?_⟩
    · simp only [stampVertexMV_zero, stampVertexMV_one, stampVertexMV_two, stampVertexMV_three]
      omega
    · simp only [hr, ↓reduceIte]; exact hcyc
  · have hodd : Odd r.val := Nat.odd_iff.mpr (by omega)
    have hpow0 : (-1 : ℤ) ^ r.val = -1 := hodd.neg_one_pow
    have hpow1 : (-1 : ℤ) ^ (r.val + 1) = 1 := hodd.add_one.neg_one_pow
    have hcyc : -(heightFnToMiuraMV h (.horiz r ⟨c.val, by omega⟩)).toInt -
        (heightFnToMiuraMV h (.vert ⟨r.val, by omega⟩ c)).toInt +
        (heightFnToMiuraMV h (.horiz r ⟨c.val + 1, by omega⟩)).toInt -
        (heightFnToMiuraMV h (.vert ⟨r.val + 1, by omega⟩ c)).toInt = 0 := by
      rw [hs0, hs1, hs2, hs3, hpow0, hpow1]; ring
    refine ⟨satisfiesMaekawa_of_cycle_eq _ (Or.inr ?_), ?_⟩
    · simp only [stampVertexMV_zero, stampVertexMV_one, stampVertexMV_two, stampVertexMV_three]
      omega
    · simp only [hr, ↓reduceIte]; exact hcyc

private def horizInt {m n : ℕ} (f : MVAssignment (StampCrease m n)) (r c : ℕ) : ℤ :=
  if h : r < m - 1 ∧ c < n then (f (.horiz ⟨r, h.1⟩ ⟨c, h.2⟩)).toInt else 0

private def vertInt {m n : ℕ} (f : MVAssignment (StampCrease m n)) (r c : ℕ) : ℤ :=
  if h : r < m ∧ c < n - 1 then (f (.vert ⟨r, h.1⟩ ⟨c, h.2⟩)).toInt else 0

private lemma horizInt_eq {m n : ℕ} (f : MVAssignment (StampCrease m n))
    {r c : ℕ} (hr : r < m - 1) (hc : c < n) :
    horizInt f r c = (f (.horiz ⟨r, hr⟩ ⟨c, hc⟩)).toInt := by simp [horizInt, hr, hc]

private lemma vertInt_eq {m n : ℕ} (f : MVAssignment (StampCrease m n))
    {r c : ℕ} (hr : r < m) (hc : c < n - 1) :
    vertInt f r c = (f (.vert ⟨r, hr⟩ ⟨c, hc⟩)).toInt := by simp [vertInt, hr, hc]

private lemma neg_one_pow_mul_toInt_natAbs (k : ℕ) (s : CreaseSign) :
    ((-1 : ℤ) ^ k * s.toInt).natAbs = 1 := by
  rw [Int.natAbs_mul, Int.natAbs_pow]; cases s <;> simp

private def miuraRawHeight {m n : ℕ} (f : MVAssignment (StampCrease m n)) (i j : ℕ) : ℤ :=
  (∑ c ∈ Finset.range j, vertInt f 0 c) + ∑ r ∈ Finset.range i, horizInt f r j

private lemma miuraRawHeight_horiz {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (r c : ℕ) :
    miuraRawHeight f (r + 1) c - miuraRawHeight f r c = horizInt f r c := by
  simp only [miuraRawHeight, Finset.sum_range_succ]; ring

private lemma miuraOri_signed_cycle {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) {m n : ℕ}
    {f : MVAssignment (StampCrease m n)} (hf : IsLocallyFlatFoldableMiuraOri α₁ α₂ f)
    {r c : ℕ} (hr : r < m - 1) (hc : c < n - 1) :
    horizInt f r (c + 1) - horizInt f r c =
      -((-1 : ℤ) ^ r * (vertInt f r c + vertInt f (r + 1) c)) := by
  have hcyc := ((isLocallyFlatFoldableMiuraOri_iff_cycle_eq h1 h2 f).mp hf
    ⟨r, hr⟩ ⟨c, hc⟩).2
  rw [horizInt_eq f hr (by omega), horizInt_eq f hr (by omega),
    vertInt_eq f (by omega) hc, vertInt_eq f (by omega) hc]
  by_cases hpar : r % 2 = 0
  · simp only [hpar, ↓reduceIte] at hcyc
    rw [(Nat.even_iff.mpr hpar).neg_one_pow]; omega
  · simp only [hpar, ↓reduceIte] at hcyc
    rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow]; omega

private lemma miuraRawHeight_vert {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) {m n : ℕ}
    {f : MVAssignment (StampCrease m n)} (hf : IsLocallyFlatFoldableMiuraOri α₁ α₂ f)
    (c : ℕ) (hc : c < n - 1) :
    ∀ i : ℕ, i < m →
      miuraRawHeight f i (c + 1) - miuraRawHeight f i c = (-1 : ℤ) ^ i * vertInt f i c
  | 0, _ => by simp only [miuraRawHeight, Finset.sum_range_zero, add_zero, Finset.sum_range_succ,
      pow_zero, one_mul]; ring
  | i + 1, hi => by
    have ih := miuraRawHeight_vert h1 h2 hf c hc i (Nat.lt_of_succ_lt hi)
    have hv1 := miuraRawHeight_horiz f i (c + 1)
    have hv0 := miuraRawHeight_horiz f i c
    have hcyc := miuraOri_signed_cycle h1 h2 hf (by omega : i < m - 1) hc
    rw [pow_succ']; linarith

/-- Reconstruct the unique origin-normalized grid height function in `RectGridHeightFn m n`
from a locally flat-foldable Miura-ori MV assignment `f`. -/
def miuraOriToHeightFn {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) {m n : ℕ}
    {f : MVAssignment (StampCrease m n)} (hf : IsLocallyFlatFoldableMiuraOri α₁ α₂ f) :
    RectGridHeightFn m n where
  toFun v := miuraRawHeight f v.1.val v.2.val
  isHeight' := by
    rw [isHeightFn_iff]; intro u v huv
    rcases rectGridGraph_adj_iff_step.mp huv with
      ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · have hstep := miuraRawHeight_horiz f v.1.val u.2.val
      rw [horizInt_eq f (by omega) u.2.isLt] at hstep
      have hcol : miuraRawHeight f v.1.val v.2.val = miuraRawHeight f v.1.val u.2.val := by rw [h2']
      have hrow : miuraRawHeight f u.1.val u.2.val = miuraRawHeight f (v.1.val + 1) u.2.val := by
        rw [h1']
      have hsq : ((f (.horiz ⟨v.1.val, by omega⟩ ⟨u.2.val, u.2.isLt⟩)).toInt).natAbs = 1 := by
        cases f (.horiz ⟨v.1.val, by omega⟩ ⟨u.2.val, u.2.isLt⟩) <;> decide
      rw [hrow, hcol, hstep]; exact hsq
    · have hstep := miuraRawHeight_horiz f u.1.val u.2.val
      rw [horizInt_eq f (by omega) u.2.isLt] at hstep
      have hcol : miuraRawHeight f v.1.val v.2.val = miuraRawHeight f (u.1.val + 1) u.2.val := by
        rw [h1', h2']
      have hsq : ((f (.horiz ⟨u.1.val, by omega⟩ ⟨u.2.val, u.2.isLt⟩)).toInt).natAbs = 1 := by
        cases f (.horiz ⟨u.1.val, by omega⟩ ⟨u.2.val, u.2.isLt⟩) <;> decide
      rw [hcol, ← neg_sub, Int.natAbs_neg, hstep]; exact hsq
    · have hstep := miuraRawHeight_vert h1 h2 hf v.2.val (by omega) u.1.val u.1.isLt
      rw [vertInt_eq f u.1.isLt (by omega)] at hstep
      have hrow : miuraRawHeight f v.1.val v.2.val = miuraRawHeight f u.1.val v.2.val := by rw [h1']
      have hcol : miuraRawHeight f u.1.val u.2.val = miuraRawHeight f u.1.val (v.2.val + 1) := by
        rw [h2']
      have hsq := neg_one_pow_mul_toInt_natAbs u.1.val (f
          (.vert ⟨u.1.val, u.1.isLt⟩ ⟨v.2.val, by omega⟩))
      rw [hrow, hcol, hstep]; exact hsq
    · have hstep := miuraRawHeight_vert h1 h2 hf u.2.val (by omega) u.1.val u.1.isLt
      rw [vertInt_eq f u.1.isLt (by omega)] at hstep
      have hrow : miuraRawHeight f v.1.val v.2.val = miuraRawHeight f u.1.val (u.2.val + 1) := by
        rw [h1', h2']
      have hsq := neg_one_pow_mul_toInt_natAbs u.1.val (f
          (.vert ⟨u.1.val, u.1.isLt⟩ ⟨u.2.val, by omega⟩))
      rw [hrow, ← neg_sub, Int.natAbs_neg, hstep]; exact hsq
  origin_zero' _ _ := by simp [miuraRawHeight]

/-- Vertical height step of `miuraOriToHeightFn` along a horizontal crease `.horiz r c`. -/
theorem miuraOriToHeightFn_horiz {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) {m n : ℕ}
    {f : MVAssignment (StampCrease m n)} (hf : IsLocallyFlatFoldableMiuraOri α₁ α₂ f)
    (r : Fin (m - 1)) (c : Fin n) :
    miuraOriToHeightFn h1 h2 hf (⟨r.val + 1, by omega⟩, c) -
        miuraOriToHeightFn h1 h2 hf (⟨r.val, by omega⟩, c) =
      (f (.horiz r c)).toInt := by
  change miuraRawHeight f (r.val + 1) c.val - miuraRawHeight f r.val c.val = (f (.horiz r c)).toInt
  rw [miuraRawHeight_horiz, horizInt_eq f r.isLt c.isLt]

/-- Horizontal height step of `miuraOriToHeightFn` along a vertical crease `.vert r c`. -/
theorem miuraOriToHeightFn_vert {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) {m n : ℕ}
    {f : MVAssignment (StampCrease m n)} (hf : IsLocallyFlatFoldableMiuraOri α₁ α₂ f)
    (r : Fin m) (c : Fin (n - 1)) :
    miuraOriToHeightFn h1 h2 hf (r, ⟨c.val + 1, by omega⟩) -
        miuraOriToHeightFn h1 h2 hf (r, ⟨c.val, by omega⟩) =
      (-1 : ℤ) ^ r.val * (f (.vert r c)).toInt := by
  change miuraRawHeight f r.val (c.val + 1) - miuraRawHeight f r.val c.val = _
  rw [miuraRawHeight_vert h1 h2 hf c.val c.isLt r.val r.isLt, vertInt_eq f r.isLt c.isLt]

private lemma neg_one_pow_mul_neg_one_pow (k : ℕ) : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
  rw [← sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma heightFnToMiuraMV_miuraOriToHeightFn {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) {m n : ℕ}
    {f : MVAssignment (StampCrease m n)} (hf : IsLocallyFlatFoldableMiuraOri α₁ α₂ f) :
    heightFnToMiuraMV (miuraOriToHeightFn h1 h2 hf) = f := by
  ext e; apply CreaseSign.toInt_injective
  cases e with
  | horiz r c => rw [heightFnToMiuraMV_toInt_horiz, miuraOriToHeightFn_horiz h1 h2 hf r c]
  | vert r c =>
    rw [heightFnToMiuraMV_toInt_vert, miuraOriToHeightFn_vert h1 h2 hf r c,
      ← mul_assoc, neg_one_pow_mul_neg_one_pow, one_mul]

private lemma diff_eq_of_grid_adj {m n : ℕ} (P : Fin m × Fin n → Prop)
    (h₁ h₂ : Fin m × Fin n → ℤ)
    (hh : ∀ (r : Fin (m - 1)) (c : Fin n),
      P (⟨r.val, by omega⟩, c) → P (⟨r.val + 1, by omega⟩, c) →
      h₁ (⟨r.val + 1, by omega⟩, c) - h₁ (⟨r.val, by omega⟩, c) =
        h₂ (⟨r.val + 1, by omega⟩, c) - h₂ (⟨r.val, by omega⟩, c))
    (hv : ∀ (r : Fin m) (c : Fin (n - 1)),
      P (r, ⟨c.val, by omega⟩) → P (r, ⟨c.val + 1, by omega⟩) →
      h₁ (r, ⟨c.val + 1, by omega⟩) - h₁ (r, ⟨c.val, by omega⟩) =
        h₂ (r, ⟨c.val + 1, by omega⟩) - h₂ (r, ⟨c.val, by omega⟩))
    {u w : Fin m × Fin n} (huw : (rectGridGraph m n).Adj u w) (hu : P u) (hw : P w) :
    h₁ w - h₁ u = h₂ w - h₂ u := by
  rcases rectGridGraph_adj_iff_step.mp huw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · let r : Fin (m - 1) := ⟨w.1.val, by omega⟩
    have hu_eq : u = (⟨r.val + 1, by omega⟩, w.2) := Prod.ext (Fin.ext h1'.symm) h2'.symm
    have hw_eq : w = (⟨r.val, by omega⟩, w.2) := Prod.ext (Fin.ext rfl) rfl
    have heq := hh r w.2 (hw_eq ▸ hw) (hu_eq ▸ hu)
    have h1u := congrArg h₁ hu_eq; have h1w := congrArg h₁ hw_eq
    have h2u := congrArg h₂ hu_eq; have h2w := congrArg h₂ hw_eq
    omega
  · let r : Fin (m - 1) := ⟨u.1.val, by omega⟩
    have hu_eq : u = (⟨r.val, by omega⟩, u.2) := Prod.ext (Fin.ext rfl) rfl
    have hw_eq : w = (⟨r.val + 1, by omega⟩, u.2) := Prod.ext (Fin.ext h1'.symm) h2'
    have heq := hh r u.2 (hu_eq ▸ hu) (hw_eq ▸ hw)
    have h1u := congrArg h₁ hu_eq; have h1w := congrArg h₁ hw_eq
    have h2u := congrArg h₂ hu_eq; have h2w := congrArg h₂ hw_eq
    omega
  · let c : Fin (n - 1) := ⟨w.2.val, by omega⟩
    have hu_eq : u = (w.1, ⟨c.val + 1, by omega⟩) := Prod.ext h1'.symm (Fin.ext h2'.symm)
    have hw_eq : w = (w.1, ⟨c.val, by omega⟩) := Prod.ext rfl (Fin.ext rfl)
    have heq := hv w.1 c (hw_eq ▸ hw) (hu_eq ▸ hu)
    have h1u := congrArg h₁ hu_eq; have h1w := congrArg h₁ hw_eq
    have h2u := congrArg h₂ hu_eq; have h2w := congrArg h₂ hw_eq
    omega
  · let c : Fin (n - 1) := ⟨u.2.val, by omega⟩
    have hu_eq : u = (u.1, ⟨c.val, by omega⟩) := Prod.ext rfl (Fin.ext rfl)
    have hw_eq : w = (u.1, ⟨c.val + 1, by omega⟩) := Prod.ext h1' (Fin.ext h2'.symm)
    have heq := hv u.1 c (hu_eq ▸ hu) (hw_eq ▸ hw)
    have h1u := congrArg h₁ hu_eq; have h1w := congrArg h₁ hw_eq
    have h2u := congrArg h₂ hu_eq; have h2w := congrArg h₂ hw_eq
    omega

private lemma miuraOriToHeightFn_heightFnToMiuraMV {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) {m n : ℕ}
    (h : RectGridHeightFn m n) :
    miuraOriToHeightFn h1 h2 (isLocallyFlatFoldableMiuraOri_heightFnToMiuraMV h1 h2 h) = h := by
  ext v
  let h' := miuraOriToHeightFn h1 h2 (isLocallyFlatFoldableMiuraOri_heightFnToMiuraMV h1 h2 h)
  have hstep : ∀ {u w : Fin m × Fin n}, (rectGridGraph m n).Adj u w →
      h' w - h' u = h w - h u := fun {u w} huw ↦
    diff_eq_of_grid_adj (fun _ ↦ True) h' h
      (fun r c _ _ ↦ by
        simpa [h', heightFnToMiuraMV_toInt_horiz] using
          miuraOriToHeightFn_horiz h1 h2
            (isLocallyFlatFoldableMiuraOri_heightFnToMiuraMV h1 h2 h) r c)
      (fun r c _ _ ↦ by
        have hs := miuraOriToHeightFn_vert h1 h2
          (isLocallyFlatFoldableMiuraOri_heightFnToMiuraMV h1 h2 h) r c
        rw [heightFnToMiuraMV_toInt_vert, ← mul_assoc, neg_one_pow_mul_neg_one_pow, one_mul] at hs
        exact hs)
      huw trivial trivial
  obtain ⟨p⟩ := preconnected_rectGridGraph m n (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) v
  have hwalk : ∀ {a b : Fin m × Fin n}, (rectGridGraph m n).Walk a b →
      h' b - h' a = h b - h a := by
    intro a b q
    induction q with
    | nil => simp
    | @cons x y z hxy _ ih => have := hstep hxy; omega
  have hp := hwalk p
  rw [h'.origin_zero v.1.pos v.2.pos, h.origin_zero v.1.pos v.2.pos, sub_zero, sub_zero] at hp
  exact hp

/-- **Ginepro--Hull Bijection**: explicit equivalence between locally flat-foldable Miura-ori MV
assignments on `StampCrease m n` (`0 < α₁ < α₂`) and origin-normalized height functions in
`Combinatorics.Grid.RectGridHeightFn m n`. -/
def miuraOriEquivHeightFn {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) (m n : ℕ) :
    {f : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ f} ≃
      RectGridHeightFn m n where
  toFun f := miuraOriToHeightFn h1 h2 f.property
  invFun h := ⟨heightFnToMiuraMV h, isLocallyFlatFoldableMiuraOri_heightFnToMiuraMV h1 h2 h⟩
  left_inv f := Subtype.ext (heightFnToMiuraMV_miuraOriToHeightFn h1 h2 f.property)
  right_inv h := miuraOriToHeightFn_heightFnToMiuraMV h1 h2 h

/-- Definitional expansion of `miuraOriEquivHeightFn`. -/
lemma miuraOriEquivHeightFn_def {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) (m n : ℕ) :
    (miuraOriEquivHeightFn h1 h2 m n :
        {f : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ f} →
          RectGridHeightFn m n) =
      fun f ↦ miuraOriToHeightFn h1 h2 f.property := by rfl

/-- Forward evaluation of `miuraOriEquivHeightFn`. -/
@[simp, grind =] lemma miuraOriEquivHeightFn_apply {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) (m n : ℕ)
    (f : {f : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ f}) :
    miuraOriEquivHeightFn h1 h2 m n f = miuraOriToHeightFn h1 h2 f.property := by rfl

/-- Inverse evaluation of `miuraOriEquivHeightFn`. -/
@[simp, grind =] lemma miuraOriEquivHeightFn_symm_apply {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) (m n : ℕ)
    (h : RectGridHeightFn m n) :
    (miuraOriEquivHeightFn h1 h2 m n).symm h =
      ⟨heightFnToMiuraMV h, isLocallyFlatFoldableMiuraOri_heightFnToMiuraMV h1 h2 h⟩ := by rfl

end HeightBijection

/-! ### Section 4: Flip-graph isomorphism, connectedness, and exact median-dispersion metric -/

section FlipGraphIso

open Combinatorics.Grid

private lemma row_walk_const {m n : ℕ} (r : Fin m) (c₁ c₂ : Fin n) {F : Fin m × Fin n → ℤ}
    (hstep : ∀ ⦃x y : Fin m × Fin n⦄, (rectGridGraph m n).Adj x y →
      x.1 = r → y.1 = r → F x = F y) :
    F (r, c₁) = F (r, c₂) := by
  have hinc : ∀ (k : ℕ) (hk : k < n), F (r, ⟨0, c₁.pos⟩) = F (r, ⟨k, hk⟩) := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans
        (hstep (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp)) rfl rfl)
  exact (hinc c₁.val c₁.isLt).symm.trans (hinc c₂.val c₂.isLt)

private lemma col_walk_const {m n : ℕ} (c : Fin n) (r₁ r₂ : Fin m) {F : Fin m × Fin n → ℤ}
    (hstep : ∀ ⦃x y : Fin m × Fin n⦄, (rectGridGraph m n).Adj x y →
      x.2 = c → y.2 = c → F x = F y) :
    F (r₁, c) = F (r₂, c) := by
  have hinc : ∀ (k : ℕ) (hk : k < m), F (⟨0, r₁.pos⟩, c) = F (⟨k, hk⟩, c) := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans
        (hstep (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp)) rfl rfl)
  exact (hinc r₁.val r₁.isLt).symm.trans (hinc r₂.val r₂.isLt)

private lemma eq_on_compl_singleton_of_two_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (v : Fin m × Fin n) (F : Fin m × Fin n → ℤ)
    (hF : ∀ ⦃x y : Fin m × Fin n⦄, (rectGridGraph m n).Adj x y →
      x ≠ v → y ≠ v → F x = F y) :
    ∃ s : ℤ, ∀ w : Fin m × Fin n, w ≠ v → F w = s := by
  have ha : ∃ a : Fin m, a ≠ v.1 := by
    by_cases h0 : (⟨0, by omega⟩ : Fin m) = v.1
    · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  have hb : ∃ b : Fin n, b ≠ v.2 := by
    by_cases h0 : (⟨0, by omega⟩ : Fin n) = v.2
    · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  refine ⟨F (a, b), fun w hw ↦ ?_⟩
  have hrow : ∀ (r : Fin m) (hr : r ≠ v.1) (c₁ c₂ : Fin n), F (r, c₁) = F (r, c₂) :=
    fun r hr c₁ c₂ ↦ row_walk_const r c₁ c₂ fun x y hxy hx hy ↦
      hF hxy (fun h ↦ hr (by rw [← hx, h])) (fun h ↦ hr (by rw [← hy, h]))
  have hcol : ∀ (c : Fin n) (hc : c ≠ v.2) (r₁ r₂ : Fin m), F (r₁, c) = F (r₂, c) :=
    fun c hc r₁ r₂ ↦ col_walk_const c r₁ r₂ fun x y hxy hx hy ↦
      hF hxy (fun h ↦ hc (by rw [← hx, h])) (fun h ↦ hc (by rw [← hy, h]))
  by_cases hwr : w.1 = v.1
  · exact (hcol w.2 (fun h ↦ hw (Prod.ext hwr h)) w.1 a).trans (hrow a ha w.2 b)
  · exact (hrow w.1 hwr w.2 b).trans (hcol b hb w.1 a)

private lemma eq_on_compl_singleton_of_mul_le_two {m n : ℕ} (hmn : m * n ≤ 2)
    (v : Fin m × Fin n) (F : Fin m × Fin n → ℤ) :
    ∃ s : ℤ, ∀ w : Fin m × Fin n, w ≠ v → F w = s := by
  classical
  by_cases hex : ∃ w₀ : Fin m × Fin n, w₀ ≠ v
  · obtain ⟨w₀, hw₀⟩ := hex
    refine ⟨F w₀, fun w hw ↦ ?_⟩
    by_contra hne
    have hww₀ : w ≠ w₀ := fun h ↦ hne (congrArg F h)
    have hcard3 : ({v, w₀, w} : Finset (Fin m × Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hww₀.symm]
      · simp [hw₀.symm, hw.symm]
    have hle := Finset.card_le_univ ({v, w₀, w} : Finset (Fin m × Fin n))
    simp only [Fintype.card_prod, Fintype.card_fin] at hle
    omega
  · push Not at hex
    exact ⟨0, fun w hw ↦ absurd (hex w) hw⟩

private lemma step_eq_of_flipAt_not_incident {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) {m n : ℕ}
    {f₁ f₂ : {f : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ f}}
    {v : Fin m × Fin n} (hv : f₂.val = miuraOriFlipAt v f₁.val)
    {x y : Fin m × Fin n} (hxy : (rectGridGraph m n).Adj x y) (hx : x ≠ v) (hy : y ≠ v) :
    (miuraOriToHeightFn h1 h2 f₁.property x - miuraOriToHeightFn h1 h2 f₂.property x) =
      (miuraOriToHeightFn h1 h2 f₁.property y - miuraOriToHeightFn h1 h2 f₂.property y) := by
  have hd := diff_eq_of_grid_adj (· ≠ v)
    (miuraOriToHeightFn h1 h2 f₂.property) (miuraOriToHeightFn h1 h2 f₁.property)
    (fun r c h0 h1' ↦ by
      rw [miuraOriToHeightFn_horiz, miuraOriToHeightFn_horiz, hv, miuraOriFlipAt_apply]
      have hnot : ¬ IsIncidentCrease v (.horiz r c) := by
        rw [isIncidentCrease_horiz_iff]
        rintro ⟨hr0 | hr1, hc⟩
        · exact h0 (Prod.ext (Fin.ext hr0) hc)
        · exact h1' (Prod.ext (Fin.ext hr1) hc)
      simp [hnot])
    (fun r c h0 h1' ↦ by
      rw [miuraOriToHeightFn_vert, miuraOriToHeightFn_vert, hv, miuraOriFlipAt_apply]
      have hnot : ¬ IsIncidentCrease v (.vert r c) := by
        rw [isIncidentCrease_vert_iff]
        rintro ⟨hr, hc0 | hc1⟩
        · exact h0 (Prod.ext hr (Fin.ext hc0))
        · exact h1' (Prod.ext hr (Fin.ext hc1))
      simp [hnot])
    hxy hx hy
  omega

private lemma heightFlip_adj_natAbs_two {m n : ℕ} {h₁ h₂ : RectGridHeightFn m n}
    (hne : h₁ ≠ h₂) {v : Fin m × Fin n} {s : ℤ} (hs : ∀ w ≠ v, h₂ w + s = h₁ w) :
    (h₂ v + s - h₁ v).natAbs = 2 := by
  have hne_v : h₂ v + s ≠ h₁ v := fun heq ↦ by
    have hall : ∀ w : Fin m × Fin n, h₂ w + s = h₁ w := fun w ↦
      if hw : w = v then hw ▸ heq else hs w hw
    have h0 := hall (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩)
    rw [h₁.origin_zero v.1.pos v.2.pos, h₂.origin_zero v.1.pos v.2.pos] at h0
    exact hne (RectGridHeightFn.ext fun w ↦ by have := hall w; omega)
  have hex_adj : ∃ u : Fin m × Fin n, (rectGridGraph m n).Adj v u := by
    by_contra hno
    push Not at hno
    have hv_uniq : ∀ w : Fin m × Fin n, w = v := fun w ↦ by
      obtain ⟨p⟩ := preconnected_rectGridGraph m n v w
      cases p with
      | nil => rfl
      | cons hadj _ => exact False.elim (hno _ hadj)
    have h0v : (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) = v := hv_uniq _
    exact hne (RectGridHeightFn.ext fun w ↦ by
      rw [hv_uniq w, ← h0v, h₁.origin_zero v.1.pos v.2.pos, h₂.origin_zero v.1.pos v.2.pos])
  obtain ⟨u, hu⟩ := hex_adj
  have hsu := hs u hu.ne'
  have ha1 := isHeightFn_iff.mp h₁.isHeight hu
  have ha2 := isHeightFn_iff.mp h₂.isHeight hu
  omega

private lemma heightFlip_adj_implies_flipAt {m n : ℕ} {h₁ h₂ : RectGridHeightFn m n}
    (hadj : (heightFlipGraph m n).Adj h₁ h₂) :
    ∃ v : Fin m × Fin n, heightFnToMiuraMV h₂ = miuraOriFlipAt v (heightFnToMiuraMV h₁) := by
  obtain ⟨hne, v, s, hs⟩ := heightFlipGraph_adj.mp hadj
  have hv2 := heightFlip_adj_natAbs_two hne hs
  refine ⟨v, funext fun e ↦ CreaseSign.toInt_injective ?_⟩
  rw [miuraOriFlipAt_apply]
  have hstep_flip : ∀ (a b : Fin m × Fin n), (rectGridGraph m n).Adj a b →
      (v = a ∨ v = b) → h₂ b - h₂ a = -(h₁ b - h₁ a) := fun a b hadj_ab hva ↦ by
    have hab := hadj_ab.ne
    have h1ab := isHeightFn_iff.mp h₁.isHeight hadj_ab.symm
    have h2ab := isHeightFn_iff.mp h₂.isHeight hadj_ab.symm
    rcases hva with rfl | rfl
    · have hsb := hs b hab.symm; omega
    · have hsa := hs a hab; omega
  cases e with
  | horiz r c =>
    let a : Fin m × Fin n := (⟨r.val, by omega⟩, c)
    let b : Fin m × Fin n := (⟨r.val + 1, by omega⟩, c)
    have hadj_ab : (rectGridGraph m n).Adj a b :=
      rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp [a, b])
    rw [heightFnToMiuraMV_toInt_horiz]
    by_cases hinc : IsIncidentCrease v (.horiz r c)
    · simp only [hinc, ↓reduceIte, CreaseSign.toInt_flip, heightFnToMiuraMV_toInt_horiz]
      rw [isIncidentCrease_horiz_iff] at hinc
      exact hstep_flip a b hadj_ab (hinc.1.elim
        (fun h ↦ Or.inl (Prod.ext (Fin.ext h.symm) hinc.2.symm))
        (fun h ↦ Or.inr (Prod.ext (Fin.ext h.symm) hinc.2.symm)))
    · simp only [hinc, ↓reduceIte, heightFnToMiuraMV_toInt_horiz]
      have hav : a ≠ v := fun h ↦ hinc ((isIncidentCrease_horiz_iff v r c).mpr
        ⟨Or.inl (congrArg (fun p ↦ p.1.val) h), congrArg Prod.snd h⟩)
      have hbv : b ≠ v := fun h ↦ hinc ((isIncidentCrease_horiz_iff v r c).mpr
        ⟨Or.inr (congrArg (fun p ↦ p.1.val) h), congrArg Prod.snd h⟩)
      have hsa := hs a hav; have hsb := hs b hbv
      change h₂ b - h₂ a = h₁ b - h₁ a; omega
  | vert r c =>
    let a : Fin m × Fin n := (r, ⟨c.val, by omega⟩)
    let b : Fin m × Fin n := (r, ⟨c.val + 1, by omega⟩)
    have hadj_ab : (rectGridGraph m n).Adj a b :=
      rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp [a, b])
    rw [heightFnToMiuraMV_toInt_vert]
    by_cases hinc : IsIncidentCrease v (.vert r c)
    · simp only [hinc, ↓reduceIte, CreaseSign.toInt_flip, heightFnToMiuraMV_toInt_vert]
      rw [isIncidentCrease_vert_iff] at hinc
      have hdiff := hstep_flip a b hadj_ab (hinc.2.elim
        (fun h ↦ Or.inl (Prod.ext hinc.1.symm (Fin.ext h.symm)))
        (fun h ↦ Or.inr (Prod.ext hinc.1.symm (Fin.ext h.symm))))
      change (-1 : ℤ) ^ r.val * (h₂ b - h₂ a) = -((-1 : ℤ) ^ r.val * (h₁ b - h₁ a))
      rw [hdiff, mul_neg]
    · simp only [hinc, ↓reduceIte, heightFnToMiuraMV_toInt_vert]
      have hav : a ≠ v := fun h ↦ hinc ((isIncidentCrease_vert_iff v r c).mpr
        ⟨congrArg Prod.fst h, Or.inl (congrArg (fun p ↦ p.2.val) h)⟩)
      have hbv : b ≠ v := fun h ↦ hinc ((isIncidentCrease_vert_iff v r c).mpr
        ⟨congrArg Prod.fst h, Or.inr (congrArg (fun p ↦ p.2.val) h)⟩)
      have hsa := hs a hav; have hsb := hs b hbv
      change (-1 : ℤ) ^ r.val * (h₂ b - h₂ a) = (-1 : ℤ) ^ r.val * (h₁ b - h₁ a)
      congr 1; omega

/-- **Flip-Graph Isomorphism Theorem**: when `(2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2`, the Miura-ori flip
graph is isomorphic to `Combinatorics.Grid.heightFlipGraph m n` via `miuraOriEquivHeightFn`. -/
def miuraOrigamiFlipGraphIsoHeightGraph {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    (m n : ℕ) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    miuraOrigamiFlipGraph α₁ α₂ m n ≃g heightFlipGraph m n where
  toEquiv := miuraOriEquivHeightFn h1 h2 m n
  map_rel_iff' {f₁ f₂} := by
    simp only [miuraOriEquivHeightFn_apply, heightFlipGraph_adj, miuraOrigamiFlipGraph_adj]
    constructor
    · rintro ⟨hne, v, s, hs⟩
      have hfne : f₁ ≠ f₂ := fun heq ↦ hne (congrArg (miuraOriEquivHeightFn h1 h2 m n) heq)
      obtain ⟨v', hv'⟩ := heightFlip_adj_implies_flipAt (heightFlipGraph_adj.mpr ⟨hne, v, s, hs⟩)
      have hmv1 := heightFnToMiuraMV_miuraOriToHeightFn h1 h2 f₁.property
      have hmv2 := heightFnToMiuraMV_miuraOriToHeightFn h1 h2 f₂.property
      exact ⟨hfne, v', by rwa [hmv1, hmv2] at hv'⟩
    · rintro ⟨hfne, v, hv⟩
      have hne : miuraOriToHeightFn h1 h2 f₁.property ≠ miuraOriToHeightFn h1 h2 f₂.property :=
          fun heq ↦
        hfne ((miuraOriEquivHeightFn h1 h2 m n).injective heq)
      let F : Fin m × Fin n → ℤ := fun w ↦
        miuraOriToHeightFn h1 h2 f₁.property w - miuraOriToHeightFn h1 h2 f₂.property w
      have hconst : ∃ s : ℤ, ∀ w : Fin m × Fin n, w ≠ v → F w = s := by
        rcases hmn with ⟨hm2, hn2⟩ | hmul2
        · exact eq_on_compl_singleton_of_two_le hm2 hn2 v F
            (fun x y hxy hx hy ↦ step_eq_of_flipAt_not_incident h1 h2 hv hxy hx hy)
        · exact eq_on_compl_singleton_of_mul_le_two hmul2 v F
      obtain ⟨s, hs⟩ := hconst
      exact ⟨hne, v, s, fun w hw ↦ by have h := hs w hw; dsimp [F] at h; omega⟩

/-- Definitional expansion of `miuraOrigamiFlipGraphIsoHeightGraph`. -/
lemma miuraOrigamiFlipGraphIsoHeightGraph_def {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    (m n : ℕ) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    (miuraOrigamiFlipGraphIsoHeightGraph h1 h2 m n hmn).toEquiv =
      miuraOriEquivHeightFn h1 h2 m n := by rfl

/-- Forward evaluation of `miuraOrigamiFlipGraphIsoHeightGraph`. -/
@[simp, grind =] lemma miuraOrigamiFlipGraphIsoHeightGraph_apply {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    (m n : ℕ) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2)
    (f : {f : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ f}) :
    miuraOrigamiFlipGraphIsoHeightGraph h1 h2 m n hmn f =
      miuraOriEquivHeightFn h1 h2 m n f := by rfl

/-- Inverse evaluation of `miuraOrigamiFlipGraphIsoHeightGraph`. -/
@[simp, grind =] lemma miuraOrigamiFlipGraphIsoHeightGraph_symm_apply {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    (m n : ℕ) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) (h : RectGridHeightFn m n) :
    (miuraOrigamiFlipGraphIsoHeightGraph h1 h2 m n hmn).symm h =
      (miuraOriEquivHeightFn h1 h2 m n).symm h := by rfl

/-- Graph isomorphism between `miuraOrigamiFlipGraph` and the 3-recoloring quotient graph
`Combinatorics.Grid.recoloringQuotientGraph m n` when `(2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2`. -/
def miuraOrigamiFlipGraphIsoRecoloringQuotient {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    (m n : ℕ) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    miuraOrigamiFlipGraph α₁ α₂ m n ≃g recoloringQuotientGraph m n :=
  (miuraOrigamiFlipGraphIsoHeightGraph h1 h2 m n hmn).trans
    (recoloringQuotientIsoHeightGraph m n).symm

/-- Definitional expansion of `miuraOrigamiFlipGraphIsoRecoloringQuotient`. -/
lemma miuraOrigamiFlipGraphIsoRecoloringQuotient_def {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    (m n : ℕ) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    miuraOrigamiFlipGraphIsoRecoloringQuotient h1 h2 m n hmn =
      (miuraOrigamiFlipGraphIsoHeightGraph h1 h2 m n hmn).trans
        (recoloringQuotientIsoHeightGraph m n).symm := by rfl

/-- Forward evaluation of `miuraOrigamiFlipGraphIsoRecoloringQuotient`. -/
@[simp, grind =] lemma miuraOrigamiFlipGraphIsoRecoloringQuotient_apply {R : Type*}
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R}
    (h1 : 0 < α₁) (h2 : α₁ < α₂) (m n : ℕ) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2)
    (f : {f : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ f}) :
    miuraOrigamiFlipGraphIsoRecoloringQuotient h1 h2 m n hmn f =
      (recoloringQuotientEquivHeightFn m n).symm (miuraOriToHeightFn h1 h2 f.property) := by
  rw [miuraOrigamiFlipGraphIsoRecoloringQuotient_def, RelIso.trans_apply,
    miuraOrigamiFlipGraphIsoHeightGraph_apply, miuraOriEquivHeightFn_apply,
    recoloringQuotientIsoHeightGraph_symm_apply]

/-- Inverse evaluation of `miuraOrigamiFlipGraphIsoRecoloringQuotient`. -/
@[simp, grind =] lemma miuraOrigamiFlipGraphIsoRecoloringQuotient_symm_apply {R : Type*}
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R}
    (h1 : 0 < α₁) (h2 : α₁ < α₂) (m n : ℕ) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2)
    (q : Quotient (colorShiftSetoid m n)) :
    (miuraOrigamiFlipGraphIsoRecoloringQuotient h1 h2 m n hmn).symm q =
      (miuraOriEquivHeightFn h1 h2 m n).symm (recoloringQuotientEquivHeightFn m n q) := by
  rw [miuraOrigamiFlipGraphIsoRecoloringQuotient_def, RelIso.symm_trans_apply,
    RelIso.symm_symm_apply, recoloringQuotientIsoHeightGraph_apply,
    miuraOrigamiFlipGraphIsoHeightGraph_symm_apply]

/-- **Connectedness of the Miura-Ori Flip Graph**: when `(2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2`,
`miuraOrigamiFlipGraph α₁ α₂ m n` is connected. -/
theorem miuraOrigamiFlipGraph_connected {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    (m n : ℕ) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    (miuraOrigamiFlipGraph α₁ α₂ m n).Connected :=
  (miuraOrigamiFlipGraphIsoHeightGraph h1 h2 m n hmn).connected_iff.mpr
    (heightFlipGraph_connected m n)

/-- **Exact Shortest-Path Miura-Ori Flip Distance**: twice the distance between `f₁` and `f₂` in
`miuraOrigamiFlipGraph` equals the `ℓ₁` median dispersion of the difference of their lifted
height functions. -/
theorem two_mul_dist_miuraOrigamiFlipGraph {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2)
    (f₁ f₂ : {f : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ f}) :
    2 * (miuraOrigamiFlipGraph α₁ α₂ m n).dist f₁ f₂ =
      l1MedianDisp (fun v ↦
        miuraOriToHeightFn h1 h2 f₂.property v - miuraOriToHeightFn h1 h2 f₁.property v) := by
  rw [← (miuraOrigamiFlipGraphIsoHeightGraph h1 h2 m n hmn).dist_eq f₁ f₂]
  exact two_mul_dist_heightFlipGraph _ _

/-- Shortest-path distance in `miuraOrigamiFlipGraph` equals half the `ℓ₁` median dispersion of
the lifted height difference. -/
theorem dist_miuraOrigamiFlipGraph_eq {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2)
    (f₁ f₂ : {f : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ f}) :
    (miuraOrigamiFlipGraph α₁ α₂ m n).dist f₁ f₂ =
      l1MedianDisp (fun v ↦ miuraOriToHeightFn h1 h2 f₂.property v -
        miuraOriToHeightFn h1 h2 f₁.property v) / 2 := by
  have h2mul := two_mul_dist_miuraOrigamiFlipGraph h1 h2 hmn f₁ f₂
  omega

/-- Diameter equality between `miuraOrigamiFlipGraph` and `Combinatorics.Grid.heightFlipGraph`
whenever `(2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2`. -/
theorem diam_miuraOrigamiFlipGraph_eq_heightFlipGraph {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    (m n : ℕ) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    (miuraOrigamiFlipGraph α₁ α₂ m n).diam = (heightFlipGraph m n).diam := by
  let φ := miuraOrigamiFlipGraphIsoHeightGraph h1 h2 m n hmn
  have hed : (miuraOrigamiFlipGraph α₁ α₂ m n).ediam = (heightFlipGraph m n).ediam := by
    rw [SimpleGraph.ediam_def, SimpleGraph.ediam_def]
    have hcomp : (⨆ p : _ × _, (miuraOrigamiFlipGraph α₁ α₂ m n).edist p.1 p.2) =
        ⨆ p : _ × _, (heightFlipGraph m n).edist (φ p.1) (φ p.2) :=
      iSup_congr fun p ↦ (φ.edist_eq p.1 p.2).symm
    rw [hcomp]
    exact (Equiv.prodCongr φ.toEquiv φ.toEquiv).iSup_comp
      (g := fun p ↦ (heightFlipGraph m n).edist p.1 p.2)
  rw [SimpleGraph.diam, SimpleGraph.diam, hed]

end FlipGraphIso

/-! ### Section 5: The `1 × 3` strip counterexample -/

section OneThreeCounterexample

open Combinatorics.Grid

private lemma isLocallyFlatFoldableMiuraOri_one_three {R : Type*} [AddCommGroup R] [LinearOrder R]
    (α₁ α₂ : R) (f : MVAssignment (StampCrease 1 3)) :
    IsLocallyFlatFoldableMiuraOri α₁ α₂ f := by
  rw [isLocallyFlatFoldableMiuraOri_iff]; intro r; exact r.elim0

private lemma card_stampCrease_one_three_subtype {R : Type*} [AddCommGroup R] [LinearOrder R]
    (α₁ α₂ : R) :
    Fintype.card {f : MVAssignment (StampCrease 1 3) //
      IsLocallyFlatFoldableMiuraOri α₁ α₂ f} = 4 := by
  have heq : Fintype.card {f : MVAssignment (StampCrease 1 3) //
      IsLocallyFlatFoldableMiuraOri α₁ α₂ f} = Fintype.card (MVAssignment (StampCrease 1 3)) :=
    Fintype.card_congr ⟨fun f ↦ f.val,
      fun f ↦ ⟨f, isLocallyFlatFoldableMiuraOri_one_three α₁ α₂ f⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [heq, Fintype.card_fun, CreaseSign.card_eq_two, card_stampCrease]
  norm_num

/-- On the `1 × 3` grid, `miuraOrigamiFlipGraph` is the complete graph `K₄` (`⊤`). -/
theorem miuraOrigamiFlipGraph_one_three_eq_top {R : Type*} [AddCommGroup R] [LinearOrder R]
    (α₁ α₂ : R) :
    miuraOrigamiFlipGraph α₁ α₂ 1 3 = ⊤ := by
  ext f₁ f₂
  simp only [miuraOrigamiFlipGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
  intro hne
  let e₀ : StampCrease 1 3 := .vert 0 0
  let e₁ : StampCrease 1 3 := .vert 0 1
  have hcover : ∀ e : StampCrease 1 3, e = e₀ ∨ e = e₁ := fun e ↦ by
    cases e with
    | horiz r _ => exact r.elim0
    | vert r c =>
      have hr : r = 0 := Subsingleton.elim r 0
      fin_cases c <;> [left; right] <;> simp [e₀, e₁, hr]
  have hf_eq : ∀ f g : MVAssignment (StampCrease 1 3),
      f e₀ = g e₀ → f e₁ = g e₁ → f = g := fun f g h0 h1 ↦ funext fun e ↦ by
    rcases hcover e with rfl | rfl <;> assumption
  by_cases h0 : f₂.val e₀ = f₁.val e₀
  · have h1 : f₂.val e₁ ≠ f₁.val e₁ := fun heq ↦ hne (Subtype.ext (hf_eq f₂.val f₁.val h0 heq).symm)
    refine ⟨(0, 2), hf_eq _ _ ?_ ?_⟩
    · rw [miuraOriFlipAt_apply]; split_ifs with hc
      · exact absurd hc (by decide)
      · exact h0
    · rw [miuraOriFlipAt_apply]; split_ifs with hc
      · exact CreaseSign.eq_flip_of_ne h1
      · exact absurd (by decide : IsIncidentCrease ((0, 2) : Fin 1 × Fin 3) e₁) hc
  · by_cases h1 : f₂.val e₁ = f₁.val e₁
    · refine ⟨(0, 0), hf_eq _ _ ?_ ?_⟩
      · rw [miuraOriFlipAt_apply]; split_ifs with hc
        · exact CreaseSign.eq_flip_of_ne h0
        · exact absurd (by decide : IsIncidentCrease ((0, 0) : Fin 1 × Fin 3) e₀) hc
      · rw [miuraOriFlipAt_apply]; split_ifs with hc
        · exact absurd hc (by decide)
        · exact h1
    · refine ⟨(0, 1), hf_eq _ _ ?_ ?_⟩
      · rw [miuraOriFlipAt_apply]; split_ifs with hc
        · exact CreaseSign.eq_flip_of_ne h0
        · exact absurd (by decide : IsIncidentCrease ((0, 1) : Fin 1 × Fin 3) e₀) hc
      · rw [miuraOriFlipAt_apply]; split_ifs with hc
        · exact CreaseSign.eq_flip_of_ne h1
        · exact absurd (by decide : IsIncidentCrease ((0, 1) : Fin 1 × Fin 3) e₁) hc

/-- Every vertex of `miuraOrigamiFlipGraph α₁ α₂ 1 3` has degree `3`. -/
theorem degree_miuraOrigamiFlipGraph_one_three {R : Type*} [AddCommGroup R] [LinearOrder R]
    (α₁ α₂ : R)
    (f : {g : MVAssignment (StampCrease 1 3) // IsLocallyFlatFoldableMiuraOri α₁ α₂ g}) :
    (miuraOrigamiFlipGraph α₁ α₂ 1 3).degree f = 3 := by
  have huniv : (miuraOrigamiFlipGraph α₁ α₂ 1 3).IsUniversal f := fun g hne ↦ by
    rw [miuraOrigamiFlipGraph_one_three_eq_top]; exact hne
  rw [(SimpleGraph.degree_eq_card_sub_one (miuraOrigamiFlipGraph α₁ α₂ 1 3) f).mpr huniv,
    card_stampCrease_one_three_subtype]

/-- The diameter of `miuraOrigamiFlipGraph α₁ α₂ 1 3` is `1`. -/
theorem diam_miuraOrigamiFlipGraph_one_three {R : Type*} [AddCommGroup R] [LinearOrder R]
    (α₁ α₂ : R) :
    (miuraOrigamiFlipGraph α₁ α₂ 1 3).diam = 1 := by
  have hnt : Nontrivial {g : MVAssignment (StampCrease 1 3) //
      IsLocallyFlatFoldableMiuraOri α₁ α₂ g} := by
    refine ⟨⟨⟨fun _ ↦ .mountain, isLocallyFlatFoldableMiuraOri_one_three α₁ α₂ _⟩,
      ⟨fun _ ↦ .valley, isLocallyFlatFoldableMiuraOri_one_three α₁ α₂ _⟩, fun h ↦ ?_⟩⟩
    have h0 := congrFun (congrArg Subtype.val h) (.vert 0 0)
    simp at h0
  rw [miuraOrigamiFlipGraph_one_three_eq_top, SimpleGraph.diam_top]

private lemma not_adj_standard_neg_standard_one_three :
    ¬ (heightFlipGraph 1 3).Adj (RectGridHeightFn.standard 1 3)
      (-RectGridHeightFn.standard 1 3) := by
  rw [heightFlipGraph_adj]
  rintro ⟨_, v, s, hs⟩
  have h00 := hs (0, 0); have h01 := hs (0, 1); have h02 := hs (0, 2)
  simp only [RectGridHeightFn.neg_apply, RectGridHeightFn.standard_apply] at h00 h01 h02
  rcases v with ⟨vr, vc⟩
  have hvr : vr = 0 := Subsingleton.elim vr 0
  subst hvr
  fin_cases vc
  · have h1 := h01 (by decide); have h2 := h02 (by decide); norm_num at h1 h2; omega
  · have h1 := h00 (by decide); have h2 := h02 (by decide); norm_num at h1 h2; omega
  · have h1 := h00 (by decide); have h2 := h01 (by decide); norm_num at h1 h2; omega

private lemma dist_standard_neg_standard_one_three :
    (heightFlipGraph 1 3).dist (RectGridHeightFn.standard 1 3)
      (-RectGridHeightFn.standard 1 3) = 2 := by
  rw [dist_heightFlipGraph_eq]
  have hdisp : l1MedianDisp (fun v : Fin 1 × Fin 3 ↦
      (-RectGridHeightFn.standard 1 3) v - RectGridHeightFn.standard 1 3 v) = 4 := by
    apply le_antisymm
    · refine (l1MedianDisp_le _ (-2)).trans_eq ?_
      simp only [RectGridHeightFn.neg_apply, RectGridHeightFn.standard_apply]; decide
    · obtain ⟨K, hK⟩ := exists_l1MedianDisp_eq (fun v : Fin 1 × Fin 3 ↦
        (-RectGridHeightFn.standard 1 3) v - RectGridHeightFn.standard 1 3 v)
      rw [hK, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one, Fin.sum_univ_three, RectGridHeightFn.neg_apply,
        RectGridHeightFn.standard_apply]
      norm_num; omega
  rw [hdisp]

/-- The diameter of `Combinatorics.Grid.heightFlipGraph 1 3` is `2`. -/
theorem diam_heightFlipGraph_one_three :
    (heightFlipGraph 1 3).diam = 2 := by
  have hed_le : (heightFlipGraph 1 3).ediam ≤ 2 := by
    rw [SimpleGraph.ediam_le_iff]; intro h h'
    have hconn := heightFlipGraph_connected 1 3 h h'
    rw [← ENat.natCast_toNat (SimpleGraph.edist_ne_top_iff_reachable.mpr hconn)]
    change ((heightFlipGraph 1 3).dist h h' : ℕ∞) ≤ ((2 : ℕ) : ℕ∞)
    rw [ENat.natCast_le_natCast]
    have h2dist := two_mul_dist_heightFlipGraph h h'
    let K : ℤ := h' (0, 1) - h (0, 1)
    have hle_sum := l1MedianDisp_le (fun v : Fin 1 × Fin 3 ↦ h' v - h v) K
    have hsum_le : ∑ v : Fin 1 × Fin 3, ((h' v - h v) - K).natAbs ≤ 4 := by
      have ha1 : (h (0, 1) - h (0, 0)).natAbs = 1 :=
        isHeightFn_iff.mp h.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
      have ha1' : (h' (0, 1) - h' (0, 0)).natAbs = 1 :=
        isHeightFn_iff.mp h'.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
      have ha2 : (h (0, 2) - h (0, 1)).natAbs = 1 :=
        isHeightFn_iff.mp h.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
      have ha2' : (h' (0, 2) - h' (0, 1)).natAbs = 1 :=
        isHeightFn_iff.mp h'.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
      have h0 := h.origin_zero (by omega) (by omega)
      have h0' := h'.origin_zero (by omega) (by omega)
      rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_three]
      dsimp only [Fin.isValue, K]; omega
    omega
  have hed_ne_top : (heightFlipGraph 1 3).ediam ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hed_le (by decide : (2 : ℕ∞) < ⊤))
  have hle : (heightFlipGraph 1 3).diam ≤ 2 := by
    rw [SimpleGraph.diam]; exact ENat.toNat_le_of_le_natCast hed_le
  have hge : 2 ≤ (heightFlipGraph 1 3).diam := by
    rw [← dist_standard_neg_standard_one_three]
    exact SimpleGraph.dist_le_diam hed_ne_top
  omega

/-- The standard height function `(0, 1, 2)` in `Combinatorics.Grid.heightFlipGraph 1 3` has
degree `2` (whereas every vertex in `miuraOrigamiFlipGraph α₁ α₂ 1 3` has degree `3`). -/
theorem degree_heightFlipGraph_one_three_standard :
    (heightFlipGraph 1 3).degree (RectGridHeightFn.standard 1 3) = 2 := by
  let h₀ := RectGridHeightFn.standard 1 3
  let h₁ : RectGridHeightFn 1 3 := ⟨fun v ↦ if v.2.val = 2 then 0 else (v.2.val : ℤ), by
    rw [isHeightFn_iff]; intro u v huv; rw [rectGridGraph_adj_iff_step] at huv
    fin_cases u <;> fin_cases v <;> simp at huv <;> decide, fun _ _ ↦ rfl⟩
  let h₂ : RectGridHeightFn 1 3 := ⟨fun v ↦ if v.2.val = 1 then -1 else 0, by
    rw [isHeightFn_iff]; intro u v huv; rw [rectGridGraph_adj_iff_step] at huv
    fin_cases u <;> fin_cases v <;> simp at huv <;> decide, fun _ _ ↦ rfl⟩
  have hh₁ : ∀ w, h₁ w = if w.2.val = 2 then 0 else (w.2.val : ℤ) := fun _ ↦ rfl
  have hh₂ : ∀ w, h₂ w = if w.2.val = 1 then -1 else 0 := fun _ ↦ rfl
  have h12 : h₁ ≠ h₂ := fun heq ↦ by
    have hval := congrFun (congrArg DFunLike.coe heq) (0, 1)
    change h₁ (0, 1) = h₂ (0, 1) at hval
    rw [hh₁, hh₂] at hval; norm_num at hval
  have hadj1 : (heightFlipGraph 1 3).Adj h₀ h₁ := by
    rw [heightFlipGraph_adj]
    refine ⟨fun heq ↦ by
      have hval : h₀ (0, 2) = h₁ (0, 2) := congrFun (congrArg DFunLike.coe heq) (0, 2)
      rw [hh₁] at hval; simp [h₀] at hval, (0, 2), 0, fun w hw ↦ ?_⟩
    fin_cases w <;> simp [h₀, hh₁] at hw ⊢
  have hadj2 : (heightFlipGraph 1 3).Adj h₀ h₂ := by
    rw [heightFlipGraph_adj]
    refine ⟨fun heq ↦ by
      have hval : h₀ (0, 1) = h₂ (0, 1) := congrFun (congrArg DFunLike.coe heq) (0, 1)
      rw [hh₂] at hval; simp [h₀] at hval, (0, 0), 2, fun w hw ↦ ?_⟩
    fin_cases w <;> simp [h₀, hh₂] at hw ⊢
  have hset : (heightFlipGraph 1 3).neighborFinset h₀ = {h₁, h₂} := by
    ext h
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hadj
      have hne_std : h ≠ h₀ := hadj.ne.symm
      have hne_neg : h ≠ -h₀ := fun heq ↦ not_adj_standard_neg_standard_one_three (heq ▸ hadj)
      have ha1 : (h (0, 1) - h (0, 0)).natAbs = 1 :=
        isHeightFn_iff.mp h.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
      have ha2 : (h (0, 2) - h (0, 1)).natAbs = 1 :=
        isHeightFn_iff.mp h.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
      have h00 : h (0, 0) = 0 := h.origin_zero (by omega) (by omega)
      rcases (by omega : h (0, 1) = 1 ∨ h (0, 1) = -1) with hv1 | hv1 <;>
        rcases (by omega : h (0, 2) = h (0, 1) + 1 ∨ h (0, 2) = h (0, 1) - 1) with hv2 | hv2
      · exfalso; apply hne_std; ext w; fin_cases w <;> simp [h₀, h00, hv1, hv2]
      · left; ext w; fin_cases w <;> simp [hh₁, h00, hv1, hv2]
      · right; ext w; fin_cases w <;> simp [hh₂, h00, hv1, hv2]
      · exfalso; apply hne_neg; ext w; fin_cases w <;> simp [h₀, h00, hv1, hv2]
    · rintro (rfl | rfl)
      exacts [hadj1, hadj2]
  rw [SimpleGraph.degree, hset, Finset.card_pair h12]

/-- **1 × 3 Counterexample**: `miuraOrigamiFlipGraph α₁ α₂ 1 3` (`K₄`, diameter `1`, all degrees
`3`) is not isomorphic to `Combinatorics.Grid.heightFlipGraph 1 3` (`K₄ - e`, diameter `2`,
minimum degree `2`). -/
theorem not_isomorphic_miuraOrigamiFlipGraph_heightFlipGraph_one_three {R : Type*}
    [AddCommGroup R] [LinearOrder R] (α₁ α₂ : R) :
    IsEmpty (miuraOrigamiFlipGraph α₁ α₂ 1 3 ≃g heightFlipGraph 1 3) := by
  refine ⟨fun φ ↦ ?_⟩
  have hne : RectGridHeightFn.standard 1 3 ≠ -RectGridHeightFn.standard 1 3 := fun heq ↦ by
    have hval := congrFun (congrArg DFunLike.coe heq) (0, 1)
    simp at hval
  let u := φ.symm (RectGridHeightFn.standard 1 3)
  let v := φ.symm (-RectGridHeightFn.standard 1 3)
  have hne' : u ≠ v := fun heq ↦ hne (φ.symm.injective heq)
  have hadj' : (miuraOrigamiFlipGraph α₁ α₂ 1 3).Adj u v := by
    rw [miuraOrigamiFlipGraph_one_three_eq_top]; exact hne'
  have hadj := (φ.map_rel_iff).mpr hadj'
  dsimp only [u, v] at hadj
  rw [φ.apply_symm_apply, φ.apply_symm_apply] at hadj
  exact not_adj_standard_neg_standard_one_three hadj

end OneThreeCounterexample

end OrigamiFlatFold
