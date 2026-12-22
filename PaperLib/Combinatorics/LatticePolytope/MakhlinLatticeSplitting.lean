module

public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import PaperLib.Combinatorics.LatticePolytope.MakhlinPolytope
public import PaperLib.Combinatorics.LatticePolytope.SymplecticDyckPath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Makhlin's Lattice Splitting Lemma for Type-B Polytopes

Constructive proof of Makhlin's lattice splitting lemma
(`LatticePolytope.makhlin_lattice_splitting`) for nonnegative integer points in
`LatticePolytope.makhlinPolytope`: any integer vector `q` in `makhlinPolytope n lam` (for a
nonzero weight `lam : Fin n → ℕ` dominating `LatticePolytope.makhlinAtomWeight` at its smallest
positive index `l`, i.e., `ω_l` when `l + 1 < n` and `2 ω_n` otherwise) decomposes as
`q = r + q'` with `r ∈ makhlinPolytope n ν` and `q' ∈ makhlinPolytope n (lam - ν)` under standard
Lean axioms.

## Main declarations

- Doubled integer Dyck sums and bounds: `LatticePolytope.twoSBList`, `LatticePolytope.twoSB`,
  `LatticePolytope.twoSB_def`, `LatticePolytope.twoSBList_append`, `LatticePolytope.twoSB_add`,
  `LatticePolytope.twoSB_eq_two_mul_dyckSumB`, `LatticePolytope.twoMB`,
  `LatticePolytope.twoMB_def`, `LatticePolytope.twoMB_eq_two_mul_dyckBoundB`,
  `LatticePolytope.twoMB_add`, `LatticePolytope.twoMB_le_twoMB`, `LatticePolytope.twoMB_sub`,
  `LatticePolytope.intCast_mem_makhlinPolytope_iff_twoSB_le`.
- Atomic weight peeling and splitting: `LatticePolytope.makhlinFirstPos`,
  `LatticePolytope.makhlinFirstPos_pos`, `LatticePolytope.eq_zero_of_lt_makhlinFirstPos`,
  `LatticePolytope.makhlinAtomWeight`, `LatticePolytope.makhlinAtomWeight_def`,
  `LatticePolytope.makhlinAtomWeight_le_iff`, `LatticePolytope.makhlin_lattice_splitting`,
  `LatticePolytope.makhlin_lattice_splitting_of_ne_single`.
- Concrete rank-2 witness: `LatticePolytope.makhlin_lattice_splitting_fin2_witness`.

## References

* Ghislain Fourier, *Makhlin polytopes are Demazure string polytopes*, arXiv:2608.23431 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace LatticePolytope

/-! ### Doubled Integer Path Sums and Bounds -/

section IntegerBounds

/-- Doubled integer type-B Dyck path sum on a list of cells. -/
def twoSBList {n : ℕ} (q : FFLVIdx n → ℕ) (l : List (FFLVIdx n)) : ℕ :=
  (l.map fun c ↦ dyckDoubleWeightB c * q c).sum

@[simp] theorem twoSBList_nil {n : ℕ} (q : FFLVIdx n → ℕ) : twoSBList q [] = 0 := by
  simp [twoSBList]

@[simp] theorem twoSBList_cons {n : ℕ} (q : FFLVIdx n → ℕ) (c : FFLVIdx n)
    (l : List (FFLVIdx n)) :
    twoSBList q (c :: l) = dyckDoubleWeightB c * q c + twoSBList q l := by
  simp [twoSBList]

/-- Doubled integer type-B Dyck path sum on `p : SymplecticDyckPath n`. -/
def twoSB {n : ℕ} (q : FFLVIdx n → ℕ) (p : SymplecticDyckPath n) : ℕ :=
  twoSBList q p.cells

/-- Definitional characterization of `LatticePolytope.twoSB`. -/
theorem twoSB_def {n : ℕ} (q : FFLVIdx n → ℕ) (p : SymplecticDyckPath n) :
    twoSB q p = (p.cells.map fun c ↦ dyckDoubleWeightB c * q c).sum := by rfl

@[simp] theorem twoSB_zero {n : ℕ} (p : SymplecticDyckPath n) : twoSB 0 p = 0 := by
  simp [twoSB, twoSBList]

/-- Additivity of `LatticePolytope.twoSBList` under list concatenation. -/
theorem twoSBList_append {n : ℕ} (q : FFLVIdx n → ℕ) (l₁ l₂ : List (FFLVIdx n)) :
    twoSBList q (l₁ ++ l₂) = twoSBList q l₁ + twoSBList q l₂ := by
  simp [twoSBList, List.map_append, List.sum_append]

/-- Additivity of `LatticePolytope.twoSB` in the vector argument. -/
theorem twoSB_add {n : ℕ} (r q' : FFLVIdx n → ℕ) (p : SymplecticDyckPath n) :
    twoSB (r + q') p = twoSB r p + twoSB q' p := by
  simp only [twoSB, twoSBList]
  induction p.cells with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hmul : dyckDoubleWeightB a * (r + q') a =
        dyckDoubleWeightB a * r a + dyckDoubleWeightB a * q' a := Nat.mul_add _ _ _
    omega

/-- Real-cast identity `twoSB q p = 2 * dyckSumB p q`. -/
theorem twoSB_eq_two_mul_dyckSumB {n : ℕ} (q : FFLVIdx n → ℕ) (p : SymplecticDyckPath n) :
    (twoSB q p : ℝ) = 2 * dyckSumB p (fun c ↦ (q c : ℝ)) := by
  simp only [twoSB, twoSBList, dyckSumB_def]
  induction p.cells with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
    rw [ih, mul_add, ← mul_assoc, two_mul_dyckWeightB]

/-- Doubled integer type-B Dyck path upper bound associated to `lam : Fin n → ℕ`. -/
def twoMB {n : ℕ} (lam : Fin n → ℕ) (p : SymplecticDyckPath n) : ℕ :=
  let i := p.startRow
  let endCell := p.endCell
  if (endCell.row : ℕ) = endCell.col ∧ (endCell.row : ℕ) + 1 < n then
    2 * ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ) ∧ (k : ℕ) ≤ endCell.row), lam k
  else
    2 * (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ) ∧ (k : ℕ) + 1 < n), lam k) +
      if h : 0 < n then lam ⟨n - 1, Nat.sub_lt h one_pos⟩ else 0

/-- Definitional characterization of `LatticePolytope.twoMB`. -/
theorem twoMB_def {n : ℕ} (lam : Fin n → ℕ) (p : SymplecticDyckPath n) :
    twoMB lam p =
      let i := p.startRow
      let endCell := p.endCell
      if (endCell.row : ℕ) = endCell.col ∧ (endCell.row : ℕ) + 1 < n then
        2 * ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ) ∧ (k : ℕ) ≤ endCell.row),
          lam k
      else
        2 * (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ) ∧ (k : ℕ) + 1 < n),
          lam k) +
          if h : 0 < n then lam ⟨n - 1, Nat.sub_lt h one_pos⟩ else 0 := by rfl

@[simp] theorem twoMB_zero {n : ℕ} (p : SymplecticDyckPath n) : twoMB 0 p = 0 := by
  simp [twoMB]

/-- Real-cast identity `twoMB lam p = 2 * dyckBoundB lam p`. -/
theorem twoMB_eq_two_mul_dyckBoundB {n : ℕ} (lam : Fin n → ℕ) (p : SymplecticDyckPath n) :
    (twoMB lam p : ℝ) = 2 * dyckBoundB (fun k ↦ (lam k : ℝ)) p := by
  simp only [twoMB, dyckBoundB_def]
  split_ifs with hcond hn <;> push_cast <;> ring

/-- Additivity of `LatticePolytope.twoMB` in the weight argument. -/
theorem twoMB_add {n : ℕ} (μ₁ μ₂ : Fin n → ℕ) (p : SymplecticDyckPath n) :
    twoMB (μ₁ + μ₂) p = twoMB μ₁ p + twoMB μ₂ p := by
  simp only [twoMB, Pi.add_apply]
  split_ifs <;> rw [Finset.sum_add_distrib] <;> ring

/-- Monotonicity of `LatticePolytope.twoMB` with respect to componentwise weight domination. -/
theorem twoMB_le_twoMB {n : ℕ} {μ₁ μ₂ : Fin n → ℕ} (h : ∀ k, μ₁ k ≤ μ₂ k)
    (p : SymplecticDyckPath n) : twoMB μ₁ p ≤ twoMB μ₂ p := by
  simp only [twoMB]
  split_ifs
  · exact Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun k _ ↦ h k)
  · exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun k _ ↦ h k)) (h _)
  · exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun k _ ↦ h k)) le_rfl

/-- Subtractivity of `LatticePolytope.twoMB` when `ν ≤ lam` componentwise. -/
theorem twoMB_sub {n : ℕ} {lam ν : Fin n → ℕ} (h : ∀ k, ν k ≤ lam k)
    (p : SymplecticDyckPath n) : twoMB (lam - ν) p = twoMB lam p - twoMB ν p := by
  have heq : (lam - ν) + ν = lam := funext fun k ↦ Nat.sub_add_cancel (h k)
  have hadd : twoMB lam p = twoMB (lam - ν) p + twoMB ν p := by
    conv_lhs => rw [← heq]
    exact twoMB_add (lam - ν) ν p
  omega

/-- Membership of a nonnegative integer vector in `makhlinPolytope` reduces to `twoSB ≤ twoMB`. -/
theorem intCast_mem_makhlinPolytope_iff_twoSB_le {n : ℕ} (q : FFLVIdx n → ℕ)
    (lam : Fin n → ℕ) :
    intCast (fun c ↦ (q c : ℤ)) ∈ makhlinPolytope n (fun i ↦ (lam i : ℝ)) ↔
      ∀ p : SymplecticDyckPath n, twoSB q p ≤ twoMB lam p := by
  have hcast : intCast (fun c ↦ (q c : ℤ)) = fun c ↦ (q c : ℝ) :=
    funext fun c ↦ by simp [intCast_apply]
  rw [mem_makhlinPolytope_iff, hcast]
  constructor
  · intro h p
    exact Nat.cast_le.mp <| by
      have hR := h.2 p
      rw [twoSB_eq_two_mul_dyckSumB, twoMB_eq_two_mul_dyckBoundB]; linarith
  · refine fun h ↦ ⟨fun c ↦ Nat.cast_nonneg _, fun p ↦ ?_⟩
    have h2 : (2 : ℝ) * dyckSumB p (fun c ↦ (q c : ℝ)) ≤
        2 * dyckBoundB (fun i ↦ (lam i : ℝ)) p := by
      rw [← twoSB_eq_two_mul_dyckSumB, ← twoMB_eq_two_mul_dyckBoundB]
      exact Nat.cast_le.mpr (h p)
    linarith

end IntegerBounds

/-! ### Atomic Weight Peeling and Lattice Splitting -/

section LatticeSplitting

/-- Minimum coordinate `l : Fin n` where `0 < lam l`. -/
def makhlinFirstPos {n : ℕ} (lam : Fin n → ℕ) (hlam : ∃ i, 0 < lam i) : Fin n :=
  (Finset.univ.filter fun i ↦ 0 < lam i).min'
    (let ⟨i, hi⟩ := hlam; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

/-- `0 < lam (makhlinFirstPos lam hlam)`. -/
theorem makhlinFirstPos_pos {n : ℕ} (lam : Fin n → ℕ) (hlam : ∃ i, 0 < lam i) :
    0 < lam (makhlinFirstPos lam hlam) := by
  rw [makhlinFirstPos]
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun i ↦ 0 < lam i) _)).2

/-- `lam k = 0` for all `k` strictly below `makhlinFirstPos lam hlam`. -/
theorem eq_zero_of_lt_makhlinFirstPos {n : ℕ} (lam : Fin n → ℕ) (hlam : ∃ i, 0 < lam i)
    {k : Fin n} (hk : (k : ℕ) < makhlinFirstPos lam hlam) : lam k = 0 := by
  by_contra h0
  have hmem : k ∈ Finset.univ.filter fun i ↦ 0 < lam i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, Nat.pos_of_ne_zero h0⟩
  have hle : makhlinFirstPos lam hlam ≤ k := Finset.min'_le _ _ hmem
  exact Nat.not_lt.mpr (Fin.le_def.mp hle) hk

/-- Atomic fundamental weight (or `2 * ω_n` when supported at the last node) peeled off in
Makhlin's lattice splitting lemma. -/
def makhlinAtomWeight {n : ℕ} (hn : 0 < n) (lam : Fin n → ℕ) (hlam : ∃ i, 0 < lam i) :
    Fin n → ℕ :=
  let l := makhlinFirstPos lam hlam
  if (l : ℕ) + 1 < n then Pi.single l 1 else Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ 2

/-- Definitional characterization of `LatticePolytope.makhlinAtomWeight`. -/
theorem makhlinAtomWeight_def {n : ℕ} (hn : 0 < n) (lam : Fin n → ℕ) (hlam : ∃ i, 0 < lam i) :
    makhlinAtomWeight hn lam hlam =
      let l := makhlinFirstPos lam hlam
      if (l : ℕ) + 1 < n then Pi.single l 1
      else Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ 2 := by rfl

/-- Componentwise domination `makhlinAtomWeight ≤ lam` holds iff `lam` is not the last
fundamental weight `Pi.single ⟨n - 1, _⟩ 1`. -/
theorem makhlinAtomWeight_le_iff {n : ℕ} (hn : 0 < n) (lam : Fin n → ℕ) (hlam : ∃ i, 0 < lam i) :
    (∀ k, makhlinAtomWeight hn lam hlam k ≤ lam k) ↔
      lam ≠ Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ 1 := by
  let l := makhlinFirstPos lam hlam
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn one_pos⟩
  constructor
  · intro hle hEq
    have hl_pos : 0 < lam l := makhlinFirstPos_pos lam hlam
    have hl_eq : l = last := by
      by_contra hne
      rw [hEq, Pi.single_eq_of_ne hne] at hl_pos
      exact Nat.lt_irrefl 0 hl_pos
    have hnot : ¬ ((l : ℕ) + 1 < n) := by rw [hl_eq]; simp [last]; omega
    have h2 := hle last
    rw [makhlinAtomWeight_def] at h2
    dsimp only at h2
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot), Pi.single_eq_same, hEq,
      Pi.single_eq_same] at h2
    omega
  · intro hne k
    rw [makhlinAtomWeight_def]
    dsimp only
    split_ifs with hl
    · by_cases hk : k = l
      · subst hk; rw [Pi.single_eq_same]; exact makhlinFirstPos_pos lam hlam
      · rw [Pi.single_eq_of_ne hk]; exact Nat.zero_le _
    · have hl_eq : l = last := Fin.ext (by have := l.isLt; simp [last]; omega)
      by_cases hk : k = last
      · subst hk; rw [Pi.single_eq_same]
        have hpos : 0 < lam last := hl_eq ▸ makhlinFirstPos_pos lam hlam
        have hlam_eq : ∀ j : Fin n, j ≠ last → lam j = 0 := fun j hj ↦
          eq_zero_of_lt_makhlinFirstPos lam hlam (by
            change (j : ℕ) < (l : ℕ); rw [hl_eq]
            have := j.isLt; have : (j : ℕ) ≠ n - 1 := fun h ↦ hj (Fin.ext (by simp [last, h]))
            simp [last]; omega)
        by_contra hlt; have h1 : lam last = 1 := by omega
        apply hne; funext j
        by_cases hj : j = last
        · subst hj; dsimp only [last]; rw [Pi.single_eq_same]; exact h1
        · rw [Pi.single_eq_of_ne hj, hlam_eq j hj]
      · rw [Pi.single_eq_of_ne hk]; exact Nat.zero_le _

private lemma pairwise_rel_or_symm {α : Type*} {R : α → α → Prop} {l : List α}
    (hl : l.Pairwise R) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    R x y ∨ R y x := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp hx with rfl | hxa <;> rcases List.mem_cons.mp hy with rfl | hya
    · exact absurd rfl hne
    · exact Or.inl (hl.1 y hya)
    · exact Or.inr (hl.1 x hxa)
    · exact ih hl.2 hxa hya

private lemma twoSBList_eq_zero_of_forall {n : ℕ} (q : FFLVIdx n → ℕ) {l : List (FFLVIdx n)}
    (h : ∀ d ∈ l, q d = 0) : twoSBList q l = 0 := by
  rw [twoSBList]; exact List.sum_eq_zero fun y hy ↦ by
    rcases List.mem_map.mp hy with ⟨d, hd, rfl⟩; simp [h d hd]

private lemma twoSBList_single_of_zero_other {n : ℕ} (r : FFLVIdx n → ℕ) :
    ∀ {l : List (FFLVIdx n)} {c : FFLVIdx n}, l.Nodup → c ∈ l →
      (∀ d ∈ l, d ≠ c → dyckDoubleWeightB d * r d = 0) →
      twoSBList r l = dyckDoubleWeightB c * r c
  | [], _, _, hmem, _ => by cases hmem
  | x :: xs, c, hnodup, hmem, hzero => by
    simp only [twoSBList_cons]
    rcases List.mem_cons.mp hmem with rfl | hxmem
    · have hrest : twoSBList r xs = 0 := by
        rw [twoSBList]; exact List.sum_eq_zero fun y hy ↦ by
          rcases List.mem_map.mp hy with ⟨d, hd, rfl⟩
          exact hzero d (List.mem_cons_of_mem c hd)
            fun h ↦ (List.nodup_cons.mp hnodup).1 (h ▸ hd)
      omega
    · have hx0 := hzero x List.mem_cons_self
        fun h ↦ (List.nodup_cons.mp hnodup).1 (h ▸ hxmem)
      have ih := twoSBList_single_of_zero_other r (List.nodup_cons.mp hnodup).2 hxmem
        fun d hd hne ↦ hzero d (List.mem_cons_of_mem x hd) hne
      omega

private lemma twoSBList_mono {n : ℕ} {r q : FFLVIdx n → ℕ} (h : ∀ d, r d ≤ q d) :
    ∀ l : List (FFLVIdx n), twoSBList r l ≤ twoSBList q l
  | [] => by simp
  | x :: xs => by
    simp only [twoSBList_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h x)) (twoSBList_mono h xs)

private lemma twoSBList_le_filter_of_zero {n : ℕ} (q : FFLVIdx n → ℕ) (P : FFLVIdx n → Bool) :
    ∀ l : List (FFLVIdx n), (∀ d ∈ l, P d = false → q d = 0) →
      twoSBList q l ≤ twoSBList q (l.filter P)
  | [], _ => by simp
  | x :: xs, hzero => by
    have ih := twoSBList_le_filter_of_zero q P xs fun d hd hPd ↦
      hzero d (List.mem_cons_of_mem x hd) hPd
    cases hPx : P x with
    | true =>
      rw [List.filter_cons_of_pos hPx, twoSBList_cons]; exact Nat.add_le_add_left ih _
    | false =>
      rw [List.filter_cons_of_neg (by simp [hPx]), twoSBList_cons,
        hzero x List.mem_cons_self hPx, mul_zero, zero_add]
      exact ih

private lemma chain_crosses_rect {n : ℕ} (l : ℕ) :
    ∀ {L : List (FFLVIdx n)} (hL : L ≠ []), L.IsChain DyckStep →
      ((L.head hL).row : ℕ) ≤ l → l ≤ (L.getLast hL).col →
      ∃ c ∈ L, (c.row : ℕ) ≤ l ∧ l ≤ (c.col : ℕ)
  | [], hL, _, _, _ => absurd rfl hL
  | [c], _, _, hr, hc => ⟨c, List.mem_singleton_self c, hr, hc⟩
  | c₁ :: c₂ :: xs, _, hchain, hr, hc => by
    by_cases hcol : l ≤ (c₁.col : ℕ)
    · exact ⟨c₁, List.mem_cons_self, hr, hcol⟩
    · have hc₁_le : (c₁.row : ℕ) ≤ c₁.col := c₁.row_le_col
      have hstep : DyckStep c₁ c₂ := (List.isChain_cons_cons.mp hchain).1
      have hchain' : (c₂ :: xs).IsChain DyckStep := (List.isChain_cons_cons.mp hchain).2
      have hne' : c₂ :: xs ≠ [] := List.cons_ne_nil c₂ xs
      have hc' : l ≤ ((c₂ :: xs).getLast hne').col := by
        simpa [List.getLast_cons hne'] using hc
      have hr' : (c₂.row : ℕ) ≤ l := by
        rw [dyckStep_iff] at hstep
        rcases hstep with ⟨hr2, hc2⟩ | ⟨hr2, hc2⟩
        · omega
        · have := c₂.row_le_col; omega
      rcases chain_crosses_rect l hne' hchain' hr' hc' with ⟨c, hcmem, hcr, hcc⟩
      exact ⟨c, List.mem_cons_of_mem c₁ hcmem, hcr, hcc⟩

private lemma twoMB_atom_eq_ite {n : ℕ} (hn : 0 < n) (lam : Fin n → ℕ) (hlam : ∃ i, 0 < lam i)
    (p : SymplecticDyckPath n) :
    twoMB (makhlinAtomWeight hn lam hlam) p =
      if (∃ c ∈ p.cells, (c.row : ℕ) ≤ (makhlinFirstPos lam hlam : ℕ) ∧
          (makhlinFirstPos lam hlam : ℕ) ≤ c.col) then 2 else 0 := by
  let l := makhlinFirstPos lam hlam
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn one_pos⟩
  have hsingle_sum : ∀ (S : Finset (Fin n)) (a : Fin n) (v : ℕ),
      ∑ k ∈ S, Pi.single a v k = if a ∈ S then v else 0 := fun S a v ↦ by
    split_ifs with ha
    · rw [Finset.sum_eq_single a (fun b _ hba ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℕ) hba v)
        (fun hna ↦ absurd ha hna), Pi.single_eq_same]
    · exact Finset.sum_eq_zero fun b hb ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℕ)
        (fun h : b = a ↦ ha (h ▸ hb)) v
  have hν_lt : (l : ℕ) + 1 < n → makhlinAtomWeight hn lam hlam = Pi.single l 1 := fun hl ↦ by
    rw [makhlinAtomWeight_def]; exact ite_eq_left_iff.mpr (fun hp ↦ absurd hl hp)
  have hν_ge : ¬ ((l : ℕ) + 1 < n) → makhlinAtomWeight hn lam hlam = Pi.single last 2 :=
    fun hl ↦ by rw [makhlinAtomWeight_def]; exact ite_eq_right_iff.mpr (fun hp ↦ absurd hp hl)
  by_cases hex : ∃ c ∈ p.cells, (c.row : ℕ) ≤ (l : ℕ) ∧ (l : ℕ) ≤ c.col
  · rw [ite_eq_left_iff.mpr (fun hp ↦ absurd hex hp)]
    rcases hex with ⟨c, hcmem, hcr, hcc⟩
    have hbd := p.coord_bounds hcmem
    have hstart : p.startRow ≤ (l : ℕ) := by
      rw [SymplecticDyckPath.startRow_def]; exact hbd.1.trans hcr
    have hend : (l : ℕ) ≤ p.endCell.col := hcc.trans hbd.2.2.2
    rw [twoMB_def]; dsimp only
    by_cases hl : (l : ℕ) + 1 < n
    · rw [hν_lt hl]
      split_ifs with hcond
      · have hmem : l ∈ Finset.univ.filter (fun k : Fin n ↦
            p.startRow ≤ (k : ℕ) ∧ (k : ℕ) ≤ p.endCell.row) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hstart, hcond.1 ▸ hend⟩
        rw [hsingle_sum, ite_eq_left_iff.mpr (fun hp ↦ absurd hmem hp)]
      · have hmem : l ∈ Finset.univ.filter (fun k : Fin n ↦
            p.startRow ≤ (k : ℕ) ∧ (k : ℕ) + 1 < n) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hstart, hl⟩
        have hl_ne : l ≠ last := fun h ↦ by rw [h] at hl; simp [last] at hl; omega
        rw [hsingle_sum, ite_eq_left_iff.mpr (fun hp ↦ absurd hmem hp),
          Pi.single_eq_of_ne hl_ne.symm]
        norm_num
    · have hl_eq : l = last := Fin.ext (by have := l.isLt; simp [last]; omega)
      have hnot_cond : ¬ ((p.endCell.row : ℕ) = p.endCell.col ∧ (p.endCell.row : ℕ) + 1 < n) := by
        rintro ⟨h1, h2⟩; have : (l : ℕ) ≤ p.endCell.row := h1 ▸ hend; omega
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot_cond), hν_ge hl, hsingle_sum]
      split_ifs with hmem
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, last] at hmem; omega
      · rw [Pi.single_eq_same]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hex)]
    have hdisj : (l : ℕ) < p.startRow ∨ (p.endCell.col : ℕ) < l := by
      by_contra hnot; push Not at hnot
      have h1 : (p.cells.head p.nonempty).row ≤ (l : ℕ) := by
        rw [← SymplecticDyckPath.startCell_def, ← SymplecticDyckPath.startRow_def]; exact hnot.1
      have h2 : (l : ℕ) ≤ (p.cells.getLast p.nonempty).col := by
        rw [← SymplecticDyckPath.endCell_def]; exact hnot.2
      exact hex (chain_crosses_rect (l : ℕ) p.nonempty p.isChain h1 h2)
    have hcond_of_lt : (p.endCell.col : ℕ) < l →
        (p.endCell.row : ℕ) = p.endCell.col ∧ (p.endCell.row : ℕ) + 1 < n := fun hlt ↦ by
      have hrle : (p.endCell.row : ℕ) ≤ p.endCell.col := p.endCell.row_le_col
      have hshort : ¬ p.endCell.isShortDiag := by
        rw [FFLVIdx.isShortDiag_iff]; have := l.isLt; omega
      rw [SymplecticDyckPath.endCell_def] at hshort ⊢
      exact ⟨p.end_cond.resolve_right hshort, by
        rw [← SymplecticDyckPath.endCell_def]; omega⟩
    rw [twoMB_def]; dsimp only
    by_cases hl : (l : ℕ) + 1 < n
    · rw [hν_lt hl]
      rcases hdisj with hlt | hlt
      · split_ifs with hcond
        · have hna : l ∉ Finset.univ.filter (fun k : Fin n ↦
              p.startRow ≤ (k : ℕ) ∧ (k : ℕ) ≤ p.endCell.row) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hsingle_sum, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hna)]
        · have hna : l ∉ Finset.univ.filter (fun k : Fin n ↦
              p.startRow ≤ (k : ℕ) ∧ (k : ℕ) + 1 < n) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have hl_ne : l ≠ last := fun h ↦ by rw [h] at hl; simp [last] at hl; omega
          rw [hsingle_sum, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hna),
            Pi.single_eq_of_ne hl_ne.symm]
          norm_num
      · rw [ite_eq_left_iff.mpr (fun hp ↦ absurd (hcond_of_lt hlt) hp)]
        have hna : l ∉ Finset.univ.filter (fun k : Fin n ↦
            p.startRow ≤ (k : ℕ) ∧ (k : ℕ) ≤ p.endCell.row) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := p.endCell.row_le_col; omega
        rw [hsingle_sum, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hna)]
    · have hl_eq : l = last := Fin.ext (by have := l.isLt; simp [last]; omega)
      rcases hdisj with hlt | hlt
      · have := p.startCell.row_lt; rw [SymplecticDyckPath.startRow_def] at hlt; omega
      · rw [ite_eq_left_iff.mpr (fun hp ↦ absurd (hcond_of_lt hlt) hp), hν_ge hl, hsingle_sum,
          ite_eq_right_iff.mpr]
        intro hmem; simp only [Finset.mem_filter, Finset.mem_univ, true_and, last] at hmem
        have := p.endCell.row_le_col; omega

private lemma twoMB_eq_of_startRow_le {n : ℕ} (lam : Fin n → ℕ) (hlam : ∃ i, 0 < lam i)
    {p₁ p₂ : SymplecticDyckPath n} (hend : p₁.endCell = p₂.endCell)
    (hs₁ : p₁.startRow ≤ (makhlinFirstPos lam hlam : ℕ))
    (hs₂ : p₂.startRow ≤ (makhlinFirstPos lam hlam : ℕ)) :
    twoMB lam p₁ = twoMB lam p₂ := by
  let l := makhlinFirstPos lam hlam
  have hzero : ∀ k : Fin n, (k : ℕ) < l → lam k = 0 :=
    fun k hk ↦ eq_zero_of_lt_makhlinFirstPos lam hlam hk
  have hsum_eq : ∀ P : Fin n → Prop, [DecidablePred P] →
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ p₁.startRow ≤ (k : ℕ) ∧ P k), lam k =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ p₂.startRow ≤ (k : ℕ) ∧ P k), lam k := by
    intro P _
    have hsplit : ∀ s : ℕ, s ≤ (l : ℕ) →
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ s ≤ (k : ℕ) ∧ P k), lam k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (l : ℕ) ≤ (k : ℕ) ∧ P k), lam k := by
      intro s hs
      symm
      refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnk ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨hs.trans hk.1, hk.2⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hk hnk
        exact hzero k (lt_of_not_ge fun hge ↦ hnk hge hk.2)
    rw [hsplit p₁.startRow hs₁, hsplit p₂.startRow hs₂]
  simp only [twoMB, hend]
  split_ifs
  · rw [hsum_eq (fun k ↦ (k : ℕ) ≤ p₂.endCell.row)]
  · rw [hsum_eq (fun k ↦ (k : ℕ) + 1 < n)]
  · rw [hsum_eq (fun k ↦ (k : ℕ) + 1 < n)]

private lemma twoMB_sub_le_of_startRow_gt {n : ℕ} {lam ν : Fin n → ℕ}
    {p₁ p₂ : SymplecticDyckPath n} (hend : p₁.endCell = p₂.endCell)
    (hs : p₂.startRow ≤ p₁.startRow) (hvanish : ∀ k : Fin n, p₁.startRow ≤ (k : ℕ) → ν k = 0) :
    twoMB lam p₁ ≤ twoMB (lam - ν) p₂ := by
  have hlam_eq : ∀ k : Fin n, p₁.startRow ≤ (k : ℕ) → lam k = (lam - ν) k := fun k hk ↦ by
    simp [Pi.sub_apply, hvanish k hk]
  have hsum_sub : ∀ P : Fin n → Prop, [DecidablePred P] →
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ p₁.startRow ≤ (k : ℕ) ∧ P k), lam k ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ p₂.startRow ≤ (k : ℕ) ∧ P k), (lam - ν) k := by
    intro P _
    calc
      _ = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ p₁.startRow ≤ (k : ℕ) ∧ P k),
          (lam - ν) k := Finset.sum_congr rfl fun k hk ↦ hlam_eq k (Finset.mem_filter.mp hk).2.1
      _ ≤ _ := Finset.sum_le_sum_of_subset fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨hs.trans hk.1, hk.2⟩
  simp only [twoMB, hend]
  split_ifs with hcond hn
  · exact Nat.mul_le_mul_left 2 (hsum_sub (fun k ↦ (k : ℕ) ≤ p₂.endCell.row))
  · have hsum := hsum_sub (fun k ↦ (k : ℕ) + 1 < n)
    have hlast : lam ⟨n - 1, Nat.sub_lt hn one_pos⟩ =
        (lam - ν) ⟨n - 1, Nat.sub_lt hn one_pos⟩ :=
      hlam_eq ⟨n - 1, Nat.sub_lt hn one_pos⟩ (by
        have := p₁.startCell.row_lt; rw [SymplecticDyckPath.startRow_def]; dsimp; omega)
    omega
  · have := p₁.startCell.rank_pos; omega

private lemma list_split_first {α : Type*} (P : α → Prop) :
    ∀ {l : List α}, (∃ x ∈ l, P x) →
      ∃ (pref : List α) (c : α) (suf : List α),
        l = pref ++ c :: suf ∧ P c ∧ ∀ d ∈ pref, ¬ P d
  | [], ⟨_, h, _⟩ => by cases h
  | x :: xs, hex => by
    classical
    by_cases hx : P x
    · exact ⟨[], x, xs, rfl, hx, fun _ h ↦ by cases h⟩
    · have hex' : ∃ y ∈ xs, P y := by
        rcases hex with ⟨y, hy, hyP⟩
        rcases List.mem_cons.mp hy with rfl | hys
        · exact absurd hyP hx
        · exact ⟨y, hys, hyP⟩
      rcases list_split_first P hex' with ⟨pref, c, suf, hxs, hcP, hpref⟩
      exact ⟨x :: pref, c, suf, by rw [hxs]; rfl, hcP, fun d hd ↦ by
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hx
        · exact hpref d hd'⟩

private lemma mem_le_twoSBList {n : ℕ} (q : FFLVIdx n → ℕ) {l : List (FFLVIdx n)}
    {c : FFLVIdx n} (hc : c ∈ l) : dyckDoubleWeightB c * q c ≤ twoSBList q l := by
  induction l with
  | nil => cases hc
  | cons a as ih =>
    simp only [twoSBList_cons]
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact Nat.le_add_right _ _
    · exact (ih hmem).trans (Nat.le_add_left _ _)

private lemma exists_corner_chain {n : ℕ} (a r b : ℕ) (ha : a ≤ r) (hrb : r ≤ b)
    (hrn : r < n) (hsum : r + b ≤ 2 * n - 2) (hbcol : b < 2 * n - 1) :
    ∃ L : List (FFLVIdx n), ∃ hne : L ≠ [],
      L.IsChain DyckStep ∧
      ((L.head hne).row : ℕ) = a ∧ ((L.head hne).col : ℕ) = a ∧
      ((L.getLast hne).row : ℕ) = r ∧ ((L.getLast hne).col : ℕ) = b ∧
      ∀ c : FFLVIdx n, (c.row : ℕ) = a → a ≤ (c.col : ℕ) → (c.col : ℕ) ≤ b → c ∈ L.dropLast ∨
        c = L.getLast hne := by
  have han : a < n := lt_of_le_of_lt ha hrn
  have h1sum : a + (a + (b - a)) ≤ 2 * n - 2 := by omega
  set h1 := horizRun n a a (b - a) han le_rfl h1sum
  set v1 := vertRun n a (r - a) b (by omega) (by omega) (by omega) hbcol
  have h1_ne := horizRun_ne_nil n a a (b - a) han le_rfl h1sum
  have v1_ne := vertRun_ne_nil n a (r - a) b (by omega) (by omega) (by omega) hbcol
  have h1_last := horizRun_getLast n a a (b - a) han le_rfl h1sum
  have h1_head := horizRun_head n a a (b - a) han le_rfl h1sum
  have v1_head := vertRun_head n a (r - a) b (by omega) (by omega) (by omega) hbcol
  have v1_last := vertRun_getLast n a (r - a) b (by omega) (by omega) (by omega) hbcol
  have heq_hv : h1.getLast h1_ne = v1.head v1_ne :=
    FFLVIdx.ext (by rw [h1_last.1, v1_head.1]) (Fin.ext (by rw [h1_last.2, v1_head.2]; omega))
  set cells := h1 ++ v1.tail
  have hne := splice_ne_nil (l₂ := v1) h1_ne
  have hhead : cells.head hne = h1.head h1_ne := splice_head h1_ne
  have hlast : cells.getLast hne = v1.getLast v1_ne := splice_getLast h1_ne v1_ne heq_hv
  refine ⟨cells, hne, isChain_splice h1_ne v1_ne (horizRun_isChain _ _ _ _ _ _ _)
    (vertRun_isChain _ _ _ _ _ _ _ _) heq_hv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hhead, h1_head]
  · rw [hhead, h1_head]
  · rw [hlast, v1_last.1]; omega
  · rw [hlast, v1_last.2]
  · intro c hcr hc1 hc2
    have hcmem : c ∈ cells :=
      List.mem_append_left _ (mem_horizRun _ _ _ _ _ _ _ c ⟨hcr, hc1, by omega⟩)
    have hdl : cells = cells.dropLast ++ [cells.getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    rcases List.mem_append.mp (hdl ▸ hcmem) with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.mp h)

private lemma exists_splice_suffix_path {n : ℕ} (p : SymplecticDyckPath n)
    (pref : List (FFLVIdx n)) (c : FFLVIdx n) (suf : List (FFLVIdx n))
    (hcells : p.cells = pref ++ c :: suf) (hv : List (FFLVIdx n)) (hv_ne : hv ≠ [])
    (hv_chain : hv.IsChain DyckStep)
    (hv_diag : ((hv.head hv_ne).row : ℕ) = (hv.head hv_ne).col)
    (hv_last : hv.getLast hv_ne = c) :
    ∃ p' : SymplecticDyckPath n,
      p'.cells = hv.dropLast ++ (c :: suf) ∧
      p'.startRow = (hv.head hv_ne).row ∧
      p'.endCell = p.endCell := by
  have hsuf_chain : (c :: suf).IsChain DyckStep := by
    have hc := p.isChain; rw [hcells] at hc; exact (List.isChain_split.mp hc).2
  have heq_vc : hv.getLast hv_ne = (c :: suf).head (List.cons_ne_nil c suf) := by
    rw [hv_last, List.head_cons]
  have hend_eq : (c :: suf).getLast (List.cons_ne_nil c suf) = p.endCell := by
    rw [SymplecticDyckPath.endCell_def]
    apply Option.some.inj
    rw [← List.getLast?_eq_some_getLast (List.cons_ne_nil c suf),
      ← List.getLast?_eq_some_getLast p.nonempty, hcells, List.getLast?_append,
      List.getLast?_eq_some_getLast (List.cons_ne_nil c suf), Option.some_or]
  set cells' := hv ++ (c :: suf).tail
  have hne' := splice_ne_nil (l₂ := c :: suf) hv_ne
  have hhead' : cells'.head hne' = hv.head hv_ne := splice_head hv_ne
  have hlast' : cells'.getLast hne' = (c :: suf).getLast (List.cons_ne_nil c suf) :=
    splice_getLast hv_ne (List.cons_ne_nil c suf) heq_vc
  refine ⟨⟨cells', hne', by rw [hhead', hv_diag],
      isChain_splice hv_ne (List.cons_ne_nil c suf) hv_chain hsuf_chain heq_vc,
      by rw [hlast', hend_eq, SymplecticDyckPath.endCell_def]; exact p.end_cond⟩,
    ?_, ?_, ?_⟩
  · have hdl : hv = hv.dropLast ++ [hv.getLast hv_ne] := (List.dropLast_append_getLast hv_ne).symm
    dsimp only [cells']
    conv_lhs => rw [hdl, List.append_assoc, List.singleton_append, heq_vc]
    rfl
  · rw [SymplecticDyckPath.startRow_def, SymplecticDyckPath.startCell_def]
    exact congrArg (fun x ↦ (x.row : ℕ)) hhead'
  · rw [SymplecticDyckPath.endCell_def]; exact hlast'.trans hend_eq

/-- Constructive proof of Makhlin's lattice splitting lemma: for `n > 0`, a nonzero weight
`lam : Fin n → ℕ` with minimum positive index `l` dominating the atomic weight `ν` (`ν = ω_l`
if `l + 1 < n`, else `2 ω_n`), any integer point `q` in `makhlinPolytope n lam` splits as
`q = r + q'` with `r ∈ makhlinPolytope n ν` and `q' ∈ makhlinPolytope n (lam - ν)`. -/
theorem makhlin_lattice_splitting {n : ℕ} (hn : 0 < n) (lam : Fin n → ℕ)
    (hlam : ∃ i, 0 < lam i) (hν : ∀ k, makhlinAtomWeight hn lam hlam k ≤ lam k)
    (q : FFLVIdx n → ℕ)
    (hq : intCast (fun c ↦ (q c : ℤ)) ∈ makhlinPolytope n (fun i ↦ (lam i : ℝ))) :
    ∃ r q' : FFLVIdx n → ℕ,
      q = r + q' ∧
      intCast (fun c ↦ (r c : ℤ)) ∈
        makhlinPolytope n (fun i ↦ (makhlinAtomWeight hn lam hlam i : ℝ)) ∧
      intCast (fun c ↦ (q' c : ℤ)) ∈
        makhlinPolytope n (fun i ↦ ((lam i - makhlinAtomWeight hn lam hlam i : ℕ) : ℝ)) := by
  let _instFintype : Fintype (SymplecticDyckPath n) :=
    @Fintype.ofFinite _ (SymplecticDyckPath.finite n)
  let l := makhlinFirstPos lam hlam
  let ν := makhlinAtomWeight hn lam hlam
  have hq_le : ∀ p : SymplecticDyckPath n, twoSB q p ≤ twoMB lam p :=
    (intCast_mem_makhlinPolytope_iff_twoSB_le q lam).mp hq
  let Rl : Finset (FFLVIdx n) :=
    Finset.univ.filter fun c ↦ (c.row : ℕ) ≤ (l : ℕ) ∧ (l : ℕ) ≤ (c.col : ℕ)
  let H : FFLVIdx n → ℕ := fun c ↦
    (Finset.univ.filter fun p : SymplecticDyckPath n ↦ c ∈ p.cells).sup
      fun p ↦ twoSB q p - twoMB (lam - ν) p
  let A : Finset (FFLVIdx n) := Rl.filter fun c ↦ 0 < q c ∧ 0 < H c
  let Amin : Finset (FFLVIdx n) :=
    A.filter fun c ↦ ∀ c' ∈ A, (c'.row : ℕ) ≤ c.row → (c'.col : ℕ) ≤ c.col → c' = c
  let r : FFLVIdx n → ℕ :=
    fun c ↦ if c ∈ Amin then (if c.isShortDiag then min (q c) (H c) else 1) else 0
  let q' : FFLVIdx n → ℕ := fun c ↦ q c - r c
  have hH_le_two : ∀ c ∈ Rl, H c ≤ 2 := fun c hcRl ↦ by
    refine Finset.sup_le fun p hp ↦ ?_
    have hνp : twoMB ν p = 2 := by
      rw [twoMB_atom_eq_ite]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd
        ⟨c, (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hcRl).2⟩ hnot
    have hsub : twoMB (lam - ν) p = twoMB lam p - 2 := by rw [twoMB_sub hν p, hνp]
    have hqp := hq_le p
    omega
  have hr_le_q : ∀ c, r c ≤ q c := fun c ↦ by
    dsimp only [r]
    split_ifs with hAmin hsd
    · exact min_le_left _ _
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hAmin).1).2.1
    · exact Nat.zero_le _
  have hq_split : q = r + q' := funext fun c ↦ (Nat.add_sub_of_le (hr_le_q c)).symm
  have hr_bound : ∀ p : SymplecticDyckPath n, twoSB r p ≤ twoMB ν p := fun p ↦ by
    by_cases hex : ∃ c ∈ p.cells, c ∈ Amin
    · rcases hex with ⟨c, hcmem, hcAmin⟩
      have hcA : c ∈ A := (Finset.mem_filter.mp hcAmin).1
      have hcRl : c ∈ Rl := (Finset.mem_filter.mp hcA).1
      have hνp : twoMB ν p = 2 := by
        rw [twoMB_atom_eq_ite]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd
          ⟨c, hcmem, (Finset.mem_filter.mp hcRl).2⟩ hnot
      rw [hνp]
      have huniq : ∀ d ∈ p.cells, d ∈ Amin → d = c := fun d hdmem hdAmin ↦ by
        have hp_pw := isChain_dyckStep_pairwise_coordLe p.isChain
        by_contra hne
        rcases pairwise_rel_or_symm hp_pw hdmem hcmem hne with hdc | hcd
        · exact hne ((Finset.mem_filter.mp hcAmin).2 d (Finset.mem_filter.mp hdAmin).1 hdc.1 hdc.2)
        · exact hne ((Finset.mem_filter.mp hdAmin).2 c hcA hcd.1 hcd.2).symm
      have hsum_single : twoSB r p = dyckDoubleWeightB c * r c := by
        rw [twoSB]
        refine twoSBList_single_of_zero_other r p.nodup hcmem fun d hd hne ↦ ?_
        have hd_not : d ∉ Amin := fun h ↦ hne (huniq d hd h)
        simp [r, hd_not]
      rw [hsum_single]
      dsimp only [r]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hcAmin hnot]
      split_ifs with hsd
      · have hdw : dyckDoubleWeightB c = 1 := by
          rw [dyckDoubleWeightB_apply]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hsd hnot
        rw [hdw, one_mul]
        exact (min_le_right _ _).trans (hH_le_two c hcRl)
      · have hdw : dyckDoubleWeightB c = 2 := by
          rw [dyckDoubleWeightB_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hsd
        rw [hdw]
    · push Not at hex
      rw [twoSB, twoSBList_eq_zero_of_forall r fun d hd ↦ by simp [r, hex d hd]]
      exact Nat.zero_le _
  have hq_before_l : ∀ d : FFLVIdx n, (d.col : ℕ) < l → q d = 0 := fun d hd ↦ by
    obtain ⟨cells, hne, hchain, hr1, hc1, hr2, hc2, hmem_d⟩ :=
      exists_corner_chain (d.row : ℕ) (d.col : ℕ) (d.col : ℕ) d.row_le_col le_rfl
        (lt_trans hd l.isLt) (by have := l.isLt; omega) d.col.isLt
    let p_d : SymplecticDyckPath n :=
      ⟨cells, hne, by rw [hr1, hc1], hchain, Or.inl (by rw [hr2, hc2])⟩
    have hd_mem : d ∈ p_d.cells := by
      rcases hmem_d d rfl d.row_le_col le_rfl with h | h
      · exact List.mem_of_mem_dropLast h
      · exact h ▸ List.getLast_mem hne
    have hmb0 : twoMB lam p_d = 0 := by
      have hstart_d : p_d.startRow = d.row := by
        rw [SymplecticDyckPath.startRow_def, SymplecticDyckPath.startCell_def]; exact hr1
      have hend_r : (p_d.endCell.row : ℕ) = d.col := by
        rw [SymplecticDyckPath.endCell_def]; exact hr2
      have hend_c : (p_d.endCell.col : ℕ) = d.col := by
        rw [SymplecticDyckPath.endCell_def]; exact hc2
      have hcond : (p_d.endCell.row : ℕ) = p_d.endCell.col ∧ (p_d.endCell.row : ℕ) + 1 < n := by
        have := l.isLt; exact ⟨by omega, by omega⟩
      rw [twoMB_def]; dsimp only
      rw [ite_eq_left_iff.mpr (fun hp ↦ absurd hcond hp)]
      refine Nat.mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun k hk ↦ ?_))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact eq_zero_of_lt_makhlinFirstPos lam hlam (by omega)
    have hsb := hq_le p_d
    rw [hmb0, twoSB] at hsb
    have hdw_le := mem_le_twoSBList q hd_mem
    have hdw_pos : 0 < dyckDoubleWeightB d := by
      rw [dyckDoubleWeightB_def]; split_ifs <;> omega
    nlinarith [show dyckDoubleWeightB d * q d = 0 by omega]
  have hq'_bound : ∀ p : SymplecticDyckPath n, twoSB q' p ≤ twoMB (lam - ν) p := fun p ↦ by
    by_cases hle : twoSB q p ≤ twoMB (lam - ν) p
    · have hsub_le : twoSB q' p ≤ twoSB q p := by
        rw [twoSB, twoSB]; exact twoSBList_mono (fun c ↦ Nat.sub_le _ _) p.cells
      exact hsub_le.trans hle
    · have hgt : twoMB (lam - ν) p < twoSB q p := Nat.lt_of_not_ge hle
      have hp_Rl : ∃ c ∈ p.cells, c ∈ Rl := by
        by_contra hno
        have hν0 : twoMB ν p = 0 := by
          rw [twoMB_atom_eq_ite]
          exact ite_eq_right_iff.mpr fun ⟨c, hc, hcr, hcc⟩ ↦
            absurd ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcr, hcc⟩⟩ hno
        have hlam_eq : twoMB (lam - ν) p = twoMB lam p := by
          rw [twoMB_sub hν p, hν0, Nat.sub_zero]
        have := hq_le p; omega
      have h_mem_A : ∀ d ∈ p.cells, (d.row : ℕ) ≤ (l : ℕ) → ¬ (d.col : ℕ) < l → 0 < q d →
          d ∈ A := fun d hd hrow hcol hqd ↦ by
        have hdRl : d ∈ Rl := Finset.mem_filter.mpr ⟨Finset.mem_univ d, hrow, by omega⟩
        have hp_mem : p ∈ Finset.univ.filter fun p' : SymplecticDyckPath n ↦ d ∈ p'.cells :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, hd⟩
        have hdH : 0 < H d := lt_of_lt_of_le (Nat.sub_pos_of_lt hgt)
          (Finset.le_sup (f := fun p' : SymplecticDyckPath n ↦ twoSB q p' - twoMB (lam - ν) p')
            hp_mem)
        exact Finset.mem_filter.mpr ⟨hdRl, hqd, hdH⟩
      have hp_below : twoSBList q (p.cells.filter fun d ↦ decide ((l : ℕ) < d.row)) ≤
          twoMB (lam - ν) p := by
        by_cases hgt_l : ∃ d ∈ p.cells, (l : ℕ) < d.row
        · rcases list_split_first (fun d : FFLVIdx n ↦ (l : ℕ) < d.row) hgt_l with
            ⟨pref_r, d₁, suf_r, hcells_r, hd₁_gt, hpref_le⟩
          have hsuf_pw := isChain_dyckStep_pairwise_coordLe
            (by have hc := p.isChain; rw [hcells_r] at hc; exact (List.isChain_split.mp hc).2)
          have hfilt_eq : p.cells.filter (fun d ↦ decide ((l : ℕ) < d.row)) = d₁ :: suf_r := by
            rw [hcells_r, List.filter_append, List.filter_eq_nil_iff.mpr fun d hd ↦ by
              simp [hpref_le d hd], List.nil_append, List.filter_cons_of_pos (by simp [hd₁_gt])]
            congr 1
            refine List.filter_eq_self.mpr fun d hd ↦ ?_
            simp only [decide_eq_true_eq]
            have hle' := (List.rel_of_pairwise_cons hsuf_pw hd).1
            omega
          rw [hfilt_eq]
          set len := (d₁.col : ℕ) - d₁.row
          have hsum_d1 : (d₁.row : ℕ) + ((d₁.row : ℕ) + len) ≤ 2 * n - 2 := by
            have := d₁.sum_le; omega
          set h_pre := horizRun n (d₁.row : ℕ) (d₁.row : ℕ) len d₁.row_lt le_rfl hsum_d1
          have h_pre_ne := horizRun_ne_nil n _ _ _ d₁.row_lt le_rfl hsum_d1
          have h_pre_last := horizRun_getLast n _ _ _ d₁.row_lt le_rfl hsum_d1
          have h_pre_head := horizRun_head n _ _ _ d₁.row_lt le_rfl hsum_d1
          have heq_pre : h_pre.getLast h_pre_ne = d₁ := FFLVIdx.ext h_pre_last.1
            (Fin.ext (by rw [h_pre_last.2]; have := d₁.row_le_col; omega))
          obtain ⟨p_suf, hcells_suf, hst_suf, hend_eq⟩ := exists_splice_suffix_path p pref_r d₁
            suf_r hcells_r h_pre h_pre_ne (horizRun_isChain _ _ _ _ _ _ _) (by rw [h_pre_head])
            heq_pre
          have hsb_suf : twoSBList q (d₁ :: suf_r) ≤ twoSB q p_suf := by
            rw [twoSB, hcells_suf, twoSBList_append]; exact Nat.le_add_left _ _
          have hstart_suf : p.startRow ≤ p_suf.startRow := by
            have hd₁_mem : d₁ ∈ p.cells := by rw [hcells_r]; simp
            have hbd := p.coord_bounds hd₁_mem
            rw [hst_suf, h_pre_head, SymplecticDyckPath.startRow_def]; exact hbd.1
          have hvanish : ∀ k : Fin n, p_suf.startRow ≤ (k : ℕ) → ν k = 0 := fun k hk ↦ by
            have hst : p_suf.startRow = d₁.row := by rw [hst_suf, h_pre_head]
            have hkl : (l : ℕ) < k := by omega
            have hl_lt : (l : ℕ) + 1 < n := by have := k.isLt; omega
            have hν_eq : ν = Pi.single l 1 := by
              dsimp only [ν]; rw [makhlinAtomWeight_def]
              exact ite_eq_left_iff.mpr fun hp ↦ absurd hl_lt hp
            rw [hν_eq, Pi.single_eq_of_ne (fun h ↦ by rw [h] at hkl; exact Nat.lt_irrefl _ hkl)]
          exact hsb_suf.trans ((hq_le p_suf).trans
            (twoMB_sub_le_of_startRow_gt hend_eq hstart_suf hvanish))
        · have hnil : p.cells.filter (fun d ↦ decide ((l : ℕ) < d.row)) = [] :=
            List.filter_eq_nil_iff.mpr fun d hd ↦ by
              simp only [decide_eq_true_eq]; by_contra hlt; exact hgt_l ⟨d, hd, hlt⟩
          rw [hnil]; simp
      have hp_A : ∃ d ∈ p.cells, d ∈ A := by
        by_contra hnoA
        have hzero_R : ∀ d ∈ p.cells, (d.row : ℕ) ≤ (l : ℕ) → q d = 0 := fun d hd hrow ↦ by
          by_cases hcol : (d.col : ℕ) < l
          · exact hq_before_l d hcol
          · by_contra hq0
            exact hnoA ⟨d, hd, h_mem_A d hd hrow hcol (Nat.pos_of_ne_zero hq0)⟩
        have hle_filt : twoSB q p ≤
            twoSBList q (p.cells.filter fun d ↦ decide ((l : ℕ) < d.row)) := by
          rw [twoSB]
          exact twoSBList_le_filter_of_zero q (fun d ↦ decide ((l : ℕ) < d.row)) p.cells
            fun d hd hfalse ↦ hzero_R d hd (by
              simp only [decide_eq_false_iff_not, not_lt] at hfalse; exact hfalse)
        exact absurd (hle_filt.trans hp_below) (Nat.not_le.mpr hgt)
      rcases list_split_first (fun d : FFLVIdx n ↦ d ∈ A) hp_A with
        ⟨pref, c, suf, hcells, hcA, hpref⟩
      have hcRl : c ∈ Rl := (Finset.mem_filter.mp hcA).1
      have hc_prop := (Finset.mem_filter.mp hcRl).2
      have hc_mem : c ∈ p.cells := by rw [hcells]; simp
      have hpref_zero : ∀ d ∈ pref, q d = 0 := fun d hd ↦ by
        have hd_mem : d ∈ p.cells := by rw [hcells]; exact List.mem_append_left _ hd
        have hd_le_c : (d.row : ℕ) ≤ c.row := by
          have hp_pw := isChain_dyckStep_pairwise_coordLe p.isChain
          rw [hcells] at hp_pw
          exact ((List.pairwise_append.mp hp_pw).2.2 d hd c List.mem_cons_self).1
        by_cases hcol : (d.col : ℕ) < l
        · exact hq_before_l d hcol
        · by_contra hq0
          exact hpref d hd (h_mem_A d hd_mem (hd_le_c.trans hc_prop.1) hcol
            (Nat.pos_of_ne_zero hq0))
      have hc_Amin : c ∈ Amin := by
        by_contra hc_not
        have hnot_min : ∃ c' ∈ A, (c'.row : ℕ) ≤ c.row ∧ (c'.col : ℕ) ≤ c.col ∧ c' ≠ c := by
          have := Finset.mem_filter.not.mp hc_not
          simp only [hcA, true_and, not_forall, exists_prop] at this; exact this
        rcases hnot_min with ⟨c', hc'A, hc'r, hc'c, hc'ne⟩
        have hc'_prop := (Finset.mem_filter.mp (Finset.mem_filter.mp hc'A).1).2
        have hc'q : 0 < q c' := (Finset.mem_filter.mp hc'A).2.1
        obtain ⟨hv, hv_ne, hv_chain, hv_hr, hv_hc, hv_lr, hv_lc, hc'_in_hv⟩ :=
          exists_corner_chain (c'.row : ℕ) (c.row : ℕ) (c.col : ℕ) hc'r c.row_le_col c.row_lt
            c.sum_le c.col.isLt
        have hv_last : hv.getLast hv_ne = c := FFLVIdx.ext (Fin.ext hv_lr) (Fin.ext hv_lc)
        obtain ⟨p₁, hcells₁, hst_p1, hend_p1⟩ := exists_splice_suffix_path p pref c suf hcells
          hv hv_ne hv_chain (by rw [hv_hr, hv_hc]) hv_last
        have hc'_mem_drop : c' ∈ hv.dropLast := by
          rcases hc'_in_hv c' rfl c'.row_le_col hc'c with h | h
          · exact h
          · exact absurd (hv_last ▸ h) hc'ne
        have hsb_p1 : 2 * q c' + twoSBList q (c :: suf) ≤ twoSB q p₁ := by
          have hnot_sd : ¬ c'.isShortDiag := by
            rw [FFLVIdx.isShortDiag_iff]; have := c.sum_le
            have : (c'.row : ℕ) + c'.col < (c.row : ℕ) + c.col := by
              by_contra hge
              have : (c'.row : ℕ) = c.row ∧ (c'.col : ℕ) = c.col := by omega
              exact hc'ne (FFLVIdx.ext (Fin.ext this.1) (Fin.ext this.2))
            omega
          have hdw : dyckDoubleWeightB c' = 2 := by
            rw [dyckDoubleWeightB_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot_sd
          rw [twoSB, hcells₁, twoSBList_append]
          exact Nat.add_le_add_right (hdw ▸ mem_le_twoSBList q hc'_mem_drop) _
        have hmb_p1 : twoMB lam p₁ = twoMB lam p := by
          have hs₁ : p₁.startRow ≤ (l : ℕ) := by rw [hst_p1, hv_hr]; exact hc'_prop.1
          have hs₂ : p.startRow ≤ (l : ℕ) := by
            rw [SymplecticDyckPath.startRow_def]; exact (p.coord_bounds hc_mem).1.trans hc_prop.1
          exact twoMB_eq_of_startRow_le lam hlam hend_p1 hs₁ hs₂
        have hνp : twoMB ν p = 2 := by
          rw [twoMB_atom_eq_ite]
          exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨c, hc_mem, hc_prop⟩ hnot
        have hpref_0 : twoSBList q pref = 0 := twoSBList_eq_zero_of_forall q hpref_zero
        have hsb_p : twoSB q p = twoSBList q (c :: suf) := by
          rw [twoSB, hcells, twoSBList_append, hpref_0, zero_add]
        have h1 := hq_le p₁
        have hsub : twoMB (lam - ν) p = twoMB lam p - 2 := by rw [twoMB_sub hν p, hνp]
        omega
      by_cases hsd : c.isShortDiag
      · have hlast_c : suf = [] := by
          cases suf with
          | nil => rfl
          | cons y ys =>
            exfalso
            have hp_sum := isChain_dyckStep_pairwise_sumLt p.isChain
            rw [hcells] at hp_sum
            have hlt_sum := List.rel_of_pairwise_cons (List.pairwise_append.mp hp_sum).2.1
              List.mem_cons_self
            have hcsd := hsd; rw [FFLVIdx.isShortDiag_iff] at hcsd; have := y.sum_le; omega
        subst hlast_c
        have hpref_q'0 : twoSBList q' pref = 0 :=
          twoSBList_eq_zero_of_forall q' fun d hd ↦ by simp [q', hpref_zero d hd]
        have hdw : dyckDoubleWeightB c = 1 := by
          rw [dyckDoubleWeightB_apply]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hsd hnot
        have hsb_q : twoSB q p = q c := by
          rw [twoSB, hcells, twoSBList_append, twoSBList_eq_zero_of_forall q hpref_zero, zero_add]
          simp only [twoSBList_cons, twoSBList_nil, hdw, one_mul, add_zero]
        have hsb_q' : twoSB q' p = q' c := by
          rw [twoSB, hcells, twoSBList_append, hpref_q'0, zero_add]
          simp only [twoSBList_cons, twoSBList_nil, hdw, one_mul, add_zero]
        have hrc : r c = min (q c) (H c) := by
          dsimp only [r]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hc_Amin hnot,
            ite_eq_left_iff.mpr fun hnot ↦ absurd hsd hnot]
        have hHc : twoSB q p - twoMB (lam - ν) p ≤ H c := Finset.le_sup
          (f := fun p' : SymplecticDyckPath n ↦ twoSB q p' - twoMB (lam - ν) p')
          (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hc_mem⟩)
        rw [hsb_q] at hHc; rw [hsb_q']; dsimp only [q']; rw [hrc]; omega
      · have hdw : dyckDoubleWeightB c = 2 := by
          rw [dyckDoubleWeightB_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hsd
        have hrc : r c = 1 := by
          dsimp only [r]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hc_Amin hnot,
            ite_eq_right_iff.mpr fun h ↦ absurd h hsd]
        have h2_le_r : 2 ≤ twoSB r p := by
          rw [twoSB]; have := mem_le_twoSBList r hc_mem; rw [hdw, hrc, mul_one] at this; exact this
        have hadd_p : twoSB q p = twoSB r p + twoSB q' p := by rw [hq_split, twoSB_add]
        have hνp : twoMB ν p = 2 := by
          rw [twoMB_atom_eq_ite]
          exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨c, hc_mem, hc_prop⟩ hnot
        have hsub : twoMB (lam - ν) p = twoMB lam p - 2 := by rw [twoMB_sub hν p, hνp]
        have hqp := hq_le p
        omega
  exact ⟨r, q', hq_split, (intCast_mem_makhlinPolytope_iff_twoSB_le r ν).mpr hr_bound,
    (intCast_mem_makhlinPolytope_iff_twoSB_le q' (lam - ν)).mpr hq'_bound⟩

/-- Corollary of `makhlin_lattice_splitting` assuming `lam` is nonzero and not the last half-integer
fundamental weight `Pi.single ⟨n - 1, _⟩ 1`. -/
theorem makhlin_lattice_splitting_of_ne_single {n : ℕ} (hn : 0 < n) (lam : Fin n → ℕ)
    (hlam : ∃ i, 0 < lam i) (hne : lam ≠ Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ 1)
    (q : FFLVIdx n → ℕ)
    (hq : intCast (fun c ↦ (q c : ℤ)) ∈ makhlinPolytope n (fun i ↦ (lam i : ℝ))) :
    ∃ r q' : FFLVIdx n → ℕ,
      q = r + q' ∧
      intCast (fun c ↦ (r c : ℤ)) ∈
        makhlinPolytope n (fun i ↦ (makhlinAtomWeight hn lam hlam i : ℝ)) ∧
      intCast (fun c ↦ (q' c : ℤ)) ∈
        makhlinPolytope n (fun i ↦ ((lam i - makhlinAtomWeight hn lam hlam i : ℕ) : ℝ)) :=
  makhlin_lattice_splitting hn lam hlam ((makhlinAtomWeight_le_iff hn lam hlam).mpr hne) q hq

end LatticeSplitting

/-! ### Concrete Rank-2 Witness -/

section Witness

private lemma twoMB_fin2_eval (lam : Fin 2 → ℕ) (p : SymplecticDyckPath 2)
    (hnot : ¬ ((p.endCell.row : ℕ) = p.endCell.col ∧ (p.endCell.row : ℕ) + 1 < 2)) :
    twoMB lam p = (if p.startRow = 0 then 2 * lam 0 else 0) + lam 1 := by
  rw [twoMB_def]; dsimp only
  rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot)]
  have h0 : p.startRow = 0 ∨ p.startRow = 1 := by
    have := p.startCell.row_lt; rw [SymplecticDyckPath.startRow_def]; omega
  rcases h0 with hs | hs
  · have hset : Finset.univ.filter (fun k : Fin 2 ↦
        p.startRow ≤ (k : ℕ) ∧ (k : ℕ) + 1 < 2) = {0} := by
      ext k; fin_cases k <;> simp [hs]
    rw [ite_eq_left_iff.mpr (fun hp ↦ absurd hs hp), hset, Finset.sum_singleton]; simp
  · have hset : Finset.univ.filter (fun k : Fin 2 ↦
        p.startRow ≤ (k : ℕ) ∧ (k : ℕ) + 1 < 2) = ∅ := by
      ext k; fin_cases k <;> simp [hs]
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hs ▸ hp) (by decide)), hset, Finset.sum_empty]
    simp

/-- Non-vacuity witness for `makhlin_lattice_splitting` at rank `n = 2` and `lam = ![1, 1]`. -/
theorem makhlin_lattice_splitting_fin2_witness :
    ∃ (lam : Fin 2 → ℕ) (hlam : ∃ i, 0 < lam i) (q r q' : FFLVIdx 2 → ℕ),
      (∀ k, makhlinAtomWeight (by decide) lam hlam k ≤ lam k) ∧
      intCast (fun c ↦ (q c : ℤ)) ∈ makhlinPolytope 2 (fun i ↦ (lam i : ℝ)) ∧
      q = r + q' ∧
      intCast (fun c ↦ (r c : ℤ)) ∈
        makhlinPolytope 2 (fun i ↦ (makhlinAtomWeight (by decide) lam hlam i : ℝ)) ∧
      intCast (fun c ↦ (q' c : ℤ)) ∈
        makhlinPolytope 2 (fun i ↦ ((lam i - makhlinAtomWeight (by decide) lam hlam i : ℕ) : ℝ)) ∧
      r ≠ 0 ∧ q' ≠ 0 := by
  let lam : Fin 2 → ℕ := ![1, 1]
  have hlam : ∃ i, 0 < lam i := ⟨0, by decide⟩
  have hν : ∀ k, makhlinAtomWeight (by decide) lam hlam k ≤ lam k :=
    (makhlinAtomWeight_le_iff (by decide) lam hlam).mpr (by
      intro h; have h0 := congrFun h 0; simp [lam] at h0)
  let q : FFLVIdx 2 → ℕ := fun c ↦ if (c.row : ℕ) = 0 ∧ (c.col : ℕ) = 1 then 1
    else if (c.row : ℕ) = 1 ∧ (c.col : ℕ) = 1 then 1 else 0
  let c00 : FFLVIdx 2 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by decide, by decide⟩
  let c01 : FFLVIdx 2 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide⟩
  let c11 : FFLVIdx 2 := ⟨⟨1, by decide⟩, ⟨1, by decide⟩, by decide, by decide⟩
  have hne01 : c01 ≠ c11 := fun h ↦ by
    have := congrArg (fun x ↦ (x.row : ℕ)) h; simp [c01, c11] at this
  have hq : intCast (fun c ↦ (q c : ℤ)) ∈ makhlinPolytope 2 (fun i ↦ (lam i : ℝ)) := by
    rw [intCast_mem_makhlinPolytope_iff_twoSB_le]
    intro p
    by_cases hstart : p.startRow = 0
    · by_cases hcond : (p.endCell.row : ℕ) = p.endCell.col ∧ (p.endCell.row : ℕ) + 1 < 2
      · have hlast : p.endCell = c00 :=
          FFLVIdx.ext (Fin.ext (by dsimp [c00]; omega)) (Fin.ext (by dsimp [c00]; omega))
        have hcells : ∀ c ∈ p.cells, q c = 0 := fun c hc ↦ by
          have hbd := p.coord_bounds hc; rw [hlast] at hbd; dsimp [c00] at hbd
          have hr0 : (c.row : ℕ) = 0 := by omega
          have hc0 : (c.col : ℕ) = 0 := by omega
          simp [q, hr0, hc0]
        rw [twoSB, twoSBList_eq_zero_of_forall q hcells]; exact Nat.zero_le _
      · have hmb : twoMB lam p = 3 := by
          rw [twoMB_fin2_eval lam p hcond, hstart]; simp [lam]
        have hval : ∀ d : FFLVIdx 2, dyckDoubleWeightB d * q d =
            (if d = c01 then 2 else 0) + (if d = c11 then 1 else 0) := fun d ↦ by
          rcases d with ⟨r, c, hrc, hsum⟩
          fin_cases r <;> fin_cases c <;>
            simp [dyckDoubleWeightB_apply, FFLVIdx.isShortDiag_iff, q, c01, c11] at hrc hsum ⊢
        have hite_cons : ∀ {a b : FFLVIdx 2} {l : List (FFLVIdx 2)} {v : ℕ},
            a ≠ b → (if a ∈ b :: l then v else 0) = if a ∈ l then v else 0 := fun hab ↦ by
          simp [List.mem_cons, hab]
        have hite_self : ∀ {a : FFLVIdx 2} {l : List (FFLVIdx 2)} {v : ℕ},
            a ∉ l → (if a ∈ a :: l then v else 0) = v ∧ (if a ∈ l then v else 0) = 0 :=
          fun ha ↦ ⟨ite_eq_left_iff.mpr fun h ↦ absurd List.mem_cons_self h,
            ite_eq_right_iff.mpr fun h ↦ absurd h ha⟩
        have hbound_list : ∀ l : List (FFLVIdx 2), l.Nodup →
            twoSBList q l ≤ (if c01 ∈ l then 2 else 0) + (if c11 ∈ l then 1 else 0) :=
          fun l hl ↦ by
            induction l with
            | nil => simp
            | cons x xs ih =>
              rw [twoSBList_cons, hval x]
              have ih' := ih (List.nodup_cons.mp hl).2
              have hnx := (List.nodup_cons.mp hl).1
              by_cases hx1 : x = c01
              · subst hx1
                rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hne01),
                  (hite_self hnx).1, hite_cons hne01.symm]
                rw [(hite_self hnx).2] at ih'; omega
              · by_cases hx2 : x = c11
                · subst hx2
                  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx1),
                    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
                    hite_cons hne01, (hite_self hnx).1]
                  rw [(hite_self hnx).2] at ih'; omega
                · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx1),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hx2),
                    hite_cons (Ne.symm hx1), hite_cons (Ne.symm hx2)]
                  omega
        have hbd := hbound_list p.cells p.nodup
        rw [← twoSB] at hbd
        split_ifs at hbd <;> omega
    · have hstart1 : p.startRow = 1 := by
        have := p.startCell.row_lt
        rw [SymplecticDyckPath.startRow_def] at hstart ⊢; omega
      have hnot : ¬ ((p.endCell.row : ℕ) = p.endCell.col ∧ (p.endCell.row : ℕ) + 1 < 2) := by
        have := p.coord_bounds (by
          simpa [← SymplecticDyckPath.startCell_def] using List.head_mem p.nonempty)
        have : (p.startCell.row : ℕ) ≤ p.endCell.row := this.2.2.1
        rw [SymplecticDyckPath.startRow_def] at hstart1; omega
      have hmb : twoMB lam p = 1 := by
        rw [twoMB_fin2_eval lam p hnot, hstart1]; simp [lam]
      have hcells : ∀ c ∈ p.cells, (c.row : ℕ) = 1 ∧ (c.col : ℕ) = 1 := fun c hc ↦ by
        have hbd := p.coord_bounds hc; rw [SymplecticDyckPath.startRow_def] at hstart1
        have := c.row_lt; have := c.row_le_col; have := c.sum_le; omega
      have hsb_le : twoSB q p ≤ 1 := by
        have hcells_eq : p.cells = [c11] := by
          cases hpc : p.cells with
          | nil => exact absurd hpc p.nonempty
          | cons a as =>
            have ha := hcells a (by simp [hpc])
            have ha_eq : a = c11 := FFLVIdx.ext (Fin.ext ha.1) (Fin.ext ha.2)
            cases as with
            | nil => simp [ha_eq]
            | cons b bs =>
              have hb := hcells b (by simp [hpc])
              have hb_eq : b = c11 := FFLVIdx.ext (Fin.ext hb.1) (Fin.ext hb.2)
              exact absurd (by simp [ha_eq, hb_eq]) (List.nodup_cons.mp (hpc ▸ p.nodup)).1
        rw [twoSB, twoSBList, hcells_eq]
        simp [c11, q, dyckDoubleWeightB_apply, FFLVIdx.isShortDiag_iff]
      omega
  obtain ⟨r, q', hrq, hr_mem, hq'_mem⟩ := makhlin_lattice_splitting (by decide) lam hlam hν q hq
  have hν0 : makhlinFirstPos lam hlam = 0 := by
    rw [makhlinFirstPos]; exact le_antisymm (Finset.min'_le _ 0 (by simp [lam])) (Fin.zero_le _)
  have hν_eq : makhlinAtomWeight (by decide) lam hlam = Pi.single 0 1 := by
    rw [makhlinAtomWeight_def]; simp [hν0]
  refine ⟨lam, hlam, q, r, q', hν, hq, hrq, hr_mem, hq'_mem, ?_, ?_⟩
  · intro hr0
    let p_full : SymplecticDyckPath 2 :=
      { cells := [c00, c01, c11], nonempty := by simp, start_diag := by simp [c00]
        isChain := List.IsChain.cons_cons (dyckStep_iff.mpr (Or.inl (by decide)))
          (List.IsChain.cons_cons (dyckStep_iff.mpr (Or.inr (by decide)))
            (List.isChain_singleton _))
        end_cond := Or.inr ((FFLVIdx.isShortDiag_iff c11).mpr (by decide)) }
    have hq'_full : twoSB q' p_full ≤
        twoMB (fun i ↦ lam i - makhlinAtomWeight (by decide) lam hlam i) p_full :=
      (intCast_mem_makhlinPolytope_iff_twoSB_le q' _).mp hq'_mem p_full
    have hq'eq : q' = q := by
      have : r + q' = 0 + q' := hr0 ▸ rfl; rw [← hrq, zero_add] at this; exact this.symm
    have hsb : twoSB q' p_full = 3 := by
      rw [hq'eq, twoSB, twoSBList]
      simp [p_full, c00, c01, c11, q, dyckDoubleWeightB_apply, FFLVIdx.isShortDiag_iff]
    have hend1 : (p_full.endCell.row : ℕ) = 1 ∧ (p_full.endCell.col : ℕ) = 1 := by
      rw [SymplecticDyckPath.endCell_def]; simp [p_full, c11]
    have hst0 : p_full.startRow = 0 := by
      rw [SymplecticDyckPath.startRow_def, SymplecticDyckPath.startCell_def]; rfl
    have hmb : twoMB (fun i ↦ lam i - makhlinAtomWeight (by decide) lam hlam i) p_full = 1 := by
      rw [twoMB_fin2_eval _ p_full (by omega), hst0, hν_eq]; simp [lam]
    omega
  · intro hq'0
    let p_short : SymplecticDyckPath 2 :=
      ⟨[c11], by simp, by simp [c11], List.isChain_singleton _, Or.inl (by simp [c11])⟩
    have hr_short : twoSB r p_short ≤ twoMB (makhlinAtomWeight (by decide) lam hlam) p_short :=
      (intCast_mem_makhlinPolytope_iff_twoSB_le r _).mp hr_mem p_short
    have hreq : r = q := by
      have : r + q' = r + 0 := hq'0 ▸ rfl; rw [← hrq, add_zero] at this; exact this.symm
    have hsb : twoSB r p_short = 1 := by
      rw [hreq, twoSB, twoSBList]
      simp [p_short, c11, q, dyckDoubleWeightB_apply, FFLVIdx.isShortDiag_iff]
    have hend1 : (p_short.endCell.row : ℕ) = 1 ∧ (p_short.endCell.col : ℕ) = 1 := by
      rw [SymplecticDyckPath.endCell_def]; simp [p_short, c11]
    have hst1 : p_short.startRow = 1 := by
      rw [SymplecticDyckPath.startRow_def, SymplecticDyckPath.startCell_def]; rfl
    have hmb : twoMB (makhlinAtomWeight (by decide) lam hlam) p_short = 0 := by
      rw [twoMB_fin2_eval _ p_short (by omega), hst1, hν_eq]; simp
    omega

end Witness

end LatticePolytope
