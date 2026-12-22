module

public import PaperLib.Combinatorics.Derangements.Excedance
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg

import PaperLib.Combinatorics.Derangements.MajorIndex
import Mathlib.Tactic.FinCases

/-!
# Refined Eulerian Numbers, Centrosymmetry, and the Mu–Welker Total Nonnegativity Conjecture

This module develops the refined Eulerian numbers `Nat.refinedEulerianNumber d i j` (denoted
$A(d, i, j)$ by Brenti and Welker, *Math. Z.* 259 (2008), 849–865), which refine the classical
Eulerian numbers `Nat.eulerianNumber d i` by simultaneously tracking the descent count and the final
value of a permutation in `Equiv.Perm (Fin d)`. In geometric combinatorics, for $d \ge 2$ the square
matrix `(A(d, i, j))_{0 ≤ i, j < d}` (`Nat.refinedEulerianMatrix`) represents the $h$-vector
transformation matrix of barycentric subdivision on $(d - 2)$-dimensional simplicial complexes
(Brenti and Welker, *Math. Z.* 259 (2008); Mu and Welker (2024)).

Under standard Lean axioms, we establish the boundary and vanishing laws, the row-sum identity
recovering `Nat.eulerianNumber`, the constant column-sum identity $(d - 1)!$, the centrosymmetry
$A(d, d - 1 - i, d - 1 - j) = A(d, i, j)$ via value reversal `Fin.revPerm`, the two-sum recurrence
from $d$ to $d + 1$ obtained by peeling off the final value via `Fin.succAbove`, the exact
zero/positivity characterization across $0 \le i, j < d$, border-row Laplace reduction for
`Nat.refinedEulerianMatrix`, unconditional total nonnegativity of `Nat.refinedEulerianMatrix R d`
for $0 \le d \le 4$ over arbitrary ordered commutative rings, and the canonical open conjecture
`Nat.MuWelkerBarycentricTPConjecture` together with its equivalence over `ℤ`.

## Main declarations

* `Equiv.Perm.refinedEulerianSet`, `Equiv.Perm.refinedEulerianSet_def`,
  `Equiv.Perm.mem_refinedEulerianSet_iff`, `Equiv.Perm.mem_refinedEulerianSet_succ_iff`,
  `Equiv.Perm.mem_refinedEulerianSet_iff_sub`, `Equiv.Perm.map_revPerm_mul_refinedEulerianSet`:
  the finset of permutations in `Perm (Fin d)` with `descentCount = i` and final value
  corresponding to `d - 1 - j`, together with value-reversal transport under `Fin.revPerm`.
* `Nat.refinedEulerianNumber`, `Nat.refinedEulerianNumber_def`, `Nat.refinedEulerianNumber_zero`,
  `Nat.refinedEulerianNumber_eq_zero_of_le_left`, `Nat.refinedEulerianNumber_eq_zero_of_le_right`,
  `Nat.refinedEulerianNumber_one`, `Nat.refinedEulerianNumber_one_zero_zero`: refined Eulerian
  numbers $A(d, i, j)$ and boundary/vanishing evaluations.
* `Nat.sum_refinedEulerianNumber_right`, `Nat.sum_refinedEulerianNumber_left`,
  `Nat.refinedEulerianNumber_zero_left`, `Nat.refinedEulerianNumber_pred_left`,
  `Nat.refinedEulerianNumber_sub`: row sums recovering `Nat.eulerianNumber`, column sums equal to
  $(d - 1)!$, top/bottom row evaluations, and centrosymmetry.
* `Nat.refinedEulerianNumber_succ`, `Nat.refinedEulerianNumber_eq_zero_iff`,
  `Nat.refinedEulerianNumber_pos_iff`, `Nat.refinedEulerianNumber_pos_of_lt`: the two-sum recurrence
  from $d$ to $d + 1$ and the exact zero and strict-positivity characterizations on
  $0 \le i, j < d$.
* `Nat.refinedEulerianMatrix`, `Nat.refinedEulerianMatrix_def`, `Nat.refinedEulerianMatrix_apply`,
  `Nat.refinedEulerianMatrix_apply_rev`, `Nat.refinedEulerianMatrix_submatrix_rev`,
  `Nat.refinedEulerianMatrix_one`, `Nat.refinedEulerianMatrix_two`,
  `Nat.refinedEulerianMatrix_three`, `Nat.refinedEulerianMatrix_four`,
  `Nat.isTotallyNonneg_refinedEulerianMatrix_zero`,
  `Nat.isTotallyNonneg_refinedEulerianMatrix_one`,
  `Nat.isTotallyNonneg_refinedEulerianMatrix_two`,
  `Nat.isTotallyNonneg_refinedEulerianMatrix_three`,
  `Nat.isTotallyNonneg_refinedEulerianMatrix_four`,
  `Nat.isTotallyNonneg_refinedEulerianMatrix_of_le_four`: the $d \times d$ refined Eulerian matrix,
  its `Fin.rev` centrosymmetry, explicit small-dimension evaluations, and proved total
  nonnegativity in dimensions $d \le 4$.
* `Nat.MuWelkerBarycentricTPConjecture`, `Nat.muWelkerBarycentricTPConjecture_def`,
  `Nat.muWelkerBarycentricTPConjecture_iff`, `Nat.muWelkerBarycentricTPConjecture_iff_int`,
  `Nat.muWelkerBarycentricTPConjecture_iff_five_le`: canonical `Prop` formulation of the Mu–Welker
  barycentric subdivision total nonnegativity conjecture over `ℝ` and `ℤ`.
-/

@[expose] public section

open scoped BigOperators Matrix

/-! ### 1. Refined Eulerian permutation fibers and `Fin.succAbove` peel-off -/

namespace Equiv.Perm

/-- The finset of permutations `σ : Perm (Fin d)` contributing to the refined Eulerian number
$A(d, i, j)$: when $d \ge 1$, those permutations with `σ.descentCount = i` whose final value
satisfies `(σ ⟨d - 1, _⟩).val + j + 1 = d` (corresponding under the shift $[d] \xrightarrow{\sim}
\{1, \dots, d\}$, $v \mapsto v + 1$, to $\mathrm{des}(\sigma) = i$ and $\sigma(d) = d - j$); empty
when $d = 0$. -/
def refinedEulerianSet (d i j : ℕ) : Finset (Perm (Fin d)) :=
  if hd : 0 < d then
    Finset.univ.filter fun σ : Perm (Fin d) ↦
      σ.descentCount = i ∧ (σ ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩).val + j + 1 = d
  else
    ∅

/-- Definitional expansion of `Equiv.Perm.refinedEulerianSet`. -/
theorem refinedEulerianSet_def (d i j : ℕ) :
    refinedEulerianSet d i j =
      if hd : 0 < d then
        Finset.univ.filter fun σ : Perm (Fin d) ↦
          σ.descentCount = i ∧ (σ ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩).val + j + 1 = d
      else
        ∅ := rfl

/-- At `d = 0`, `refinedEulerianSet 0 i j` is empty for all `i, j : ℕ`. -/
@[simp, grind =]
theorem refinedEulerianSet_zero (i j : ℕ) : refinedEulerianSet 0 i j = ∅ := rfl

/-- Membership characterization for `Equiv.Perm.refinedEulerianSet`. -/
theorem mem_refinedEulerianSet_iff {d i j : ℕ} {σ : Perm (Fin d)} :
    σ ∈ refinedEulerianSet d i j ↔
      σ.descentCount = i ∧
        ∃ hd : 0 < d, (σ ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩).val + j + 1 = d := by
  rw [refinedEulerianSet_def]
  split_ifs with hd
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hd, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  · simp [hd]

/-- On `Fin (m + 1)`, membership in `refinedEulerianSet (m + 1) i j` holds iff `σ.descentCount = i`
and `(σ (Fin.last m)).val + j = m`. -/
@[simp, grind =]
theorem mem_refinedEulerianSet_succ_iff {m i j : ℕ} {σ : Perm (Fin (m + 1))} :
    σ ∈ refinedEulerianSet (m + 1) i j ↔
      σ.descentCount = i ∧ (σ (Fin.last m)).val + j = m := by
  rw [mem_refinedEulerianSet_iff]
  have hlast : (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ : Fin (m + 1)) =
      Fin.last m := Fin.ext (Nat.add_sub_cancel m 1)
  refine ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.succ_pos m, ?_⟩⟩
  · rw [hlast] at h2
    omega
  · rw [hlast]
    omega

/-- On `Fin (m + 1)` with `j < m + 1`, `σ ∈ refinedEulerianSet (m + 1) i j` iff
`σ.descentCount = i` and `σ (Fin.last m) = ⟨m - j, _⟩`. -/
theorem mem_refinedEulerianSet_succ_iff_last_eq {m i j : ℕ} (hj : j < m + 1)
    {σ : Perm (Fin (m + 1))} :
    σ ∈ refinedEulerianSet (m + 1) i j ↔
      σ.descentCount = i ∧ σ (Fin.last m) = ⟨m - j, by omega⟩ := by
  rw [mem_refinedEulerianSet_succ_iff, Fin.ext_iff]
  simp only
  exact and_congr_right fun _ ↦ by omega

/-- For `j < d`, `σ ∈ refinedEulerianSet d i j` iff `σ.descentCount = i` and
`(σ ⟨d - 1, _⟩).val = d - 1 - j`. -/
theorem mem_refinedEulerianSet_iff_sub {d i j : ℕ} (hj : j < d)
    {σ : Perm (Fin d)} :
    σ ∈ refinedEulerianSet d i j ↔
      σ.descentCount = i ∧ (σ ⟨d - 1, by omega⟩).val = d - 1 - j := by
  rw [mem_refinedEulerianSet_iff]
  have hd0 : 0 < d := by omega
  refine ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hd0, by omega⟩⟩

/-- When `d ≤ i`, `refinedEulerianSet d i j` is empty because every permutation on `Fin d` has at
most `d - 1` descents. -/
theorem refinedEulerianSet_eq_empty_of_le_left {d i j : ℕ} (hi : d ≤ i) :
    refinedEulerianSet d i j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  rw [mem_refinedEulerianSet_iff] at hσ
  obtain ⟨rfl, hd, _⟩ := hσ
  have hle := σ.descentCount_le_pred
  omega

/-- When `d ≤ j`, `refinedEulerianSet d i j` is empty. -/
theorem refinedEulerianSet_eq_empty_of_le_right {d i j : ℕ} (hj : d ≤ j) :
    refinedEulerianSet d i j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  rw [mem_refinedEulerianSet_iff] at hσ
  obtain ⟨_, _, hlast⟩ := hσ
  omega

/-- Left-multiplication by the value-reversing involution `Fin.revPerm` maps
`refinedEulerianSet d i j` bijectively onto `refinedEulerianSet d (d - 1 - i) (d - 1 - j)`
whenever `i < d` and `j < d`. -/
theorem map_revPerm_mul_refinedEulerianSet {d i j : ℕ} (hi : i < d) (hj : j < d) :
    (refinedEulerianSet d i j).map (Equiv.mulLeft Fin.revPerm).toEmbedding =
      refinedEulerianSet d (d - 1 - i) (d - 1 - j) := by
  rcases d with _ | m
  · omega
  · ext τ
    simp only [Finset.mem_map, Equiv.toEmbedding_apply,
      mem_refinedEulerianSet_succ_iff, Nat.add_sub_cancel]
    constructor
    · rintro ⟨σ, ⟨hdes, hlast⟩, rfl⟩
      change (Fin.revPerm * σ).descentCount = m - i ∧
        ((Fin.revPerm * σ : Perm (Fin (m + 1))) (Fin.last m)).val + (m - j) = m
      rw [descentCount_revPerm_mul, ascentCount_eq_pred_sub_descentCount, Nat.add_sub_cancel, hdes]
      simp only [Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev, true_and]
      have hlt := (σ (Fin.last m)).isLt
      omega
    · rintro ⟨hdes, hlast⟩
      refine ⟨Fin.revPerm * τ, ⟨?_, ?_⟩, ?_⟩
      · rw [descentCount_revPerm_mul, ascentCount_eq_pred_sub_descentCount, Nat.add_sub_cancel]
        omega
      · simp only [Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
        have hlt := (τ (Fin.last m)).isLt
        omega
      · change Fin.revPerm * (Fin.revPerm * τ) = τ
        ext x
        simp [Perm.mul_apply]

/-- Appends a prescribed final value `y : Fin (n + 1)` to `τ : Perm (Fin n)` by embedding the
preceding `n` values order-isomorphically into `{y}ᶜ` via `y.succAbove`. -/
private noncomputable def snocPerm {n : ℕ} (y : Fin (n + 1)) (τ : Perm (Fin n)) :
    Perm (Fin (n + 1)) :=
  Equiv.ofBijective (Fin.snoc (α := fun _ ↦ Fin (n + 1)) (y.succAbove ∘ τ) y) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun a b ↦ ?_, rfl⟩
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a
    · refine Fin.lastCases (fun _ ↦ rfl) (fun b' h ↦ ?_) b
      rw [Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply] at h
      exact absurd h.symm (Fin.succAbove_ne y (τ b'))
    · refine Fin.lastCases (fun h ↦ ?_) (fun b' h ↦ ?_) b
      · rw [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply] at h
        exact absurd h (Fin.succAbove_ne y (τ a'))
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Function.comp_apply, Function.comp_apply,
          Fin.succAbove_right_inj] at h
        rw [τ.injective h]

private lemma snocPerm_castSucc {n : ℕ} (y : Fin (n + 1)) (τ : Perm (Fin n)) (a : Fin n) :
    snocPerm y τ a.castSucc = y.succAbove (τ a) := by
  simp [snocPerm]

private lemma snocPerm_last {n : ℕ} (y : Fin (n + 1)) (τ : Perm (Fin n)) :
    snocPerm y τ (Fin.last n) = y := by
  simp [snocPerm]

private noncomputable def snocPermEmb {n : ℕ} (y : Fin (n + 1)) :
    Perm (Fin n) ↪ Perm (Fin (n + 1)) where
  toFun := snocPerm y
  inj' τ₁ τ₂ h := Equiv.ext fun a ↦ by
    have ha := congr($h a.castSucc)
    rw [snocPerm_castSucc, snocPerm_castSucc, Fin.succAbove_right_inj] at ha
    exact ha

/-- The fiber of permutations `σ : Perm (Fin (n + 1))` with `σ (Fin.last n) = y` is the image of
`Perm (Fin n)` under `snocPermEmb y`. -/
private lemma filter_last_eq_map_snocPerm {n : ℕ} (y : Fin (n + 1)) :
    (Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦ σ (Fin.last n) = y) =
      Finset.univ.map (snocPermEmb y) := by
  have hsub : ∀ z : Fin (n + 1),
      Finset.univ.map (snocPermEmb z) ⊆
        Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦ σ (Fin.last n) = z := by
    intro z σ hσ
    obtain ⟨τ, -, rfl⟩ := Finset.mem_map.mp hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, snocPerm_last z τ⟩
  have hle : ∀ z ∈ (Finset.univ : Finset (Fin (n + 1))),
      (Finset.univ.map (snocPermEmb z)).card ≤
        (Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦ σ (Fin.last n) = z).card :=
    fun z _ ↦ Finset.card_le_card (hsub z)
  have hsum : ∑ z : Fin (n + 1), (Finset.univ.map (snocPermEmb z)).card =
      ∑ z : Fin (n + 1),
        (Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦ σ (Fin.last n) = z).card := by
    have hlhs : ∑ z : Fin (n + 1), (Finset.univ.map (snocPermEmb z)).card = (n + 1).factorial := by
      simp [Fintype.card_perm, Nat.factorial_succ]
    have hrhs : ∑ z : Fin (n + 1),
        (Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦ σ (Fin.last n) = z).card =
          (Finset.univ : Finset (Perm (Fin (n + 1)))).card :=
      (Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _).symm
    rw [hlhs, hrhs, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hcard := (Finset.sum_eq_sum_iff_of_le hle).mp hsum y (Finset.mem_univ y)
  exact (Finset.eq_of_subset_of_card_le (hsub y) hcard.ge).symm

/-- Descent-count evolution under `snocPerm`: appending `y : Fin (m + 2)` to
`τ : Perm (Fin (m + 1))` preserves all interior comparisons and creates a terminal descent iff
`y.val ≤ (τ (Fin.last m)).val`. -/
private lemma descentCount_snocPerm {m : ℕ} (y : Fin (m + 2)) (τ : Perm (Fin (m + 1))) :
    (snocPerm y τ).descentCount =
      if y.val ≤ (τ (Fin.last m)).val then τ.descentCount + 1 else τ.descentCount := by
  rw [descentCount_succ_eq_card_filter, descentCount_succ_eq_card_filter]
  let D : Finset (Fin m) := Finset.univ.filter fun a : Fin m ↦ τ a.succ < τ a.castSucc
  have hlast_cmp : y < y.succAbove (τ (Fin.last m)) ↔ y.val ≤ (τ (Fin.last m)).val := by
    by_cases hlt : (τ (Fin.last m)).castSucc < y
    · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      have h1 : ¬ y < (τ (Fin.last m)).castSucc := not_lt.mpr hlt.le
      have h2 : ¬ y.val ≤ (τ (Fin.last m)).val := by
        simp only [Fin.lt_def, Fin.val_castSucc] at hlt
        omega
      exact iff_of_false h1 h2
    · have hge : y ≤ (τ (Fin.last m)).castSucc := not_lt.mp hlt
      rw [Fin.succAbove_of_le_castSucc _ _ hge]
      have h1 : y < (τ (Fin.last m)).succ := lt_of_le_of_lt hge Fin.castSucc_lt_succ
      have h2 : y.val ≤ (τ (Fin.last m)).val := by
        simpa [Fin.le_def] using hge
      exact iff_of_true h1 h2
  have hpart : (Finset.univ.filter fun r : Fin (m + 1) ↦
      snocPerm y τ r.succ < snocPerm y τ r.castSucc) =
      if y.val ≤ (τ (Fin.last m)).val then
        insert (Fin.last m) (D.map Fin.castSuccEmb)
      else
        D.map Fin.castSuccEmb := by
    ext r
    refine Fin.lastCases ?_ (fun a ↦ ?_) r
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_last,
        snocPerm_last, snocPerm_castSucc, hlast_cmp]
      split_ifs with h
      · simp [h]
      · simp [h]
    · have hsucc : a.castSucc.succ = a.succ.castSucc := Fin.succ_castSucc a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsucc, snocPerm_castSucc,
        Fin.succAbove_lt_succAbove_iff]
      split_ifs <;> simp [D, Fin.castSucc_ne_last]
  rw [hpart]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map]
  · rw [Finset.card_map]

end Equiv.Perm

/-! ### 2. Refined Eulerian numbers: sums, centrosymmetry, recurrence, and positivity -/

namespace Nat

/-- The **refined Eulerian number** $A(d, i, j)$ (Brenti–Welker 2008; Mu–Welker 2024), counting
for $d \ge 1$ the permutations $\sigma \in \mathfrak{S}_d$ with $\mathrm{des}(\sigma) = i$ and
$(\sigma(d - 1)) + j + 1 = d$ (corresponding on $\{1, \dots, d\}$ to $\mathrm{des}(\sigma) = i$ and
$\sigma(d) = d - j$), with $A(0, i, j) = 0$. -/
def refinedEulerianNumber (d i j : ℕ) : ℕ :=
  (Equiv.Perm.refinedEulerianSet d i j).card

/-- Definitional equality
`d.refinedEulerianNumber i j = (Equiv.Perm.refinedEulerianSet d i j).card`. -/
theorem refinedEulerianNumber_def (d i j : ℕ) :
    refinedEulerianNumber d i j = (Equiv.Perm.refinedEulerianSet d i j).card := rfl

/-- Boundary vanishing at $d = 0$: `refinedEulerianNumber 0 i j = 0`. -/
@[simp, grind =]
theorem refinedEulerianNumber_zero (i j : ℕ) : refinedEulerianNumber 0 i j = 0 := rfl

/-- Row-index vanishing: `d.refinedEulerianNumber i j = 0` whenever `d ≤ i`. -/
theorem refinedEulerianNumber_eq_zero_of_le_left {d i j : ℕ} (hi : d ≤ i) :
    d.refinedEulerianNumber i j = 0 := by
  rw [refinedEulerianNumber_def, Equiv.Perm.refinedEulerianSet_eq_empty_of_le_left hi,
    Finset.card_empty]

/-- Column-index vanishing: `d.refinedEulerianNumber i j = 0` whenever `d ≤ j`. -/
theorem refinedEulerianNumber_eq_zero_of_le_right {d i j : ℕ} (hj : d ≤ j) :
    d.refinedEulerianNumber i j = 0 := by
  rw [refinedEulerianNumber_def, Equiv.Perm.refinedEulerianSet_eq_empty_of_le_right hj,
    Finset.card_empty]

/-- Complete evaluation at $d = 1$: `refinedEulerianNumber 1 i j` equals `1` at `(0, 0)` and `0`
otherwise. -/
theorem refinedEulerianNumber_one (i j : ℕ) :
    refinedEulerianNumber 1 i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  rw [refinedEulerianNumber_def]
  split_ifs with hij
  · obtain ⟨rfl, rfl⟩ := hij
    have huniv : Equiv.Perm.refinedEulerianSet 1 0 0 = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun σ ↦ ?_
      rw [Equiv.Perm.mem_refinedEulerianSet_succ_iff]
      exact ⟨by simp, by simp⟩
    rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_one]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro σ hσ
    rw [Equiv.Perm.mem_refinedEulerianSet_succ_iff, Equiv.Perm.descentCount_one,
      Subsingleton.elim (σ (Fin.last 0)) 0] at hσ
    exact hij ⟨hσ.1.symm, by omega⟩

/-- Base evaluation $A(1, 0, 0) = 1$. -/
@[simp, grind =]
theorem refinedEulerianNumber_one_zero_zero : refinedEulerianNumber 1 0 0 = 1 := by
  rw [refinedEulerianNumber_one]
  simp

/-- **Row sum of refined Eulerian numbers**: for every $d \ge 1$ and $i \in \mathbb{N}$, summing
$A(d, i, j)$ across $0 \le j < d$ recovers the Eulerian number $E(d, i)$. -/
theorem sum_refinedEulerianNumber_right {d : ℕ} (hd : 1 ≤ d) (i : ℕ) :
    ∑ j ∈ Finset.range d, d.refinedEulerianNumber i j = d.eulerianNumber i := by
  rcases d with _ | m
  · omega
  · rw [← Equiv.Perm.card_filter_descentCount_eq_eulerianNumber]
    let S := Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ.descentCount = i
    have hmaps : ∀ σ ∈ S, m - (σ (Fin.last m)).val ∈ Finset.range (m + 1) := by
      intro σ _
      exact Finset.mem_range.mpr (by omega)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [refinedEulerianNumber_def]
    congr 1
    ext σ
    simp only [Equiv.Perm.mem_refinedEulerianSet_succ_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, S]
    have hlt := (σ (Fin.last m)).isLt
    exact and_congr_right fun _ ↦ by omega

/-- Sharpness witness for `1 ≤ d` in `sum_refinedEulerianNumber_right`: at `d = 0` and `i = 0`,
the empty range sum is `0` while `eulerianNumber 0 0 = 1`. -/
theorem sum_refinedEulerianNumber_right_zero_ne :
    ∑ j ∈ Finset.range 0, (0 : ℕ).refinedEulerianNumber 0 j ≠ (0 : ℕ).eulerianNumber 0 := by
  simp

/-- Top-row evaluation ($i = 0$): for $d \ge 1$ and every $j \in \mathbb{N}$,
$A(d, 0, j) = \delta_{j, 0}$. -/
theorem refinedEulerianNumber_zero_left {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    d.refinedEulerianNumber 0 j = if j = 0 then 1 else 0 := by
  rcases d with _ | m
  · omega
  · have hmem1 : (1 : Equiv.Perm (Fin (m + 1))) ∈ Equiv.Perm.refinedEulerianSet (m + 1) 0 0 := by
      rw [Equiv.Perm.mem_refinedEulerianSet_succ_iff]
      simp [Fin.val_last]
    have hge1 : 1 ≤ (m + 1).refinedEulerianNumber 0 0 :=
      Finset.card_pos.mpr ⟨1, hmem1⟩
    have hsum := sum_refinedEulerianNumber_right (Nat.succ_pos m) 0
    rw [eulerianNumber_succ_zero] at hsum
    have hsplit : (m + 1).refinedEulerianNumber 0 0 +
        ∑ k ∈ (Finset.range (m + 1)).erase 0, (m + 1).refinedEulerianNumber 0 k = 1 := by
      rwa [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos m))] at hsum
    split_ifs with hj
    · subst hj
      omega
    · by_cases hlt : j < m + 1
      · have hjmem : j ∈ (Finset.range (m + 1)).erase 0 :=
          Finset.mem_erase.mpr ⟨hj, Finset.mem_range.mpr hlt⟩
        have hle := Finset.single_le_sum
          (f := fun k ↦ (m + 1).refinedEulerianNumber 0 k) (fun _ _ ↦ Nat.zero_le _) hjmem
        omega
      · exact refinedEulerianNumber_eq_zero_of_le_right (not_lt.mp hlt)

/-- **Centrosymmetry of refined Eulerian numbers**: for $i < d$ and $j < d$,
$A(d, d - 1 - i, d - 1 - j) = A(d, i, j)$. -/
theorem refinedEulerianNumber_sub {d i j : ℕ} (hi : i < d) (hj : j < d) :
    d.refinedEulerianNumber (d - 1 - i) (d - 1 - j) = d.refinedEulerianNumber i j := by
  rw [refinedEulerianNumber_def, refinedEulerianNumber_def,
    ← Equiv.Perm.map_revPerm_mul_refinedEulerianSet hi hj, Finset.card_map]

/-- Bottom-row evaluation ($i = d - 1$): for $d \ge 1$ and every $j \in \mathbb{N}$,
$A(d, d - 1, j) = \delta_{j, d - 1}$. -/
theorem refinedEulerianNumber_pred_left {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    d.refinedEulerianNumber (d - 1) j = if j = d - 1 then 1 else 0 := by
  by_cases hj : j < d
  · have hsub := refinedEulerianNumber_sub (d := d) (i := 0) (j := d - 1 - j)
      (by omega) (by omega)
    have hjj : d - 1 - (d - 1 - j) = j := by omega
    rw [Nat.sub_zero, hjj] at hsub
    rw [hsub, refinedEulerianNumber_zero_left hd]
    split_ifs <;> omega
  · rw [refinedEulerianNumber_eq_zero_of_le_right (not_lt.mp hj)]
    split_ifs <;> omega

/-- **Column sum of refined Eulerian numbers**: for every $j < d$, summing $A(d, i, j)$ across
$0 \le i < d$ yields $(d - 1)!$. -/
theorem sum_refinedEulerianNumber_left {d j : ℕ} (hj : j < d) :
    ∑ i ∈ Finset.range d, d.refinedEulerianNumber i j = (d - 1).factorial := by
  rcases d with _ | m
  · omega
  · rw [Nat.add_sub_cancel]
    let y : Fin (m + 1) := ⟨m - j, by omega⟩
    let F := Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ (Fin.last m) = y
    have hFcard : F.card = m.factorial := by
      dsimp only [F]
      rw [Equiv.Perm.filter_last_eq_map_snocPerm y, Finset.card_map, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin]
    have hmaps : ∀ σ ∈ F, σ.descentCount ∈ Finset.range (m + 1) := by
      intro σ _
      have hle := σ.descentCount_le_pred
      exact Finset.mem_range.mpr (by omega)
    rw [← hFcard, Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [refinedEulerianNumber_def]
    congr 1
    ext σ
    simp [Equiv.Perm.mem_refinedEulerianSet_succ_iff_last_eq hj, F, y, and_comm]

/-- **Two-sum recurrence for refined Eulerian numbers**: for $d \ge 1$, $i \in \mathbb{N}$, and
$j < d + 1$,
$$
  A(d + 1, i, j)
  = \mathbf{1}_{i \ge 1} \sum_{k = 0}^{j - 1} A(d, i - 1, k) + \sum_{k = j}^{d - 1} A(d, i, k).
$$ -/
theorem refinedEulerianNumber_succ {d : ℕ} (hd : 1 ≤ d) (i : ℕ) {j : ℕ} (hj : j < d + 1) :
    (d + 1).refinedEulerianNumber i j =
      (if 1 ≤ i then ∑ k ∈ Finset.range j, d.refinedEulerianNumber (i - 1) k else 0) +
        ∑ k ∈ Finset.Ico j d, d.refinedEulerianNumber i k := by
  rcases d with _ | m
  · omega
  · let y : Fin (m + 2) := ⟨m + 1 - j, by omega⟩
    have hset : Equiv.Perm.refinedEulerianSet (m + 2) i j =
        (Finset.univ.filter fun τ : Equiv.Perm (Fin (m + 1)) ↦
          (Equiv.Perm.snocPerm y τ).descentCount = i).map (Equiv.Perm.snocPermEmb y) := by
      ext σ
      rw [Equiv.Perm.mem_refinedEulerianSet_succ_iff_last_eq hj]
      have hmem : σ (Fin.last (m + 1)) = y ↔ σ ∈ Finset.univ.map (Equiv.Perm.snocPermEmb y) := by
        rw [← Equiv.Perm.filter_last_eq_map_snocPerm y, Finset.mem_filter,
          and_iff_right (Finset.mem_univ σ)]
      rw [and_comm, hmem]
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨τ, rfl⟩, hdes⟩
        exact ⟨τ, hdes, rfl⟩
      · rintro ⟨τ, hdes, rfl⟩
        exact ⟨⟨τ, rfl⟩, hdes⟩
    rw [refinedEulerianNumber_def, hset, Finset.card_map]
    let S := Finset.univ.filter fun τ : Equiv.Perm (Fin (m + 1)) ↦
      (Equiv.Perm.snocPerm y τ).descentCount = i
    have hmaps : ∀ τ ∈ S, m - (τ (Fin.last m)).val ∈ Finset.range (m + 1) :=
      fun τ _ ↦ Finset.mem_range.mpr (by omega)
    change S.card = _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hunion : Finset.range (m + 1) = Finset.range j ∪ Finset.Ico j (m + 1) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range j) (Finset.Ico j (m + 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1
      rw [Finset.mem_Ico] at hk2
      omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    · split_ifs with hi
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [refinedEulerianNumber_def]
        congr 1
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S,
          Equiv.Perm.descentCount_snocPerm, Equiv.Perm.mem_refinedEulerianSet_succ_iff]
        have hlt := (τ (Fin.last m)).isLt
        constructor
        · rintro ⟨hdes, rfl⟩
          have hy : y.val ≤ (τ (Fin.last m)).val := by dsimp [y]; omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h] at hdes
          exact ⟨by omega, by omega⟩
        · rintro ⟨hdes, hlast⟩
          have hy : y.val ≤ (τ (Fin.last m)).val := by dsimp [y]; omega
          refine ⟨?_, by omega⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
          omega
      · refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S,
          Equiv.Perm.descentCount_snocPerm] at hτ
        rw [Finset.mem_range] at hk
        have hlt := (τ (Fin.last m)).isLt
        have hy : y.val ≤ (τ (Fin.last m)).val := by dsimp [y]; omega
        have hdes := hτ.1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h] at hdes
        omega
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      rw [refinedEulerianNumber_def]
      congr 1
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S,
        Equiv.Perm.descentCount_snocPerm, Equiv.Perm.mem_refinedEulerianSet_succ_iff]
      have hlt := (τ (Fin.last m)).isLt
      constructor
      · rintro ⟨hdes, rfl⟩
        have hy : ¬ y.val ≤ (τ (Fin.last m)).val := by dsimp [y]; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy] at hdes
        exact ⟨hdes, by omega⟩
      · rintro ⟨hdes, hlast⟩
        have hy : ¬ y.val ≤ (τ (Fin.last m)).val := by dsimp [y]; omega
        refine ⟨?_, by omega⟩
        rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hy]

/-- Sharpness witness for `1 ≤ d` in `refinedEulerianNumber_succ`: at `d = 0, i = 0, j = 0`,
`refinedEulerianNumber 1 0 0 = 1` whereas the recurrence right-hand side is `0`. -/
theorem refinedEulerianNumber_succ_zero_ne :
    (0 + 1).refinedEulerianNumber 0 0 ≠
      (if 1 ≤ 0 then ∑ k ∈ Finset.range 0, (0 : ℕ).refinedEulerianNumber (0 - 1) k else 0) +
        ∑ k ∈ Finset.Ico 0 0, (0 : ℕ).refinedEulerianNumber 0 k := by
  simp

/-- Sharpness witness for `j < d + 1` in `refinedEulerianNumber_succ`: at `d = 1, i = 1, j = 2`,
`refinedEulerianNumber 2 1 2 = 0` whereas the unguarded formula evaluates to `1`. -/
theorem refinedEulerianNumber_succ_ge_ne :
    (1 + 1).refinedEulerianNumber 1 2 ≠
      (if 1 ≤ 1 then ∑ k ∈ Finset.range 2, (1 : ℕ).refinedEulerianNumber (1 - 1) k else 0) +
        ∑ k ∈ Finset.Ico 2 1, (1 : ℕ).refinedEulerianNumber 1 k := by
  rw [refinedEulerianNumber_eq_zero_of_le_right (le_refl 2)]
  simp [refinedEulerianNumber_one]

/-- Strict interior positivity of refined Eulerian numbers: for $0 < i < d - 1$ and $j < d$,
$A(d, i, j) > 0$. -/
theorem refinedEulerianNumber_pos_of_lt {d i j : ℕ} (hi0 : 0 < i) (hid : i < d - 1) (hj : j < d) :
    0 < d.refinedEulerianNumber i j := by
  induction d generalizing i j with
  | zero => omega
  | succ m ih =>
    have hm2 : 2 ≤ m := by omega
    rw [refinedEulerianNumber_succ (by omega : 1 ≤ m) i hj,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 1 ≤ i) h]
    rcases eq_or_ne j 0 with rfl | hj0
    · have hmem : m - 1 ∈ Finset.Ico 0 m := Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
      have hpos : 0 < m.refinedEulerianNumber i (m - 1) := by
        by_cases him : i = m - 1
        · rw [him, refinedEulerianNumber_pred_left (by omega : 1 ≤ m)]
          simp
        · exact ih hi0 (by omega) (by omega)
      exact lt_of_lt_of_le hpos (le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
        (Nat.le_add_left _ _))
    · have hmem : 0 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
      have hpos : 0 < m.refinedEulerianNumber (i - 1) 0 := by
        by_cases hi1 : i - 1 = 0
        · rw [hi1, refinedEulerianNumber_zero_left (by omega : 1 ≤ m)]
          simp
        · exact ih (by omega) (by omega) (by omega)
      exact lt_of_lt_of_le hpos (le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
        (Nat.le_add_right _ _))

/-- **Zero characterization for refined Eulerian numbers**: for $i < d$ and $j < d$,
$A(d, i, j) = 0$ if and only if $(i = 0 \land j \neq 0)$ or $(i = d - 1 \land j \neq d - 1)$. -/
theorem refinedEulerianNumber_eq_zero_iff {d i j : ℕ} (hi : i < d) (hj : j < d) :
    d.refinedEulerianNumber i j = 0 ↔ (i = 0 ∧ j ≠ 0) ∨ (i = d - 1 ∧ j ≠ d - 1) := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [refinedEulerianNumber_zero_left (by omega : 1 ≤ d)]
    split_ifs with hj0
    · subst hj0
      simp
    · simp [hj0]
  · by_cases hid : i = d - 1
    · subst hid
      rw [refinedEulerianNumber_pred_left (by omega : 1 ≤ d)]
      split_ifs with hjd
      · subst hjd
        simp
      · simp [hjd]
    · have hpos := refinedEulerianNumber_pos_of_lt (by omega : 0 < i) (by omega : i < d - 1) hj
      exact iff_of_false hpos.ne' (by simp [hi0, hid])

/-- **Strict-positivity characterization for refined Eulerian numbers**: for $i < d$ and $j < d$,
$0 < A(d, i, j)$ if and only if $(i \neq 0 \lor j = 0)$ and $(i \neq d - 1 \lor j = d - 1)$. -/
theorem refinedEulerianNumber_pos_iff {d i j : ℕ} (hi : i < d) (hj : j < d) :
    0 < d.refinedEulerianNumber i j ↔ (i ≠ 0 ∨ j = 0) ∧ (i ≠ d - 1 ∨ j = d - 1) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, refinedEulerianNumber_eq_zero_iff hi hj, not_or,
    Classical.not_and_iff_not_or_not, Classical.not_and_iff_not_or_not, not_ne_iff, not_ne_iff]

/-! ### 3. Refined Eulerian matrices, border Laplace reduction, and small-dimension TP -/

/-- The $d \times d$ **refined Eulerian matrix** `(A(d, i, j))_{0 ≤ i, j < d}` over a semiring `R`,
representing for $d \ge 2$ the $h$-vector transformation matrix of barycentric subdivision on
$(d - 2)$-dimensional simplicial complexes. -/
def refinedEulerianMatrix (R : Type*) [Semiring R] (d : ℕ) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j ↦ (d.refinedEulerianNumber i.val j.val : R)

/-- Definitional expansion of `Nat.refinedEulerianMatrix`. -/
theorem refinedEulerianMatrix_def (R : Type*) [Semiring R] (d : ℕ) :
    refinedEulerianMatrix R d =
      Matrix.of fun i j ↦ (d.refinedEulerianNumber i.val j.val : R) := rfl

/-- Entrywise evaluation of `Nat.refinedEulerianMatrix`. -/
@[simp, grind =]
theorem refinedEulerianMatrix_apply (R : Type*) [Semiring R] (d : ℕ) (i j : Fin d) :
    refinedEulerianMatrix R d i j = (d.refinedEulerianNumber i.val j.val : R) := rfl

/-- Semiring-homomorphism functoriality for `Nat.refinedEulerianMatrix`. -/
theorem refinedEulerianMatrix_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (d : ℕ) :
    (refinedEulerianMatrix R d).map f = refinedEulerianMatrix S d := by
  ext i j
  simp

/-- Entrywise centrosymmetry of `Nat.refinedEulerianMatrix`: reversing both row and column indices
via `Fin.rev` leaves every entry invariant. -/
theorem refinedEulerianMatrix_apply_rev (R : Type*) [Semiring R] (d : ℕ) (i j : Fin d) :
    refinedEulerianMatrix R d i.rev j.rev = refinedEulerianMatrix R d i j := by
  simp only [refinedEulerianMatrix_apply, Fin.val_rev]
  have hi' : d - (i.val + 1) = d - 1 - i.val := by omega
  have hj' : d - (j.val + 1) = d - 1 - j.val := by omega
  rw [hi', hj', refinedEulerianNumber_sub i.isLt j.isLt]

/-- Matrix centrosymmetry of `Nat.refinedEulerianMatrix`:
`(refinedEulerianMatrix R d).submatrix Fin.rev Fin.rev = refinedEulerianMatrix R d`. -/
@[simp, grind =]
theorem refinedEulerianMatrix_submatrix_rev (R : Type*) [Semiring R] (d : ℕ) :
    (refinedEulerianMatrix R d).submatrix Fin.rev Fin.rev = refinedEulerianMatrix R d := by
  ext i j
  exact refinedEulerianMatrix_apply_rev R d i j

/-- At $d = 1$, `refinedEulerianMatrix R 1` is the $1 \times 1$ identity matrix. -/
@[simp]
theorem refinedEulerianMatrix_one (R : Type*) [Semiring R] :
    refinedEulerianMatrix R 1 = 1 := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp

private lemma refinedEulerianMatrix_row_zero (m : ℕ) (R : Type*) [Semiring R]
    (j : Fin (m + 2)) :
    refinedEulerianMatrix R (m + 2) 0 j = if j = 0 then 1 else 0 := by
  rw [refinedEulerianMatrix_apply, Fin.val_zero,
    refinedEulerianNumber_zero_left (by omega : 1 ≤ m + 2)]
  by_cases hj : j = 0
  · subst hj
    simp
  · have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [hj, hjv]

private lemma refinedEulerianMatrix_row_last (m : ℕ) (R : Type*) [Semiring R]
    (j : Fin (m + 2)) :
    refinedEulerianMatrix R (m + 2) (Fin.last (m + 1)) j =
      if j = Fin.last (m + 1) then 1 else 0 := by
  rw [refinedEulerianMatrix_apply, Fin.val_last]
  change ((m + 2).refinedEulerianNumber (m + 2 - 1) j.val : R) = _
  rw [refinedEulerianNumber_pred_left (by omega : 1 ≤ m + 2)]
  by_cases hj : j = Fin.last (m + 1)
  · subst hj
    simp
  · have hjv : j.val ≠ m + 2 - 1 := fun h ↦ hj (Fin.ext (by simpa using h))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjv, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    simp

/-- At $d = 2$, `refinedEulerianMatrix R 2` is the $2 \times 2$ identity matrix. -/
@[simp]
theorem refinedEulerianMatrix_two (R : Type*) [Semiring R] :
    refinedEulerianMatrix R 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using refinedEulerianMatrix_row_zero 0 R 0
  · simpa using refinedEulerianMatrix_row_zero 0 R 1
  · simpa using refinedEulerianMatrix_row_last 0 R 0
  · simpa using refinedEulerianMatrix_row_last 0 R 1

private lemma refinedEulerianNumber_three_eval :
    (3 : ℕ).refinedEulerianNumber 1 0 = 1 ∧
      (3 : ℕ).refinedEulerianNumber 1 1 = 2 ∧
      (3 : ℕ).refinedEulerianNumber 1 2 = 1 := by
  have h10 := refinedEulerianNumber_succ (d := 2) (by omega) 1 (j := 0) (by omega)
  have h11 := refinedEulerianNumber_succ (d := 2) (by omega) 1 (j := 1) (by omega)
  have h12 := refinedEulerianNumber_succ (d := 2) (by omega) 1 (j := 2) (by omega)
  have ha00 : (2 : ℕ).refinedEulerianNumber 0 0 = 1 := by simp [refinedEulerianNumber_zero_left]
  have ha01 : (2 : ℕ).refinedEulerianNumber 0 1 = 0 := by simp [refinedEulerianNumber_zero_left]
  have ha10 : (2 : ℕ).refinedEulerianNumber 1 0 = 0 :=
    refinedEulerianNumber_pred_left (d := 2) (by omega) 0
  have ha11 : (2 : ℕ).refinedEulerianNumber 1 1 = 1 :=
    refinedEulerianNumber_pred_left (d := 2) (by omega) 1
  have hico0 : Finset.Ico 0 2 = {0, 1} := by decide
  have hico1 : Finset.Ico 1 2 = {1} := by decide
  have hico2 : Finset.Ico 2 2 = ∅ := by decide
  have hr1 : Finset.range 1 = {0} := by decide
  have hr2 : Finset.range 2 = {0, 1} := by decide
  rw [hico0] at h10
  rw [hr1, hico1] at h11
  rw [hr2, hico2] at h12
  simp only [le_refl, ↓reduceIte, Nat.sub_self, Finset.range_zero, Finset.sum_empty, zero_add,
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton, add_zero,
    ha00, ha01, ha10, ha11] at h10 h11 h12
  exact ⟨h10, h11, h12⟩

private lemma refinedEulerianNumber_four_row_one :
    (4 : ℕ).refinedEulerianNumber 1 0 = 4 ∧
      (4 : ℕ).refinedEulerianNumber 1 1 = 4 ∧
      (4 : ℕ).refinedEulerianNumber 1 2 = 2 ∧
      (4 : ℕ).refinedEulerianNumber 1 3 = 1 := by
  obtain ⟨h3_10, h3_11, h3_12⟩ := refinedEulerianNumber_three_eval
  have ha00 : (3 : ℕ).refinedEulerianNumber 0 0 = 1 := by simp [refinedEulerianNumber_zero_left]
  have ha01 : (3 : ℕ).refinedEulerianNumber 0 1 = 0 := by simp [refinedEulerianNumber_zero_left]
  have ha02 : (3 : ℕ).refinedEulerianNumber 0 2 = 0 := by simp [refinedEulerianNumber_zero_left]
  have g0 := refinedEulerianNumber_succ (d := 3) (by omega) 1 (j := 0) (by omega)
  have g1 := refinedEulerianNumber_succ (d := 3) (by omega) 1 (j := 1) (by omega)
  have g2 := refinedEulerianNumber_succ (d := 3) (by omega) 1 (j := 2) (by omega)
  have g3 := refinedEulerianNumber_succ (d := 3) (by omega) 1 (j := 3) (by omega)
  have hi0 : Finset.Ico 0 3 = {0, 1, 2} := by decide
  have hi1 : Finset.Ico 1 3 = {1, 2} := by decide
  have hi2 : Finset.Ico 2 3 = {2} := by decide
  have hi3 : Finset.Ico 3 3 = ∅ := by decide
  have hr1 : Finset.range 1 = {0} := by decide
  have hr2 : Finset.range 2 = {0, 1} := by decide
  have hr3 : Finset.range 3 = {0, 1, 2} := by decide
  rw [hi0] at g0
  rw [hr1, hi1] at g1
  rw [hr2, hi2] at g2
  rw [hr3, hi3] at g3
  simp only [le_refl, ↓reduceIte, Nat.sub_self, Finset.range_zero, Finset.sum_empty,
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)),
    Finset.sum_singleton, h3_10, h3_11, h3_12, ha00, ha01, ha02] at g0 g1 g2 g3
  exact ⟨g0, g1, g2, g3⟩

private lemma refinedEulerianNumber_four_row_two :
    (4 : ℕ).refinedEulerianNumber 2 0 = 1 ∧
      (4 : ℕ).refinedEulerianNumber 2 1 = 2 ∧
      (4 : ℕ).refinedEulerianNumber 2 2 = 4 ∧
      (4 : ℕ).refinedEulerianNumber 2 3 = 4 := by
  obtain ⟨h0, h1, h2, h3⟩ := refinedEulerianNumber_four_row_one
  have s0 := refinedEulerianNumber_sub (d := 4) (i := 1) (j := 3) (by omega) (by omega)
  have s1 := refinedEulerianNumber_sub (d := 4) (i := 1) (j := 2) (by omega) (by omega)
  have s2 := refinedEulerianNumber_sub (d := 4) (i := 1) (j := 1) (by omega) (by omega)
  have s3 := refinedEulerianNumber_sub (d := 4) (i := 1) (j := 0) (by omega) (by omega)
  exact ⟨s0.trans h3, s1.trans h2, s2.trans h1, s3.trans h0⟩

/-- Explicit evaluation of `refinedEulerianMatrix R 3`. -/
theorem refinedEulerianMatrix_three (R : Type*) [Semiring R] :
    refinedEulerianMatrix R 3 = !![1, 0, 0; 1, 2, 1; 0, 0, 1] := by
  obtain ⟨h10, h11, h12⟩ := refinedEulerianNumber_three_eval
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using refinedEulerianMatrix_row_zero 1 R 0
  · simpa using refinedEulerianMatrix_row_zero 1 R 1
  · simpa using refinedEulerianMatrix_row_zero 1 R 2
  · simp [refinedEulerianMatrix_apply, h10]
  · simp [refinedEulerianMatrix_apply, h11]
  · simp [refinedEulerianMatrix_apply, h12]
  · simpa using refinedEulerianMatrix_row_last 1 R 0
  · simpa using refinedEulerianMatrix_row_last 1 R 1
  · simpa using refinedEulerianMatrix_row_last 1 R 2

/-- Explicit evaluation of `refinedEulerianMatrix R 4`. -/
theorem refinedEulerianMatrix_four (R : Type*) [Semiring R] :
    refinedEulerianMatrix R 4 = !![1, 0, 0, 0; 4, 4, 2, 1; 1, 2, 4, 4; 0, 0, 0, 1] := by
  obtain ⟨h10, h11, h12, h13⟩ := refinedEulerianNumber_four_row_one
  obtain ⟨h20, h21, h22, h23⟩ := refinedEulerianNumber_four_row_two
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using refinedEulerianMatrix_row_zero 2 R 0
  · simpa using refinedEulerianMatrix_row_zero 2 R 1
  · simpa using refinedEulerianMatrix_row_zero 2 R 2
  · simpa using refinedEulerianMatrix_row_zero 2 R 3
  · simp [refinedEulerianMatrix_apply, h10]
  · simp [refinedEulerianMatrix_apply, h11]
  · simp [refinedEulerianMatrix_apply, h12]
  · simp [refinedEulerianMatrix_apply, h13]
  · simp [refinedEulerianMatrix_apply, h20]
  · simp [refinedEulerianMatrix_apply, h21]
  · simp [refinedEulerianMatrix_apply, h22]
  · simp [refinedEulerianMatrix_apply, h23]
  · simpa using refinedEulerianMatrix_row_last 2 R 0
  · simpa using refinedEulerianMatrix_row_last 2 R 1
  · simpa using refinedEulerianMatrix_row_last 2 R 2
  · simpa using refinedEulerianMatrix_row_last 2 R 3

/-- Top-row Laplace reduction for any square matrix whose row `0` equals the first standard basis
vector: every minor with `rows 0 = 0` vanishes if `cols 0 ≠ 0` and equals the complementary minor
on `(rows ∘ Fin.succ, cols ∘ Fin.succ)` if `cols 0 = 0`. -/
private lemma det_submatrix_of_row_zero {m r : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (h0 : ∀ j : Fin (m + 2), M 0 j = if j = 0 then 1 else 0)
    {rows cols : Fin (r + 1) → Fin (m + 2)} (hcols : StrictMono cols)
    (hr0 : rows 0 = 0) :
    (M.submatrix rows cols).det =
      if cols 0 = 0 then (M.submatrix (rows ∘ Fin.succ) (cols ∘ Fin.succ)).det else 0 := by
  split_ifs with hc0
  · have hhead : M (rows 0) (cols 0) = 1 := by simp [hr0, hc0, h0]
    have htail : ∑ j : Fin r, (-1 : R) ^ (j.succ : ℕ) * (M.submatrix rows cols) 0 j.succ *
        ((M.submatrix rows cols).submatrix Fin.succ j.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hjne : cols j.succ ≠ 0 := by
        have hpos : 0 < cols j.succ := hc0 ▸ hcols (Fin.succ_pos j)
        exact hpos.ne'
      simp [Matrix.submatrix_apply, hr0, h0, hjne]
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, htail, add_zero]
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, hhead,
      Matrix.submatrix_submatrix]
    congr 2
  · refine Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ ?_
    have hjne : cols j ≠ 0 := by
      have hpos : 0 < cols 0 := Fin.pos_iff_ne_zero.mpr hc0
      exact (lt_of_lt_of_le hpos (hcols.monotone (Fin.zero_le j))).ne'
    simp [Matrix.submatrix_apply, hr0, h0, hjne]

/-- Bottom-row Laplace reduction for any square matrix whose last row equals the last standard
basis vector. -/
private lemma det_submatrix_of_row_last {m s : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (hlast : ∀ j : Fin (m + 2), M (Fin.last (m + 1)) j = if j = Fin.last (m + 1) then 1 else 0)
    {rows cols : Fin (s + 1) → Fin (m + 2)} (hcols : StrictMono cols)
    (hrs : rows (Fin.last s) = Fin.last (m + 1)) :
    (M.submatrix rows cols).det =
      if cols (Fin.last s) = Fin.last (m + 1) then
        (M.submatrix (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc)).det
      else 0 := by
  split_ifs with hcs
  · rw [Matrix.det_succ_row _ (Fin.last s), Fin.sum_univ_castSucc]
    have hinit : ∑ j : Fin s, (-1 : R) ^ ((Fin.last s : ℕ) + (j.castSucc : ℕ)) *
        (M.submatrix rows cols) (Fin.last s) j.castSucc *
        ((M.submatrix rows cols).submatrix (Fin.last s).succAbove j.castSucc.succAbove).det =
          0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hjne : cols j.castSucc ≠ Fin.last (m + 1) := by
        have hlt : cols j.castSucc < Fin.last (m + 1) :=
          hcs ▸ hcols (Fin.castSucc_lt_last j)
        exact hlt.ne
      simp [Matrix.submatrix_apply, hrs, hlast, hjne]
    have hsign : (-1 : R) ^ ((Fin.last s : ℕ) + (Fin.last s : ℕ)) = 1 := by
      rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hterm : M (rows (Fin.last s)) (cols (Fin.last s)) = 1 := by
      simp [hrs, hcs, hlast]
    rw [hinit, zero_add, hsign, one_mul, Matrix.submatrix_apply, hterm, one_mul,
      Fin.succAbove_last, Matrix.submatrix_submatrix]
  · refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last s) fun j ↦ ?_
    have hjne : cols j ≠ Fin.last (m + 1) := by
      have hlt : cols (Fin.last s) < Fin.last (m + 1) :=
        lt_of_le_of_ne (Fin.le_last _) hcs
      exact (lt_of_le_of_lt (hcols.monotone (Fin.le_last j)) hlt).ne
    simp [Matrix.submatrix_apply, hrs, hlast, hjne]

/-- **Border-row reduction for refined Eulerian matrices**: for $d = m + 2 \ge 2$,
`refinedEulerianMatrix R (m + 2)` is totally nonnegative as soon as all minors taking row indices
strictly inside `{1, …, m}` have nonnegative determinant. -/
private lemma isTotallyNonneg_refinedEulerianMatrix_of_interior {m : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (hint : ∀ ⦃t : ℕ⦄ ⦃rows cols : Fin t → Fin (m + 2)⦄,
      StrictMono rows → StrictMono cols →
      (∀ a : Fin t, 0 < rows a ∧ rows a < Fin.last (m + 1)) →
      0 ≤ ((refinedEulerianMatrix R (m + 2)).submatrix rows cols).det) :
    (refinedEulerianMatrix R (m + 2)).IsTotallyNonneg := by
  have h0 := refinedEulerianMatrix_row_zero m R
  have hlast := refinedEulerianMatrix_row_last m R
  have hno_zero : ∀ ⦃k : ℕ⦄ ⦃rows cols : Fin k → Fin (m + 2)⦄,
      StrictMono rows → StrictMono cols → (∀ a : Fin k, 0 < rows a) →
      0 ≤ ((refinedEulerianMatrix R (m + 2)).submatrix rows cols).det := by
    intro k rows cols hrows hcols hpos
    rcases k with _ | s
    · simp
    · by_cases hrs : rows (Fin.last s) = Fin.last (m + 1)
      · rw [det_submatrix_of_row_last _ hlast hcols hrs]
        split_ifs
        · refine hint (hrows.comp Fin.strictMono_castSucc) (hcols.comp Fin.strictMono_castSucc)
            fun a ↦ ⟨hpos a.castSucc, ?_⟩
          exact hrs ▸ hrows (Fin.castSucc_lt_last a)
        · exact le_rfl
      · refine hint hrows hcols fun a ↦ ⟨hpos a, ?_⟩
        exact lt_of_le_of_lt (hrows.monotone (Fin.le_last a))
          (lt_of_le_of_ne (Fin.le_last _) hrs)
  intro k rows cols hrows hcols
  rcases k with _ | r
  · simp
  · by_cases hr0 : rows 0 = 0
    · rw [det_submatrix_of_row_zero _ h0 hcols hr0]
      split_ifs
      · refine hno_zero (hrows.comp Fin.strictMono_succ) (hcols.comp Fin.strictMono_succ)
          fun a ↦ ?_
        exact hr0 ▸ hrows (Fin.succ_pos a)
      · exact le_rfl
    · refine hno_zero hrows hcols fun a ↦ ?_
      exact lt_of_lt_of_le (Fin.pos_iff_ne_zero.mpr hr0) (hrows.monotone (Fin.zero_le a))

/-- Determinant evaluation $\det A(1) = 1$. -/
@[grind =]
theorem det_refinedEulerianMatrix_one (R : Type*) [CommRing R] :
    (refinedEulerianMatrix R 1).det = 1 := by
  simp

/-- Determinant evaluation $\det A(2) = 1$. -/
@[grind =]
theorem det_refinedEulerianMatrix_two (R : Type*) [CommRing R] :
    (refinedEulerianMatrix R 2).det = 1 := by
  simp

/-- Determinant evaluation $\det A(3) = 2$. -/
@[simp, grind =]
theorem det_refinedEulerianMatrix_three (R : Type*) [CommRing R] :
    (refinedEulerianMatrix R 3).det = 2 := by
  obtain ⟨_, h11, _⟩ := refinedEulerianNumber_three_eval
  have hsub := det_submatrix_of_row_zero (m := 1) (r := 2) (refinedEulerianMatrix R 3)
    (refinedEulerianMatrix_row_zero 1 R) (rows := id) (cols := id) strictMono_id rfl
  have hsub2 := det_submatrix_of_row_last (m := 1) (s := 1) (refinedEulerianMatrix R 3)
    (refinedEulerianMatrix_row_last 1 R) (rows := Fin.succ) (cols := Fin.succ)
    Fin.strictMono_succ (Fin.succ_last 1)
  simp only [Matrix.submatrix_id_id, Function.id_comp, id_eq,
    Fin.succ_last, ↓reduceIte] at hsub hsub2
  rw [hsub, hsub2, Matrix.det_fin_one, Matrix.submatrix_apply, refinedEulerianMatrix_apply]
  change ((3 : ℕ).refinedEulerianNumber 1 1 : R) = 2
  rw [h11]
  simp

/-- Determinant evaluation $\det A(4) = 12$. -/
@[simp, grind =]
theorem det_refinedEulerianMatrix_four (R : Type*) [CommRing R] :
    (refinedEulerianMatrix R 4).det = 12 := by
  obtain ⟨_, h11, h12, _⟩ := refinedEulerianNumber_four_row_one
  obtain ⟨_, h21, h22, _⟩ := refinedEulerianNumber_four_row_two
  have hsub := det_submatrix_of_row_zero (m := 2) (r := 3) (refinedEulerianMatrix R 4)
    (refinedEulerianMatrix_row_zero 2 R) (rows := id) (cols := id) strictMono_id rfl
  have hsub2 := det_submatrix_of_row_last (m := 2) (s := 2) (refinedEulerianMatrix R 4)
    (refinedEulerianMatrix_row_last 2 R) (rows := Fin.succ) (cols := Fin.succ)
    Fin.strictMono_succ (Fin.succ_last 2)
  simp only [Matrix.submatrix_id_id, Function.id_comp, id_eq,
    Fin.succ_last, ↓reduceIte] at hsub hsub2
  rw [hsub, hsub2, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Function.comp_apply, refinedEulerianMatrix_apply,
    Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_one, zero_add]
  rw [h11, h22, h12, h21]
  norm_num

/-- Total nonnegativity of `refinedEulerianMatrix R 0`. -/
theorem isTotallyNonneg_refinedEulerianMatrix_zero (R : Type*)
    [CommRing R] [PartialOrder R] [IsOrderedRing R] :
    (refinedEulerianMatrix R 0).IsTotallyNonneg := by
  intro k rows _ _ _
  rcases k with _ | r
  · simp
  · exact Fin.elim0 (rows 0)

/-- Total nonnegativity of `refinedEulerianMatrix R 1`. -/
theorem isTotallyNonneg_refinedEulerianMatrix_one (R : Type*)
    [CommRing R] [PartialOrder R] [IsOrderedRing R] :
    (refinedEulerianMatrix R 1).IsTotallyNonneg := by
  rw [refinedEulerianMatrix_one]
  exact Matrix.IsTotallyNonneg.one

/-- Total nonnegativity of `refinedEulerianMatrix R 2`. -/
theorem isTotallyNonneg_refinedEulerianMatrix_two (R : Type*)
    [CommRing R] [PartialOrder R] [IsOrderedRing R] :
    (refinedEulerianMatrix R 2).IsTotallyNonneg := by
  rw [refinedEulerianMatrix_two]
  exact Matrix.IsTotallyNonneg.one

/-- Total nonnegativity of `refinedEulerianMatrix R 3` over any ordered commutative ring. -/
theorem isTotallyNonneg_refinedEulerianMatrix_three (R : Type*)
    [CommRing R] [PartialOrder R] [IsOrderedRing R] :
    (refinedEulerianMatrix R 3).IsTotallyNonneg := by
  refine isTotallyNonneg_refinedEulerianMatrix_of_interior (m := 1) fun t rows _ hrows _ hbnd ↦ ?_
  rcases t with _ | u
  · simp
  · rcases u with _ | v
    · rw [Matrix.det_fin_one, Matrix.submatrix_apply, refinedEulerianMatrix_apply]
      exact Nat.cast_nonneg _
    · exfalso
      let i0 : Fin (v + 2) := ⟨0, Nat.zero_lt_succ (v + 1)⟩
      let i1 : Fin (v + 2) := ⟨1, Nat.succ_lt_succ v.succ_pos⟩
      have hlt : (rows i0).val < (rows i1).val :=
        Fin.lt_def.mp (hrows (Fin.lt_def.mpr Nat.zero_lt_one))
      have b01 : 0 < (rows i0).val := Fin.lt_def.mp (hbnd i0).1
      have b12 : (rows i1).val < 2 := Fin.lt_def.mp (hbnd i1).2
      omega

private lemma det_pair_four_nonneg {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (c0 c1 : Fin 4) (hc : c0 < c1) :
    (0 : R) ≤ ((4 : ℕ).refinedEulerianNumber 1 c0.val : R) *
        ((4 : ℕ).refinedEulerianNumber 2 c1.val : R) -
      ((4 : ℕ).refinedEulerianNumber 1 c1.val : R) *
        ((4 : ℕ).refinedEulerianNumber 2 c0.val : R) := by
  obtain ⟨h10, h11, h12, h13⟩ := refinedEulerianNumber_four_row_one
  obtain ⟨h20, h21, h22, h23⟩ := refinedEulerianNumber_four_row_two
  fin_cases c0 <;> fin_cases c1
  · exact absurd hc (by decide)
  · change (0 : R) ≤ ((4 : ℕ).refinedEulerianNumber 1 0 : R) *
        ((4 : ℕ).refinedEulerianNumber 2 1 : R) -
      ((4 : ℕ).refinedEulerianNumber 1 1 : R) * ((4 : ℕ).refinedEulerianNumber 2 0 : R)
    rw [h10, h21, h11, h20, show ((4 : ℕ) : R) * (2 : ℕ) - (4 : ℕ) * (1 : ℕ) = ((4 : ℕ) : R) by
      norm_num]
    exact Nat.cast_nonneg _
  · change (0 : R) ≤ ((4 : ℕ).refinedEulerianNumber 1 0 : R) *
        ((4 : ℕ).refinedEulerianNumber 2 2 : R) -
      ((4 : ℕ).refinedEulerianNumber 1 2 : R) * ((4 : ℕ).refinedEulerianNumber 2 0 : R)
    rw [h10, h22, h12, h20, show ((4 : ℕ) : R) * (4 : ℕ) - (2 : ℕ) * (1 : ℕ) = ((14 : ℕ) : R) by
      norm_num]
    exact Nat.cast_nonneg _
  · change (0 : R) ≤ ((4 : ℕ).refinedEulerianNumber 1 0 : R) *
        ((4 : ℕ).refinedEulerianNumber 2 3 : R) -
      ((4 : ℕ).refinedEulerianNumber 1 3 : R) * ((4 : ℕ).refinedEulerianNumber 2 0 : R)
    rw [h10, h23, h13, h20, show ((4 : ℕ) : R) * (4 : ℕ) - (1 : ℕ) * (1 : ℕ) = ((15 : ℕ) : R) by
      norm_num]
    exact Nat.cast_nonneg _
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · change (0 : R) ≤ ((4 : ℕ).refinedEulerianNumber 1 1 : R) *
        ((4 : ℕ).refinedEulerianNumber 2 2 : R) -
      ((4 : ℕ).refinedEulerianNumber 1 2 : R) * ((4 : ℕ).refinedEulerianNumber 2 1 : R)
    rw [h11, h22, h12, h21, show ((4 : ℕ) : R) * (4 : ℕ) - (2 : ℕ) * (2 : ℕ) = ((12 : ℕ) : R) by
      norm_num]
    exact Nat.cast_nonneg _
  · change (0 : R) ≤ ((4 : ℕ).refinedEulerianNumber 1 1 : R) *
        ((4 : ℕ).refinedEulerianNumber 2 3 : R) -
      ((4 : ℕ).refinedEulerianNumber 1 3 : R) * ((4 : ℕ).refinedEulerianNumber 2 1 : R)
    rw [h11, h23, h13, h21, show ((4 : ℕ) : R) * (4 : ℕ) - (1 : ℕ) * (2 : ℕ) = ((14 : ℕ) : R) by
      norm_num]
    exact Nat.cast_nonneg _
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · change (0 : R) ≤ ((4 : ℕ).refinedEulerianNumber 1 2 : R) *
        ((4 : ℕ).refinedEulerianNumber 2 3 : R) -
      ((4 : ℕ).refinedEulerianNumber 1 3 : R) * ((4 : ℕ).refinedEulerianNumber 2 2 : R)
    rw [h12, h23, h13, h22, show ((2 : ℕ) : R) * (4 : ℕ) - (1 : ℕ) * (4 : ℕ) = ((4 : ℕ) : R) by
      norm_num]
    exact Nat.cast_nonneg _
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)

/-- Total nonnegativity of `refinedEulerianMatrix R 4` over any ordered commutative ring. -/
theorem isTotallyNonneg_refinedEulerianMatrix_four (R : Type*)
    [CommRing R] [PartialOrder R] [IsOrderedRing R] :
    (refinedEulerianMatrix R 4).IsTotallyNonneg := by
  refine isTotallyNonneg_refinedEulerianMatrix_of_interior (m := 2)
    fun t rows cols hrows hcols hbnd ↦ ?_
  rcases t with _ | u
  · simp
  · rcases u with _ | v
    · rw [Matrix.det_fin_one, Matrix.submatrix_apply, refinedEulerianMatrix_apply]
      exact Nat.cast_nonneg _
    · rcases v with _ | w
      · have hr01 : (rows 0).val = 1 ∧ (rows 1).val = 2 := by
          have b0 := hbnd 0
          have b1 := hbnd 1
          have hlt : (rows 0).val < (rows 1).val := Fin.lt_def.mp (hrows (by decide))
          have b01 : 0 < (rows 0).val := Fin.lt_def.mp b0.1
          have b02 : (rows 0).val < 3 := Fin.lt_def.mp b0.2
          have b11 : 0 < (rows 1).val := Fin.lt_def.mp b1.1
          have b12 : (rows 1).val < 3 := Fin.lt_def.mp b1.2
          omega
        rw [Matrix.det_fin_two]
        simp only [Matrix.submatrix_apply, refinedEulerianMatrix_apply, hr01.1, hr01.2]
        exact det_pair_four_nonneg (cols 0) (cols 1) (hcols (by decide))
      · exfalso
        let i0 : Fin (w + 3) := ⟨0, by omega⟩
        let i1 : Fin (w + 3) := ⟨1, by omega⟩
        let i2 : Fin (w + 3) := ⟨2, by omega⟩
        have h01 : (rows i0).val < (rows i1).val :=
          Fin.lt_def.mp (hrows (Fin.lt_def.mpr Nat.zero_lt_one))
        have h12 : (rows i1).val < (rows i2).val :=
          Fin.lt_def.mp (hrows (Fin.lt_def.mpr (Nat.lt_succ_self 1)))
        have b01 : 0 < (rows i0).val := Fin.lt_def.mp (hbnd i0).1
        have b22 : (rows i2).val < 3 := Fin.lt_def.mp (hbnd i2).2
        omega

/-- Every refined Eulerian matrix of dimension $d \le 4$ is totally nonnegative over any ordered
commutative ring. -/
theorem isTotallyNonneg_refinedEulerianMatrix_of_le_four {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {d : ℕ} (hd : d ≤ 4) :
    (refinedEulerianMatrix R d).IsTotallyNonneg := by
  rcases d with _ | _ | _ | _ | _ | d
  · exact isTotallyNonneg_refinedEulerianMatrix_zero R
  · exact isTotallyNonneg_refinedEulerianMatrix_one R
  · exact isTotallyNonneg_refinedEulerianMatrix_two R
  · exact isTotallyNonneg_refinedEulerianMatrix_three R
  · exact isTotallyNonneg_refinedEulerianMatrix_four R
  · omega

/-- Unconditional real base case $d = 1$: `(Nat.refinedEulerianMatrix ℝ 1).IsTotallyNonneg`. -/
theorem isTotallyNonneg_refinedEulerianMatrix_real_one :
    (refinedEulerianMatrix ℝ 1).IsTotallyNonneg :=
  isTotallyNonneg_refinedEulerianMatrix_one ℝ

/-- Unconditional real base case $d = 2$: `(Nat.refinedEulerianMatrix ℝ 2).IsTotallyNonneg`. -/
theorem isTotallyNonneg_refinedEulerianMatrix_real_two :
    (refinedEulerianMatrix ℝ 2).IsTotallyNonneg :=
  isTotallyNonneg_refinedEulerianMatrix_two ℝ

/-- Unconditional real base case $d = 3$: `(Nat.refinedEulerianMatrix ℝ 3).IsTotallyNonneg`. -/
theorem isTotallyNonneg_refinedEulerianMatrix_real_three :
    (refinedEulerianMatrix ℝ 3).IsTotallyNonneg :=
  isTotallyNonneg_refinedEulerianMatrix_three ℝ

/-- Unconditional real base case $d = 4$: `(Nat.refinedEulerianMatrix ℝ 4).IsTotallyNonneg`. -/
theorem isTotallyNonneg_refinedEulerianMatrix_real_four :
    (refinedEulerianMatrix ℝ 4).IsTotallyNonneg :=
  isTotallyNonneg_refinedEulerianMatrix_four ℝ

/-- For every dimension `d`, total nonnegativity of `refinedEulerianMatrix` over `ℝ` is equivalent
to total nonnegativity over `ℤ`. -/
theorem isTotallyNonneg_refinedEulerianMatrix_real_iff_int (d : ℕ) :
    (refinedEulerianMatrix ℝ d).IsTotallyNonneg ↔
      (refinedEulerianMatrix ℤ d).IsTotallyNonneg := by
  rw [← refinedEulerianMatrix_map (Int.castRingHom ℝ) d]
  constructor
  · intro hR k rows cols hrows hcols
    have hdet : (0 : ℝ) ≤ (((refinedEulerianMatrix ℤ d).submatrix rows cols).map
        (Int.castRingHom ℝ)).det := hR hrows hcols
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Int.coe_castRingHom] at hdet
    exact_mod_cast hdet
  · intro hZ k rows cols hrows hcols
    change (0 : ℝ) ≤ (((refinedEulerianMatrix ℤ d).submatrix rows cols).map
      (Int.castRingHom ℝ)).det
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Int.coe_castRingHom]
    exact_mod_cast hZ hrows hcols

/-! ### 4. The Mu–Welker barycentric subdivision total nonnegativity conjecture -/

/-- **Mu–Welker barycentric subdivision total nonnegativity conjecture** (L. Mu and V. Welker,
*Total positivity and two inequalities by Athanasiadis and Tzanaki* (2024); F. Brenti and
V. Welker, *f-Vectors of barycentric subdivisions*, Math. Z. 259 (2008), 849–865): for every
$d \ge 1$, the refined Eulerian matrix `(A(d, i, j))_{0 ≤ i, j < d}` (representing the $h$-vector
transformation matrix of barycentric subdivision on $(d - 2)$-dimensional simplicial complexes,
where total positivity in the combinatorial sense denotes nonnegativity of all minors, i.e.,
`Matrix.IsTotallyNonneg`) has all minors nonnegative over `ℝ`. -/
def MuWelkerBarycentricTPConjecture : Prop :=
  ∀ d : ℕ, 1 ≤ d → (refinedEulerianMatrix ℝ d).IsTotallyNonneg

/-- Definitional unfolding of `Nat.MuWelkerBarycentricTPConjecture`. -/
theorem muWelkerBarycentricTPConjecture_def :
    MuWelkerBarycentricTPConjecture ↔
      ∀ d : ℕ, 1 ≤ d → (refinedEulerianMatrix ℝ d).IsTotallyNonneg := Iff.rfl

/-- Equivalence characterization of `Nat.MuWelkerBarycentricTPConjecture`. -/
@[simp, grind =]
theorem muWelkerBarycentricTPConjecture_iff :
    MuWelkerBarycentricTPConjecture ↔
      ∀ d : ℕ, 1 ≤ d → (refinedEulerianMatrix ℝ d).IsTotallyNonneg := Iff.rfl

/-- Integer-matrix equivalence for `Nat.MuWelkerBarycentricTPConjecture`: total nonnegativity of
all refined Eulerian matrices over `ℝ` is equivalent to total nonnegativity over `ℤ`. -/
theorem muWelkerBarycentricTPConjecture_iff_int :
    MuWelkerBarycentricTPConjecture ↔
      ∀ d : ℕ, 1 ≤ d → (refinedEulerianMatrix ℤ d).IsTotallyNonneg := by
  rw [muWelkerBarycentricTPConjecture_def]
  exact forall_congr' fun d ↦ imp_congr_right fun _ ↦
    isTotallyNonneg_refinedEulerianMatrix_real_iff_int d

/-- Since total nonnegativity holds unconditionally for $d \le 4$,
`Nat.MuWelkerBarycentricTPConjecture` is equivalent to total nonnegativity for all $d \ge 5$. -/
theorem muWelkerBarycentricTPConjecture_iff_five_le :
    MuWelkerBarycentricTPConjecture ↔
      ∀ d : ℕ, 5 ≤ d → (refinedEulerianMatrix ℝ d).IsTotallyNonneg := by
  rw [muWelkerBarycentricTPConjecture_def]
  constructor
  · exact fun h d hd ↦ h d (by omega)
  · intro h d hd
    by_cases h4 : d ≤ 4
    · exact isTotallyNonneg_refinedEulerianMatrix_of_le_four h4
    · exact h d (by omega)

end Nat
