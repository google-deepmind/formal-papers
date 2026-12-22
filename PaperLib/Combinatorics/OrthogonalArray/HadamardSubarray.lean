module

public import PaperLib.Combinatorics.OrthogonalArray.Hadamard

import PaperLib.Combinatorics.OrthogonalArray.RaoBound
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hadamard Column-Deletion Subarrays, Orthogonal Column-Sum Pairs, and Paley Witnesses

Normalized Hadamard column-deletion binary orthogonal arrays over `ZMod 2`, combinatorially
orthogonal pairs of binary column sums, subarray extension along factor embeddings, unconditional
Paley quadratic-residue witnesses at orders `12` (`ZMod 11`) and `20` (`ZMod 19`), and the
Hadamard orthogonal-subarray conjecture of F. Rahim and N. J. Cavenagh (*Linear Algebra Appl.*
667 (2023), 244–269) proved unconditionally at `m = 3` and `m = 5` under standard Lean axioms.

## Main declarations

- `Matrix.hadamardSubarrayOA`, `Matrix.IsHadamard.isStrengthOA_hadamardSubarrayOA`,
  `Matrix.paleyBinaryOA`, `Matrix.isStrengthOA_paleyBinaryOA`.
- `OrthogonalArray.AreOrthogonalBinaryCols`, `OrthogonalArray.AreOrthogonalBinaryCols.symm`,
  `OrthogonalArray.areOrthogonalBinaryCols_iff_card_filter`.
- `OrthogonalArray.HasOrthogonalColSumPair`, `OrthogonalArray.HasOrthogonalColSumPair.symm`,
  `OrthogonalArray.HasOrthogonalColSumPair.comp_row_equiv`,
  `OrthogonalArray.HasOrthogonalColSumPair.map_emb`,
  `OrthogonalArray.exists_subarray_hasOrthogonalColSumPair_of_le`.
- `OrthogonalArray.hasOrthogonalColSumPair_paley12`,
  `OrthogonalArray.hasOrthogonalColSumPair_paley20`,
  `OrthogonalArray.exists_oa_twelve_hasOrthogonalColSumPair`,
  `OrthogonalArray.exists_oa_twenty_hasOrthogonalColSumPair`.
- `OrthogonalArray.HadamardOrthogonalSubarrayConjecture`,
  `OrthogonalArray.exists_hadamardOrthogonalSubarray_three`,
  `OrthogonalArray.exists_hadamardOrthogonalSubarray_five`,
  `OrthogonalArray.not_existsOA_four_eight_two_two`,
  `OrthogonalArray.HadamardOrthogonalSubarrayConjecture.exists_oa_hasOrthogonalColSumPair`.

## References

* Fahim Rahim, Nicholas J. Cavenagh, *Row-column factorial designs with strength at least 2*,
  arXiv:2207.02397 (2023) (source licensed under CC BY 4.0).
-/

public section

private lemma zmod_two_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b; exacts [Or.inl rfl, Or.inr rfl]

/-! ### 1. Normalized Hadamard Column-Deletion and Paley Binary Orthogonal Arrays -/

namespace Matrix

/-- Normalized Hadamard column-deletion binary array mapping `+1 ↦ 1` and `-1 ↦ 0` in `ZMod 2` on
the factor set `{c : C // c ≠ c₀}` obtained by deleting a reference column `c₀ : C`. -/
def hadamardSubarrayOA {R C : Type*} (H : Matrix R C ℤ) (c₀ : C)
    (i : R) (c : {c : C // c ≠ c₀}) : ZMod 2 :=
  if H i c.val = 1 then 1 else 0

/-- Unapplied definitional equation for `Matrix.hadamardSubarrayOA`. -/
lemma hadamardSubarrayOA_def {R C : Type*} (H : Matrix R C ℤ) (c₀ : C) :
    H.hadamardSubarrayOA c₀ =
      fun i (c : {c : C // c ≠ c₀}) ↦ if H i c.val = 1 then (1 : ZMod 2) else 0 := by rfl

/-- Pointwise evaluation rule for `Matrix.hadamardSubarrayOA`. -/
@[simp, grind =]
lemma hadamardSubarrayOA_apply {R C : Type*} (H : Matrix R C ℤ) (c₀ : C)
    (i : R) (c : {c : C // c ≠ c₀}) :
    H.hadamardSubarrayOA c₀ i c = if H i c.val = 1 then 1 else 0 := by rfl

private def bitToSign (b : ZMod 2) : ℤ := if b = 1 then 1 else -1

private lemma card_subtype_ne_eq {C : Type*} [Fintype C] [DecidableEq C] (c₀ : C) :
    Fintype.card {c : C // c ≠ c₀} = Fintype.card C - 1 := by
  rw [Fintype.card_subtype]
  have hfilt : Finset.univ.filter (fun c : C ↦ c ≠ c₀) = Finset.univ.erase c₀ := by
    ext c; simp [eq_comm]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ]

/-- Deleting an all-ones column `c₀` from an integer Hadamard matrix `H : Matrix n n ℤ` of order
`3 ≤ Fintype.card n` and mapping `+1 ↦ 1, -1 ↦ 0` yields a strength-`2` binary orthogonal array. -/
theorem IsHadamard.isStrengthOA_hadamardSubarrayOA {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℤ} (hH : H.IsHadamard) (hn : 3 ≤ Fintype.card n)
    {c₀ : n} (hc₀ : ∀ i : n, H i c₀ = 1) :
    OrthogonalArray.IsStrengthOA 2 (H.hadamardSubarrayOA c₀) := by
  obtain ⟨hpm, hmul⟩ := isHadamard_iff_transpose_mul.mp hH
  have hcol_orth : ∀ {j₁ j₂ : n}, j₁ ≠ j₂ → ∑ i : n, H i j₁ * H i j₂ = 0 := fun {j₁ j₂} hne ↦ by
    simpa [Matrix.mul_apply, hne] using congr($hmul j₁ j₂)
  have hcol_sum : ∀ {j : n}, j ≠ c₀ → ∑ i : n, H i j = 0 := fun {j} hj ↦ by
    have h := hcol_orth hj.symm
    simpa [hc₀] using h
  refine ⟨by omega, by simp, by rw [card_subtype_ne_eq]; omega, fun e w ↦ ?_⟩
  rw [OrthogonalArray.subtupleFiberCount_eq_card_filter]
  have hpt : ∀ i : n,
      (if ∀ j : Fin 2, H.hadamardSubarrayOA c₀ i (e j) = w j then (4 : ℤ) else 0) =
        (1 + bitToSign (w 0) * H i (e 0).val) * (1 + bitToSign (w 1) * H i (e 1).val) := fun i ↦ by
    simp only [Fin.forall_fin_two]
    rcases hpm i (e 0).val with h0 | h0 <;> rcases hpm i (e 1).val with h1 | h1 <;>
      rcases zmod_two_cases (w 0) with hw0 | hw0 <;>
      rcases zmod_two_cases (w 1) with hw1 | hw1 <;>
      simp [hadamardSubarrayOA_apply, bitToSign, h0, h1, hw0, hw1]
  have hsum_ite : ∑ i : n,
      (if ∀ j : Fin 2, H.hadamardSubarrayOA c₀ i (e j) = w j then (4 : ℤ) else 0) =
      ((Finset.univ.filter
        (fun i : n ↦ ∀ j : Fin 2, H.hadamardSubarrayOA c₀ i (e j) = w j)).card : ℤ) * 4 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hexp : ∀ i : n,
      (1 + bitToSign (w 0) * H i (e 0).val) * (1 + bitToSign (w 1) * H i (e 1).val) =
        1 + bitToSign (w 0) * H i (e 0).val + bitToSign (w 1) * H i (e 1).val +
          (bitToSign (w 0) * bitToSign (w 1)) * (H i (e 0).val * H i (e 1).val) := fun _ ↦ by ring
  have hne01 : (e 0).val ≠ (e 1).val := fun h ↦
    (e.injective (Subtype.ext h) : (0 : Fin 2) = 1) |> absurd <| by decide
  have hsum_int : ((Finset.univ.filter
      (fun i : n ↦ ∀ j : Fin 2, H.hadamardSubarrayOA c₀ i (e j) = w j)).card : ℤ) * 4 =
      Fintype.card n := by
    rw [← hsum_ite]
    simp_rw [hpt, hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
      hcol_sum (e 0).property, hcol_sum (e 1).property, hcol_orth hne01]
    simp
  have hnat : (Finset.univ.filter
      (fun i : n ↦ ∀ j : Fin 2, H.hadamardSubarrayOA c₀ i (e j) = w j)).card * 4 =
      Fintype.card n := by exact_mod_cast hsum_int
  simpa using hnat

/-- Paley binary orthogonal array on `Option F × F` over `ZMod 2`, obtained by deleting the
all-ones border column `none` of `Matrix.paleyMatrix F` and mapping `+1 ↦ 1, -1 ↦ 0`. -/
def paleyBinaryOA (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (x : Option F) (b : F) : ZMod 2 :=
  if paleyMatrix F x (some b) = 1 then 1 else 0

/-- Unapplied definitional equation for `Matrix.paleyBinaryOA`. -/
lemma paleyBinaryOA_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    paleyBinaryOA F = fun x b ↦ if paleyMatrix F x (some b) = 1 then (1 : ZMod 2) else 0 := by rfl

/-- Pointwise evaluation rule for `Matrix.paleyBinaryOA`. -/
@[simp, grind =]
lemma paleyBinaryOA_apply (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (x : Option F) (b : F) :
    paleyBinaryOA F x b = if paleyMatrix F x (some b) = 1 then 1 else 0 := by rfl

/-- When `Fintype.card F % 4 = 3`, `Matrix.paleyBinaryOA F` is a strength-`2` orthogonal array. -/
theorem isStrengthOA_paleyBinaryOA (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 3) :
    OrthogonalArray.IsStrengthOA 2 (paleyBinaryOA F) := by
  have hH : (paleyMatrix F).IsHadamard := isHadamard_paleyMatrix hF
  have hcard : 3 ≤ Fintype.card (Option F) := by rw [Fintype.card_option]; omega
  have hc₀ : ∀ x : Option F, paleyMatrix F x none = 1 := fun x ↦ by cases x <;> simp
  have hsub := hH.isStrengthOA_hadamardSubarrayOA hcard hc₀
  let σC : F ≃ {y : Option F // y ≠ none} :=
    { toFun := fun b ↦ ⟨some b, Option.some_ne_none b⟩
      invFun := fun ⟨y, hy⟩ ↦ match y, hy with
        | some b, _ => b
        | none, hy => (hy rfl).elim
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨y, hy⟩ ↦ by cases y with | none => exact (hy rfl).elim | some _ => rfl }
  have heq : paleyBinaryOA F = fun x b ↦ (paleyMatrix F).hadamardSubarrayOA none x (σC b) := by
    ext x b; simp [σC]
  rw [heq]
  exact (OrthogonalArray.isStrengthOA_comp_col_equiv_iff σC).mpr hsub

end Matrix

/-! ### 2. Combinatorially Orthogonal Binary Column-Sum Pairs and Subarray Extension -/

namespace OrthogonalArray

/-- Two binary columns `u v : R → ZMod 2` on a finite run set `R` are combinatorially orthogonal
when the `2`-column array `(i, b) ↦ if b = 0 then u i else v i` has strength `2`. -/
def AreOrthogonalBinaryCols {R : Type*} [Fintype R] (u v : R → ZMod 2) : Prop :=
  IsStrengthOA 2 (fun i (b : Fin 2) ↦ if b = 0 then u i else v i)

/-- Unapplied definitional equation for `OrthogonalArray.AreOrthogonalBinaryCols`. -/
lemma areOrthogonalBinaryCols_def {R : Type*} [Fintype R] (u v : R → ZMod 2) :
    AreOrthogonalBinaryCols u v =
      IsStrengthOA 2 (fun i (b : Fin 2) ↦ if b = 0 then u i else v i) := by rfl

/-- Rewriting equivalence for `OrthogonalArray.AreOrthogonalBinaryCols`. -/
@[grind =]
lemma areOrthogonalBinaryCols_iff {R : Type*} [Fintype R] {u v : R → ZMod 2} :
    AreOrthogonalBinaryCols u v ↔
      IsStrengthOA 2 (fun i (b : Fin 2) ↦ if b = 0 then u i else v i) := by rfl

/-- Symmetry of combinatorial orthogonality for binary columns `u, v : R → ZMod 2`. -/
theorem AreOrthogonalBinaryCols.symm {R : Type*} [Fintype R] {u v : R → ZMod 2}
    (h : AreOrthogonalBinaryCols u v) : AreOrthogonalBinaryCols v u := by
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have heq : (fun i (b : Fin 2) ↦ if b = 0 then v i else u i) =
      fun i (b : Fin 2) ↦ if σ b = 0 then u i else v i := by
    ext i b; fin_cases b <;> rfl
  rw [areOrthogonalBinaryCols_iff, heq]
  exact (isStrengthOA_comp_col_equiv_iff σ).mpr (areOrthogonalBinaryCols_iff.mp h)

/-- Weight and overlap characterization of `AreOrthogonalBinaryCols u v` when `|R| = 4 * m`
(`1 ≤ m`): both columns have weight `2 * m` and simultaneously equal `1` on `m` runs. -/
theorem areOrthogonalBinaryCols_iff_card_filter {R : Type*} [Fintype R] {u v : R → ZMod 2}
    {m : ℕ} (hm : 1 ≤ m) (hR : Fintype.card R = 4 * m) :
    AreOrthogonalBinaryCols u v ↔
      (Finset.univ.filter (fun i : R ↦ u i = 1)).card = 2 * m ∧
        (Finset.univ.filter (fun i : R ↦ v i = 1)).card = 2 * m ∧
        (Finset.univ.filter (fun i : R ↦ u i = 1 ∧ v i = 1)).card = m := by
  let n00 := (Finset.univ.filter (fun i : R ↦ u i = 0 ∧ v i = 0)).card
  let n01 := (Finset.univ.filter (fun i : R ↦ u i = 0 ∧ v i = 1)).card
  let n10 := (Finset.univ.filter (fun i : R ↦ u i = 1 ∧ v i = 0)).card
  let n11 := (Finset.univ.filter (fun i : R ↦ u i = 1 ∧ v i = 1)).card
  let nu := (Finset.univ.filter (fun i : R ↦ u i = 1)).card
  let nv := (Finset.univ.filter (fun i : R ↦ v i = 1)).card
  have hnu : nu = n10 + n11 := by
    have hpt : ∀ i : R, (if u i = 1 then 1 else 0) =
        (if u i = 1 ∧ v i = 0 then 1 else 0) + (if u i = 1 ∧ v i = 1 then 1 else 0) := fun i ↦ by
      rcases zmod_two_cases (u i) with hu | hu <;> rcases zmod_two_cases (v i) with hv | hv <;>
        simp [hu, hv]
    simpa only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] using
      Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ hpt i
  have hnv : nv = n01 + n11 := by
    have hpt : ∀ i : R, (if v i = 1 then 1 else 0) =
        (if u i = 0 ∧ v i = 1 then 1 else 0) + (if u i = 1 ∧ v i = 1 then 1 else 0) := fun i ↦ by
      rcases zmod_two_cases (u i) with hu | hu <;> rcases zmod_two_cases (v i) with hv | hv <;>
        simp [hu, hv]
    simpa only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] using
      Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ hpt i
  have htot : Fintype.card R = n00 + n01 + n10 + n11 := by
    have hpt : ∀ i : R, (1 : ℕ) =
        (if u i = 0 ∧ v i = 0 then 1 else 0) + (if u i = 0 ∧ v i = 1 then 1 else 0) +
          (if u i = 1 ∧ v i = 0 then 1 else 0) + (if u i = 1 ∧ v i = 1 then 1 else 0) := fun i ↦ by
      rcases zmod_two_cases (u i) with hu | hu <;> rcases zmod_two_cases (v i) with hv | hv <;>
        simp [hu, hv]
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Finset.sum_boole, Nat.cast_id] using
      Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ hpt i
  constructor
  · intro h
    rw [areOrthogonalBinaryCols_iff] at h
    have hp := fun s₁ s₂ ↦ h.card_filter_pair_mul_eq (c₁ := (0 : Fin 2)) (c₂ := 1) (by decide) s₁ s₂
    have h10 : n10 * 4 = 4 * m := by simpa [n10, hR] using hp 1 0
    have h01 : n01 * 4 = 4 * m := by simpa [n01, hR] using hp 0 1
    have h11 : n11 * 4 = 4 * m := by simpa [n11, hR] using hp 1 1
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨hu_eq, hv_eq, h11_eq⟩
    rw [areOrthogonalBinaryCols_iff]
    have hn10 : n10 = m := by omega
    have hn01 : n01 = m := by omega
    have hn00 : n00 = m := by omega
    have hpair : ∀ s₁ s₂ : ZMod 2,
        (Finset.univ.filter (fun i : R ↦ u i = s₁ ∧ v i = s₂)).card = m := fun s₁ s₂ ↦ by
      rcases zmod_two_cases s₁ with rfl | rfl <;> rcases zmod_two_cases s₂ with rfl | rfl
      exacts [hn00, hn01, hn10, h11_eq]
    refine ⟨by omega, by simp, by simp, fun e w ↦ ?_⟩
    rw [subtupleFiberCount_eq_card_filter]
    have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
    have hfib : (Finset.univ.filter
        (fun i : R ↦ ∀ j : Fin 2, (if e j = 0 then u i else v i) = w j)).card = m := by
      rcases h0 : e 0 with ⟨_ | _ | _, _⟩ <;> rcases h1 : e 1 with ⟨_ | _ | _, _⟩
      · exact (hne (h0.trans h1.symm)).elim
      · have hfilt : (Finset.univ.filter
            (fun i : R ↦ ∀ j : Fin 2, (if e j = 0 then u i else v i) = w j)) =
            Finset.univ.filter (fun i : R ↦ u i = w 0 ∧ v i = w 1) := by
          ext i; simp [Fin.forall_fin_two, h0, h1]
        rw [hfilt]; exact hpair (w 0) (w 1)
      · omega
      · have hfilt : (Finset.univ.filter
            (fun i : R ↦ ∀ j : Fin 2, (if e j = 0 then u i else v i) = w j)) =
            Finset.univ.filter (fun i : R ↦ u i = w 1 ∧ v i = w 0) := by
          ext i; simp [Fin.forall_fin_two, h0, h1, and_comm]
        rw [hfilt]; exact hpair (w 1) (w 0)
      · exact (hne (h0.trans h1.symm)).elim
      · omega
      · omega
      · omega
      · omega
    rw [hfib, ZMod.card, hR]; ring

/-- Predicate asserting that column subsets `V, W : Finset C` of a binary array `A : R → C → ZMod 2`
each have cardinality at least `3`, admit `v ∈ V \ W` and `w ∈ W \ V` with `V.erase v ≠ W.erase w`
(so `|V Δ W| > 2`), and produce combinatorially orthogonal column-sum vectors over `ZMod 2`. -/
def HasOrthogonalColSumPair {R C : Type*} [Fintype R] [DecidableEq C]
    (A : R → C → ZMod 2) (V W : Finset C) : Prop :=
  3 ≤ V.card ∧ 3 ≤ W.card ∧ (∃ v ∈ V \ W, ∃ w ∈ W \ V, V.erase v ≠ W.erase w) ∧
    AreOrthogonalBinaryCols (fun i ↦ ∑ c ∈ V, A i c) (fun i ↦ ∑ c ∈ W, A i c)

/-- Unapplied definitional equation for `OrthogonalArray.HasOrthogonalColSumPair`. -/
lemma hasOrthogonalColSumPair_def {R C : Type*} [Fintype R] [DecidableEq C]
    (A : R → C → ZMod 2) (V W : Finset C) :
    HasOrthogonalColSumPair A V W =
      (3 ≤ V.card ∧ 3 ≤ W.card ∧ (∃ v ∈ V \ W, ∃ w ∈ W \ V, V.erase v ≠ W.erase w) ∧
        AreOrthogonalBinaryCols (fun i ↦ ∑ c ∈ V, A i c) (fun i ↦ ∑ c ∈ W, A i c)) := by rfl

/-- Rewriting equivalence for `OrthogonalArray.HasOrthogonalColSumPair`. -/
lemma hasOrthogonalColSumPair_iff {R C : Type*} [Fintype R] [DecidableEq C]
    {A : R → C → ZMod 2} {V W : Finset C} :
    HasOrthogonalColSumPair A V W ↔
      3 ≤ V.card ∧ 3 ≤ W.card ∧ (∃ v ∈ V \ W, ∃ w ∈ W \ V, V.erase v ≠ W.erase w) ∧
        AreOrthogonalBinaryCols (fun i ↦ ∑ c ∈ V, A i c) (fun i ↦ ∑ c ∈ W, A i c) := by rfl

/-- Symmetry of `HasOrthogonalColSumPair` in `(V, W)`. -/
theorem HasOrthogonalColSumPair.symm {R C : Type*} [Fintype R] [DecidableEq C]
    {A : R → C → ZMod 2} {V W : Finset C} (h : HasOrthogonalColSumPair A V W) :
    HasOrthogonalColSumPair A W V := by
  rw [hasOrthogonalColSumPair_iff] at h ⊢
  obtain ⟨hV, hW, ⟨v, hv, w, hw, hne⟩, horth⟩ := h
  exact ⟨hW, hV, ⟨w, hw, v, hv, hne.symm⟩, horth.symm⟩

/-- Reindexing the run type along `σR : R' ≃ R` preserves `HasOrthogonalColSumPair`. -/
theorem HasOrthogonalColSumPair.comp_row_equiv {R R' C : Type*} [Fintype R] [Fintype R']
    [DecidableEq C] {A : R → C → ZMod 2} {V W : Finset C}
    (σR : R' ≃ R) (h : HasOrthogonalColSumPair A V W) :
    HasOrthogonalColSumPair (fun i' c ↦ A (σR i') c) V W := by
  rw [hasOrthogonalColSumPair_iff] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1,
    areOrthogonalBinaryCols_iff.mpr ((isStrengthOA_comp_row_equiv_iff σR).mpr
      (areOrthogonalBinaryCols_iff.mp h.2.2.2))⟩

/-- Transporting `HasOrthogonalColSumPair` forward along a column embedding `e : C ↪ C'`. -/
theorem HasOrthogonalColSumPair.map_emb {R C C' : Type*} [Fintype R] [DecidableEq C]
    [DecidableEq C'] {A : R → C' → ZMod 2} {V W : Finset C} (e : C ↪ C')
    (h : HasOrthogonalColSumPair (fun i c ↦ A i (e c)) V W) :
    HasOrthogonalColSumPair A (V.map e) (W.map e) := by
  rw [hasOrthogonalColSumPair_iff] at h ⊢
  obtain ⟨hV, hW, ⟨v, hv, w, hw, hne⟩, horth⟩ := h
  refine ⟨by simpa using hV, by simpa using hW, ?_, ?_⟩
  · refine ⟨e v, ?_, e w, ?_, fun heq ↦ hne ?_⟩
    · rw [← Finset.map_sdiff]; exact Finset.mem_map_of_mem e hv
    · rw [← Finset.map_sdiff]; exact Finset.mem_map_of_mem e hw
    · rw [← Finset.map_erase, ← Finset.map_erase] at heq
      exact (Finset.map_inj (f := e)).mp heq
  · simpa [areOrthogonalBinaryCols_iff, Finset.sum_map] using horth

/-- Subarray extension theorem: if a strength-`2` binary orthogonal array `A : R → C → ZMod 2`
contains a `d`-column subarray satisfying `HasOrthogonalColSumPair`, then for every `k` with
`d ≤ k` and `k ≤ Fintype.card C`, `A` restricts to a `k`-column strength-`2` orthogonal array
`B : R → Fin k → ZMod 2` admitting `HasOrthogonalColSumPair`. -/
theorem exists_subarray_hasOrthogonalColSumPair_of_le {R C : Type*} [Fintype R] [Fintype C]
    {d k : ℕ} {A : R → C → ZMod 2} (hA : IsStrengthOA 2 A)
    {e₀ : Fin d ↪ C} {V₀ W₀ : Finset (Fin d)}
    (hVW : HasOrthogonalColSumPair (fun i j ↦ A i (e₀ j)) V₀ W₀)
    (hd : d ≤ k) (hk : k ≤ Fintype.card C) :
    ∃ (B : R → Fin k → ZMod 2) (V W : Finset (Fin k)),
      IsStrengthOA 2 B ∧ HasOrthogonalColSumPair B V W := by
  classical
  have hd3 : 3 ≤ d :=
    le_trans (hasOrthogonalColSumPair_iff.mp hVW).1 (by simpa using V₀.card_le_univ)
  let S : Finset C := Finset.univ.map e₀
  have hU_card : Fintype.card {c : C // c ∉ S} = Fintype.card C - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
  have hrem : k - d ≤ Fintype.card {c : C // c ∉ S} := by omega
  let g : Fin (k - d) ↪ {c : C // c ∉ S} :=
    (Fin.castLEEmb hrem).trans (Fintype.equivFin {c : C // c ∉ S}).symm.toEmbedding
  let f : Fin k → C := fun j ↦
    if hj : j.val < d then e₀ ⟨j.val, hj⟩ else (g ⟨j.val - d, by omega⟩).val
  have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
    by_cases hj₁ : j₁.val < d <;> by_cases hj₂ : j₂.val < d
    · simp only [f, hj₁, hj₂, ↓reduceDIte, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at heq
      exact Fin.ext heq
    · simp only [f, hj₁, hj₂, ↓reduceDIte] at heq
      have hmem : e₀ ⟨j₁.val, hj₁⟩ ∈ S := Finset.mem_map.mpr ⟨⟨j₁.val, hj₁⟩, Finset.mem_univ _, rfl⟩
      exact ((g ⟨j₂.val - d, by omega⟩).property (heq ▸ hmem)).elim
    · simp only [f, hj₁, hj₂, ↓reduceDIte] at heq
      have hmem : e₀ ⟨j₂.val, hj₂⟩ ∈ S := Finset.mem_map.mpr ⟨⟨j₂.val, hj₂⟩, Finset.mem_univ _, rfl⟩
      exact ((g ⟨j₁.val - d, by omega⟩).property (heq.symm ▸ hmem)).elim
    · simp only [f, hj₁, hj₂, ↓reduceDIte] at heq
      have hg_eq := g.injective (Subtype.ext heq)
      have hval := Fin.mk.inj hg_eq
      exact Fin.ext (by omega)
  let eₖ : Fin k ↪ C := ⟨f, hf_inj⟩
  let B : R → Fin k → ZMod 2 := fun i j ↦ A i (eₖ j)
  have hB_oa : IsStrengthOA 2 B := hA.comp_col eₖ (by simp; omega)
  have hB_init : (fun i (j : Fin d) ↦ B i (Fin.castLEEmb hd j)) = fun i j ↦ A i (e₀ j) := by
    ext i j; simp [B, eₖ, f, j.isLt]
  refine ⟨B, V₀.map (Fin.castLEEmb hd), W₀.map (Fin.castLEEmb hd), hB_oa, ?_⟩
  rw [← hB_init] at hVW
  exact hVW.map_emb (Fin.castLEEmb hd)

/-! ### 3. Unconditional Paley `H(12)` and `H(20)` Orthogonal-Subarray Witnesses -/

private def eulerPaleyBit (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (x : Option F) (b : F) : ZMod 2 :=
  match x with
  | none => 1
  | some a => if (a - b) ^ (Fintype.card F / 2) = 1 then 1 else 0

private lemma paleyBinaryOA_eq_eulerPaleyBit {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 3) :
    Matrix.paleyBinaryOA F = eulerPaleyBit F := by
  have hnot_sq : ¬ IsSquare (-1 : F) := by rw [FiniteField.isSquare_neg_one_iff]; omega
  have hchar : ringChar F ≠ 2 := fun h2 ↦ hnot_sq (FiniteField.isSquare_of_char_two h2 (-1))
  have hdiv_ne : Fintype.card F / 2 ≠ 0 := by omega
  ext x b
  cases x with
  | none => simp [eulerPaleyBit]
  | some a =>
    by_cases hab : a = b
    · subst hab; simp [eulerPaleyBit, zero_pow hdiv_ne]
    · rw [Matrix.paleyBinaryOA_apply, Matrix.paleyMatrix_some_of_ne hab,
        quadraticChar_eq_pow_of_char_ne_two hchar (sub_ne_zero.mpr hab)]
      by_cases hp : (a - b) ^ (Fintype.card F / 2) = 1 <;> simp [eulerPaleyBit, hp]

private def paleyWitnessV : Finset (Fin 8) := {0, 2, 3, 5, 6}

private def paleyWitnessW : Finset (Fin 8) := {1, 2, 4, 5, 7}

private lemma paleyWitnessVW_struct :
    3 ≤ paleyWitnessV.card ∧ 3 ≤ paleyWitnessW.card ∧
      ∃ v ∈ paleyWitnessV \ paleyWitnessW, ∃ w ∈ paleyWitnessW \ paleyWitnessV,
        paleyWitnessV.erase v ≠ paleyWitnessW.erase w := by
  refine ⟨by decide, by decide, 0, by decide, 1, by decide, ?_⟩
  decide

private def cols11 : Fin 8 ↪ ZMod 11 :=
  ⟨![0, 1, 2, 3, 4, 5, 6, 7], fun i j h ↦ by revert i j h; decide⟩

private def cols19 : Fin 8 ↪ ZMod 19 :=
  ⟨![14, 9, 4, 12, 1, 15, 6, 5], fun i j h ↦ by revert i j h; decide⟩

/-- Local primality instance enabling `Field (ZMod 11)` in Paley order-`12` statements. -/
local instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Local primality instance enabling `Field (ZMod 19)` in Paley order-`20` statements. -/
local instance instFactPrimeNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- The `12 × 11` Paley binary orthogonal array over `ZMod 11` contains an `8`-column subarray
admitting an orthogonal column-sum pair `HasOrthogonalColSumPair`. -/
theorem hasOrthogonalColSumPair_paley12 :
    ∃ (e : Fin 8 ↪ ZMod 11) (V W : Finset (Fin 8)),
      HasOrthogonalColSumPair (fun x j ↦ Matrix.paleyBinaryOA (ZMod 11) x (e j)) V W := by
  obtain ⟨hV, hW, hdiff⟩ := paleyWitnessVW_struct
  refine ⟨cols11, paleyWitnessV, paleyWitnessW, ?_⟩
  rw [hasOrthogonalColSumPair_iff]
  refine ⟨hV, hW, hdiff, ?_⟩
  rw [paleyBinaryOA_eq_eulerPaleyBit (F := ZMod 11) (by decide),
    areOrthogonalBinaryCols_iff_card_filter (m := 3) (by decide) (by decide)]
  decide

/-- The `20 × 19` Paley binary orthogonal array over `ZMod 19` contains an `8`-column subarray
admitting an orthogonal column-sum pair `HasOrthogonalColSumPair`. -/
theorem hasOrthogonalColSumPair_paley20 :
    ∃ (e : Fin 8 ↪ ZMod 19) (V W : Finset (Fin 8)),
      HasOrthogonalColSumPair (fun x j ↦ Matrix.paleyBinaryOA (ZMod 19) x (e j)) V W := by
  obtain ⟨hV, hW, hdiff⟩ := paleyWitnessVW_struct
  refine ⟨cols19, paleyWitnessV, paleyWitnessW, ?_⟩
  rw [hasOrthogonalColSumPair_iff]
  refine ⟨hV, hW, hdiff, ?_⟩
  rw [paleyBinaryOA_eq_eulerPaleyBit (F := ZMod 19) (by decide),
    areOrthogonalBinaryCols_iff_card_filter (m := 5) (by decide) (by decide)]
  decide

private lemma exists_hadamardSubarray_of_paley {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (hwit : ∃ (e : Fin 8 ↪ ZMod p) (V W : Finset (Fin 8)),
      HasOrthogonalColSumPair (fun x j ↦ Matrix.paleyBinaryOA (ZMod p) x (e j)) V W) :
    ∃ (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ),
      H.IsHadamard ∧ (∀ i : Fin (p + 1), H i 0 = 1) ∧
      ∃ (e : Fin 8 ↪ {j : Fin (p + 1) // j ≠ 0}) (V W : Finset (Fin 8)),
        HasOrthogonalColSumPair (fun i c ↦ H.hadamardSubarrayOA 0 i (e c)) V W := by
  let σF : ZMod p ≃ Fin p :=
    { toFun := fun a ↦ ⟨a.val, a.val_lt⟩
      invFun := fun k ↦ (k.val : ZMod p)
      left_inv := fun a ↦ ZMod.natCast_zmod_val a
      right_inv := fun k ↦ Fin.ext (ZMod.val_natCast_of_lt k.isLt) }
  let τ : Fin (p + 1) ≃ Option (ZMod p) := (finSuccEquiv p).trans (Equiv.optionCongr σF.symm)
  have hτ0 : τ 0 = none := by simp [τ]
  have hτ_succ : ∀ b : ZMod p, τ (σF b).succ = some b := fun b ↦ by
    simp only [τ, Equiv.trans_apply, finSuccEquiv_succ]
    exact congrArg some (σF.symm_apply_apply b)
  let H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ :=
    Matrix.reindex τ.symm τ.symm (Matrix.paleyMatrix (ZMod p))
  have hH : H.IsHadamard :=
    (Matrix.isHadamard_reindex_iff τ.symm τ.symm).mpr
      (Matrix.isHadamard_paleyMatrix (by rw [ZMod.card]; exact hp))
  have hc₀ : ∀ i : Fin (p + 1), H i 0 = 1 := fun i ↦ by
    change Matrix.paleyMatrix (ZMod p) (τ i) (τ 0) = 1
    rw [hτ0]; cases τ i <;> simp
  obtain ⟨e₀, V, W, hVW⟩ := hwit
  let emb : ZMod p ↪ {j : Fin (p + 1) // j ≠ 0} :=
    ⟨fun b ↦ ⟨(σF b).succ, Fin.succ_ne_zero _⟩,
      fun b₁ b₂ h ↦ σF.injective (Fin.succ_injective p (Subtype.ext_iff.mp h))⟩
  refine ⟨H, hH, hc₀, e₀.trans emb, V, W, ?_⟩
  have heq : (fun i (c : Fin 8) ↦ H.hadamardSubarrayOA 0 i ((e₀.trans emb) c)) =
      fun i c ↦ Matrix.paleyBinaryOA (ZMod p) (τ i) (e₀ c) := by
    ext i c
    rw [Matrix.hadamardSubarrayOA_apply, Matrix.paleyBinaryOA_apply]
    change (if Matrix.paleyMatrix (ZMod p) (τ i) (τ (σF (e₀ c)).succ) = 1 then (1 : ZMod 2)
      else 0) = if Matrix.paleyMatrix (ZMod p) (τ i) (some (e₀ c)) = 1 then 1 else 0
    rw [hτ_succ]
  rw [heq]
  exact hVW.comp_row_equiv τ

private lemma exists_oa_hasOrthogonalColSumPair_of_hadamard {N k : ℕ} (hN : 3 ≤ N)
    (hk8 : 8 ≤ k) (hk : k ≤ N - 1)
    (hwit : ∃ (H : Matrix (Fin N) (Fin N) ℤ),
      H.IsHadamard ∧ (∀ i : Fin N, H i ⟨0, by omega⟩ = 1) ∧
      ∃ (e : Fin 8 ↪ {j : Fin N // j ≠ ⟨0, by omega⟩}) (V W : Finset (Fin 8)),
        HasOrthogonalColSumPair (fun i c ↦ H.hadamardSubarrayOA ⟨0, by omega⟩ i (e c)) V W) :
    ∃ (A : Fin N → Fin k → ZMod 2) (V W : Finset (Fin k)),
      IsStrengthOA 2 A ∧ HasOrthogonalColSumPair A V W := by
  let c₀ : Fin N := ⟨0, by omega⟩
  obtain ⟨H, hH, hc₀, e, V₀, W₀, hVW⟩ := hwit
  have hOA : IsStrengthOA 2 (H.hadamardSubarrayOA c₀) :=
    hH.isStrengthOA_hadamardSubarrayOA (by simp; omega) hc₀
  have hcard : Fintype.card {j : Fin N // j ≠ c₀} = N - 1 := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun j : Fin N ↦ j ≠ c₀) = Finset.univ.erase c₀ := by
      ext j; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin]
  exact exists_subarray_hasOrthogonalColSumPair_of_le hOA hVW hk8 (hcard ▸ hk)

/-- For every `8 ≤ k ≤ 11`, there exists a strength-`2` binary orthogonal array
`A : Fin 12 → Fin k → ZMod 2` admitting `HasOrthogonalColSumPair`. -/
theorem exists_oa_twelve_hasOrthogonalColSumPair {k : ℕ} (hk8 : 8 ≤ k) (hk11 : k ≤ 11) :
    ∃ (A : Fin 12 → Fin k → ZMod 2) (V W : Finset (Fin k)),
      IsStrengthOA 2 A ∧ HasOrthogonalColSumPair A V W :=
  exists_oa_hasOrthogonalColSumPair_of_hadamard (by decide) hk8 hk11
    (exists_hadamardSubarray_of_paley (p := 11) (by decide) hasOrthogonalColSumPair_paley12)

/-- For every `8 ≤ k ≤ 19`, there exists a strength-`2` binary orthogonal array
`A : Fin 20 → Fin k → ZMod 2` admitting `HasOrthogonalColSumPair`. -/
theorem exists_oa_twenty_hasOrthogonalColSumPair {k : ℕ} (hk8 : 8 ≤ k) (hk19 : k ≤ 19) :
    ∃ (A : Fin 20 → Fin k → ZMod 2) (V W : Finset (Fin k)),
      IsStrengthOA 2 A ∧ HasOrthogonalColSumPair A V W :=
  exists_oa_hasOrthogonalColSumPair_of_hadamard (by decide) hk8 hk19
    (exists_hadamardSubarray_of_paley (p := 19) (by decide) hasOrthogonalColSumPair_paley20)

/-! ### 4. Rahim–Cavenagh Hadamard Orthogonal-Subarray Conjecture and Base Cases -/

/-- **Rahim–Cavenagh Hadamard Orthogonal-Subarray Conjecture** (Rahim & Cavenagh, *Linear Algebra
Appl.* 667 (2023), Conjecture 1): for every odd integer `m ≥ 3`, there exists a Hadamard matrix
`H` of order `4 * m` normalized so that column `0` equals `1`, whose deleted `8`-column binary
subarray admits an orthogonal column-sum pair `HasOrthogonalColSumPair`. -/
def HadamardOrthogonalSubarrayConjecture : Prop :=
  ∀ m : ℕ, Odd m → (hm : 3 ≤ m) →
    ∃ (H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ),
      H.IsHadamard ∧ (∀ i : Fin (4 * m), H i ⟨0, by omega⟩ = 1) ∧
      ∃ (e : Fin 8 ↪ {j : Fin (4 * m) // j ≠ ⟨0, by omega⟩}) (V W : Finset (Fin 8)),
        HasOrthogonalColSumPair
          (fun i c ↦ H.hadamardSubarrayOA ⟨0, by omega⟩ i (e c)) V W

/-- Unapplied definitional equation for `HadamardOrthogonalSubarrayConjecture`. -/
lemma hadamardOrthogonalSubarrayConjecture_def :
    HadamardOrthogonalSubarrayConjecture =
      (∀ m : ℕ, Odd m → (hm : 3 ≤ m) →
        ∃ (H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ),
          H.IsHadamard ∧ (∀ i : Fin (4 * m), H i ⟨0, by omega⟩ = 1) ∧
          ∃ (e : Fin 8 ↪ {j : Fin (4 * m) // j ≠ ⟨0, by omega⟩}) (V W : Finset (Fin 8)),
            HasOrthogonalColSumPair
              (fun i c ↦ H.hadamardSubarrayOA ⟨0, by omega⟩ i (e c)) V W) := by rfl

/-- Rewriting equivalence for `HadamardOrthogonalSubarrayConjecture`. -/
lemma hadamardOrthogonalSubarrayConjecture_iff :
    HadamardOrthogonalSubarrayConjecture ↔
      ∀ m : ℕ, Odd m → (hm : 3 ≤ m) →
        ∃ (H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ),
          H.IsHadamard ∧ (∀ i : Fin (4 * m), H i ⟨0, by omega⟩ = 1) ∧
          ∃ (e : Fin 8 ↪ {j : Fin (4 * m) // j ≠ ⟨0, by omega⟩}) (V W : Finset (Fin 8)),
            HasOrthogonalColSumPair
              (fun i c ↦ H.hadamardSubarrayOA ⟨0, by omega⟩ i (e c)) V W := by rfl

/-- Unconditional verification of `HadamardOrthogonalSubarrayConjecture` at `m = 3` (`4 * 3 = 12`)
via the Paley Hadamard matrix over `ZMod 11`. -/
theorem exists_hadamardOrthogonalSubarray_three :
    ∃ (H : Matrix (Fin 12) (Fin 12) ℤ),
      H.IsHadamard ∧ (∀ i : Fin 12, H i 0 = 1) ∧
      ∃ (e : Fin 8 ↪ {j : Fin 12 // j ≠ 0}) (V W : Finset (Fin 8)),
        HasOrthogonalColSumPair (fun i c ↦ H.hadamardSubarrayOA 0 i (e c)) V W :=
  exists_hadamardSubarray_of_paley (p := 11) (by decide) hasOrthogonalColSumPair_paley12

/-- Unconditional verification of `HadamardOrthogonalSubarrayConjecture` at `m = 5` (`4 * 5 = 20`)
via the Paley Hadamard matrix over `ZMod 19`. -/
theorem exists_hadamardOrthogonalSubarray_five :
    ∃ (H : Matrix (Fin 20) (Fin 20) ℤ),
      H.IsHadamard ∧ (∀ i : Fin 20, H i 0 = 1) ∧
      ∃ (e : Fin 8 ↪ {j : Fin 20 // j ≠ 0}) (V W : Finset (Fin 8)),
        HasOrthogonalColSumPair (fun i c ↦ H.hadamardSubarrayOA 0 i (e c)) V W :=
  exists_hadamardSubarray_of_paley (p := 19) (by decide) hasOrthogonalColSumPair_paley20

/-- Sharpness of the threshold `3 ≤ m` at the excluded odd value `m = 1`: no `8`-column binary
orthogonal array of strength `2` on `4` runs (`OA(4, 8, 2, 2)`) exists. -/
theorem not_existsOA_four_eight_two_two : ¬ ExistsOA 4 8 2 2 :=
  fun h ↦ absurd h.degree_add_one_le_of_binary_two (by decide)

/-- Assuming `HadamardOrthogonalSubarrayConjecture`, for every odd `m ≥ 3` and every factor count
`k` with `8 ≤ k` and `k ≤ 4 * m - 1`, there exists a strength-`2` binary orthogonal array
`A : Fin (4 * m) → Fin k → ZMod 2` admitting `HasOrthogonalColSumPair`. -/
theorem HadamardOrthogonalSubarrayConjecture.exists_oa_hasOrthogonalColSumPair
    (hConj : HadamardOrthogonalSubarrayConjecture) {m k : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (hk8 : 8 ≤ k) (hk : k ≤ 4 * m - 1) :
    ∃ (A : Fin (4 * m) → Fin k → ZMod 2) (V W : Finset (Fin k)),
      IsStrengthOA 2 A ∧ HasOrthogonalColSumPair A V W :=
  exists_oa_hasOrthogonalColSumPair_of_hadamard (by omega) hk8 hk
    (hadamardOrthogonalSubarrayConjecture_iff.mp hConj m hm_odd hm3)

end OrthogonalArray

end
