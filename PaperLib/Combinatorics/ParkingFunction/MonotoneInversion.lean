module

public import PaperLib.Combinatorics.ParkingFunction.InversionSequence
public import PaperLib.Combinatorics.Enumerative.Kupisch
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Monotone Inversion Sequences, Tuple Sorting, and Catalan Enumeration

This module connects `Combinatorics.InversionSequence n` with Dyck area vectors
(`DyckAreaVec n`), `Tuple.sort`, and the Catalan numbers (`catalan n`):

1. **Order-reversing bijection with Dyck area vectors**: the map
   `ρ ↦ (i ↦ i - (ρ i : ℕ))` defines an explicit equivalence
   `Combinatorics.InversionSequence.monotoneEquivDyckAreaVec` from nondecreasing inversion
   sequences `{ρ : InversionSequence n // Monotone (fun i ↦ (ρ i : ℕ))}` onto `DyckAreaVec n`.
2. **Catalan enumeration**: transferring `DyckAreaVec.card_eq_catalan` along this bijection shows
   that both `{ρ : InversionSequence n // Monotone (fun i ↦ (ρ i : ℕ))}` and
   `Finset.univ.filter fun ρ : InversionSequence n ↦ Monotone (fun i ↦ (ρ i : ℕ))` have
   cardinality `catalan n`.
3. **Sorting closure**: rearranging any `ρ : InversionSequence n` into nondecreasing order via
   `Tuple.sort` produces a nondecreasing inversion sequence `ρ.sort` satisfying `ρ.sort = ρ` if
   and only if `Monotone (fun i ↦ (ρ i : ℕ))`.

## Main declarations

- `Combinatorics.InversionSequence.monotoneEquivDyckAreaVec`: bijection between monotone inversion
  sequences of length `n` and `DyckAreaVec n`.
- `Combinatorics.InversionSequence.card_monotone`,
  `Combinatorics.InversionSequence.card_filter_monotone`: Catalan enumeration of monotone
  inversion sequences.
- `Combinatorics.InversionSequence.sort`, `Combinatorics.InversionSequence.val_sort`,
  `Combinatorics.InversionSequence.monotone_sort`,
  `Combinatorics.InversionSequence.sort_eq_self_iff`: sorting an inversion sequence into a monotone
  inversion sequence.
- `Combinatorics.InversionSequence.card_filter_monotone_two`,
  `Combinatorics.InversionSequence.card_filter_monotone_three`,
  `Combinatorics.InversionSequence.sort_witness_three`: concrete witnesses on `n = 2, 3`.

## References

* Julian Allagan, Shanzhen Gao, Benjamin Testart, *Iterating the Lehmer code on inversion
  sequences: Catalan fixed points and finite stabilization*, arXiv:2608.24476 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.InversionSequence

open PaperLib

section MonotoneBijection

/-- Subtracting a monotone inversion sequence `ρ` from the index gives a Dyck area vector. -/
theorem isDyckAreaVec_sub {n : ℕ} {ρ : InversionSequence n}
    (hρ : Monotone (fun i : Fin n ↦ (ρ i : ℕ))) :
    IsDyckAreaVec (fun i : Fin n ↦ (i : ℕ) - (ρ i : ℕ)) := by
  refine ⟨fun i ↦ Nat.sub_le (i : ℕ) (ρ i : ℕ), fun i hi ↦ ?_⟩
  dsimp only
  have h1 : (ρ i : ℕ) ≤ i := val_le_coe ρ i
  have h2 : (ρ ⟨i.val + 1, hi⟩ : ℕ) ≤ i.val + 1 := val_le_coe ρ ⟨i.val + 1, hi⟩
  have h3 : (ρ i : ℕ) ≤ (ρ ⟨i.val + 1, hi⟩ : ℕ) :=
    hρ (Fin.le_def.mpr (Nat.le_succ i.val))
  omega

/-- Subtracting a Dyck area vector `a` from the index yields a monotone inversion sequence. -/
theorem monotone_of_isDyckAreaVec {n : ℕ} (a : DyckAreaVec n) :
    Monotone (fun i : Fin n ↦ (ofBound (fun j : Fin n ↦ (j : ℕ) - a.val j)
      (fun _ ↦ Nat.sub_le _ _) i : ℕ)) := by
  cases n with
  | zero => exact fun i _ _ ↦ Fin.elim0 i
  | succ m =>
    refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
    simp only [val_ofBound, Fin.val_castSucc, Fin.val_succ]
    have hstep := a.step_le i.castSucc (by simp [i.isLt])
    have hle := a.le_index i.castSucc
    have hle' := a.le_index i.succ
    have hi_eq : (⟨(i.castSucc : ℕ) + 1, by simp [i.isLt]⟩ : Fin (m + 1)) = i.succ :=
      Fin.ext (by simp)
    rw [hi_eq] at hstep
    rw [Fin.val_castSucc] at hle
    rw [Fin.val_succ] at hle'
    omega

/-- Canonical bijection between monotone (nondecreasing) inversion sequences of length `n` and
Dyck area vectors `DyckAreaVec n`, sending `ρ` to `i ↦ i - ρ i`. -/
def monotoneEquivDyckAreaVec (n : ℕ) :
    {ρ : InversionSequence n // Monotone (fun i : Fin n ↦ (ρ i : ℕ))} ≃ DyckAreaVec n where
  toFun ρ := DyckAreaVec.mk (fun i : Fin n ↦ (i : ℕ) - (ρ.val i : ℕ)) (isDyckAreaVec_sub ρ.property)
  invFun a :=
    ⟨ofBound (fun i : Fin n ↦ (i : ℕ) - a.val i) (fun i ↦ Nat.sub_le _ _),
      monotone_of_isDyckAreaVec a⟩
  left_inv ρ := Subtype.ext <| funext fun i ↦ Fin.ext <| by
    dsimp only
    rw [val_ofBound, DyckAreaVec.val_mk]
    have hle := val_le_coe ρ.val i
    omega
  right_inv a := DyckAreaVec.ext fun i ↦ by
    dsimp only
    rw [DyckAreaVec.val_mk, val_ofBound]
    have hle := a.le_index i
    omega

@[simp, grind =]
theorem monotoneEquivDyckAreaVec_apply {n : ℕ}
    (ρ : {ρ : InversionSequence n // Monotone (fun i : Fin n ↦ (ρ i : ℕ))}) (i : Fin n) :
    (monotoneEquivDyckAreaVec n ρ).val i = (i : ℕ) - (ρ.val i : ℕ) := rfl

@[simp, grind =]
theorem monotoneEquivDyckAreaVec_symm_apply {n : ℕ} (a : DyckAreaVec n) (i : Fin n) :
    (((monotoneEquivDyckAreaVec n).symm a).val i : ℕ) = (i : ℕ) - a.val i := rfl

/-- The number of monotone (nondecreasing) inversion sequences of length `n` is `catalan n`. -/
theorem card_monotone (n : ℕ) :
    Fintype.card {ρ : InversionSequence n // Monotone (fun i : Fin n ↦ (ρ i : ℕ))} =
      catalan n := by
  rw [Fintype.card_congr (monotoneEquivDyckAreaVec n), DyckAreaVec.card_eq_catalan]

/-- The finset of monotone (nondecreasing) inversion sequences of length `n` has cardinality
`catalan n`. -/
theorem card_filter_monotone (n : ℕ) :
    (Finset.univ.filter fun ρ : InversionSequence n ↦
      Monotone (fun i : Fin n ↦ (ρ i : ℕ))).card = catalan n := by
  rw [← Fintype.card_subtype]
  exact card_monotone n

end MonotoneBijection

section Sorting

/-- Every entry of a sorted inversion sequence `ρ` at index `i` is at most `i`. -/
theorem natVal_comp_sort_le {n : ℕ} (ρ : InversionSequence n) (i : Fin n) :
    (ρ (Tuple.sort (fun j : Fin n ↦ (ρ j : ℕ)) i) : ℕ) ≤ i := by
  let f : Fin n → ℕ := fun j ↦ (ρ j : ℕ)
  let σ := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  rw [show (ρ (σ i) : ℕ) = (f ∘ σ) i from rfl,
    ← Tuple.lt_card_le_iff_apply_le_of_monotone hmono]
  have hcard_eq :
      (Finset.univ.filter fun k : Fin n ↦ (f ∘ σ) k ≤ (i : ℕ)).card =
        (Finset.univ.filter fun j : Fin n ↦ f j ≤ (i : ℕ)).card := by
    refine Finset.card_bij (fun k _ ↦ σ k) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ σ.injective h) (fun j hj ↦ ?_)
    · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using hk
    · exact ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩
  rw [hcard_eq]
  have hsub : Finset.Iic i ⊆ Finset.univ.filter fun j : Fin n ↦ f j ≤ (i : ℕ) := by
    intro j hj
    rw [Finset.mem_Iic] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (val_le_coe ρ j).trans hj⟩
  have hiic : (Finset.Iic i).card = (i : ℕ) + 1 := by
    rw [Fin.card_Iic]
  exact Nat.lt_of_lt_of_le (by omega) (Finset.card_le_card hsub)

/-- Sort the coordinates of an inversion sequence `ρ : InversionSequence n` in nondecreasing order
via `Tuple.sort`, producing a monotone inversion sequence. -/
def sort {n : ℕ} (ρ : InversionSequence n) : InversionSequence n :=
  ofBound (fun i ↦ (ρ (Tuple.sort (fun j : Fin n ↦ (ρ j : ℕ)) i) : ℕ))
    (natVal_comp_sort_le ρ)

theorem sort_def {n : ℕ} (ρ : InversionSequence n) :
    sort ρ =
      ofBound (fun i ↦ (ρ (Tuple.sort (fun j : Fin n ↦ (ρ j : ℕ)) i) : ℕ))
        (natVal_comp_sort_le ρ) := rfl

@[simp, grind =]
theorem val_sort {n : ℕ} (ρ : InversionSequence n) (i : Fin n) :
    (sort ρ i : ℕ) = (ρ (Tuple.sort (fun j : Fin n ↦ (ρ j : ℕ)) i) : ℕ) := rfl

/-- The sorted inversion sequence `ρ.sort` is monotone (nondecreasing). -/
theorem monotone_sort {n : ℕ} (ρ : InversionSequence n) :
    Monotone (fun i : Fin n ↦ (sort ρ i : ℕ)) := by
  intro i j hij
  exact Tuple.monotone_sort (fun k : Fin n ↦ (ρ k : ℕ)) hij

/-- Sorting fixes an inversion sequence `ρ` if and only if `ρ` is already monotone. -/
theorem sort_eq_self_iff {n : ℕ} (ρ : InversionSequence n) :
    sort ρ = ρ ↔ Monotone (fun i : Fin n ↦ (ρ i : ℕ)) := by
  constructor
  · intro h
    rw [← h]
    exact monotone_sort ρ
  · intro h
    have hperm : Tuple.sort (fun j : Fin n ↦ (ρ j : ℕ)) = Equiv.refl _ :=
      Tuple.sort_eq_refl_iff_monotone.mpr h
    ext i
    rw [val_sort, hperm, Equiv.refl_apply]

/-- Two inversion sequences have equal sorted forms if and only if they determine the same
coordinate multiset (via `Tuple.sort`). -/
theorem sort_eq_sort_iff {n : ℕ} (ρ₁ ρ₂ : InversionSequence n) :
    sort ρ₁ = sort ρ₂ ↔
      (fun j : Fin n ↦ (ρ₁ j : ℕ)) ∘ Tuple.sort (fun j : Fin n ↦ (ρ₁ j : ℕ)) =
        (fun j : Fin n ↦ (ρ₂ j : ℕ)) ∘ Tuple.sort (fun j : Fin n ↦ (ρ₂ j : ℕ)) := by
  simp only [funext_iff, Fin.ext_iff, val_sort, Function.comp_apply]

end Sorting

section Witnesses

/-- In length `2`, both inversion sequences `(0, 0)` and `(0, 1)` are monotone (`catalan 2 = 2`). -/
theorem card_filter_monotone_two :
    (Finset.univ.filter fun ρ : InversionSequence 2 ↦
      Monotone (fun i : Fin 2 ↦ (ρ i : ℕ))).card = 2 := by
  rw [card_filter_monotone]
  exact catalan_two

/-- In length `3`, exactly `5 = catalan 3` of the `6` inversion sequences are monotone. -/
theorem card_filter_monotone_three :
    (Finset.univ.filter fun ρ : InversionSequence 3 ↦
      Monotone (fun i : Fin 3 ↦ (ρ i : ℕ))).card = 5 := by
  rw [card_filter_monotone]
  exact catalan_three

/-- Concrete non-monotone witness `(0, 1, 0)` in `InversionSequence 3`, whose sorted rearrangement
is `(0, 0, 1)`. -/
theorem sort_witness_three :
    let ρ : InversionSequence 3 :=
      ofBound (![0, 1, 0]) (fun i ↦ by fin_cases i <;> decide)
    ¬ Monotone (fun i : Fin 3 ↦ (ρ i : ℕ)) ∧
      sort ρ = ofBound (![0, 0, 1]) (fun i ↦ by fin_cases i <;> decide) := by
  intro ρ
  refine ⟨fun hm ↦ ?_, ?_⟩
  · have h := hm (by decide : (1 : Fin 3) ≤ 2)
    simp [ρ] at h
  · ext i
    rw [val_sort, val_ofBound]
    have hsort :
        (fun j : Fin 3 ↦ (ρ j : ℕ)) ∘ Tuple.sort (fun j : Fin 3 ↦ (ρ j : ℕ)) =
          ![0, 0, 1] := by
      have hm : Monotone (![0, 0, 1] : Fin 3 → ℕ) := by decide
      let σ : Equiv.Perm (Fin 3) :=
        Equiv.swap (1 : Fin 3) 2
      have heq : (fun j : Fin 3 ↦ (ρ j : ℕ)) ∘ σ = ![0, 0, 1] := by
        ext j
        dsimp only [Function.comp_apply, ρ, val_ofBound, σ]
        fin_cases j <;> decide
      rw [← heq]
      exact (Tuple.comp_sort_eq_comp_iff_monotone.mpr (heq ▸ hm)).symm
    have hval := congrFun hsort i
    fin_cases i <;> simpa [ρ] using hval

end Witnesses

end Combinatorics.InversionSequence
