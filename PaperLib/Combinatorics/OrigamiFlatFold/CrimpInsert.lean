module

public import PaperLib.Combinatorics.OrigamiFlatFold.SingleVertex

import Mathlib.Tactic.Abel

/-!
# Flat-Foldable Single-Vertex Origami: Crimp Reduction and Insertion

Crimp reduction at a weak local minimum sector (shrinking a `2 * n`-sector vertex to `2 * (n - 1)`
sectors by merging sectors `0, 1, 2` into `α 0 - α 1 + α 2` and deleting opposite-sign creases `1`
and `2`), algebraic preservation of folded crease positions, Kawasaki--Justin, positivity, and
Maekawa--Justin, and the forward crimp-insertion theorem (`isFoldableFlatVertex_of_crimpAtOne` and
`isFoldableFlatVertex_of_crimp`).

## Main declarations

- `crimpKeepIdx`, `crimpAnglesAtOne`, `crimpMVAtOne`, `crimpAngles`, `crimpMV`.
- `foldedCreasePos_crimpAnglesAtOne`, `alternatingAngleSum_crimpAnglesAtOne`,
  `satisfiesKawasaki_crimpAnglesAtOne`, `satisfiesKawasaki_crimpAngles`,
  `isPositiveAngleSeq_crimpAnglesAtOne`, `isPositiveAngleSeq_crimpAngles`,
  `mvDiff_crimpMVAtOne`, `satisfiesMaekawa_crimpMVAtOne_iff`, `mvDiff_crimpMV`,
  `satisfiesMaekawa_crimpMV_iff`.
- `isFoldableFlatVertex_of_crimpAtOne`, `isFoldableFlatVertex_of_crimp`.
-/

@[expose] public section

namespace OrigamiFlatFold

/-! ### Section 1: Crimp reduction definitions and algebraic preservation -/

section CrimpDefs

/-- Embedding of kept sector/crease indices `Fin (2 * (n - 1)) → Fin (2 * n)` when crimping
sector `1`: maps `0 ↦ 0` and `k + 1 ↦ k + 3`. -/
def crimpKeepIdx {n : ℕ} (hn2 : 2 ≤ n) (u : Fin (2 * (n - 1))) : Fin (2 * n) :=
  if u.val = 0 then ⟨0, by omega⟩ else ⟨u.val + 2, by omega⟩

lemma crimpKeepIdx_def {n : ℕ} (hn2 : 2 ≤ n) (u : Fin (2 * (n - 1))) :
    crimpKeepIdx hn2 u = if u.val = 0 then ⟨0, by omega⟩ else ⟨u.val + 2, by omega⟩ := rfl

@[simp, grind =] lemma crimpKeepIdx_zero {n : ℕ} (hn2 : 2 ≤ n) :
    crimpKeepIdx hn2 ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl

@[simp, grind =] lemma crimpKeepIdx_succ {n : ℕ} (hn2 : 2 ≤ n) (m : ℕ)
    (hm : m + 1 < 2 * (n - 1)) :
    crimpKeepIdx hn2 ⟨m + 1, hm⟩ = ⟨m + 3, by omega⟩ := by simp [crimpKeepIdx]

@[simp, grind =] lemma crimpKeepIdx_val {n : ℕ} (hn2 : 2 ≤ n) (u : Fin (2 * (n - 1))) :
    (crimpKeepIdx hn2 u).val = if u.val = 0 then 0 else u.val + 2 := by
  simp only [crimpKeepIdx]; split_ifs <;> rfl

lemma crimpKeepIdx_injective {n : ℕ} (hn2 : 2 ≤ n) : Function.Injective (crimpKeepIdx hn2) := by
  intro u v h; have hv := congrArg Fin.val h; simp only [crimpKeepIdx_val] at hv
  split_ifs at hv <;> ext <;> omega

lemma crimpKeepIdx_ne_one {n : ℕ} (hn2 : 2 ≤ n) (u : Fin (2 * (n - 1))) :
    crimpKeepIdx hn2 u ≠ ⟨1, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h
  simp only [crimpKeepIdx_val] at hv; split_ifs at hv; omega

lemma crimpKeepIdx_ne_two {n : ℕ} (hn2 : 2 ≤ n) (u : Fin (2 * (n - 1))) :
    crimpKeepIdx hn2 u ≠ ⟨2, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h
  simp only [crimpKeepIdx_val] at hv; split_ifs at hv; omega

lemma crimpKeepIdx_even_iff {n : ℕ} (hn2 : 2 ≤ n) (u : Fin (2 * (n - 1))) :
    Even (crimpKeepIdx hn2 u : ℕ) ↔ Even (u : ℕ) := by
  simp only [crimpKeepIdx_val]; split_ifs with hu0 <;> simp [hu0, Nat.even_add]

lemma crimpKeepIdx_neg_one_pow {n : ℕ} (hn2 : 2 ≤ n) (u : Fin (2 * (n - 1))) :
    (-1 : ℤ) ^ (crimpKeepIdx hn2 u : ℕ) = (-1 : ℤ) ^ (u : ℕ) := by
  simp only [crimpKeepIdx_val]; split_ifs with hu0
  · simp [hu0]
  · rw [pow_add]; simp

lemma crimpKeepIdx_cyclicPred {n : ℕ} (hn2 : 2 ≤ n) (u : Fin (2 * (n - 1))) :
    crimpKeepIdx hn2 (cyclicPred (by omega) u) =
      if u.val = 0 then ⟨2 * n - 1, by omega⟩
      else if u.val = 1 then ⟨0, by omega⟩
      else ⟨u.val + 1, by omega⟩ := by
  have hu := u.isLt; ext
  by_cases h0 : u.val = 0
  · have hm : (2 * (n - 1) - 1) % (2 * (n - 1)) = 2 * (n - 1) - 1 := Nat.mod_eq_of_lt (by omega)
    simp [crimpKeepIdx_val, cyclicPred_val, h0, hm, show 2 * (n - 1) - 1 ≠ 0 by omega]; omega
  · have hm : (u.val + 2 * (n - 1) - 1) % (2 * (n - 1)) = u.val - 1 := by
      rw [show u.val + 2 * (n - 1) - 1 = (u.val - 1) + 2 * (n - 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases h1 : u.val = 1
    · simp [crimpKeepIdx_val, cyclicPred_val, h1]
    · simp [crimpKeepIdx_val, cyclicPred_val, h0, h1, hm, show u.val - 1 ≠ 0 by omega]; omega

lemma cyclicPred_crimpKeepIdx_of_ne_one {n : ℕ} (hn2 : 2 ≤ n)
    {u : Fin (2 * (n - 1))} (hu1 : u.val ≠ 1) :
    cyclicPred (by omega) (crimpKeepIdx hn2 u) = crimpKeepIdx hn2 (cyclicPred (by omega) u) := by
  rw [crimpKeepIdx_cyclicPred hn2 u]; ext; simp only [cyclicPred_val, crimpKeepIdx_val]
  by_cases hu0 : u.val = 0
  · simp [hu0, Nat.mod_eq_of_lt (show 2 * n - 1 < 2 * n by omega)]
  · simp only [hu0, hu1, ↓reduceIte]
    rw [show u.val + 2 + 2 * n - 1 = (u.val + 1) + 2 * n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by have := u.isLt; omega)]

lemma crimpKeepIdx_cyclicSucc {n : ℕ} (hn2 : 2 ≤ n) (u : Fin (2 * (n - 1))) :
    crimpKeepIdx hn2 (cyclicSucc (by omega) u) =
      if u.val = 0 then ⟨3, by omega⟩
      else cyclicSucc (by omega) (crimpKeepIdx hn2 u) := by
  have hu := u.isLt; ext
  by_cases h0 : u.val = 0
  · simp [crimpKeepIdx_val, cyclicSucc_val, h0, Nat.mod_eq_of_lt (show 1 < 2 * (n - 1) by omega)]
  · by_cases hlast : u.val + 1 < 2 * (n - 1)
    · simp [crimpKeepIdx_val, cyclicSucc_val, h0, Nat.mod_eq_of_lt hlast,
        Nat.mod_eq_of_lt (show u.val + 2 + 1 < 2 * n by omega)]
    · have hm1 : (u.val + 1) % (2 * (n - 1)) = 0 := by
        rw [show u.val + 1 = 2 * (n - 1) by omega, Nat.mod_self]
      have hm2 : (u.val + 2 + 1) % (2 * n) = 0 := by
        rw [show u.val + 2 + 1 = 2 * n by omega, Nat.mod_self]
      simp [crimpKeepIdx_val, cyclicSucc_val, h0, hm1, hm2]

/-- Reduced sector angle sequence on `Fin (2 * (n - 1))` obtained by crimping sector `1`:
sector `0` becomes `α 0 - α 1 + α 2`, and sector `m + 1` becomes `α (m + 3)`. -/
def crimpAnglesAtOne {R : Type*} [AddCommGroup R] {n : ℕ} (hn2 : 2 ≤ n)
    (α : Fin (2 * n) → R) (u : Fin (2 * (n - 1))) : R :=
  if u.val = 0 then α ⟨0, by omega⟩ - α ⟨1, by omega⟩ + α ⟨2, by omega⟩
  else α ⟨u.val + 2, by omega⟩

/-- Reduced MV assignment on `Fin (2 * (n - 1))` obtained by crimping sector `1` (deleting creases
`1` and `2`): maps `0 ↦ f 0` and `m + 1 ↦ f (m + 3)`. -/
def crimpMVAtOne {n : ℕ} (hn2 : 2 ≤ n) (f : MVAssignment (Fin (2 * n))) :
    MVAssignment (Fin (2 * (n - 1))) :=
  fun u ↦ f (crimpKeepIdx hn2 u)

/-- Reduced sector angle sequence obtained by crimping sector `i` (shifting `i` to `1`). -/
def crimpAngles {R : Type*} [AddCommGroup R] {n : ℕ} (hn2 : 2 ≤ n) (i : Fin (2 * n))
    (α : Fin (2 * n) → R) : Fin (2 * (n - 1)) → R :=
  crimpAnglesAtOne hn2 (shiftAngles (by omega) ((i.val + 2 * n - 1) % (2 * n)) α)

/-- Reduced MV assignment obtained by crimping sector `i` (shifting `i` to `1`). -/
def crimpMV {n : ℕ} (hn2 : 2 ≤ n) (i : Fin (2 * n)) (f : MVAssignment (Fin (2 * n))) :
    MVAssignment (Fin (2 * (n - 1))) :=
  crimpMVAtOne hn2 (shiftMV (by omega) ((i.val + 2 * n - 1) % (2 * n)) f)

lemma crimpAnglesAtOne_def {R : Type*} [AddCommGroup R] {n : ℕ} (hn2 : 2 ≤ n)
    (α : Fin (2 * n) → R) (u : Fin (2 * (n - 1))) :
    crimpAnglesAtOne hn2 α u =
      if u.val = 0 then α ⟨0, by omega⟩ - α ⟨1, by omega⟩ + α ⟨2, by omega⟩
      else α ⟨u.val + 2, by omega⟩ := rfl

lemma crimpAngles_def {R : Type*} [AddCommGroup R] {n : ℕ} (hn2 : 2 ≤ n) (i : Fin (2 * n))
    (α : Fin (2 * n) → R) :
    crimpAngles hn2 i α =
      crimpAnglesAtOne hn2 (shiftAngles (by omega) ((i.val + 2 * n - 1) % (2 * n)) α) := rfl

lemma crimpMV_def {n : ℕ} (hn2 : 2 ≤ n) (i : Fin (2 * n)) (f : MVAssignment (Fin (2 * n))) :
    crimpMV hn2 i f =
      crimpMVAtOne hn2 (shiftMV (by omega) ((i.val + 2 * n - 1) % (2 * n)) f) := rfl

@[simp, grind =] lemma crimpAnglesAtOne_zero {R : Type*} [AddCommGroup R] {n : ℕ} (hn2 : 2 ≤ n)
    (α : Fin (2 * n) → R) :
    crimpAnglesAtOne hn2 α ⟨0, by omega⟩ =
      α ⟨0, by omega⟩ - α ⟨1, by omega⟩ + α ⟨2, by omega⟩ := rfl

@[simp, grind =] lemma crimpAnglesAtOne_succ {R : Type*} [AddCommGroup R] {n : ℕ} (hn2 : 2 ≤ n)
    (α : Fin (2 * n) → R) (m : ℕ) (hm : m + 1 < 2 * (n - 1)) :
    crimpAnglesAtOne hn2 α ⟨m + 1, hm⟩ = α ⟨m + 3, by omega⟩ := by simp [crimpAnglesAtOne]

@[simp, grind =] lemma crimpMVAtOne_apply {n : ℕ} (hn2 : 2 ≤ n) (f : MVAssignment (Fin (2 * n)))
    (u : Fin (2 * (n - 1))) :
    crimpMVAtOne hn2 f u = f (crimpKeepIdx hn2 u) := rfl

@[simp, grind =] lemma crimpMVAtOne_flip {n : ℕ} (hn2 : 2 ≤ n) (f : MVAssignment (Fin (2 * n))) :
    crimpMVAtOne hn2 f.flip = (crimpMVAtOne hn2 f).flip := rfl

@[simp, grind =] lemma crimpMV_flip {n : ℕ} (hn2 : 2 ≤ n) (i : Fin (2 * n))
    (f : MVAssignment (Fin (2 * n))) :
    crimpMV hn2 i f.flip = (crimpMV hn2 i f).flip := rfl

lemma crimpAnglesAtOne_apply_of_ne_zero {R : Type*} [AddCommGroup R] {n : ℕ} (hn2 : 2 ≤ n)
    (α : Fin (2 * n) → R) {u : Fin (2 * (n - 1))} (hu : u.val ≠ 0) :
    crimpAnglesAtOne hn2 α u = α (crimpKeepIdx hn2 u) := by
  simp [crimpAnglesAtOne, crimpKeepIdx, hu]

/-- Helper for shifting index `i` to position `1` by `s = (i.1 + 2 * n - 1) % (2 * n)`. -/
lemma shiftToOne_indices {n : ℕ} (hn2 : 2 ≤ n) (i : Fin (2 * n)) :
    let s := (i.val + 2 * n - 1) % (2 * n)
    (⟨(0 + s) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) = cyclicPred (by omega) i ∧
    (⟨(1 + s) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) = i ∧
    (⟨(2 + s) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) = cyclicSucc (by omega) i := by
  have hi := i.isLt
  refine ⟨by ext; simp [cyclicPred_val], by ext; dsimp; rw [Nat.add_mod_mod,
    show 1 + (i.val + 2 * n - 1) = i.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi],
    by ext; dsimp; rw [Nat.add_mod_mod,
      show 2 + (i.val + 2 * n - 1) = (i.val + 1) + 2 * n by omega, Nat.add_mod_right]⟩

/-- Crimping at sector `1` preserves the folded crease positions of all kept creases. -/
theorem foldedCreasePos_crimpAnglesAtOne {R : Type*} [AddCommGroup R] {n : ℕ} (hn2 : 2 ≤ n)
    (α : Fin (2 * n) → R) (u : Fin (2 * (n - 1))) :
    foldedCreasePos (crimpAnglesAtOne hn2 α) u = foldedCreasePos α (crimpKeepIdx hn2 u) := by
  rcases u with ⟨m, hm⟩
  induction m with
  | zero => simp [crimpKeepIdx]
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have h1 := foldedCreasePos_add_one (crimpAnglesAtOne hn2 α) (i := ⟨0, by omega⟩) hm
      have ha0 := foldedCreasePos_add_one α (i := ⟨0, by omega⟩) (show 0 + 1 < 2 * n by omega)
      have ha1 := foldedCreasePos_add_one α (i := ⟨1, by omega⟩) (show 1 + 1 < 2 * n by omega)
      have ha2 := foldedCreasePos_add_one α (i := ⟨2, by omega⟩) (show 2 + 1 < 2 * n by omega)
      simp only [foldedCreasePos_zero, zero_add, pow_zero, pow_one,
        show (-1 : ℤ) ^ 2 = 1 by decide, one_zsmul, neg_one_zsmul,
        crimpAnglesAtOne_zero] at h1 ha0 ha1 ha2
      rw [h1, crimpKeepIdx_succ, ha2, ha1, ha0]; abel
    · have hm' : m < 2 * (n - 1) := by omega
      have hstep := foldedCreasePos_add_one (crimpAnglesAtOne hn2 α) (i := ⟨m, hm'⟩) hm
      have hstepα := foldedCreasePos_add_one α (i := ⟨m + 2, by omega⟩)
        (show m + 2 + 1 < 2 * n by omega)
      have hkeep_m : crimpKeepIdx hn2 ⟨m, hm'⟩ = ⟨m + 2, by omega⟩ := by simp [crimpKeepIdx, hm0]
      have hpow : (-1 : ℤ) ^ (m + 2) = (-1 : ℤ) ^ m := by rw [pow_add]; simp
      have hcrimp : crimpAnglesAtOne hn2 α ⟨m, hm'⟩ = α ⟨m + 2, by omega⟩ := by
        simp [crimpAnglesAtOne, hm0]
      rw [hstep, ih hm', hkeep_m, hcrimp, crimpKeepIdx_succ, hstepα]; simp only [hpow]

/-- Crimping at sector `1` preserves the alternating angle sum. -/
theorem alternatingAngleSum_crimpAnglesAtOne {R : Type*} [AddCommGroup R] {n : ℕ} (hn2 : 2 ≤ n)
    (α : Fin (2 * n) → R) :
    alternatingAngleSum (crimpAnglesAtOne hn2 α) = alternatingAngleSum α := by
  have hsum_eq : ∀ (k : ℕ) (hk : 0 < k) (β : Fin k → R), alternatingAngleSum β =
      foldedCreasePos β ⟨k - 1, by omega⟩ + (-1 : ℤ) ^ (k - 1) • β ⟨k - 1, by omega⟩ := by
    intro k hk β
    have hset : Finset.univ = insert (⟨k - 1, by omega⟩ : Fin k)
        (Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < (⟨k - 1, by omega⟩ : Fin k).val)) := by
      ext j; have := j.isLt; simp [Fin.ext_iff]; omega
    rw [alternatingAngleSum_def, hset, Finset.sum_insert (by simp), ← foldedCreasePos_def, add_comm]
  rw [hsum_eq (2 * (n - 1)) (by omega) (crimpAnglesAtOne hn2 α), hsum_eq (2 * n) (by omega) α]
  have hm0 : 2 * (n - 1) - 1 ≠ 0 := by omega
  have hkeep : crimpKeepIdx hn2 ⟨2 * (n - 1) - 1, by omega⟩ = ⟨2 * n - 1, by omega⟩ := by
    ext; simp [crimpKeepIdx_val, hm0]; omega
  rw [foldedCreasePos_crimpAnglesAtOne, crimpAnglesAtOne_apply_of_ne_zero hn2 α hm0, hkeep,
    (show Odd (2 * (n - 1) - 1) from ⟨n - 2, by omega⟩).neg_one_pow,
    (show Odd (2 * n - 1) from ⟨n - 1, by omega⟩).neg_one_pow]

/-- Crimping at sector `1` preserves the Kawasaki--Justin condition. -/
theorem satisfiesKawasaki_crimpAnglesAtOne {R : Type*} [AddCommGroup R] {n : ℕ} (hn2 : 2 ≤ n)
    {α : Fin (2 * n) → R} (hK : SatisfiesKawasaki α) :
    SatisfiesKawasaki (crimpAnglesAtOne hn2 α) := by
  rw [satisfiesKawasaki_iff, alternatingAngleSum_crimpAnglesAtOne]; exact hK

/-- Crimping at any sector `i` preserves the Kawasaki--Justin condition. -/
theorem satisfiesKawasaki_crimpAngles {R : Type*} [AddCommGroup R] {n : ℕ} (hn2 : 2 ≤ n)
    (i : Fin (2 * n)) {α : Fin (2 * n) → R} (hK : SatisfiesKawasaki α) :
    SatisfiesKawasaki (crimpAngles hn2 i α) :=
  satisfiesKawasaki_crimpAnglesAtOne hn2 (satisfiesKawasaki_shiftAngles (by omega) _ hK)

/-- Crimping at a weak local minimum sector `1` preserves positivity of sector angles. -/
theorem isPositiveAngleSeq_crimpAnglesAtOne {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    (hpos : IsPositiveAngleSeq α) (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩) :
    IsPositiveAngleSeq (crimpAnglesAtOne hn2 α) := fun u ↦ by
  by_cases hu : u.val = 0
  · simp only [crimpAnglesAtOne, hu, ↓reduceIte]
    have hpred : cyclicPred (by omega : 0 < 2 * n) ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
      ext; simp [cyclicPred_val, show 1 + 2 * n - 1 = 2 * n by omega]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (by simpa [hpred] using hmin.1))
      (hpos ⟨2, by omega⟩)
  · simp only [crimpAnglesAtOne, hu, ↓reduceIte]; exact hpos _

/-- Shifting a weak local minimum `i` to index `1` yields a weak local minimum at `1`. -/
lemma isWeakLocalMin_one_shiftAngles {R : Type*} [Preorder R] {n : ℕ} (hn2 : 2 ≤ n)
    {α : Fin (2 * n) → R} {i : Fin (2 * n)} (hmin : IsWeakLocalMin (by omega) α i) :
    IsWeakLocalMin (by omega)
      (shiftAngles (by omega) ((i.val + 2 * n - 1) % (2 * n)) α) ⟨1, by omega⟩ := by
  obtain ⟨h0, h1, h2⟩ := shiftToOne_indices hn2 i
  have hpred1 : cyclicPred (by omega : 0 < 2 * n) ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    ext; simp [cyclicPred_val, show 1 + 2 * n - 1 = 2 * n by omega]
  have hsucc1 : cyclicSucc (by omega : 0 < 2 * n) ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
    ext; simp [cyclicSucc_val, Nat.mod_eq_of_lt (show 2 < 2 * n by omega)]
  rw [isWeakLocalMin_def, hpred1, hsucc1, shiftAngles_apply, shiftAngles_apply, shiftAngles_apply,
    h0, h1, h2]
  exact ⟨hmin.1, hmin.2⟩

/-- Crimping at any weak local minimum sector `i` preserves positivity of sector angles. -/
theorem isPositiveAngleSeq_crimpAngles {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n : ℕ} (hn2 : 2 ≤ n) {i : Fin (2 * n)} {α : Fin (2 * n) → R}
    (hpos : IsPositiveAngleSeq α) (hmin : IsWeakLocalMin (by omega) α i) :
    IsPositiveAngleSeq (crimpAngles hn2 i α) :=
  isPositiveAngleSeq_crimpAnglesAtOne hn2 (isPositiveAngleSeq_shiftAngles (by omega) _ hpos)
    (isWeakLocalMin_one_shiftAngles hn2 hmin)

/-- Deleting two opposite-sign creases at `1` and `2` preserves `mvDiff`. -/
theorem mvDiff_crimpMVAtOne {n : ℕ} (hn2 : 2 ≤ n) {f : MVAssignment (Fin (2 * n))}
    (hne : f ⟨1, by omega⟩ ≠ f ⟨2, by omega⟩) :
    (crimpMVAtOne hn2 f).mvDiff = f.mvDiff := by
  rw [MVAssignment.mvDiff_eq_sum_toInt, MVAssignment.mvDiff_eq_sum_toInt]
  let s : Finset (Fin (2 * n)) := Finset.univ.image (crimpKeepIdx hn2)
  have hs_card : s.card = 2 * (n - 1) := by
    rw [Finset.card_image_of_injective _ (crimpKeepIdx_injective hn2), Finset.card_univ,
      Fintype.card_fin]
  have h1_not_mem : (⟨1, by omega⟩ : Fin (2 * n)) ∉ s := by
    simp only [s, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact crimpKeepIdx_ne_one hn2
  have h2_not_mem : (⟨2, by omega⟩ : Fin (2 * n)) ∉ s := by
    simp only [s, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact crimpKeepIdx_ne_two hn2
  have h12 : (⟨1, by omega⟩ : Fin (2 * n)) ≠ ⟨2, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  have huniv : Finset.univ = insert (⟨1, by omega⟩ : Fin (2 * n)) (insert ⟨2, by omega⟩ s) := by
    symm; apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [h12, h1_not_mem]),
      Finset.card_insert_of_notMem h2_not_mem, hs_card, Fintype.card_fin]; omega
  have hsum_s : ∑ u : Fin (2 * (n - 1)), (crimpMVAtOne hn2 f u).toInt =
      ∑ x ∈ s, (f x).toInt :=
    (Finset.sum_image (f := fun x ↦ (f x).toInt) (g := crimpKeepIdx hn2)
      (fun _ _ _ _ h ↦ crimpKeepIdx_injective hn2 h)).symm
  rw [hsum_s, huniv, Finset.sum_insert (by simp [h12, h1_not_mem]), Finset.sum_insert h2_not_mem,
    ← add_assoc, CreaseSign.toInt_add_toInt_eq_zero_of_ne hne, zero_add]

/-- Crimping at sector `1` with opposite bounding signs preserves Maekawa--Justin. -/
theorem satisfiesMaekawa_crimpMVAtOne_iff {n : ℕ} (hn2 : 2 ≤ n) {f : MVAssignment (Fin (2 * n))}
    (hne : f ⟨1, by omega⟩ ≠ f ⟨2, by omega⟩) :
    (crimpMVAtOne hn2 f).SatisfiesMaekawa ↔ f.SatisfiesMaekawa := by
  simp only [MVAssignment.satisfiesMaekawa_iff, mvDiff_crimpMVAtOne hn2 hne]

/-- Deleting two opposite-sign creases bounding sector `i` preserves `mvDiff`. -/
theorem mvDiff_crimpMV {n : ℕ} (hn2 : 2 ≤ n) {i : Fin (2 * n)} {f : MVAssignment (Fin (2 * n))}
    (hne : f i ≠ f (cyclicSucc (by omega) i)) :
    (crimpMV hn2 i f).mvDiff = f.mvDiff := by
  obtain ⟨_, h1, h2⟩ := shiftToOne_indices hn2 i
  have hne' : shiftMV (by omega) ((i.val + 2 * n - 1) % (2 * n)) f ⟨1, by omega⟩ ≠
      shiftMV (by omega) ((i.val + 2 * n - 1) % (2 * n)) f ⟨2, by omega⟩ := by
    rw [shiftMV_apply, shiftMV_apply, h1, h2]; exact hne
  exact (mvDiff_crimpMVAtOne hn2 hne').trans (mvDiff_shiftMV (by omega) _ f)

/-- Crimping at sector `i` with opposite bounding signs preserves Maekawa--Justin. -/
theorem satisfiesMaekawa_crimpMV_iff {n : ℕ} (hn2 : 2 ≤ n) {i : Fin (2 * n)}
    {f : MVAssignment (Fin (2 * n))} (hne : f i ≠ f (cyclicSucc (by omega) i)) :
    (crimpMV hn2 i f).SatisfiesMaekawa ↔ f.SatisfiesMaekawa := by
  simp only [MVAssignment.satisfiesMaekawa_iff, mvDiff_crimpMV hn2 hne]

end CrimpDefs

/-! ### Section 2: Geometric crimp-position helpers and forward crimp insertion -/

section CrimpInsert
variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- Predecessor of a nonzero, non-one index in `Fin m` is nonzero. -/
lemma cyclicPred_ne_zero_of_ne {m : ℕ} (hm : 0 < m) {u : Fin m}
    (hu0 : u.val ≠ 0) (hu1 : u.val ≠ 1) : (cyclicPred hm u).val ≠ 0 := by
  simp only [cyclicPred_val]
  rw [show u.val + m - 1 = (u.val - 1) + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by have := u.isLt; omega)]; omega

/-- In `Fin m` with `2 ≤ m`, no index equals its own cyclic predecessor. -/
lemma cyclicPred_ne_self_of_two_le {m : ℕ} (hm : 2 ≤ m) (u : Fin m) :
    cyclicPred (by omega) u ≠ u := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [cyclicPred_val] at hv
  by_cases hu0 : u.val = 0
  · rw [hu0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [show u.val + m - 1 = (u.val - 1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by have := u.isLt; omega)] at hv; omega

/-- At a weak local minimum sector `1`, the folded crease positions satisfy
`p 0 = 0 ≤ p 2 < p 1 ≤ p 3`. -/
lemma foldedCreasePos_one_two_three {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    (hpos : IsPositiveAngleSeq α) (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩) :
    foldedCreasePos α ⟨0, by omega⟩ = 0 ∧
      foldedCreasePos α ⟨0, by omega⟩ ≤ foldedCreasePos α ⟨2, by omega⟩ ∧
      foldedCreasePos α ⟨2, by omega⟩ < foldedCreasePos α ⟨1, by omega⟩ ∧
      foldedCreasePos α ⟨1, by omega⟩ ≤ foldedCreasePos α ⟨3, by omega⟩ := by
  have hp0 : foldedCreasePos α ⟨0, by omega⟩ = 0 := foldedCreasePos_zero (by omega) α
  have ha0 := foldedCreasePos_add_one α (i := ⟨0, by omega⟩) (show 0 + 1 < 2 * n by omega)
  have ha1 := foldedCreasePos_add_one α (i := ⟨1, by omega⟩) (show 1 + 1 < 2 * n by omega)
  have ha2 := foldedCreasePos_add_one α (i := ⟨2, by omega⟩) (show 2 + 1 < 2 * n by omega)
  simp only [hp0, zero_add, pow_zero, pow_one, show (-1 : ℤ) ^ 2 = 1 by decide,
    one_zsmul, neg_one_zsmul] at ha0 ha1 ha2
  have hpred1 : cyclicPred (by omega : 0 < 2 * n) ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    ext; simp [cyclicPred_val, show 1 + 2 * n - 1 = 2 * n by omega]
  have hsucc1 : cyclicSucc (by omega : 0 < 2 * n) ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
    ext; simp [cyclicSucc_val, Nat.mod_eq_of_lt (show 2 < 2 * n by omega)]
  have h10 : α ⟨1, by omega⟩ ≤ α ⟨0, by omega⟩ := by simpa [hpred1] using hmin.1
  have h12 : α ⟨1, by omega⟩ ≤ α ⟨2, by omega⟩ := by simpa [hsucc1] using hmin.2
  refine ⟨hp0, ?_, ?_, ?_⟩
  · rw [hp0, ha1, ha0, ← sub_eq_add_neg]; exact sub_nonneg.mpr h10
  · rw [ha1]; exact add_lt_of_neg_right _ (neg_lt_zero.mpr (hpos ⟨1, by omega⟩))
  · rw [ha2, ha1, add_assoc]
    exact le_add_of_nonneg_right (by rw [neg_add_eq_sub]; exact sub_nonneg.mpr h12)

private def crimpInsertVal {n : ℕ} (hn2 : 2 ≤ n) (σ' : Equiv.Perm (Fin (2 * (n - 1))))
    (i : Fin (2 * n)) : Fin (2 * n) :=
  let h := (σ' ⟨0, by omega⟩).val
  if i.val = 0 then ⟨h, by have := (σ' ⟨0, by omega⟩).isLt; omega⟩
  else if i.val = 1 then ⟨h + 1, by have := (σ' ⟨0, by omega⟩).isLt; omega⟩
  else if i.val = 2 then ⟨h + 2, by have := (σ' ⟨0, by omega⟩).isLt; omega⟩
  else
    let r := (σ' ⟨i.val - 2, by have := i.isLt; omega⟩).val
    if r < h then ⟨r, by have := (σ' ⟨i.val - 2, by have := i.isLt; omega⟩).isLt; omega⟩
    else ⟨r + 2, by have := (σ' ⟨i.val - 2, by have := i.isLt; omega⟩).isLt; omega⟩

private lemma crimpInsertVal_val {n : ℕ} (hn2 : 2 ≤ n) (σ' : Equiv.Perm (Fin (2 * (n - 1))))
    (i : Fin (2 * n)) :
    (crimpInsertVal hn2 σ' i).val =
      let h := (σ' ⟨0, by omega⟩).val
      if i.val = 0 then h else if i.val = 1 then h + 1 else if i.val = 2 then h + 2
      else let r := (σ' ⟨i.val - 2, by have := i.isLt; omega⟩).val; if r < h then r else r + 2 := by
  dsimp only [crimpInsertVal]; split_ifs <;> rfl

private noncomputable def crimpInsertPerm {n : ℕ} (hn2 : 2 ≤ n)
    (σ' : Equiv.Perm (Fin (2 * (n - 1)))) : Equiv.Perm (Fin (2 * n)) :=
  Equiv.ofBijective (crimpInsertVal hn2 σ') <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ by
      have hv := congrArg Fin.val hij
      rw [crimpInsertVal_val, crimpInsertVal_val] at hv; dsimp only at hv
      have hinj_x : ∀ (x : Fin (2 * n)), x.val ≠ 0 → x.val ≠ 1 → x.val ≠ 2 →
          (σ' ⟨x.val - 2, by have := x.isLt; omega⟩).val ≠ (σ' ⟨0, by omega⟩).val :=
        fun x hx0 _ _ heq ↦ by
          have hval := congrArg Fin.val (σ'.injective (Fin.ext heq)); dsimp at hval; omega
      by_cases hi012 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 <;>
        by_cases hj012 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2
      · rcases hi012 with hi | hi | hi <;> rcases hj012 with hj | hj | hj <;>
          simp [hi, hj] at hv <;> ext <;> omega
      · push Not at hj012; rcases hj012 with ⟨hj0, hj1, hj2⟩
        have := hinj_x j hj0 hj1 hj2
        rcases hi012 with hi | hi | hi <;> simp [hi, hj0, hj1, hj2] at hv <;>
          split_ifs at hv <;> omega
      · push Not at hi012; rcases hi012 with ⟨hi0, hi1, hi2⟩
        have := hinj_x i hi0 hi1 hi2
        rcases hj012 with hj | hj | hj <;> simp [hj, hi0, hi1, hi2] at hv <;>
          split_ifs at hv <;> omega
      · push Not at hi012 hj012
        rcases hi012 with ⟨hi0, hi1, hi2⟩; rcases hj012 with ⟨hj0, hj1, hj2⟩
        simp only [hi0, hi1, hi2, hj0, hj1, hj2, ↓reduceIte] at hv
        have hr_eq : (σ' ⟨i.val - 2, by have := i.isLt; omega⟩).val =
            (σ' ⟨j.val - 2, by have := j.isLt; omega⟩).val := by split_ifs at hv <;> omega
        have harg := congrArg Fin.val (σ'.injective (Fin.ext hr_eq)); dsimp at harg; ext; omega,
      rfl⟩

private lemma crimpInsertPerm_strictMono_rank {n : ℕ} (hn2 : 2 ≤ n)
    (σ' : Equiv.Perm (Fin (2 * (n - 1)))) :
    StrictMono (fun r : Fin (2 * (n - 1)) ↦
      crimpInsertPerm hn2 σ' (crimpKeepIdx hn2 (σ'.symm r))) := by
  intro r₁ r₂ hr
  simp only [Fin.lt_def] at hr ⊢
  change (crimpInsertVal hn2 σ' _).val < (crimpInsertVal hn2 σ' _).val
  have val_keep : ∀ w : Fin (2 * (n - 1)),
      (crimpInsertVal hn2 σ' (crimpKeepIdx hn2 w)).val =
        if (σ' w).val ≤ (σ' ⟨0, by omega⟩).val then (σ' w).val else (σ' w).val + 2 := fun w ↦ by
    rw [crimpInsertVal_val]; dsimp only
    by_cases hw0 : w.val = 0
    · rw [show w = ⟨0, by omega⟩ from Fin.ext hw0]; simp
    · have hsub : (⟨(crimpKeepIdx hn2 w).val - 2, by have := (crimpKeepIdx hn2 w).isLt; omega⟩ :
          Fin (2 * (n - 1))) = w := by ext; simp [crimpKeepIdx_val, hw0]
      have hne : (σ' w).val ≠ (σ' ⟨0, by omega⟩).val := fun heq ↦
        hw0 (congrArg Fin.val (σ'.injective (Fin.ext heq)))
      simp only [show (crimpKeepIdx hn2 w).val ≠ 0 by simp [crimpKeepIdx_val, hw0],
        show (crimpKeepIdx hn2 w).val ≠ 1 by simp [crimpKeepIdx_val, hw0],
        show (crimpKeepIdx hn2 w).val ≠ 2 by simp [crimpKeepIdx_val, hw0], ↓reduceIte, hsub]
      split_ifs <;> omega
  rw [val_keep, val_keep, σ'.apply_symm_apply, σ'.apply_symm_apply]; split_ifs <;> omega

private lemma crimpInsertPerm_keep_lt_iff {n : ℕ} (hn2 : 2 ≤ n)
    (σ' : Equiv.Perm (Fin (2 * (n - 1)))) (u v : Fin (2 * (n - 1))) :
    crimpInsertPerm hn2 σ' (crimpKeepIdx hn2 u) < crimpInsertPerm hn2 σ' (crimpKeepIdx hn2 v) ↔
      σ' u < σ' v := by
  simpa using (crimpInsertPerm_strictMono_rank hn2 σ').lt_iff_lt (a := σ' u) (b := σ' v)

private lemma crimpInsertPerm_keep_between_iff {n : ℕ} (hn2 : 2 ≤ n)
    (σ' : Equiv.Perm (Fin (2 * (n - 1)))) (a b c : Fin (2 * (n - 1))) :
    (min (crimpInsertPerm hn2 σ' (crimpKeepIdx hn2 a))
        (crimpInsertPerm hn2 σ' (crimpKeepIdx hn2 b)) <
        crimpInsertPerm hn2 σ' (crimpKeepIdx hn2 c) ∧
      crimpInsertPerm hn2 σ' (crimpKeepIdx hn2 c) <
        max (crimpInsertPerm hn2 σ' (crimpKeepIdx hn2 a))
          (crimpInsertPerm hn2 σ' (crimpKeepIdx hn2 b))) ↔
      (min (σ' a) (σ' b) < σ' c ∧ σ' c < max (σ' a) (σ' b)) := by
  have hm := crimpInsertPerm_strictMono_rank hn2 σ'
  conv_lhs =>
    rw [show crimpInsertPerm hn2 σ' (crimpKeepIdx hn2 a) =
        (fun r ↦ crimpInsertPerm hn2 σ' (crimpKeepIdx hn2 (σ'.symm r))) (σ' a) by simp,
      show crimpInsertPerm hn2 σ' (crimpKeepIdx hn2 b) =
        (fun r ↦ crimpInsertPerm hn2 σ' (crimpKeepIdx hn2 (σ'.symm r))) (σ' b) by simp,
      show crimpInsertPerm hn2 σ' (crimpKeepIdx hn2 c) =
        (fun r ↦ crimpInsertPerm hn2 σ' (crimpKeepIdx hn2 (σ'.symm r))) (σ' c) by simp,
      ← hm.monotone.map_min, ← hm.monotone.map_max, hm.lt_iff_lt, hm.lt_iff_lt]

private lemma crimpInsertPerm_keep_out {n : ℕ} (hn2 : 2 ≤ n)
    (σ' : Equiv.Perm (Fin (2 * (n - 1)))) {w : Fin (2 * (n - 1))} (hw0 : w.val ≠ 0) :
    (crimpInsertPerm hn2 σ' (crimpKeepIdx hn2 w)).val < (σ' ⟨0, by omega⟩).val ∨
      (σ' ⟨0, by omega⟩).val + 2 < (crimpInsertPerm hn2 σ' (crimpKeepIdx hn2 w)).val := by
  set h := (σ' ⟨0, by omega⟩).val
  change (crimpInsertVal hn2 σ' _).val < h ∨ h + 2 < (crimpInsertVal hn2 σ' _).val
  rw [crimpInsertVal_val]; dsimp only
  have hsub : (⟨(crimpKeepIdx hn2 w).val - 2, by have := (crimpKeepIdx hn2 w).isLt; omega⟩ :
      Fin (2 * (n - 1))) = w := by ext; simp [crimpKeepIdx_val, hw0]
  have hne : (σ' w).val ≠ h := fun heq ↦ hw0 (congrArg Fin.val (σ'.injective (Fin.ext heq)))
  simp only [show (crimpKeepIdx hn2 w).val ≠ 0 by simp [crimpKeepIdx_val, hw0],
    show (crimpKeepIdx hn2 w).val ≠ 1 by simp [crimpKeepIdx_val, hw0],
    show (crimpKeepIdx hn2 w).val ≠ 2 by simp [crimpKeepIdx_val, hw0], ↓reduceIte, hsub]
  change (if (σ' w).val < h then _ else _) < h ∨ h + 2 < (if (σ' w).val < h then _ else _)
  split_ifs <;> omega

private lemma crimpInsertPerm_val_zero_one_two {n : ℕ} (hn2 : 2 ≤ n)
    (σ' : Equiv.Perm (Fin (2 * (n - 1)))) :
    let h := (σ' ⟨0, by omega⟩).val
    (crimpInsertPerm hn2 σ' ⟨0, by omega⟩).val = h ∧
    (crimpInsertPerm hn2 σ' ⟨1, by omega⟩).val = h + 1 ∧
    (crimpInsertPerm hn2 σ' ⟨2, by omega⟩).val = h + 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (change (crimpInsertVal hn2 σ' _).val = _; simp [crimpInsertVal_val])

private lemma crimpKeepIdx_surj {n : ℕ} (hn2 : 2 ≤ n)
    (j : Fin (2 * n)) (hj1 : j.val ≠ 1) (hj2 : j.val ≠ 2) :
    ∃ u : Fin (2 * (n - 1)), crimpKeepIdx hn2 u = j := by
  by_cases hj0 : j.val = 0
  · exact ⟨⟨0, by omega⟩, Fin.ext hj0.symm⟩
  · exact ⟨⟨j.val - 2, by have := j.isLt; omega⟩,
      by ext; simp [crimpKeepIdx_val, show j.val - 2 ≠ 0 by omega]; omega⟩

private lemma crimpInsert_small_idx_lemmas {n : ℕ} (hn2 : 2 ≤ n) :
    cyclicPred (by omega : 0 < 2 * n) ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧
    cyclicPred (by omega : 0 < 2 * n) ⟨2, by omega⟩ = ⟨1, by omega⟩ ∧
    cyclicPred (by omega : 0 < 2 * n) ⟨3, by omega⟩ = ⟨2, by omega⟩ ∧
    cyclicPred (by omega : 0 < 2 * (n - 1)) ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧
    crimpKeepIdx hn2 ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
    crimpKeepIdx hn2 ⟨1, by omega⟩ = ⟨3, by omega⟩ := by
  refine ⟨?_, ?_, ?_, ?_, rfl, by ext; simp⟩
  · ext; simp [cyclicPred_val, show 1 + 2 * n - 1 = 2 * n by omega]
  · ext; simp only [cyclicPred_val]
    rw [show 2 + 2 * n - 1 = 1 + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · ext; simp only [cyclicPred_val]
    rw [show 3 + 2 * n - 1 = 2 + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · ext; simp [cyclicPred_val, show 1 + 2 * (n - 1) - 1 = 2 * (n - 1) by omega]

omit [IsOrderedAddMonoid R] in
private lemma crimpInsert_sign_iff {n : ℕ} (hn2 : 2 ≤ n)
    {α : Fin (2 * n) → R} {f : MVAssignment (Fin (2 * n))}
    {σ' : Equiv.Perm (Fin (2 * (n - 1)))}
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ' : IsFlatVertexLayering (by omega) (crimpAnglesAtOne hn2 α) (crimpMVAtOne hn2 f) σ')
    (i : Fin (2 * n)) :
    (-1 : ℤ) ^ (i : ℕ) * (f i).toInt = 1 ↔
      crimpInsertPerm hn2 σ' (cyclicPred (by omega) i) < crimpInsertPerm hn2 σ' i := by
  obtain ⟨hσ0, hσ1, hσ2⟩ := crimpInsertPerm_val_zero_one_two hn2 σ'
  obtain ⟨hpred1, hpred2, hpred3, hpred1', hkeep0, hkeep1⟩ := crimpInsert_small_idx_lemmas hn2
  by_cases hi1 : i.val = 1
  · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
    rw [hi, hpred1]; change (-1 : ℤ) ^ 1 * (f ⟨1, by omega⟩).toInt = 1 ↔ _
    rw [hf1]; simp only [CreaseSign.toInt_valley, pow_one, mul_neg, mul_one, neg_neg, true_iff]
    exact Fin.lt_def.mpr (by omega)
  · by_cases hi2 : i.val = 2
    · have hi : i = ⟨2, by omega⟩ := Fin.ext hi2
      rw [hi, hpred2]; change (-1 : ℤ) ^ 2 * (f ⟨2, by omega⟩).toInt = 1 ↔ _
      rw [hf2]; simp only [CreaseSign.toInt_mountain, Int.reducePow, mul_one, true_iff]
      exact Fin.lt_def.mpr (by omega)
    · obtain ⟨u, rfl⟩ := crimpKeepIdx_surj hn2 i hi1 hi2
      rw [crimpKeepIdx_neg_one_pow hn2 u, ← crimpMVAtOne_apply hn2 f u, hσ'.sign_iff u]
      by_cases hu1 : u.val = 1
      · have hu : u = ⟨1, by omega⟩ := Fin.ext hu1
        rw [hu, hpred1', hkeep1, hpred3,
          ← crimpInsertPerm_keep_lt_iff hn2 σ' ⟨0, by omega⟩ ⟨1, by omega⟩, hkeep0, hkeep1]
        have h3_out := crimpInsertPerm_keep_out hn2 σ' (w := ⟨1, by omega⟩) (by simp)
        rw [hkeep1] at h3_out
        change crimpInsertPerm hn2 σ' ⟨0, by omega⟩ < crimpInsertPerm hn2 σ' ⟨3, by omega⟩ ↔
          crimpInsertPerm hn2 σ' ⟨2, by omega⟩ < crimpInsertPerm hn2 σ' ⟨3, by omega⟩
        simp only [Fin.lt_def] at h3_out ⊢; omega
      · rw [cyclicPred_crimpKeepIdx_of_ne_one hn2 hu1]
        exact (crimpInsertPerm_keep_lt_iff hn2 σ' (cyclicPred (by omega) u) u).symm

private lemma crimpInsert_no_piercing {n : ℕ} (hn2 : 2 ≤ n)
    {α : Fin (2 * n) → R} {f : MVAssignment (Fin (2 * n))}
    {σ' : Equiv.Perm (Fin (2 * (n - 1)))}
    (hpos : IsPositiveAngleSeq α) (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hσ' : IsFlatVertexLayering (by omega) (crimpAnglesAtOne hn2 α) (crimpMVAtOne hn2 f) σ')
    (i j : Fin (2 * n))
    (hp : min (foldedCreasePos α j) (foldedCreasePos α (cyclicSucc (by omega) j)) <
        foldedCreasePos α i ∧
      foldedCreasePos α i <
        max (foldedCreasePos α j) (foldedCreasePos α (cyclicSucc (by omega) j))) :
    ¬ (min (crimpInsertPerm hn2 σ' (cyclicPred (by omega) i)) (crimpInsertPerm hn2 σ' i) <
        crimpInsertPerm hn2 σ' j ∧
      crimpInsertPerm hn2 σ' j <
        max (crimpInsertPerm hn2 σ' (cyclicPred (by omega) i)) (crimpInsertPerm hn2 σ' i)) := by
  let σ := crimpInsertPerm hn2 σ'
  let h2n : 0 < 2 * n := by omega
  let h2n' : 0 < 2 * (n - 1) := by omega
  let i0 : Fin (2 * n) := ⟨0, by omega⟩
  let i1 : Fin (2 * n) := ⟨1, by omega⟩
  let i2 : Fin (2 * n) := ⟨2, by omega⟩
  let i3 : Fin (2 * n) := ⟨3, by omega⟩
  let u0 : Fin (2 * (n - 1)) := ⟨0, by omega⟩
  let u1 : Fin (2 * (n - 1)) := ⟨1, by omega⟩
  obtain ⟨_, hp02, hp21, hp13⟩ := foldedCreasePos_one_two_three hn2 hpos hmin
  have hp01 : foldedCreasePos α i0 < foldedCreasePos α i1 := lt_of_le_of_lt hp02 hp21
  have hp03 : foldedCreasePos α i0 < foldedCreasePos α i3 := lt_of_lt_of_le hp01 hp13
  have hp23 : foldedCreasePos α i2 < foldedCreasePos α i3 := lt_of_lt_of_le hp21 hp13
  obtain ⟨hσ0, hσ1, hσ2⟩ := crimpInsertPerm_val_zero_one_two hn2 σ'
  obtain ⟨hpred1, hpred2, hpred3, hpred1', hkeep0, hkeep1⟩ := crimpInsert_small_idx_lemmas hn2
  have hsucc0 : cyclicSucc h2n i0 = i1 := by
    ext; simp [i0, i1, Nat.mod_eq_of_lt (by omega : 1 < 2 * n)]
  have hsucc1 : cyclicSucc h2n i1 = i2 := by
    ext; simp [i1, i2, cyclicSucc_val, Nat.mod_eq_of_lt (by omega : 2 < 2 * n)]
  have hsucc2 : cyclicSucc h2n i2 = i3 := by
    ext; simp [i2, i3, cyclicSucc_val, Nat.mod_eq_of_lt (by omega : 3 < 2 * n)]
  have hsucc0' : cyclicSucc h2n' u0 = u1 := by
    ext; simp [u0, u1, Nat.mod_eq_of_lt (by omega : 1 < 2 * (n - 1))]
  intro hbet
  have hnot_i1 : i.val ≠ 1 := fun hi1 ↦ by
    have hi : i = i1 := Fin.ext hi1; rw [hi, hpred1] at hbet
    simp only [Fin.lt_def, min_def, max_def] at hbet
    dsimp only [σ, i0, i1] at hσ0 hσ1 hbet; split_ifs at hbet <;> omega
  have hnot_i2 : i.val ≠ 2 := fun hi2 ↦ by
    have hi : i = i2 := Fin.ext hi2; rw [hi, hpred2] at hbet
    simp only [Fin.lt_def, min_def, max_def] at hbet
    dsimp only [σ, i1, i2] at hσ1 hσ2 hbet; split_ifs at hbet <;> omega
  obtain ⟨u, rfl⟩ := crimpKeepIdx_surj hn2 i hnot_i1 hnot_i2
  by_cases hj012 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2
  · have hp_in_03 : foldedCreasePos α i0 < foldedCreasePos α (crimpKeepIdx hn2 u) ∧
        foldedCreasePos α (crimpKeepIdx hn2 u) < foldedCreasePos α i3 := by
      rcases hj012 with hj0 | hj1 | hj2
      · have hj : j = i0 := Fin.ext hj0
        rw [hj, hsucc0, min_eq_left (le_of_lt hp01), max_eq_right (le_of_lt hp01)] at hp
        exact ⟨hp.1, lt_of_lt_of_le hp.2 hp13⟩
      · have hj : j = i1 := Fin.ext hj1
        rw [hj, hsucc1, min_eq_right (le_of_lt hp21), max_eq_left (le_of_lt hp21)] at hp
        exact ⟨lt_of_le_of_lt hp02 hp.1, lt_of_lt_of_le hp.2 hp13⟩
      · have hj : j = i2 := Fin.ext hj2
        rw [hj, hsucc2, min_eq_left (le_of_lt hp23), max_eq_right (le_of_lt hp23)] at hp
        exact ⟨lt_of_le_of_lt hp02 hp.1, hp.2⟩
    have hu0 : u.val ≠ 0 := fun hu0 ↦ by
      have hu : u = u0 := Fin.ext hu0; rw [hu, hkeep0] at hp_in_03; exact lt_irrefl _ hp_in_03.1
    have hu1 : u.val ≠ 1 := fun hu1 ↦ by
      have hu : u = u1 := Fin.ext hu1; rw [hu, hkeep1] at hp_in_03; exact lt_irrefl _ hp_in_03.2
    rw [cyclicPred_crimpKeepIdx_of_ne_one hn2 hu1] at hbet
    have hj_in : (σ' u0).val ≤ (σ j).val ∧ (σ j).val ≤ (σ' u0).val + 2 := by
      rcases hj012 with hj0 | hj1 | hj2
      · have hj : j = i0 := Fin.ext hj0; rw [hj]; dsimp only [σ, i0, u0] at hσ0 ⊢; omega
      · have hj : j = i1 := Fin.ext hj1; rw [hj]; dsimp only [σ, i1, u0] at hσ1 ⊢; omega
      · have hj : j = i2 := Fin.ext hj2; rw [hj]; dsimp only [σ, i2, u0] at hσ2 ⊢; omega
    have hu_out := crimpInsertPerm_keep_out hn2 σ' hu0
    have hpu_out := crimpInsertPerm_keep_out hn2 σ' (cyclicPred_ne_zero_of_ne h2n' hu0 hu1)
    have h0_bet : min (σ (crimpKeepIdx hn2 (cyclicPred h2n' u))) (σ (crimpKeepIdx hn2 u)) <
        σ (crimpKeepIdx hn2 u0) ∧ σ (crimpKeepIdx hn2 u0) <
        max (σ (crimpKeepIdx hn2 (cyclicPred h2n' u))) (σ (crimpKeepIdx hn2 u)) := by
      rw [hkeep0]; simp only [Fin.lt_def, min_def, max_def] at hbet ⊢
      dsimp only [σ, i0, u0] at hσ0 hj_in hu_out hpu_out hbet ⊢; split_ifs at hbet ⊢ <;> omega
    exact hσ'.no_piercing
      (by rw [hsucc0', foldedCreasePos_crimpAnglesAtOne, foldedCreasePos_crimpAnglesAtOne,
            foldedCreasePos_crimpAnglesAtOne, hkeep0, hkeep1,
            min_eq_left (le_of_lt hp03), max_eq_right (le_of_lt hp03)]
          exact hp_in_03)
      ((crimpInsertPerm_keep_between_iff hn2 σ' (cyclicPred h2n' u) u u0).mp h0_bet)
  · push Not at hj012; rcases hj012 with ⟨hj0, hj1, hj2⟩
    obtain ⟨v, rfl⟩ := crimpKeepIdx_surj hn2 j hj1 hj2
    have hv0 : v.val ≠ 0 := fun hv0 ↦ hj0 (by simp [crimpKeepIdx_val, hv0])
    have hv_out := crimpInsertPerm_keep_out hn2 σ' hv0
    have hv_bet : min (σ (crimpKeepIdx hn2 (cyclicPred h2n' u))) (σ (crimpKeepIdx hn2 u)) <
        σ (crimpKeepIdx hn2 v) ∧ σ (crimpKeepIdx hn2 v) <
        max (σ (crimpKeepIdx hn2 (cyclicPred h2n' u))) (σ (crimpKeepIdx hn2 u)) := by
      by_cases hu1 : u.val = 1
      · have hu : u = u1 := Fin.ext hu1
        rw [hu, hpred1', hkeep0, hkeep1]; rw [hu, hkeep1, hpred3] at hbet
        simp only [Fin.lt_def, min_def, max_def] at hbet hv_out ⊢
        dsimp only [σ, i0, i2, u0] at hσ0 hσ2 hv_out hbet ⊢; split_ifs at hbet ⊢ <;> omega
      · rwa [← cyclicPred_crimpKeepIdx_of_ne_one hn2 hu1]
    exact hσ'.no_piercing
      (by rw [foldedCreasePos_crimpAnglesAtOne, foldedCreasePos_crimpAnglesAtOne,
            foldedCreasePos_crimpAnglesAtOne, crimpKeepIdx_cyclicSucc hn2 v]
          simpa [hv0] using hp)
      ((crimpInsertPerm_keep_between_iff hn2 σ' (cyclicPred h2n' u) u v).mp hv_bet)

omit [IsOrderedAddMonoid R] in
private lemma crimpInsert_no_crossing {n : ℕ} (hn2 : 2 ≤ n)
    {α : Fin (2 * n) → R} {f : MVAssignment (Fin (2 * n))}
    {σ' : Equiv.Perm (Fin (2 * (n - 1)))}
    (hσ' : IsFlatVertexLayering (by omega) (crimpAnglesAtOne hn2 α) (crimpMVAtOne hn2 f) σ')
    (i j : Fin (2 * n)) (heven : Even ((i : ℕ) + (j : ℕ)))
    (hp : foldedCreasePos α i = foldedCreasePos α j) :
    ¬ IntervalsCross (crimpInsertPerm hn2 σ' (cyclicPred (by omega) i))
        (crimpInsertPerm hn2 σ' i) (crimpInsertPerm hn2 σ' (cyclicPred (by omega) j))
        (crimpInsertPerm hn2 σ' j) := by
  let σ := crimpInsertPerm hn2 σ'
  let h2n : 0 < 2 * n := by omega
  let h2n' : 0 < 2 * (n - 1) := by omega
  let i0 : Fin (2 * n) := ⟨0, by omega⟩
  let i1 : Fin (2 * n) := ⟨1, by omega⟩
  let i2 : Fin (2 * n) := ⟨2, by omega⟩
  let i3 : Fin (2 * n) := ⟨3, by omega⟩
  let u0 : Fin (2 * (n - 1)) := ⟨0, by omega⟩
  let u1 : Fin (2 * (n - 1)) := ⟨1, by omega⟩
  obtain ⟨hσ0, hσ1, hσ2⟩ := crimpInsertPerm_val_zero_one_two hn2 σ'
  obtain ⟨hpred1, hpred2, hpred3, hpred1', hkeep0, hkeep1⟩ := crimpInsert_small_idx_lemmas hn2
  set h := (σ' u0).val
  intro hcross
  have hnot_consec : ∀ a b c d : Fin (2 * n), a.val + 1 = b.val → ¬ IntervalsCross a b c d := by
    intro a b c d hcon hc; rw [intervalsCross_iff] at hc
    simp only [Fin.lt_def, min_def, max_def] at hc
    rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> split_ifs at h1 h2 h3 <;> omega
  by_cases hi1 : i.val = 1
  · have hi : i = i1 := Fin.ext hi1
    exact hnot_consec _ _ _ _
      (by rw [hi, hpred1]; dsimp only [σ, i0, i1] at hσ0 hσ1 ⊢; omega) hcross
  · by_cases hi2 : i.val = 2
    · have hi : i = i2 := Fin.ext hi2
      exact hnot_consec _ _ _ _
        (by rw [hi, hpred2]; dsimp only [σ, i1, i2] at hσ1 hσ2 ⊢; omega) hcross
    · by_cases hj1 : j.val = 1
      · have hj : j = i1 := Fin.ext hj1
        exact hnot_consec _ _ _ _
          (by rw [hj, hpred1]; dsimp only [σ, i0, i1] at hσ0 hσ1 ⊢; omega)
          (intervalsCross_symm hcross)
      · by_cases hj2 : j.val = 2
        · have hj : j = i2 := Fin.ext hj2
          exact hnot_consec _ _ _ _
            (by rw [hj, hpred2]; dsimp only [σ, i1, i2] at hσ1 hσ2 ⊢; omega)
            (intervalsCross_symm hcross)
        · obtain ⟨u, rfl⟩ := crimpKeepIdx_surj hn2 i hi1 hi2
          obtain ⟨v, rfl⟩ := crimpKeepIdx_surj hn2 j hj1 hj2
          have heven' : Even ((u : ℕ) + (v : ℕ)) := by
            rwa [Nat.even_add, crimpKeepIdx_even_iff, crimpKeepIdx_even_iff,
              ← Nat.even_add] at heven
          have hshift_end : ∀ a b c d : Fin (2 * n), a.val = h + 2 → (b.val < h ∨ h + 2 < b.val) →
              (c.val < h ∨ h + 2 < c.val) → (d.val < h ∨ h + 2 < d.val) →
              IntervalsCross a b c d → IntervalsCross (σ i0) b c d := by
            intro a b c d ha hb hc hd hcr; rw [intervalsCross_iff] at hcr ⊢
            simp only [Fin.lt_def, min_def, max_def] at hcr ⊢
            dsimp only [σ, i0] at hσ0 ⊢
            rcases hcr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · left; split_ifs at h1 h2 h3 ⊢ <;> omega
            · right; split_ifs at h1 h2 h3 ⊢ <;> omega
          have h3_out := crimpInsertPerm_keep_out hn2 σ' (w := u1) (by simp [u1])
          rw [hkeep1] at h3_out
          have hsep : ∀ (w z : Fin (2 * (n - 1))), Even ((w : ℕ) + (z : ℕ)) → w ≠ z →
              w.val = 1 → z.val ≠ 0 ∧ z.val ≠ 1 ∧ (cyclicPred h2n' z).val ≠ 0 :=
                  fun w z hev hne hw1 ↦ by
            have hz0 : z.val ≠ 0 := fun hz0 ↦
              absurd (by rwa [hw1, hz0] at hev : Even (1 + 0)) (by decide)
            have hz1 : z.val ≠ 1 := fun hz1 ↦ hne (Fin.ext (hw1.trans hz1.symm))
            exact ⟨hz0, hz1, cyclicPred_ne_zero_of_ne h2n' hz0 hz1⟩
          have hne_uv : u ≠ v := fun huv ↦ by subst huv; exact not_intervalsCross_self _ _ hcross
          have hcross1 : IntervalsCross (σ (crimpKeepIdx hn2 (cyclicPred h2n' u)))
              (σ (crimpKeepIdx hn2 u)) (σ (cyclicPred h2n (crimpKeepIdx hn2 v)))
              (σ (crimpKeepIdx hn2 v)) := by
            by_cases hu1 : u.val = 1
            · obtain ⟨hv0, hv1, hpv0⟩ := hsep u v heven' hne_uv hu1
              have hu : u = u1 := Fin.ext hu1
              rw [hu, hpred1', hkeep0, hkeep1, cyclicPred_crimpKeepIdx_of_ne_one hn2 hv1]
              rw [hu, hkeep1, hpred3, cyclicPred_crimpKeepIdx_of_ne_one hn2 hv1] at hcross
              exact hshift_end _ _ _ _ hσ2 h3_out (crimpInsertPerm_keep_out hn2 σ' hpv0)
                (crimpInsertPerm_keep_out hn2 σ' hv0) hcross
            · rwa [← cyclicPred_crimpKeepIdx_of_ne_one hn2 hu1]
          have hcross2 : IntervalsCross (σ (crimpKeepIdx hn2 (cyclicPred h2n' u)))
              (σ (crimpKeepIdx hn2 u)) (σ (crimpKeepIdx hn2 (cyclicPred h2n' v)))
              (σ (crimpKeepIdx hn2 v)) := by
            by_cases hv1 : v.val = 1
            · obtain ⟨hu0, _, hpu0⟩ := hsep v u (by rwa [add_comm]) hne_uv.symm hv1
              have hv : v = u1 := Fin.ext hv1
              rw [hv, hpred1', hkeep0, hkeep1]; rw [hv, hkeep1, hpred3] at hcross1
              exact intervalsCross_symm (hshift_end _ _ _ _ hσ2 h3_out
                (crimpInsertPerm_keep_out hn2 σ' hpu0) (crimpInsertPerm_keep_out hn2 σ' hu0)
                (intervalsCross_symm hcross1))
            · rwa [← cyclicPred_crimpKeepIdx_of_ne_one hn2 hv1]
          exact hσ'.no_crossing heven'
            (by rwa [foldedCreasePos_crimpAnglesAtOne, foldedCreasePos_crimpAnglesAtOne])
            (by rw [← intervalsCross_map_iff (crimpInsertPerm_strictMono_rank hn2 σ')]
                simpa [σ] using hcross2)

private lemma isFoldableFlatVertex_of_crimpAtOne_valley {n : ℕ} (hn2 : 2 ≤ n)
    {α : Fin (2 * n) → R} {f : MVAssignment (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hfold' : IsFoldableFlatVertex (by omega) (crimpAnglesAtOne hn2 α) (crimpMVAtOne hn2 f)) :
    IsFoldableFlatVertex (by omega) α f := by
  rcases hfold' with ⟨σ', hσ'⟩
  exact ⟨crimpInsertPerm hn2 σ',
    crimpInsert_sign_iff hn2 hf1 hf2 hσ',
    crimpInsert_no_piercing hn2 hpos hmin hσ',
    crimpInsert_no_crossing hn2 hσ'⟩

/-- Forward crimp insertion at sector `1`: if sector `1` is a weak local minimum with opposite
bounding crease signs and the crimped vertex is flat-foldable, then the original vertex is
flat-foldable. -/
theorem isFoldableFlatVertex_of_crimpAtOne {n : ℕ} (hn2 : 2 ≤ n)
    {α : Fin (2 * n) → R} {f : MVAssignment (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hne : f ⟨1, by omega⟩ ≠ f ⟨2, by omega⟩)
    (hfold' : IsFoldableFlatVertex (by omega) (crimpAnglesAtOne hn2 α) (crimpMVAtOne hn2 f)) :
    IsFoldableFlatVertex (by omega) α f := by
  cases hf1 : f ⟨1, by omega⟩ <;> cases hf2 : f ⟨2, by omega⟩
  · exact absurd (hf1.trans hf2.symm) hne
  · rw [← isFoldableFlatVertex_flip_iff]
    exact isFoldableFlatVertex_of_crimpAtOne_valley hn2 hpos hmin (by simp [hf1]) (by simp [hf2])
      (by rw [crimpMVAtOne_flip, isFoldableFlatVertex_flip_iff]; exact hfold')
  · exact isFoldableFlatVertex_of_crimpAtOne_valley hn2 hpos hmin hf1 hf2 hfold'
  · exact absurd (hf1.trans hf2.symm) hne

/-- Forward crimp insertion at any weak local minimum sector `i`: if `f i ≠ f (cyclicSucc i)` and
the crimped vertex `(crimpAngles hn2 i α, crimpMV hn2 i f)` is flat-foldable under Kawasaki--Justin,
then `(α, f)` is flat-foldable. -/
theorem isFoldableFlatVertex_of_crimp {n : ℕ} (hn2 : 2 ≤ n) {i : Fin (2 * n)}
    {α : Fin (2 * n) → R} {f : MVAssignment (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α i) (hne : f i ≠ f (cyclicSucc (by omega) i))
    (hfold' : IsFoldableFlatVertex (by omega) (crimpAngles hn2 i α) (crimpMV hn2 i f)) :
    IsFoldableFlatVertex (by omega) α f := by
  obtain ⟨_, h1, h2⟩ := shiftToOne_indices hn2 i
  have hne' : shiftMV (by omega) ((i.val + 2 * n - 1) % (2 * n)) f ⟨1, by omega⟩ ≠
      shiftMV (by omega) ((i.val + 2 * n - 1) % (2 * n)) f ⟨2, by omega⟩ := by
    rw [shiftMV_apply, shiftMV_apply, h1, h2]; exact hne
  rw [← isFoldableFlatVertex_shift_iff (by omega) ((i.val + 2 * n - 1) % (2 * n)) hK f]
  exact isFoldableFlatVertex_of_crimpAtOne hn2 (isPositiveAngleSeq_shiftAngles (by omega) _ hpos)
    (isWeakLocalMin_one_shiftAngles hn2 hmin) hne' hfold'

end CrimpInsert

end OrigamiFlatFold
