module

public import PaperLib.Combinatorics.OrigamiFlatFold.Basic
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Flat-Foldable Single-Vertex Origami: Geometric Layering, Symmetries, and Local Minima

Intrinsic geometric model of flat-folded single-vertex origami over an arbitrary ordered abelian
group `R`, together with flip and cyclic shift symmetries, the degree-2 (`n = 1`) base case, and
the strict local minimum crease-sign constraint.

## Main declarations

- `IsFlatVertexLayering`, `IsFoldableFlatVertex`, `flatVertexFoldCount`,
  `exists_isFoldableFlatVertex_fin_four`, `exists_not_isFoldableFlatVertex_fin_four`.
- `shiftAngles`, `shiftMV`, `isFlatVertexLayering_flip_iff`, `isFoldableFlatVertex_flip_iff`,
  `isFlatVertexLayering_shift_one_iff`, `isFoldableFlatVertex_shift_iff`,
  `flatVertexFoldCount_shift`.
- `isFoldableFlatVertex_one_iff`, `isFoldableFlatVertex_one_iff_satisfiesMaekawa`,
  `flatVertexFoldCount_one`.
- `IsStrictLocalMin`, `IsWeakLocalMin`, `apply_ne_cyclicSucc_of_isStrictLocalMin`.
-/

namespace OrigamiFlatFold

/-! ### Section 1: Intrinsic geometric flat-folded single-vertex layering -/

section Layering
variable {R : Type*} [AddCommGroup R] [LinearOrder R]

/-- A layer ordering `σ` of the `2 * n` sectors around a vertex realizes the MV assignment `f` on
the sector angle sequence `α` if:
1. each crease sign matches the relative vertical ordering of its two adjacent sectors,
2. no crease pierces through a sector whose horizontal span strictly contains the crease position,
3. no two same-side creases at the same horizontal position have crossing layer intervals. -/
@[expose] public def IsFlatVertexLayering {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R)
    (f : MVAssignment (Fin (2 * n))) (σ : Equiv.Perm (Fin (2 * n))) : Prop :=
  let p := foldedCreasePos α
  let h2n : 0 < 2 * n := by omega
  (∀ i : Fin (2 * n), (-1 : ℤ) ^ (i : ℕ) * (f i).toInt = 1 ↔ σ (cyclicPred h2n i) < σ i) ∧
  (∀ i j : Fin (2 * n),
    min (p j) (p (cyclicSucc h2n j)) < p i ∧ p i < max (p j) (p (cyclicSucc h2n j)) →
    ¬ (min (σ (cyclicPred h2n i)) (σ i) < σ j ∧ σ j < max (σ (cyclicPred h2n i)) (σ i))) ∧
  (∀ i j : Fin (2 * n), Even ((i : ℕ) + (j : ℕ)) → p i = p j →
    ¬ IntervalsCross (σ (cyclicPred h2n i)) (σ i) (σ (cyclicPred h2n j)) (σ j))

/-- An MV assignment `f` is geometrically flat-foldable at a single vertex with angles `α` if it
admits a flat-vertex layer ordering `σ : Equiv.Perm (Fin (2 * n))`. -/
@[expose] public def IsFoldableFlatVertex {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R)
    (f : MVAssignment (Fin (2 * n))) : Prop :=
  ∃ σ : Equiv.Perm (Fin (2 * n)), IsFlatVertexLayering hn α f σ

/-- The number of geometrically flat-foldable MV assignments for sector angle sequence `α`. -/
@[expose] public noncomputable def flatVertexFoldCount {n : ℕ} (hn : 0 < n)
    (α : Fin (2 * n) → R) : ℕ := by
  classical exact (Finset.univ.filter (IsFoldableFlatVertex hn α)).card

public lemma isFlatVertexLayering_def {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R)
    (f : MVAssignment (Fin (2 * n))) (σ : Equiv.Perm (Fin (2 * n))) :
    IsFlatVertexLayering hn α f σ ↔
      let p := foldedCreasePos α
      let h2n : 0 < 2 * n := by omega
      (∀ i : Fin (2 * n), (-1 : ℤ) ^ (i : ℕ) * (f i).toInt = 1 ↔ σ (cyclicPred h2n i) < σ i) ∧
      (∀ i j : Fin (2 * n),
        min (p j) (p (cyclicSucc h2n j)) < p i ∧ p i < max (p j) (p (cyclicSucc h2n j)) →
        ¬ (min (σ (cyclicPred h2n i)) (σ i) < σ j ∧ σ j < max (σ (cyclicPred h2n i)) (σ i))) ∧
      (∀ i j : Fin (2 * n), Even ((i : ℕ) + (j : ℕ)) → p i = p j →
        ¬ IntervalsCross (σ (cyclicPred h2n i)) (σ i) (σ (cyclicPred h2n j)) (σ j)) := Iff.rfl

public lemma isFoldableFlatVertex_def {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R)
    (f : MVAssignment (Fin (2 * n))) :
    IsFoldableFlatVertex hn α f ↔
      ∃ σ : Equiv.Perm (Fin (2 * n)), IsFlatVertexLayering hn α f σ := Iff.rfl

public lemma flatVertexFoldCount_eq_card_filter {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R)
    [DecidablePred (IsFoldableFlatVertex hn α)] :
    flatVertexFoldCount hn α = (Finset.univ.filter (IsFoldableFlatVertex hn α)).card := by
  unfold flatVertexFoldCount; congr 2

/-- Decidability of `IsFlatVertexLayering`. -/
public instance instDecidableIsFlatVertexLayering {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R)
    (f : MVAssignment (Fin (2 * n))) (σ : Equiv.Perm (Fin (2 * n))) :
    Decidable (IsFlatVertexLayering hn α f σ) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Decidability of `IsFoldableFlatVertex`. -/
public instance instDecidableIsFoldableFlatVertex {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R)
    (f : MVAssignment (Fin (2 * n))) : Decidable (IsFoldableFlatVertex hn α f) :=
  Fintype.decidableExistsFintype

/-- Sign compatibility accessor for `IsFlatVertexLayering`. -/
public lemma IsFlatVertexLayering.sign_iff {n : ℕ} {hn : 0 < n} {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (h : IsFlatVertexLayering hn α f σ) (i : Fin (2 * n)) :
    (-1 : ℤ) ^ (i : ℕ) * (f i).toInt = 1 ↔ σ (cyclicPred (by omega) i) < σ i := h.1 i

/-- Reverse sign compatibility accessor for `IsFlatVertexLayering`. -/
public lemma IsFlatVertexLayering.sign_neg_iff {n : ℕ} {hn : 0 < n} {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (h : IsFlatVertexLayering hn α f σ) (i : Fin (2 * n)) :
    (-1 : ℤ) ^ (i : ℕ) * (f i).toInt = -1 ↔ σ i < σ (cyclicPred (by omega) i) := by
  have hne : σ (cyclicPred (by omega) i) ≠ σ i := fun heq ↦ by
    have hval := congrArg Fin.val (σ.injective heq)
    have hi := i.isLt
    simp only [cyclicPred_val] at hval
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [show i.val + 2 * n - 1 = (i.val - 1) + 2 * n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hiff := h.sign_iff i
  have hval : (-1 : ℤ) ^ (i : ℕ) * (f i).toInt = 1 ∨ (-1 : ℤ) ^ (i : ℕ) * (f i).toInt = -1 := by
    rcases Nat.even_or_odd (i : ℕ) with he | ho <;> cases f i
    · left; simp [he.neg_one_pow]
    · right; simp [he.neg_one_pow]
    · right; simp [ho.neg_one_pow]
    · left; simp [ho.neg_one_pow]
  rcases hval with h1 | hm1
  · simp only [h1, show (1 : ℤ) ≠ -1 by decide, false_iff, not_lt]; exact le_of_lt (hiff.mp h1)
  · simp only [hm1, true_iff]
    exact lt_of_le_of_ne (not_lt.mp fun hlt ↦ by have := hiff.mpr hlt; omega) hne.symm

/-- No-piercing accessor for `IsFlatVertexLayering`. -/
public lemma IsFlatVertexLayering.no_piercing {n : ℕ} {hn : 0 < n} {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (h : IsFlatVertexLayering hn α f σ) {i j : Fin (2 * n)}
    (hpos : min (foldedCreasePos α j) (foldedCreasePos α (cyclicSucc (by omega) j)) <
        foldedCreasePos α i ∧
      foldedCreasePos α i <
        max (foldedCreasePos α j) (foldedCreasePos α (cyclicSucc (by omega) j))) :
    ¬ (min (σ (cyclicPred (by omega) i)) (σ i) < σ j ∧
      σ j < max (σ (cyclicPred (by omega) i)) (σ i)) := h.2.1 i j hpos

/-- No-crossing accessor for `IsFlatVertexLayering`. -/
public lemma IsFlatVertexLayering.no_crossing {n : ℕ} {hn : 0 < n} {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (h : IsFlatVertexLayering hn α f σ) {i j : Fin (2 * n)}
    (heven : Even ((i : ℕ) + (j : ℕ))) (hpos : foldedCreasePos α i = foldedCreasePos α j) :
    ¬ IntervalsCross (σ (cyclicPred (by omega) i)) (σ i)
      (σ (cyclicPred (by omega) j)) (σ j) := h.2.2 i j heven hpos

/-- Positive witness for `IsFoldableFlatVertex` on `Fin 4` (all equal angles, `(M, V, M, M)`). -/
public theorem exists_isFoldableFlatVertex_fin_four :
    ∃ (α : Fin (2 * 2) → ℤ) (f : MVAssignment (Fin (2 * 2))),
      IsPositiveAngleSeq α ∧ SatisfiesKawasaki α ∧
        IsFoldableFlatVertex (by omega : 0 < 2) α f :=
  ⟨fun _ ↦ 1, ![.mountain, .valley, .mountain, .mountain],
    fun _ ↦ by norm_num, alternatingAngleSum_const_zero 2 1, by decide⟩

/-- Negative witness for `IsFoldableFlatVertex` on `Fin 4` (`(M, M, V, V)` is not foldable). -/
public theorem exists_not_isFoldableFlatVertex_fin_four :
    ∃ (α : Fin (2 * 2) → ℤ) (f : MVAssignment (Fin (2 * 2))),
      IsPositiveAngleSeq α ∧ SatisfiesKawasaki α ∧
        ¬ IsFoldableFlatVertex (by omega : 0 < 2) α f :=
  ⟨fun _ ↦ 1, ![.mountain, .mountain, .valley, .valley],
    fun _ ↦ by norm_num, alternatingAngleSum_const_zero 2 1, by decide⟩

end Layering

/-! ### Section 2: Flip invariance, cyclic shift invariance, and base case `n = 1` -/

section Shifts

/-- Cyclically shift an angle sequence on `Fin (2 * n)` by `k` steps. -/
@[expose] public def shiftAngles {R : Type*} {n : ℕ} (hn : 0 < n) (k : ℕ) (α : Fin (2 * n) → R)
    (i : Fin (2 * n)) : R :=
  α ⟨(i.val + k) % (2 * n), Nat.mod_lt _ (by omega)⟩

/-- Cyclically shift an MV assignment on `Fin (2 * n)` by `k` steps. -/
@[expose] public def shiftMV {n : ℕ} (hn : 0 < n) (k : ℕ) (f : MVAssignment (Fin (2 * n))) :
    MVAssignment (Fin (2 * n)) :=
  fun i ↦ f ⟨(i.val + k) % (2 * n), Nat.mod_lt _ (by omega)⟩

@[simp] public lemma shiftAngles_apply {R : Type*} {n : ℕ} (hn : 0 < n) (k : ℕ)
    (α : Fin (2 * n) → R) (i : Fin (2 * n)) :
    shiftAngles hn k α i = α ⟨(i.val + k) % (2 * n), Nat.mod_lt _ (by omega)⟩ := rfl

@[simp] public lemma shiftMV_apply {n : ℕ} (hn : 0 < n) (k : ℕ) (f : MVAssignment (Fin (2 * n)))
    (i : Fin (2 * n)) :
    shiftMV hn k f i = f ⟨(i.val + k) % (2 * n), Nat.mod_lt _ (by omega)⟩ := rfl

@[simp] public lemma shiftAngles_zero {R : Type*} {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R) :
    shiftAngles hn 0 α = α := by ext i; simp [Nat.mod_eq_of_lt i.isLt]

@[simp] public lemma shiftMV_zero {n : ℕ} (hn : 0 < n) (f : MVAssignment (Fin (2 * n))) :
    shiftMV hn 0 f = f := by ext i; simp [Nat.mod_eq_of_lt i.isLt]

public lemma shiftAngles_add {R : Type*} {n : ℕ} (hn : 0 < n) (k₁ k₂ : ℕ) (α : Fin (2 * n) → R) :
    shiftAngles hn (k₁ + k₂) α = shiftAngles hn k₁ (shiftAngles hn k₂ α) := by
  ext i; simp only [shiftAngles_apply, Nat.mod_add_mod, add_assoc, add_comm k₁ k₂]

public lemma shiftMV_add {n : ℕ} (hn : 0 < n) (k₁ k₂ : ℕ) (f : MVAssignment (Fin (2 * n))) :
    shiftMV hn (k₁ + k₂) f = shiftMV hn k₁ (shiftMV hn k₂ f) := by
  ext i; simp only [shiftMV_apply, Nat.mod_add_mod, add_assoc, add_comm k₁ k₂]

@[simp] public lemma shiftMV_flip {n : ℕ} (hn : 0 < n) (k : ℕ) (f : MVAssignment (Fin (2 * n))) :
    shiftMV hn k f.flip = (shiftMV hn k f).flip := rfl

public lemma isPositiveAngleSeq_shiftAngles {R : Type*} [Zero R] [LT R] {n : ℕ} (hn : 0 < n)
    (k : ℕ) {α : Fin (2 * n) → R} (hpos : IsPositiveAngleSeq α) :
    IsPositiveAngleSeq (shiftAngles hn k α) :=
  fun j ↦ hpos ⟨(j.val + k) % (2 * n), Nat.mod_lt _ (by omega)⟩

public lemma mvDiff_shiftMV {n : ℕ} (hn : 0 < n) (k : ℕ) (f : MVAssignment (Fin (2 * n))) :
    (shiftMV hn k f).mvDiff = f.mvDiff := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 = 1 + k by omega, shiftMV_add]
    have h1 : ∀ g : MVAssignment (Fin (2 * n)), (shiftMV hn 1 g).mvDiff = g.mvDiff := fun g ↦ by
      rw [MVAssignment.mvDiff_eq_sum_toInt, MVAssignment.mvDiff_eq_sum_toInt]
      exact Equiv.sum_comp (cyclicSuccEquiv (by omega : 0 < 2 * n)) (fun j ↦ (g j).toInt)
    rw [h1, ih]

private lemma strictAnti_finRev {m : ℕ} : StrictAnti (Fin.rev (n := m)) :=
  fun _ _ h ↦ Fin.rev_lt_rev.mpr h

public lemma neg_one_pow_cyclicSucc {n : ℕ} (hn : 0 < n) (i : Fin (2 * n)) :
    (-1 : ℤ) ^ (cyclicSucc (by omega : 0 < 2 * n) i : ℕ) = -(-1 : ℤ) ^ (i : ℕ) := by
  have hi := i.isLt
  by_cases h : i.val + 1 < 2 * n
  · simp [cyclicSucc_val, Nat.mod_eq_of_lt h, pow_succ]
  · have hi' : i.val = 2 * n - 1 := by omega
    have hsucc : (cyclicSucc (by omega : 0 < 2 * n) i : ℕ) = 0 := by
      simp [cyclicSucc_val, hi', show 2 * n - 1 + 1 = 2 * n by omega]
    rw [hsucc, pow_zero, hi', (show Odd (2 * n - 1) from ⟨n - 1, by omega⟩).neg_one_pow]; norm_num

private lemma even_add_cyclicSucc_iff {n : ℕ} (hn : 0 < n) (i j : Fin (2 * n)) :
    Even ((cyclicSucc (by omega : 0 < 2 * n) i : ℕ) +
      (cyclicSucc (by omega : 0 < 2 * n) j : ℕ)) ↔ Even ((i : ℕ) + (j : ℕ)) := by
  have hpar : ∀ x : Fin (2 * n),
      Even (cyclicSucc (by omega : 0 < 2 * n) x : ℕ) ↔ ¬ Even (x : ℕ) := fun x ↦ by
    have hx := x.isLt
    by_cases h : x.val + 1 < 2 * n
    · simp [cyclicSucc_val, Nat.mod_eq_of_lt h, Nat.even_add_one]
    · have hx' : x.val = 2 * n - 1 := by omega
      have hsucc : (cyclicSucc (by omega : 0 < 2 * n) x : ℕ) = 0 := by
        simp [cyclicSucc_val, hx', show 2 * n - 1 + 1 = 2 * n by omega]
      rw [hsucc, hx']; simp [Nat.not_even_iff_odd, show Odd (2 * n - 1) from ⟨n - 1, by omega⟩]
  rw [Nat.even_add, Nat.even_add, hpar i, hpar j]; tauto

public lemma alternatingAngleSum_shiftAngles_one {R : Type*} [AddCommGroup R] {n : ℕ}
    (hn : 0 < n) (α : Fin (2 * n) → R) :
    alternatingAngleSum (shiftAngles hn 1 α) = -alternatingAngleSum α := by
  rw [alternatingAngleSum_def, alternatingAngleSum_def, ← Finset.sum_neg_distrib]
  have h1 : ∑ i : Fin (2 * n), (-1 : ℤ) ^ (i : ℕ) • shiftAngles hn 1 α i =
      ∑ i : Fin (2 * n), -((-1 : ℤ) ^ (cyclicSucc (by omega : 0 < 2 * n) i : ℕ) •
        α (cyclicSucc (by omega : 0 < 2 * n) i)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [neg_one_pow_cyclicSucc hn i, neg_zsmul, neg_neg]; rfl
  rw [h1]
  exact Equiv.sum_comp (cyclicSuccEquiv (by omega : 0 < 2 * n))
    (fun j ↦ -((-1 : ℤ) ^ (j : ℕ) • α j))

public lemma satisfiesKawasaki_shiftAngles {R : Type*} [AddCommGroup R] {n : ℕ} (hn : 0 < n)
    (k : ℕ) {α : Fin (2 * n) → R} (hK : SatisfiesKawasaki α) :
    SatisfiesKawasaki (shiftAngles hn k α) := by
  induction k with
  | zero => simpa using hK
  | succ k ih =>
    rw [show k + 1 = 1 + k by omega, shiftAngles_add, satisfiesKawasaki_iff,
      alternatingAngleSum_shiftAngles_one, (satisfiesKawasaki_iff _).mp ih, neg_zero]

public lemma foldedCreasePos_shiftAngles_one {R : Type*} [AddCommGroup R] {n : ℕ} (hn : 0 < n)
    {α : Fin (2 * n) → R} (hK : SatisfiesKawasaki α) (i : Fin (2 * n)) :
    foldedCreasePos (shiftAngles hn 1 α) i =
      α ⟨0, by omega⟩ - foldedCreasePos α (cyclicSucc (by omega : 0 < 2 * n) i) := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    have hsucc : cyclicSucc (by omega : 0 < 2 * n) ⟨0, hm⟩ = ⟨1, by omega⟩ := by
      ext; simp [Nat.mod_eq_of_lt (show 1 < 2 * n by omega)]
    have h1 := foldedCreasePos_add_one α (i := ⟨0, by omega⟩) (show (0 : ℕ) + 1 < 2 * n by omega)
    simp only [foldedCreasePos_zero, zero_add, pow_zero, one_zsmul] at h1
    rw [foldedCreasePos_zero, hsucc, h1, sub_self]
  | succ m ih =>
    have hm' : m < 2 * n := by omega
    have hstep := foldedCreasePos_add_one (shiftAngles hn 1 α) (i := ⟨m, hm'⟩) hm
    have hsucc_eq : cyclicSucc (by omega : 0 < 2 * n) ⟨m, hm'⟩ = ⟨m + 1, hm⟩ := by
      ext; simp [Nat.mod_eq_of_lt hm]
    have hstepα := foldedCreasePos_cyclicSucc_sub hn hK ⟨m + 1, hm⟩
    have hpow := neg_one_pow_cyclicSucc hn ⟨m, hm'⟩
    rw [hsucc_eq] at hpow
    have hsh : shiftAngles hn 1 α ⟨m, hm'⟩ = α ⟨m + 1, hm⟩ := by
      simp [shiftAngles_apply, Nat.mod_eq_of_lt hm]
    have hneg : (-1 : ℤ) ^ m • α ⟨m + 1, hm⟩ = -((-1 : ℤ) ^ (m + 1) • α ⟨m + 1, hm⟩) := by
      rw [hpow, neg_zsmul, neg_neg]
    rw [hstep, ih hm', hsucc_eq, hsh, hneg, ← hstepα]; abel

end Shifts

section Symmetries
variable {R : Type*} [AddCommGroup R] [LinearOrder R]

/-- Turning the folded paper over (`f.flip`) corresponds to reversing the layer order
(`σ.trans Fin.revPerm`). -/
public theorem isFlatVertexLayering_flip_iff {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R)
    (f : MVAssignment (Fin (2 * n))) (σ : Equiv.Perm (Fin (2 * n))) :
    IsFlatVertexLayering hn α f.flip (σ.trans Fin.revPerm) ↔
      IsFlatVertexLayering hn α f σ := by
  have hrev_between : ∀ a b c : Fin (2 * n),
      (min (Fin.rev a) (Fin.rev b) < Fin.rev c ∧ Fin.rev c < max (Fin.rev a) (Fin.rev b)) ↔
      (min a b < c ∧ c < max a b) := fun a b c ↦ by
    rw [← strictAnti_finRev.antitone.map_max, ← strictAnti_finRev.antitone.map_min,
      strictAnti_finRev.lt_iff_gt, strictAnti_finRev.lt_iff_gt, and_comm]
  constructor <;> intro h <;> refine ⟨fun i ↦ ?_, fun i j hpos ↦ ?_, fun i j heven hpos ↦ ?_⟩
  · have h1 := h.sign_neg_iff i
    simpa only [MVAssignment.flip_apply, CreaseSign.toInt_flip, mul_neg, neg_eq_iff_eq_neg,
      neg_neg, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev] using h1
  · simpa only [Equiv.trans_apply, Fin.revPerm_apply, hrev_between] using h.no_piercing hpos
  · simpa only [Equiv.trans_apply, Fin.revPerm_apply,
      intervalsCross_anti_iff strictAnti_finRev] using h.no_crossing heven hpos
  · have h1 := h.sign_neg_iff i
    simp only [MVAssignment.flip_apply, CreaseSign.toInt_flip, mul_neg,
      show ∀ z : ℤ, -z = 1 ↔ z = -1 from fun z ↦ by omega,
      Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
    exact h1
  · simpa only [Equiv.trans_apply, Fin.revPerm_apply, hrev_between] using h.no_piercing hpos
  · simpa only [Equiv.trans_apply, Fin.revPerm_apply,
      intervalsCross_anti_iff strictAnti_finRev] using h.no_crossing heven hpos

/-- Flat-foldability of an MV assignment is invariant under flipping all crease signs. -/
@[simp] public theorem isFoldableFlatVertex_flip_iff {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R)
    (f : MVAssignment (Fin (2 * n))) :
    IsFoldableFlatVertex hn α f.flip ↔ IsFoldableFlatVertex hn α f := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ.trans Fin.revPerm, ?_⟩
    have h := (isFlatVertexLayering_flip_iff hn α f (σ.trans Fin.revPerm)).mp
    have hcomp : (σ.trans Fin.revPerm).trans Fin.revPerm = σ := by ext x; simp
    rw [hcomp] at h; exact h hσ
  · rintro ⟨σ, hσ⟩
    exact ⟨σ.trans Fin.revPerm, (isFlatVertexLayering_flip_iff hn α f σ).mpr hσ⟩

variable [IsOrderedAddMonoid R]

/-- Shifting by `1` step is an exact symmetry of flat-vertex layerings under Kawasaki--Justin. -/
public theorem isFlatVertexLayering_shift_one_iff {n : ℕ} (hn : 0 < n)
    {α : Fin (2 * n) → R} (hK : SatisfiesKawasaki α) (f : MVAssignment (Fin (2 * n)))
    (σ : Equiv.Perm (Fin (2 * n))) :
    IsFlatVertexLayering hn (shiftAngles hn 1 α) (shiftMV hn 1 f)
        ((cyclicSuccEquiv (by omega : 0 < 2 * n)).trans (σ.trans Fin.revPerm)) ↔
      IsFlatVertexLayering hn α f σ := by
  let h2n : 0 < 2 * n := by omega
  let e := cyclicSuccEquiv h2n
  let τ := e.trans (σ.trans Fin.revPerm)
  have hpos_anti : StrictAnti (fun x : R ↦ α ⟨0, h2n⟩ - x) := fun _ _ hab ↦ sub_lt_sub_left hab _
  have hpos_eq : ∀ i : Fin (2 * n),
      foldedCreasePos (shiftAngles hn 1 α) i = α ⟨0, h2n⟩ - foldedCreasePos α (e i) :=
    foldedCreasePos_shiftAngles_one hn hK
  have hτ_pred : ∀ i : Fin (2 * n), τ (cyclicPred h2n i) = Fin.rev (σ i) := fun i ↦ by simp [τ, e]
  have hτ_apply : ∀ i : Fin (2 * n), τ i = Fin.rev (σ (e i)) := fun _ ↦ rfl
  have hrev_between : ∀ a b c : Fin (2 * n),
      (min (Fin.rev a) (Fin.rev b) < Fin.rev c ∧ Fin.rev c < max (Fin.rev a) (Fin.rev b)) ↔
      (min a b < c ∧ c < max a b) := fun a b c ↦ by
    rw [← strictAnti_finRev.antitone.map_max, ← strictAnti_finRev.antitone.map_min,
      strictAnti_finRev.lt_iff_gt, strictAnti_finRev.lt_iff_gt, and_comm]
  have hpos_between : ∀ i j : Fin (2 * n),
      (min (foldedCreasePos (shiftAngles hn 1 α) j)
          (foldedCreasePos (shiftAngles hn 1 α) (cyclicSucc h2n j)) <
          foldedCreasePos (shiftAngles hn 1 α) i ∧
        foldedCreasePos (shiftAngles hn 1 α) i <
          max (foldedCreasePos (shiftAngles hn 1 α) j)
          (foldedCreasePos (shiftAngles hn 1 α) (cyclicSucc h2n j))) ↔
      (min (foldedCreasePos α (e j)) (foldedCreasePos α (cyclicSucc h2n (e j))) <
          foldedCreasePos α (e i) ∧
        foldedCreasePos α (e i) <
          max (foldedCreasePos α (e j)) (foldedCreasePos α (cyclicSucc h2n (e j)))) := fun i j ↦ by
    rw [hpos_eq j, hpos_eq (cyclicSucc h2n j), hpos_eq i,
      ← hpos_anti.antitone.map_max, ← hpos_anti.antitone.map_min,
      hpos_anti.lt_iff_gt, hpos_anti.lt_iff_gt, and_comm]; rfl
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i j hp ↦ ?_, fun i j heven hp ↦ ?_⟩
    · have h1 := h.sign_neg_iff (e.symm i)
      rw [hτ_apply, hτ_pred] at h1
      simp only [Equiv.apply_symm_apply, Fin.rev_lt_rev] at h1
      have hf : shiftMV hn 1 f (e.symm i) = f i := by change f (e (e.symm i)) = f i; simp
      have hpow : (-1 : ℤ) ^ (e.symm i : ℕ) = -(-1 : ℤ) ^ (i : ℕ) := by
        have := neg_one_pow_cyclicSucc hn (e.symm i)
        change (-1 : ℤ) ^ (e (e.symm i) : ℕ) = _ at this
        simp only [Equiv.apply_symm_apply] at this; omega
      rw [hf, hpow, neg_mul, neg_eq_iff_eq_neg, neg_neg] at h1; exact h1
    · have hp' := (hpos_between (e.symm i) (e.symm j)).mpr (by simpa [e] using hp)
      have hnp := h.no_piercing hp'
      rw [hτ_pred, hτ_apply, hτ_apply, hrev_between] at hnp; simpa [e] using hnp
    · have heven' : Even ((e.symm i : ℕ) + (e.symm j : ℕ)) := by
        rw [← even_add_cyclicSucc_iff hn]; simpa [e] using heven
      have hp' : foldedCreasePos (shiftAngles hn 1 α) (e.symm i) =
          foldedCreasePos (shiftAngles hn 1 α) (e.symm j) := by
        rw [hpos_eq, hpos_eq]; simp [hp]
      have hnc := h.no_crossing heven' hp'
      rw [hτ_pred, hτ_apply, hτ_pred, hτ_apply, intervalsCross_anti_iff strictAnti_finRev] at hnc
      simpa [e] using hnc
  · intro h
    refine ⟨fun i ↦ ?_, fun i j hp ↦ ?_, fun i j heven hp ↦ ?_⟩
    · have h1 := h.sign_neg_iff (e i)
      rw [hτ_pred, hτ_apply, Fin.rev_lt_rev]
      have hpred : cyclicPred h2n (e i) = i := cyclicPred_cyclicSucc h2n i
      have hpow : (-1 : ℤ) ^ (e i : ℕ) = -(-1 : ℤ) ^ (i : ℕ) := neg_one_pow_cyclicSucc hn i
      rw [hpred, hpow, neg_mul, show ∀ z : ℤ, -z = -1 ↔ z = 1 from fun z ↦ by omega] at h1
      exact h1
    · have hnp := h.no_piercing ((hpos_between i j).mp hp)
      rw [hτ_pred, hτ_apply, hτ_apply, hrev_between]; simpa [e] using hnp
    · have heven' : Even ((e i : ℕ) + (e j : ℕ)) := (even_add_cyclicSucc_iff hn i j).mpr heven
      have hp' : foldedCreasePos α (e i) = foldedCreasePos α (e j) := by
        rw [hpos_eq, hpos_eq] at hp; exact sub_right_inj.mp hp
      have hnc := h.no_crossing heven' hp'
      rw [hτ_pred, hτ_apply, hτ_pred, hτ_apply, intervalsCross_anti_iff strictAnti_finRev]
      simpa [e] using hnc

/-- Under Kawasaki--Justin, flat-foldability is invariant under shifting by `1`. -/
public theorem isFoldableFlatVertex_shift_one_iff {n : ℕ} (hn : 0 < n)
    {α : Fin (2 * n) → R} (hK : SatisfiesKawasaki α) (f : MVAssignment (Fin (2 * n))) :
    IsFoldableFlatVertex hn (shiftAngles hn 1 α) (shiftMV hn 1 f) ↔
      IsFoldableFlatVertex hn α f := by
  let e := cyclicSuccEquiv (by omega : 0 < 2 * n)
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨(e.symm.trans σ).trans Fin.revPerm, ?_⟩
    rw [← isFlatVertexLayering_shift_one_iff hn hK]
    convert hσ using 1; ext x; simp [e]
  · rintro ⟨σ, hσ⟩
    exact ⟨e.trans (σ.trans Fin.revPerm),
      (isFlatVertexLayering_shift_one_iff hn hK f σ).mpr hσ⟩

/-- Under Kawasaki--Justin, flat-foldability is invariant under any cyclic shift `k`. -/
public theorem isFoldableFlatVertex_shift_iff {n : ℕ} (hn : 0 < n) (k : ℕ)
    {α : Fin (2 * n) → R} (hK : SatisfiesKawasaki α) (f : MVAssignment (Fin (2 * n))) :
    IsFoldableFlatVertex hn (shiftAngles hn k α) (shiftMV hn k f) ↔
      IsFoldableFlatVertex hn α f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 = 1 + k by omega, shiftAngles_add, shiftMV_add,
      isFoldableFlatVertex_shift_one_iff hn (satisfiesKawasaki_shiftAngles hn k hK), ih]

private lemma shiftMV_comp_inv {n : ℕ} (hn : 0 < n) (k : ℕ) (f : MVAssignment (Fin (2 * n))) :
    shiftMV hn k (shiftMV hn (2 * n - k % (2 * n)) f) = f := by
  ext i
  have hk : k % (2 * n) < 2 * n := Nat.mod_lt k (by omega)
  simp only [shiftMV_apply, Nat.mod_add_mod]
  congr 1; ext; dsimp
  calc (i.val + k + (2 * n - k % (2 * n))) % (2 * n)
      = ((i.val + k) % (2 * n) + (2 * n - k % (2 * n))) % (2 * n) := by rw [Nat.mod_add_mod]
    _ = ((i.val + k % (2 * n)) % (2 * n) + (2 * n - k % (2 * n))) % (2 * n) := by
        rw [Nat.add_mod_mod]
    _ = (i.val + k % (2 * n) + (2 * n - k % (2 * n))) % (2 * n) := by rw [Nat.mod_add_mod]
    _ = (i.val + 2 * n) % (2 * n) := by congr 1; omega
    _ = i.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Under Kawasaki--Justin, `flatVertexFoldCount` is invariant under cyclic shifts. -/
public theorem flatVertexFoldCount_shift {n : ℕ} (hn : 0 < n) (k : ℕ)
    {α : Fin (2 * n) → R} (hK : SatisfiesKawasaki α) :
    flatVertexFoldCount hn (shiftAngles hn k α) = flatVertexFoldCount hn α := by
  classical
  rw [flatVertexFoldCount_eq_card_filter, flatVertexFoldCount_eq_card_filter]
  have hinv_l : ∀ f : MVAssignment (Fin (2 * n)),
      shiftMV hn (2 * n - k % (2 * n)) (shiftMV hn k f) = f := fun f ↦ by
    rw [← shiftMV_add, add_comm, shiftMV_add, shiftMV_comp_inv]
  refine Finset.card_bij (fun f _ ↦ shiftMV hn (2 * n - k % (2 * n)) f)
    (fun f hf ↦ ?_) (fun f₁ _ f₂ _ heq ↦ ?_) (fun g hg ↦ ?_)
  · rw [Finset.mem_filter] at hf ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← isFoldableFlatVertex_shift_iff hn k hK, shiftMV_comp_inv]
    exact hf.2
  · simpa [shiftMV_comp_inv] using congrArg (shiftMV hn k) heq
  · rw [Finset.mem_filter] at hg
    exact ⟨shiftMV hn k g, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isFoldableFlatVertex_shift_iff hn k hK g).mpr hg.2⟩, hinv_l g⟩

end Symmetries

section BaseCaseOne
variable {R : Type*} [AddCommGroup R] [LinearOrder R]

/-- Base case `n = 1`: on a positive degree-2 vertex, `f` is flat-foldable iff `f 0 = f 1`. -/
public theorem isFoldableFlatVertex_one_iff {α : Fin (2 * 1) → R}
    (hpos : IsPositiveAngleSeq α) (f : MVAssignment (Fin (2 * 1))) :
    IsFoldableFlatVertex (by omega : 0 < 1) α f ↔ f 0 = f 1 := by
  have hp0 : foldedCreasePos α (0 : Fin 2) = 0 := foldedCreasePos_zero (by omega) α
  have hp1 : foldedCreasePos α (1 : Fin 2) = α 0 := by
    simpa [hp0] using foldedCreasePos_add_one α (i := (0 : Fin 2)) (show (0 : ℕ) + 1 < 2 by omega)
  have hα0 : 0 < α 0 := hpos 0
  constructor
  · rintro ⟨σ, hσ⟩
    have h0 := hσ.sign_iff 0; have h1 := hσ.sign_iff 1
    rw [show cyclicPred (by omega : 0 < 2 * 1) 0 = 1 by decide] at h0
    rw [show cyclicPred (by omega : 0 < 2 * 1) 1 = 0 by decide] at h1
    cases hf0 : f 0 <;> cases hf1 : f 1
    · rfl
    · rw [hf0] at h0; rw [hf1] at h1
      simp only [Fin.val_zero, pow_zero, CreaseSign.toInt_mountain, mul_one, true_iff,
        Fin.val_one, pow_one, CreaseSign.toInt_valley, mul_neg, neg_neg] at h0 h1
      exact absurd (lt_trans h0 h1) (lt_irrefl _)
    · rw [hf0] at h0; rw [hf1] at h1
      simp only [Fin.val_zero, pow_zero, CreaseSign.toInt_valley, one_mul,
        show (-1 : ℤ) ≠ 1 by decide, false_iff, not_lt,
        Fin.val_one, pow_one, CreaseSign.toInt_mountain, mul_one] at h0 h1
      have hne : σ 0 ≠ σ 1 := fun heq ↦ absurd (σ.injective heq) (by decide)
      exact absurd (lt_of_le_of_ne h0 hne) (not_lt.mpr h1)
    · rfl
  · intro heq
    have hσ_exists : ∃ σ : Equiv.Perm (Fin 2),
        ∀ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) * (f i).toInt = 1 ↔
          σ (cyclicPred (by omega : 0 < 2 * 1) i) < σ i := by
      cases hf0 : f 0
      · refine ⟨Equiv.swap 0 1, fun i ↦ ?_⟩
        fin_cases i <;> [change (-1 : ℤ) ^ 0 * (f 0).toInt = 1 ↔ _;
          change (-1 : ℤ) ^ 1 * (f 1).toInt = 1 ↔ _] <;> [rw [hf0]; rw [← heq, hf0]] <;> decide
      · refine ⟨1, fun i ↦ ?_⟩
        fin_cases i <;> [change (-1 : ℤ) ^ 0 * (f 0).toInt = 1 ↔ _;
          change (-1 : ℤ) ^ 1 * (f 1).toInt = 1 ↔ _] <;> [rw [hf0]; rw [← heq, hf0]] <;> decide
    rcases hσ_exists with ⟨σ, hsign⟩
    refine ⟨σ, hsign, fun i j hp ↦ ?_, fun i j _ hp ↦ ?_⟩
    · fin_cases j <;> fin_cases i <;>
        simp [show cyclicSucc (by omega : 0 < 2 * 1) 0 = 1 by decide,
          show cyclicSucc (by omega : 0 < 2 * 1) 1 = 0 by decide,
          hp0, hp1, min_eq_left (le_of_lt hα0), max_eq_right (le_of_lt hα0),
          min_eq_right (le_of_lt hα0), max_eq_left (le_of_lt hα0)] at hp
    · fin_cases i <;> fin_cases j <;> dsimp only at hp ⊢
      · exact not_intervalsCross_self _ _
      · change foldedCreasePos α 0 = foldedCreasePos α 1 at hp
        rw [hp0, hp1] at hp; exact absurd hp (ne_of_lt hα0)
      · change foldedCreasePos α 1 = foldedCreasePos α 0 at hp
        rw [hp0, hp1] at hp; exact absurd hp (ne_of_gt hα0)
      · exact not_intervalsCross_self _ _

/-- Base case `n = 1`: on a positive degree-2 vertex, flat-foldability is equivalent to
Maekawa--Justin. -/
public theorem isFoldableFlatVertex_one_iff_satisfiesMaekawa {α : Fin (2 * 1) → R}
    (hpos : IsPositiveAngleSeq α) (f : MVAssignment (Fin (2 * 1))) :
    IsFoldableFlatVertex (by omega : 0 < 1) α f ↔ f.SatisfiesMaekawa := by
  rw [isFoldableFlatVertex_one_iff hpos, MVAssignment.satisfiesMaekawa_iff,
    MVAssignment.mvDiff_eq_sum_toInt, Fin.sum_univ_two]
  cases f 0 <;> cases f 1 <;> decide

/-- Base case `n = 1`: a positive degree-2 vertex has exactly `2` foldable MV assignments. -/
public theorem flatVertexFoldCount_one {α : Fin (2 * 1) → R}
    (hpos : IsPositiveAngleSeq α) :
    flatVertexFoldCount (by omega : 0 < 1) α = 2 := by
  classical
  rw [flatVertexFoldCount_eq_card_filter]
  have hset : Finset.univ.filter (IsFoldableFlatVertex (by omega : 0 < 1) α) =
      Finset.univ.filter (fun f : MVAssignment (Fin 2) ↦ f.SatisfiesMaekawa) := by
    ext f; simp [isFoldableFlatVertex_one_iff_satisfiesMaekawa hpos]
  rw [hset]
  simpa using MVAssignment.card_satisfiesMaekawa_eq_two_mul_choose (E := Fin 2) (n := 1) rfl
    (by omega)

end BaseCaseOne

/-! ### Section 3: Local minima and the strict local minimum constraint -/

section LocalMinDefs
variable {R : Type*} [Preorder R]

/-- Sector `i` is a strict local minimum if its angle is strictly smaller than both neighbors. -/
@[expose] public def IsStrictLocalMin {n : ℕ} (hn : 0 < n)
    (α : Fin (2 * n) → R) (i : Fin (2 * n)) : Prop :=
  α i < α (cyclicPred (by omega) i) ∧ α i < α (cyclicSucc (by omega) i)

/-- Sector `i` is a weak local minimum if its angle is at most both neighbors. -/
@[expose] public def IsWeakLocalMin {n : ℕ} (hn : 0 < n)
    (α : Fin (2 * n) → R) (i : Fin (2 * n)) : Prop :=
  α i ≤ α (cyclicPred (by omega) i) ∧ α i ≤ α (cyclicSucc (by omega) i)

public lemma isStrictLocalMin_def {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R) (i : Fin (2 * n)) :
    IsStrictLocalMin hn α i ↔
      α i < α (cyclicPred (by omega) i) ∧ α i < α (cyclicSucc (by omega) i) := Iff.rfl

public lemma isWeakLocalMin_def {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R) (i : Fin (2 * n)) :
    IsWeakLocalMin hn α i ↔
      α i ≤ α (cyclicPred (by omega) i) ∧ α i ≤ α (cyclicSucc (by omega) i) := Iff.rfl

public lemma IsStrictLocalMin.isWeakLocalMin {n : ℕ} {hn : 0 < n} {α : Fin (2 * n) → R}
    {i : Fin (2 * n)} (h : IsStrictLocalMin hn α i) : IsWeakLocalMin hn α i :=
  ⟨le_of_lt h.1, le_of_lt h.2⟩

end LocalMinDefs

section StrictLocalMinLemma
variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- **Strict local minimum constraint**: if sector `i` is a strict local minimum of a
positive Kawasaki angle sequence `α`, then in every flat-foldable MV assignment `f` the two
bounding creases `i` and `cyclicSucc i` have opposite signs (`f i ≠ f (cyclicSucc i)`). -/
public theorem apply_ne_cyclicSucc_of_isStrictLocalMin {n : ℕ} (hn : 0 < n)
    {α : Fin (2 * n) → R} {f : MVAssignment (Fin (2 * n))} {i : Fin (2 * n)}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hfold : IsFoldableFlatVertex hn α f) (hmin : IsStrictLocalMin hn α i) :
    f i ≠ f (cyclicSucc (by omega) i) := by
  -- Note n ≥ 2 (for n = 1, Kawasaki gives α 0 = α 1, contradicting α i < α (cyclicSucc i))
  have hn2 : 2 ≤ n := by
    by_contra hn1
    have hn_eq : n = 1 := by omega
    subst hn_eq
    have hK0 : α 0 - α 1 = 0 := by
      have := (satisfiesKawasaki_iff α).mp hK
      rw [alternatingAngleSum_def, Fin.sum_univ_two] at this
      simpa [sub_eq_add_neg] using this
    have heq : α 0 = α 1 := sub_eq_zero.mp hK0
    fin_cases i
    · exact absurd (heq ▸ hmin.2 : α 0 < α 0) (lt_irrefl _)
    · exact absurd (heq.symm ▸ hmin.2 : α 1 < α 1) (lt_irrefl _)
  -- Shift i to index 1 so the bounding creases are 1 and 2 and neighboring sectors are 0 and 2
  let s := (i.val + 2 * n - 1) % (2 * n)
  have hi := i.isLt
  have hs1 : (1 + s) % (2 * n) = i.val := by
    dsimp [s]; rw [Nat.add_mod_mod, show 1 + (i.val + 2 * n - 1) = i.val + 2 * n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hs0 : (0 + s) % (2 * n) = (cyclicPred (by omega : 0 < 2 * n) i).val := by
    simp [s, cyclicPred_val]
  have hs2 : (2 + s) % (2 * n) = (cyclicSucc (by omega : 0 < 2 * n) i).val := by
    dsimp [s]
    rw [Nat.add_mod_mod, show 2 + (i.val + 2 * n - 1) =
        (i.val + 1) + 2 * n by omega, Nat.add_mod_right]
  rcases (isFoldableFlatVertex_shift_iff hn s hK f).mpr hfold with ⟨σ, hσ⟩
  set β := shiftAngles hn s α
  set g := shiftMV hn s f
  have hβ10 : β ⟨1, by omega⟩ < β ⟨0, by omega⟩ := by
    dsimp only [β, shiftAngles]
    rw [show (⟨(1 + s) % (2 * n), _⟩ : Fin (2 * n)) = i from Fin.ext hs1,
      show (⟨(0 + s) % (2 * n), _⟩ : Fin (2 * n)) = cyclicPred (by omega) i from Fin.ext hs0]
    exact hmin.1
  have hβ12 : β ⟨1, by omega⟩ < β ⟨2, by omega⟩ := by
    dsimp only [β, shiftAngles]
    rw [show (⟨(1 + s) % (2 * n), _⟩ : Fin (2 * n)) = i from Fin.ext hs1,
      show (⟨(2 + s) % (2 * n), _⟩ : Fin (2 * n)) = cyclicSucc (by omega) i from Fin.ext hs2]
    exact hmin.2
  have hβ1_pos : 0 < β ⟨1, by omega⟩ := isPositiveAngleSeq_shiftAngles hn s hpos ⟨1, by omega⟩
  have hp0 : foldedCreasePos β ⟨0, by omega⟩ = 0 := foldedCreasePos_zero (by omega) β
  have ha0 := foldedCreasePos_add_one β (i := ⟨0, by omega⟩) (show 0 + 1 < 2 * n by omega)
  have ha1 := foldedCreasePos_add_one β (i := ⟨1, by omega⟩) (show 1 + 1 < 2 * n by omega)
  have ha2 := foldedCreasePos_add_one β (i := ⟨2, by omega⟩) (show 2 + 1 < 2 * n by omega)
  simp only [hp0, zero_add, pow_zero, pow_one, show (-1 : ℤ) ^ 2 = 1 by decide,
    one_zsmul, neg_one_zsmul] at ha0 ha1 ha2
  -- p 0 = 0 < p 2 < p 1 < p 3, so crease 2 pierces sector 0!
  have hp02 : foldedCreasePos β ⟨0, by omega⟩ < foldedCreasePos β ⟨2, by omega⟩ := by
    rw [hp0, ha1, ha0, ← sub_eq_add_neg]; exact sub_pos.mpr hβ10
  have hp21 : foldedCreasePos β ⟨2, by omega⟩ < foldedCreasePos β ⟨1, by omega⟩ := by
    rw [ha1]; exact add_lt_of_neg_right _ (neg_lt_zero.mpr hβ1_pos)
  have hp13 : foldedCreasePos β ⟨1, by omega⟩ < foldedCreasePos β ⟨3, by omega⟩ := by
    rw [ha2, ha1, add_assoc]
    exact lt_add_of_pos_right _ (by rw [neg_add_eq_sub]; exact sub_pos.mpr hβ12)
  have hp01 := lt_trans hp02 hp21
  have hp23 := lt_trans hp21 hp13
  have hpred1 : cyclicPred (by omega : 0 < 2 * n) ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    ext; simp [cyclicPred_val, show 1 + 2 * n - 1 = 2 * n by omega]
  have hpred2 : cyclicPred (by omega : 0 < 2 * n) ⟨2, by omega⟩ = ⟨1, by omega⟩ := by
    ext; simp only [cyclicPred_val]
    rw [show 2 + 2 * n - 1 = 1 + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hsucc0 : cyclicSucc (by omega : 0 < 2 * n) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    ext; simp [Nat.mod_eq_of_lt (show 1 < 2 * n by omega)]
  have hsucc2 : cyclicSucc (by omega : 0 < 2 * n) ⟨2, by omega⟩ = ⟨3, by omega⟩ := by
    ext; simp [cyclicSucc_val, Nat.mod_eq_of_lt (show 3 < 2 * n by omega)]
  -- Crease 2 cannot pierce sector 0, and crease 1 cannot pierce sector 2!
  have hnp20 := hσ.no_piercing (i := ⟨2, by omega⟩) (j := ⟨0, by omega⟩)
    (by rw [hsucc0, min_eq_left (le_of_lt hp01), max_eq_right (le_of_lt hp01)]; exact ⟨hp02, hp21⟩)
  have hnp12 := hσ.no_piercing (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩)
    (by rw [hsucc2, min_eq_left (le_of_lt hp23), max_eq_right (le_of_lt hp23)]; exact ⟨hp21, hp13⟩)
  rw [hpred2] at hnp20; rw [hpred1] at hnp12
  intro heq
  have hg_eq : g ⟨1, by omega⟩ = g ⟨2, by omega⟩ := by
    dsimp only [g, shiftMV]
    rw [show (⟨(1 + s) % (2 * n), _⟩ : Fin (2 * n)) = i from Fin.ext hs1,
      show (⟨(2 + s) % (2 * n), _⟩ : Fin (2 * n)) = cyclicSucc (by omega) i from Fin.ext hs2]
    exact heq
  cases hg1 : g ⟨1, by omega⟩
  · -- Both mountain: (-1)^1 * 1 = -1 → σ 1 < σ 0, and (-1)^2 * 1 = 1 → σ 1 < σ 2!
    have h10 : σ ⟨1, by omega⟩ < σ ⟨0, by omega⟩ := by
      have hs := hσ.sign_neg_iff ⟨1, by omega⟩; rw [hpred1] at hs
      exact hs.mp (by change (-1 : ℤ) ^ 1 * (g ⟨1, by omega⟩).toInt = -1; rw [hg1]; decide)
    have h12 : σ ⟨1, by omega⟩ < σ ⟨2, by omega⟩ := by
      have hs := hσ.sign_iff ⟨2, by omega⟩; rw [hpred2] at hs
      exact hs.mp (by change (-1 : ℤ) ^ 2 * (g ⟨2, by omega⟩).toInt = 1; rw [← hg_eq, hg1]; decide)
    have hne02 : σ ⟨0, by omega⟩ ≠ σ ⟨2, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (σ.injective h); simp at this
    rcases lt_or_gt_of_ne hne02 with h02 | h20
    · rw [min_eq_left (le_of_lt h12), max_eq_right (le_of_lt h12)] at hnp20
      exact hnp20 ⟨h10, h02⟩
    · rw [min_eq_right (le_of_lt h10), max_eq_left (le_of_lt h10)] at hnp12
      exact hnp12 ⟨h12, h20⟩
  · -- Both valley: (-1)^1 * (-1) = 1 → σ 0 < σ 1, and (-1)^2 * (-1) = -1 → σ 2 < σ 1!
    have h01 : σ ⟨0, by omega⟩ < σ ⟨1, by omega⟩ := by
      have hs := hσ.sign_iff ⟨1, by omega⟩; rw [hpred1] at hs
      exact hs.mp (by change (-1 : ℤ) ^ 1 * (g ⟨1, by omega⟩).toInt = 1; rw [hg1]; decide)
    have h21 : σ ⟨2, by omega⟩ < σ ⟨1, by omega⟩ := by
      have hs := hσ.sign_neg_iff ⟨2, by omega⟩; rw [hpred2] at hs
      exact hs.mp
        (by change (-1 : ℤ) ^ 2 * (g ⟨2, by omega⟩).toInt = -1; rw [← hg_eq, hg1]; decide)
    have hne02 : σ ⟨0, by omega⟩ ≠ σ ⟨2, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (σ.injective h); simp at this
    rcases lt_or_gt_of_ne hne02 with h02 | h20
    · rw [min_eq_left (le_of_lt h01), max_eq_right (le_of_lt h01)] at hnp12
      exact hnp12 ⟨h02, h21⟩
    · rw [min_eq_right (le_of_lt h21), max_eq_left (le_of_lt h21)] at hnp20
      exact hnp20 ⟨h20, h01⟩

end StrictLocalMinLemma

end OrigamiFlatFold
