module

public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.CombMap

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Map Surgeries and Cycle Lengths

Provides orbit-length API (`Group.cycleLen`), vertex/face projections (`Group.vertOf`,
`Group.faceOf`), left-transposition cycle formulas, and elementary combinatorial map surgeries
(`CombMap.dropIso`, `CombMap.disjUnion`, `CombMap.swapSigma`, `CombMap.restrictComp`, and
dart-level action lemmas for `CombMap.deleteEdge`).

## Main declarations

* `Group.vertOf`, `Group.faceOf`, `Group.cycleLen`: vertex/face quotients and cycle periods.
* `Group.CombMap.dropIso`, `Group.CombMap.disjUnion`, `Group.CombMap.swapSigma`,
  `Group.CombMap.restrictComp`: combinatorial map constructors and surgeries.
* `Group.deleteEdge_σ_val`, `Group.deleteEdge_φ_val`, `Group.deleteEdge_φ_sameCycle_iff`,
  `Group.deleteEdge_isEmpty_iso`: dart-level behavior of `CombMap.deleteEdge`.
-/

@[expose] public section

namespace Group

section OrbitAndCycleLen

/-- Vertex (`σ`-orbit) of a dart `d` in `M`. -/
def vertOf (M : CombMap) (d : M.Dart) : Quotient (orbitSetoid M.σ) :=
  Quotient.mk (orbitSetoid M.σ) d

/-- Face (`φ`-orbit) of a dart `d` in `M`. -/
def faceOf (M : CombMap) (d : M.Dart) : Quotient (orbitSetoid M.φ) :=
  Quotient.mk (orbitSetoid M.φ) d

/-- Applying `M.σ` preserves `vertOf`. -/
@[simp] theorem vertOf_σ (M : CombMap) (d : M.Dart) : vertOf M (M.σ d) = vertOf M d :=
  Quotient.sound (((sameCycle_iff_exists_nat_pow M.σ d (M.σ d)).mpr ⟨1, by simp⟩).symm)

/-- Applying `M.φ` preserves `faceOf`. -/
theorem faceOf_φ (M : CombMap) (d : M.Dart) : faceOf M (M.φ d) = faceOf M d :=
  Quotient.sound (((sameCycle_iff_exists_nat_pow M.φ d (M.φ d)).mpr ⟨1, by simp⟩).symm)

/-- Iterating `M.φ` preserves `faceOf`. -/
@[simp] theorem faceOf_pow_φ (M : CombMap) (k : ℕ) (d : M.Dart) :
    faceOf M ((M.φ ^ k) d) = faceOf M d :=
  Quotient.sound (((sameCycle_iff_exists_nat_pow M.φ d ((M.φ ^ k) d)).mpr ⟨k, rfl⟩).symm)

/-- `vertOf M (M.φ d)` equals `vertOf M (M.α d)`. -/
theorem vertOf_φ (M : CombMap) (d : M.Dart) : vertOf M (M.φ d) = vertOf M (M.α d) := by
  rw [CombMap.φ_apply, vertOf_σ]

/-- Equality of `faceOf` is equivalent to `M.φ.SameCycle`. -/
theorem faceOf_eq_iff (M : CombMap) (x y : M.Dart) :
    faceOf M x = faceOf M y ↔ M.φ.SameCycle x y :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

/-- Equality of `vertOf` is equivalent to `M.σ.SameCycle`. -/
theorem vertOf_eq_iff (M : CombMap) (x y : M.Dart) :
    vertOf M x = vertOf M y ↔ M.σ.SameCycle x y :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

/-- Darts in the same `M.σ`-cycle lie in the same connected component of `M`. -/
theorem comp_of_sameCycle_σ (M : CombMap) {x y : M.Dart} (h : M.σ.SameCycle x y) :
    M.compSetoid.r x y := by
  rcases (sameCycle_iff_exists_nat_pow M.σ x y).mp h with ⟨k, hk⟩
  rw [← hk]
  clear h hk
  induction k with
  | zero => exact Relation.EqvGen.refl x
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inr rfl))

/-- Darts in the same `M.φ`-cycle lie in the same connected component of `M`. -/
theorem comp_of_sameCycle_φ (M : CombMap) {x y : M.Dart} (h : M.φ.SameCycle x y) :
    M.compSetoid.r x y := by
  rcases (sameCycle_iff_exists_nat_pow M.φ x y).mp h with ⟨k, hk⟩
  rw [← hk]
  clear h hk
  induction k with
  | zero => exact Relation.EqvGen.refl x
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, CombMap.φ_apply]
    exact Relation.EqvGen.trans _ _ _ ih
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
        (Relation.EqvGen.rel _ _ (Or.inr rfl)))

/-- Length (period) of the cycle of `x` under a permutation `p` of a finite type. -/
noncomputable def cycleLen {α : Type*} [Finite α] (p : Equiv.Perm α) (x : α) : ℕ := by
  classical
  exact Nat.find (exists_pos_pow_apply_eq p x)

/-- Every cycle has positive length. -/
theorem cycleLen_pos {α : Type*} [Finite α] (p : Equiv.Perm α) (x : α) :
    0 < cycleLen p x := by
  classical
  unfold cycleLen
  exact (Nat.find_spec (exists_pos_pow_apply_eq p x)).1

/-- Applying `p ^ cycleLen p x` returns `x`. -/
@[simp] theorem pow_cycleLen {α : Type*} [Finite α] (p : Equiv.Perm α) (x : α) :
    (p ^ cycleLen p x) x = x := by
  classical
  unfold cycleLen
  exact (Nat.find_spec (exists_pos_pow_apply_eq p x)).2

/-- `cycleLen p x` is the minimal positive return time of `x`. -/
theorem cycleLen_minimal {α : Type*} [Finite α] (p : Equiv.Perm α) (x : α) {j : ℕ}
    (hj0 : 0 < j) (hj : j < cycleLen p x) : (p ^ j) x ≠ x := by
  classical
  unfold cycleLen at hj
  intro heq
  exact Nat.find_min (exists_pos_pow_apply_eq p x) hj ⟨hj0, heq⟩

/-- Reducing the exponent modulo `cycleLen p x` leaves `(p ^ k) x` unchanged. -/
theorem pow_mod_cycleLen {α : Type*} [Finite α] (p : Equiv.Perm α) (x : α) (k : ℕ) :
    (p ^ (k % cycleLen p x)) x = (p ^ k) x := by
  have hmul : ∀ q : ℕ, (p ^ (cycleLen p x * q)) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, pow_cycleLen, ih]
  conv_rhs => rw [← Nat.div_add_mod k (cycleLen p x)]
  rw [pow_add, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add,
    Equiv.Perm.mul_apply, hmul]

/-- The map `i ↦ (p ^ i.1) x` on `Fin (cycleLen p x)` is injective. -/
theorem pow_injOn_fin_cycleLen {α : Type*} [Finite α] (p : Equiv.Perm α) (x : α) :
    Function.Injective (fun i : Fin (cycleLen p x) ↦ (p ^ i.val) x) := by
  intro i j hij
  by_contra hne
  have hne' : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hmul : (p ^ i.val) ((p ^ (j.val - i.val)) x) = (p ^ i.val) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
      exact hij.symm
    exact cycleLen_minimal p x (by omega) (by omega) ((p ^ i.val).injective hmul)
  · have hmul : (p ^ j.val) ((p ^ (i.val - j.val)) x) = (p ^ j.val) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
      exact hij
    exact cycleLen_minimal p x (by omega) (by omega) ((p ^ j.val).injective hmul)

/-- `cycleLen p x` equals the cardinality of the `p`-orbit of `x`. -/
theorem cycleLen_eq_card_orbit {α : Type*} [Fintype α] (p : Equiv.Perm α)
    [DecidableEq (Quotient (orbitSetoid p))] (x : α) :
    cycleLen p x = (Finset.univ.filter (fun y : α ↦
      Quotient.mk (orbitSetoid p) y = Quotient.mk (orbitSetoid p) x)).card := by
  let S : Finset α := Finset.univ.filter (fun y : α ↦
    Quotient.mk (orbitSetoid p) y = Quotient.mk (orbitSetoid p) x)
  have hmem : ∀ i : Fin (cycleLen p x), (p ^ i.val) x ∈ S := fun i ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Quotient.sound (((sameCycle_iff_exists_nat_pow p x ((p ^ i.val) x)).mpr ⟨i.val, rfl⟩).symm)⟩
  have hbij : Function.Bijective (fun i : Fin (cycleLen p x) ↦ (⟨(p ^ i.val) x, hmem i⟩ : S)) := by
    constructor
    · intro i j hij
      exact pow_injOn_fin_cycleLen p x (congrArg Subtype.val hij)
    · rintro ⟨y, hy⟩
      have hsc : p.SameCycle x y := (Quotient.exact (Finset.mem_filter.mp hy).2).symm
      rcases (sameCycle_iff_exists_nat_pow p x y).mp hsc with ⟨k, hk⟩
      refine ⟨⟨k % cycleLen p x, Nat.mod_lt k (cycleLen_pos p x)⟩, Subtype.ext ?_⟩
      dsimp only
      rw [pow_mod_cycleLen, hk]
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_fin, Fintype.card_coe] at hcard
  exact hcard

/-- Elements in the same cycle have the same `cycleLen`. -/
theorem cycleLen_of_sameCycle {α : Type*} [Finite α] (p : Equiv.Perm α) {x y : α}
    (h : p.SameCycle x y) : cycleLen p x = cycleLen p y := by
  classical
  let instF : Fintype α := Fintype.ofFinite α
  have h1 := @cycleLen_eq_card_orbit α instF p _ x
  have h2 := @cycleLen_eq_card_orbit α instF p _ y
  have hq : Quotient.mk (orbitSetoid p) x = Quotient.mk (orbitSetoid p) y := Quotient.sound h
  rw [h1, h2, hq]

/-- Applying `p` preserves `cycleLen`. -/
@[simp] theorem cycleLen_apply {α : Type*} [Finite α] (p : Equiv.Perm α) (x : α) :
    cycleLen p (p x) = cycleLen p x :=
  cycleLen_of_sameCycle p (((sameCycle_iff_exists_nat_pow p x (p x)).mpr ⟨1, by simp⟩).symm)

private lemma swap_mul_eq_conj {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (a b : α) :
    Equiv.swap a b * p =
      (Equiv.swap a b).trans ((p * Equiv.swap a b).trans (Equiv.swap a b).symm) := by
  ext x
  simp [Equiv.Perm.mul_apply]

/-- Left-multiplying by a transposition between distinct cycles decreases `numCycles` by `1`. -/
theorem numCycles_swap_mul_of_not_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hnot : ¬ p.SameCycle a b) :
    numCycles (Equiv.swap a b * p) + 1 = numCycles p := by
  rw [swap_mul_eq_conj, numCycles_conj]
  exact numCycles_mul_swap_of_not_sameCycle p hnot

/-- Left-multiplying by a transposition inside one cycle increases `numCycles` by `1`. -/
theorem numCycles_swap_mul_of_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hsame : p.SameCycle a b) (hne : a ≠ b) :
    numCycles (Equiv.swap a b * p) = numCycles p + 1 := by
  rw [swap_mul_eq_conj, numCycles_conj]
  exact numCycles_mul_swap_of_sameCycle p hsame hne

private lemma sameCycle_swap_mul_conj_iff {α : Type*} [Finite α] [DecidableEq α]
    (p : Equiv.Perm α) (a b x y : α) :
    (Equiv.swap a b * p).SameCycle x y ↔
      (p * Equiv.swap a b).SameCycle (Equiv.swap a b x) (Equiv.swap a b y) := by
  let s := Equiv.swap a b
  have hconj : ∀ k : ℕ, ∀ z : α, ((s * p) ^ k) z = s (((p * s) ^ k) (s z)) := by
    intro k
    induction k with
    | zero => intro z; simp [s]
    | succ k ih =>
      intro z
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      simp [s]
  rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hconj] at hk
    simpa [s] using congrArg s hk
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hconj, hk]; simp [s]⟩

/-- Cycle relation for `Equiv.swap a b * p` when `a, b` lie in distinct `p`-cycles. -/
theorem sameCycle_swap_mul_iff_of_not_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hnot : ¬ p.SameCycle a b) (x y : α) :
    (Equiv.swap a b * p).SameCycle x y ↔
      p.SameCycle x y ∨ (p.SameCycle x a ∧ p.SameCycle y b) ∨
        (p.SameCycle x b ∧ p.SameCycle y a) := by
  have hsx : ∀ z, (p * Equiv.swap a b).SameCycle (Equiv.swap a b z) z := by
    intro z
    rw [sameCycle_mul_swap_iff_of_not_sameCycle p hnot]
    by_cases h1 : z = a
    · rw [h1]
      right; right
      exact ⟨by simp [Equiv.Perm.SameCycle.refl], Equiv.Perm.SameCycle.refl p a⟩
    · by_cases h2 : z = b
      · rw [h2]
        right; left
        exact ⟨by simp [Equiv.Perm.SameCycle.refl], Equiv.Perm.SameCycle.refl p b⟩
      · left; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [sameCycle_swap_mul_conj_iff, ← sameCycle_mul_swap_iff_of_not_sameCycle p hnot]
  exact ⟨fun h ↦ ((hsx x).symm.trans h).trans (hsx y),
    fun h ↦ ((hsx x).trans h).trans (hsx y).symm⟩

/-- Left-multiplying by a swap inside one cycle separates `a` and `b`. -/
theorem not_sameCycle_swap_mul_of_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hsame : p.SameCycle a b) (hne : a ≠ b) :
    ¬ (Equiv.swap a b * p).SameCycle a b := by
  rw [sameCycle_swap_mul_conj_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]
  intro h
  exact not_sameCycle_mul_swap_of_sameCycle p hsame hne h.symm

end OrbitAndCycleLen

section CombMapConstructors

/-- Drop all isolated vertices from a combinatorial map `M`. -/
def CombMap.dropIso (M : CombMap) : CombMap where
  Dart := M.Dart
  Iso := Empty
  α := M.α
  σ := M.σ
  α_involution := M.α_involution
  α_no_fix := M.α_no_fix

/-- `dropIso` has empty `Iso`. -/
theorem CombMap.dropIso_isEmpty_iso (M : CombMap) : IsEmpty M.dropIso.Iso :=
  inferInstanceAs (IsEmpty Empty)

/-- `dropIso` preserves `φ`. -/
theorem CombMap.dropIso_φ (M : CombMap) : M.dropIso.φ = M.φ := rfl

/-- `dropIso` subtracts `card M.Iso` from `numVerts`, `numFaces`, `numComps`, and `2 * card M.Iso`
from `eulerChar`. -/
theorem CombMap.dropIso_invariants (M : CombMap) :
    M.dropIso.numVerts + Fintype.card M.Iso = M.numVerts ∧
      M.dropIso.numEdges = M.numEdges ∧
      M.dropIso.numFaces + Fintype.card M.Iso = M.numFaces ∧
      M.dropIso.numComps + Fintype.card M.Iso = M.numComps ∧
      M.dropIso.eulerChar + 2 * (Fintype.card M.Iso : ℤ) = M.eulerChar := by
  have hV : M.dropIso.numVerts + Fintype.card M.Iso = M.numVerts := by
    change numCycles M.σ + Fintype.card Empty + Fintype.card M.Iso =
      numCycles M.σ + Fintype.card M.Iso
    simp
  have hE : M.dropIso.numEdges = M.numEdges := rfl
  have hF : M.dropIso.numFaces + Fintype.card M.Iso = M.numFaces := by
    change numCycles M.φ + Fintype.card Empty + Fintype.card M.Iso =
      numCycles M.φ + Fintype.card M.Iso
    simp
  have hC : M.dropIso.numComps + Fintype.card M.Iso = M.numComps := by
    change Nat.card (Quotient M.compSetoid) + Fintype.card Empty + Fintype.card M.Iso =
      Nat.card (Quotient M.compSetoid) + Fintype.card M.Iso
    simp
  have hχ : M.dropIso.eulerChar + 2 * (Fintype.card M.Iso : ℤ) = M.eulerChar := by
    change ((M.dropIso.numVerts : ℤ) - (M.dropIso.numEdges : ℤ) + (M.dropIso.numFaces : ℤ)) +
      2 * (Fintype.card M.Iso : ℤ) =
      (M.numVerts : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ)
    omega
  exact ⟨hV, hE, hF, hC, hχ⟩

/-- Disjoint union of two combinatorial maps without isolated vertices. -/
def CombMap.disjUnion (M₁ M₂ : CombMap) : CombMap where
  Dart := M₁.Dart ⊕ M₂.Dart
  Iso := Empty
  α := Equiv.Perm.sumCongr M₁.α M₂.α
  σ := Equiv.Perm.sumCongr M₁.σ M₂.σ
  α_involution := fun d ↦ by cases d <;> simp [M₁.α_involution, M₂.α_involution]
  α_no_fix := fun d h ↦ by
    cases d with
    | inl x => exact M₁.α_no_fix x (Sum.inl.inj h)
    | inr y => exact M₂.α_no_fix y (Sum.inr.inj h)

/-- `φ` of `disjUnion` is `sumCongr M₁.φ M₂.φ`. -/
theorem CombMap.disjUnion_φ (M₁ M₂ : CombMap) :
    (M₁.disjUnion M₂).φ = Equiv.Perm.sumCongr M₁.φ M₂.φ := by
  ext d
  rw [CombMap.φ_apply]
  cases d <;> rfl

/-- Cycle relation of `Equiv.Perm.sumCongr p₁ p₂`. -/
theorem sameCycle_sumCongr_iff {α β : Type*} [Finite α] [Finite β]
    (p₁ : Equiv.Perm α) (p₂ : Equiv.Perm β) :
    (∀ x y : α, (Equiv.Perm.sumCongr p₁ p₂).SameCycle (Sum.inl x) (Sum.inl y) ↔
      p₁.SameCycle x y) ∧
    (∀ x y : β, (Equiv.Perm.sumCongr p₁ p₂).SameCycle (Sum.inr x) (Sum.inr y) ↔
      p₂.SameCycle x y) ∧
    (∀ (x : α) (y : β), ¬ (Equiv.Perm.sumCongr p₁ p₂).SameCycle (Sum.inl x) (Sum.inr y)) := by
  have hpowL : ∀ (k : ℕ) (x : α),
      ((Equiv.Perm.sumCongr p₁ p₂) ^ k) (Sum.inl x) = Sum.inl ((p₁ ^ k) x) := by
    intro k x; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl
  have hpowR : ∀ (k : ℕ) (y : β),
      ((Equiv.Perm.sumCongr p₁ p₂) ^ k) (Sum.inr y) = Sum.inr ((p₂ ^ k) y) := by
    intro k y; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y h ↦ ?_⟩
  · rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
    simp [hpowL]
  · rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
    simp [hpowR]
  · rcases (sameCycle_iff_exists_nat_pow _ _ _).mp h with ⟨k, hk⟩
    rw [hpowL] at hk
    cases hk

/-- `numCycles` of a disjoint sum permutation is the sum of `numCycles`. -/
theorem numCycles_sumCongr {α β : Type*} [Finite α] [Finite β]
    (p₁ : Equiv.Perm α) (p₂ : Equiv.Perm β) :
    numCycles (Equiv.Perm.sumCongr p₁ p₂) = numCycles p₁ + numCycles p₂ := by
  classical
  have hsc := sameCycle_sumCongr_iff p₁ p₂
  let p := Equiv.Perm.sumCongr p₁ p₂
  let f : Quotient (orbitSetoid p₁) ⊕ Quotient (orbitSetoid p₂) → Quotient (orbitSetoid p) :=
    fun s ↦ match s with
    | Sum.inl q => Quotient.liftOn q (fun x ↦ Quotient.mk (orbitSetoid p) (Sum.inl x))
        fun x y h ↦ Quotient.sound ((hsc.1 x y).mpr h)
    | Sum.inr q => Quotient.liftOn q (fun y ↦ Quotient.mk (orbitSetoid p) (Sum.inr y))
        fun x y h ↦ Quotient.sound ((hsc.2.1 x y).mpr h)
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      cases a with
      | inl q₁ =>
        cases b with
        | inl q₂ =>
          congr 1
          refine Quotient.inductionOn₂ q₁ q₂ (fun x y h ↦ ?_) hab
          exact Quotient.sound ((hsc.1 x y).mp (Quotient.exact h))
        | inr q₂ =>
          refine Quotient.inductionOn₂ q₁ q₂ (fun x y h ↦ ?_) hab
          exact False.elim (hsc.2.2 x y (Quotient.exact h))
      | inr q₁ =>
        cases b with
        | inl q₂ =>
          refine Quotient.inductionOn₂ q₁ q₂ (fun x y h ↦ ?_) hab
          exact False.elim (hsc.2.2 y x (Quotient.exact h).symm)
        | inr q₂ =>
          congr 1
          refine Quotient.inductionOn₂ q₁ q₂ (fun x y h ↦ ?_) hab
          exact Quotient.sound ((hsc.2.1 x y).mp (Quotient.exact h))
    · intro q
      refine Quotient.inductionOn q fun d ↦ ?_
      cases d with
      | inl x => exact ⟨Sum.inl (Quotient.mk (orbitSetoid p₁) x), rfl⟩
      | inr y => exact ⟨Sum.inr (Quotient.mk (orbitSetoid p₂) y), rfl⟩
  rw [numCycles_def, numCycles_def, numCycles_def]
  have hcard := Nat.card_congr (Equiv.ofBijective f hbij)
  let inst1 : Fintype (Quotient (orbitSetoid p₁)) := Fintype.ofFinite _
  let inst2 : Fintype (Quotient (orbitSetoid p₂)) := Fintype.ofFinite _
  rw [← hcard, @Nat.card_eq_fintype_card _ (@instFintypeSum _ _ inst1 inst2),
    @Fintype.card_sum _ _ inst1 inst2, @Nat.card_eq_fintype_card _ inst1,
    @Nat.card_eq_fintype_card _ inst2]

/-- Vertex, edge, and face counts of `CombMap.disjUnion` (when `Iso` is empty). -/
theorem CombMap.disjUnion_counts (M₁ M₂ : CombMap) (h₁ : IsEmpty M₁.Iso) (h₂ : IsEmpty M₂.Iso) :
    (M₁.disjUnion M₂).numVerts = M₁.numVerts + M₂.numVerts ∧
      (M₁.disjUnion M₂).numEdges = M₁.numEdges + M₂.numEdges ∧
      (M₁.disjUnion M₂).numFaces = M₁.numFaces + M₂.numFaces := by
  have hi1 : Fintype.card M₁.Iso = 0 := Fintype.card_eq_zero
  have hi2 : Fintype.card M₂.Iso = 0 := Fintype.card_eq_zero
  have hV : (M₁.disjUnion M₂).numVerts = M₁.numVerts + M₂.numVerts := by
    change numCycles (Equiv.Perm.sumCongr M₁.σ M₂.σ) + Fintype.card Empty =
      (numCycles M₁.σ + Fintype.card M₁.Iso) + (numCycles M₂.σ + Fintype.card M₂.Iso)
    rw [numCycles_sumCongr, hi1, hi2]; simp
  have hF : (M₁.disjUnion M₂).numFaces = M₁.numFaces + M₂.numFaces := by
    have hφ : (M₁.disjUnion M₂).φ = Equiv.Perm.sumCongr M₁.φ M₂.φ := M₁.disjUnion_φ M₂
    have hnc : numCycles (M₁.disjUnion M₂).φ = numCycles (Equiv.Perm.sumCongr M₁.φ M₂.φ) :=
      congrArg numCycles hφ
    change numCycles (M₁.disjUnion M₂).φ + Fintype.card Empty =
      (numCycles M₁.φ + Fintype.card M₁.Iso) + (numCycles M₂.φ + Fintype.card M₂.Iso)
    rw [hnc, numCycles_sumCongr, hi1, hi2]; simp
  have hE : (M₁.disjUnion M₂).numEdges = M₁.numEdges + M₂.numEdges := by
    have h2 := (M₁.disjUnion M₂).two_mul_numEdges
    have h21 := M₁.two_mul_numEdges
    have h22 := M₂.two_mul_numEdges
    have hcard : Fintype.card (M₁.disjUnion M₂).Dart =
        Fintype.card M₁.Dart + Fintype.card M₂.Dart := by
      change Fintype.card (M₁.Dart ⊕ M₂.Dart) = _
      exact Fintype.card_sum
    omega
  exact ⟨hV, hE, hF⟩

/-- Replace `M.σ` by `Equiv.swap a b * M.σ` on the same darts and involution `M.α`. -/
def CombMap.swapSigma (M : CombMap) (a b : M.Dart) : CombMap where
  Dart := M.Dart
  Iso := M.Iso
  α := M.α
  σ := Equiv.swap a b * M.σ
  α_involution := M.α_involution
  α_no_fix := M.α_no_fix

/-- `φ` of `M.swapSigma a b` equals `Equiv.swap a b * M.φ`. -/
theorem CombMap.swapSigma_φ (M : CombMap) (a b : M.Dart) :
    (M.swapSigma a b).φ = Equiv.swap a b * M.φ := by
  ext x
  change (Equiv.swap a b * M.σ) (M.α x) = Equiv.swap a b (M.σ (M.α x))
  rfl

/-- `M.swapSigma a b` preserves `numEdges`. -/
theorem CombMap.swapSigma_numEdges (M : CombMap) (a b : M.Dart) :
    (M.swapSigma a b).numEdges = M.numEdges := rfl

/-- Vertex count change under `swapSigma` when `a, b` are at different vertices. -/
theorem CombMap.swapSigma_numVerts_of_not_sameCycle (M : CombMap) {a b : M.Dart}
    (h : ¬ M.σ.SameCycle a b) : (M.swapSigma a b).numVerts + 1 = M.numVerts := by
  change numCycles (Equiv.swap a b * M.σ) + Fintype.card M.Iso + 1 =
    numCycles M.σ + Fintype.card M.Iso
  have := numCycles_swap_mul_of_not_sameCycle M.σ h
  omega

/-- Vertex count change under `swapSigma` when `a, b` are distinct darts at the same vertex. -/
theorem CombMap.swapSigma_numVerts_of_sameCycle (M : CombMap) {a b : M.Dart}
    (h : M.σ.SameCycle a b) (hne : a ≠ b) : (M.swapSigma a b).numVerts = M.numVerts + 1 := by
  change numCycles (Equiv.swap a b * M.σ) + Fintype.card M.Iso =
    numCycles M.σ + Fintype.card M.Iso + 1
  have := numCycles_swap_mul_of_sameCycle M.σ h hne
  omega

/-- Face count change under `swapSigma` when `a, b` lie in different faces. -/
theorem CombMap.swapSigma_numFaces_of_not_sameCycle (M : CombMap) {a b : M.Dart}
    (h : ¬ M.φ.SameCycle a b) : (M.swapSigma a b).numFaces + 1 = M.numFaces := by
  have hnc : numCycles (M.swapSigma a b).φ = numCycles (Equiv.swap a b * M.φ) :=
    congrArg numCycles (M.swapSigma_φ a b)
  change numCycles (M.swapSigma a b).φ + Fintype.card M.Iso + 1 =
    numCycles M.φ + Fintype.card M.Iso
  rw [hnc]
  have h1 := numCycles_swap_mul_of_not_sameCycle M.φ h
  omega

/-- Face count change under `swapSigma` when `a, b` are distinct darts in the same face. -/
theorem CombMap.swapSigma_numFaces_of_sameCycle (M : CombMap) {a b : M.Dart}
    (h : M.φ.SameCycle a b) (hne : a ≠ b) : (M.swapSigma a b).numFaces = M.numFaces + 1 := by
  have hnc : numCycles (M.swapSigma a b).φ = numCycles (Equiv.swap a b * M.φ) :=
    congrArg numCycles (M.swapSigma_φ a b)
  change numCycles (M.swapSigma a b).φ + Fintype.card M.Iso =
    numCycles M.φ + Fintype.card M.Iso + 1
  rw [hnc]
  have h1 := numCycles_swap_mul_of_sameCycle M.φ h hne
  omega

/-- Merging two distinct vertices in `M` preserves connectivity between darts. -/
theorem CombMap.swapSigma_comp_of_not_sameCycle (M : CombMap) {a b : M.Dart}
    (h : ¬ M.σ.SameCycle a b) (x y : M.Dart) (hxy : M.compSetoid.r x y) :
    (M.swapSigma a b).compSetoid.r x y := by
  induction hxy with
  | rel u v huv =>
    rcases huv with hα | hσ
    · exact Relation.EqvGen.rel u v (Or.inl hα)
    · have hsc : M.σ.SameCycle u v :=
        (sameCycle_iff_exists_nat_pow M.σ u v).mpr ⟨1, by simpa using hσ⟩
      exact comp_of_sameCycle_σ (M.swapSigma a b)
        ((sameCycle_swap_mul_iff_of_not_sameCycle M.σ h u v).mpr (Or.inl hsc))
  | refl u => exact Relation.EqvGen.refl u
  | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans u v w _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Splitting a vertex in a connected planar map by `swapSigma` on distinct same-face darts yields
exactly `2` connected components separating `a` and `b`, with Euler characteristic `4`. -/
theorem CombMap.swapSigma_two_comps (M : CombMap) (hiso : IsEmpty M.Iso)
    (hconn : M.numComps = 1) (hpl : M.eulerChar = 2) {a b : M.Dart}
    (hσ : M.σ.SameCycle a b) (hφ : M.φ.SameCycle a b) (hne : a ≠ b) :
    (M.swapSigma a b).numComps = 2 ∧ (M.swapSigma a b).eulerChar = 4 ∧
      ¬ (M.swapSigma a b).compSetoid.r a b := by
  set M' := M.swapSigma a b
  have hV : M'.numVerts = M.numVerts + 1 := M.swapSigma_numVerts_of_sameCycle hσ hne
  have hE : M'.numEdges = M.numEdges := M.swapSigma_numEdges a b
  have hF : M'.numFaces = M.numFaces + 1 := M.swapSigma_numFaces_of_sameCycle hφ hne
  have hχ : M'.eulerChar = 4 := by
    have hm' : M'.eulerChar = (M'.numVerts : ℤ) - (M'.numEdges : ℤ) + (M'.numFaces : ℤ) := rfl
    have hm : M.eulerChar = (M.numVerts : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) := rfl
    omega
  have hle := M'.eulerChar_le_two_mul_numComps
  have hge2 : 2 ≤ M'.numComps := by omega
  have hall_M : ∀ x : M.Dart, M.compSetoid.r a x := by
    intro x
    have hi0 : Fintype.card M.Iso = 0 := Fintype.card_eq_zero
    have hq1 : Nat.card (Quotient M.compSetoid) = 1 := by
      have : Nat.card (Quotient M.compSetoid) + Fintype.card M.Iso = 1 := hconn
      omega
    have hsub : Subsingleton (Quotient M.compSetoid) :=
      Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact Quotient.exact (Subsingleton.elim (Quotient.mk M.compSetoid a)
      (Quotient.mk M.compSetoid x))
  have hcover : ∀ x : M.Dart, M'.compSetoid.r x a ∨ M'.compSetoid.r x b := by
    intro x
    have hstep : ∀ u v : M.Dart, M.compSetoid.r u v →
        ((M'.compSetoid.r u a ∨ M'.compSetoid.r u b) ↔
         (M'.compSetoid.r v a ∨ M'.compSetoid.r v b)) := by
      intro u v huv
      induction huv with
      | rel r s hrs =>
        rcases hrs with rfl | rfl
        · have hr : M'.compSetoid.r r (M.α r) := Relation.EqvGen.rel r (M.α r) (Or.inl rfl)
          exact ⟨fun h ↦ h.imp (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hr))
              (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hr)),
            fun h ↦ h.imp (Relation.EqvGen.trans _ _ _ hr) (Relation.EqvGen.trans _ _ _ hr)⟩
        · by_cases h1 : M.σ r = a
          · have hσ' : M'.σ r = b := by
              change (Equiv.swap a b * M.σ) r = b; simp [h1]
            have hrb : M'.compSetoid.r r b := Relation.EqvGen.rel r b (Or.inr hσ')
            have hsa : M'.compSetoid.r (M.σ r) a := by rw [h1]; exact Relation.EqvGen.refl a
            exact ⟨fun _ ↦ Or.inl hsa, fun _ ↦ Or.inr hrb⟩
          · by_cases h2 : M.σ r = b
            · have hσ' : M'.σ r = a := by
                change (Equiv.swap a b * M.σ) r = a; simp [h2]
              have hra : M'.compSetoid.r r a := Relation.EqvGen.rel r a (Or.inr hσ')
              have hsb : M'.compSetoid.r (M.σ r) b := by rw [h2]; exact Relation.EqvGen.refl b
              exact ⟨fun _ ↦ Or.inr hsb, fun _ ↦ Or.inl hra⟩
            · have hσ' : M'.σ r = M.σ r := by
                change (Equiv.swap a b * M.σ) r = M.σ r
                simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
              have hr : M'.compSetoid.r r (M.σ r) := Relation.EqvGen.rel r (M.σ r) (Or.inr hσ')
              exact ⟨fun h ↦ h.imp (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hr))
                  (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hr)),
                fun h ↦ h.imp (Relation.EqvGen.trans _ _ _ hr) (Relation.EqvGen.trans _ _ _ hr)⟩
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (hstep a x (hall_M x)).mp (Or.inl (Relation.EqvGen.refl a))
  classical
  let Q' := Quotient M'.compSetoid
  let c₁ : Q' := Quotient.mk M'.compSetoid a
  let c₂ : Q' := Quotient.mk M'.compSetoid b
  have hsub : (Finset.univ : Finset Q') ⊆ {c₁, c₂} := by
    intro q _
    refine Quotient.inductionOn q fun x ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcover x with h1 | h2
    · exact Or.inl (Quotient.sound h1)
    · exact Or.inr (Quotient.sound h2)
  have hi0 : Fintype.card M'.Iso = 0 := by
    change Fintype.card M.Iso = 0; exact Fintype.card_eq_zero
  have hQcard : Nat.card Q' = Fintype.card Q' := Nat.card_eq_fintype_card
  have hle2 : M'.numComps ≤ 2 := by
    have hc : Fintype.card Q' ≤ 2 := by
      calc Fintype.card Q' = (Finset.univ : Finset Q').card := rfl
        _ ≤ ({c₁, c₂} : Finset Q').card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    have : M'.numComps = Nat.card Q' + Fintype.card M'.Iso := rfl
    omega
  have hC2 : M'.numComps = 2 := by omega
  have hsep : ¬ M'.compSetoid.r a b := by
    intro hab
    have hc12 : c₁ = c₂ := Quotient.sound hab
    have hcard1 : Fintype.card Q' ≤ 1 := by
      calc Fintype.card Q' = (Finset.univ : Finset Q').card := rfl
        _ ≤ ({c₁, c₂} : Finset Q').card := Finset.card_le_card hsub
        _ = ({c₁} : Finset Q').card := by rw [hc12, Finset.pair_eq_singleton]
        _ = 1 := Finset.card_singleton c₁
    have : M'.numComps = Nat.card Q' + Fintype.card M'.Iso := rfl
    omega
  exact ⟨hC2, hχ, hsep⟩

/-- Subtype of darts in the connected component of `c₀` in `M`. -/
abbrev CompDart (M : CombMap) (c₀ : M.Dart) : Type :=
  {x : M.Dart // M.compSetoid.r x c₀}

/-- Restrict a combinatorial map `M` to the connected component of dart `c₀` (with empty `Iso`). -/
noncomputable def CombMap.restrictComp (M : CombMap) (c₀ : M.Dart) : CombMap := by
  classical
  exact
    { Dart := CompDart M c₀
      Iso := Empty
      α :=
        { toFun := fun x ↦ ⟨M.α x.val, Relation.EqvGen.trans _ _ _
              (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel x.val (M.α x.val)
                  (Or.inl rfl))) x.property⟩
          invFun := fun x ↦ ⟨M.α x.val, Relation.EqvGen.trans _ _ _
              (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel x.val (M.α x.val)
                  (Or.inl rfl))) x.property⟩
          left_inv := fun x ↦ Subtype.ext (M.α_involution x.val)
          right_inv := fun x ↦ Subtype.ext (M.α_involution x.val) }
      σ :=
        { toFun := fun x ↦ ⟨M.σ x.val, Relation.EqvGen.trans _ _ _
              (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel x.val (M.σ x.val)
                  (Or.inr rfl))) x.property⟩
          invFun := fun x ↦ ⟨M.σ.symm x.val, Relation.EqvGen.trans _ _ _
              (Relation.EqvGen.rel (M.σ.symm x.val) x.val (Or.inr
                  (M.σ.apply_symm_apply x.val))) x.property⟩
          left_inv := fun x ↦ Subtype.ext (M.σ.symm_apply_apply x.val)
          right_inv := fun x ↦ Subtype.ext (M.σ.apply_symm_apply x.val) }
      α_involution := fun x ↦ Subtype.ext (M.α_involution x.val)
      α_no_fix := fun x h ↦ M.α_no_fix x.val (congrArg Subtype.val h) }

/-- Underlying dart of `(M.restrictComp c₀).α x`. -/
@[simp] theorem CombMap.restrictComp_α_val (M : CombMap) (c₀ : M.Dart)
    (x : (M.restrictComp c₀).Dart) : ((M.restrictComp c₀).α x).val = M.α x.val := rfl

/-- Underlying dart of `(M.restrictComp c₀).σ x`. -/
@[simp] theorem CombMap.restrictComp_σ_val (M : CombMap) (c₀ : M.Dart)
    (x : (M.restrictComp c₀).Dart) : ((M.restrictComp c₀).σ x).val = M.σ x.val := rfl

/-- Underlying dart of `(M.restrictComp c₀).φ x`. -/
@[simp] theorem CombMap.restrictComp_φ_val (M : CombMap) (c₀ : M.Dart)
    (x : (M.restrictComp c₀).Dart) : ((M.restrictComp c₀).φ x).val = M.φ x.val := rfl

/-- `M.restrictComp c₀` has empty `Iso`. -/
theorem CombMap.restrictComp_isEmpty_iso (M : CombMap) (c₀ : M.Dart) :
    IsEmpty (M.restrictComp c₀).Iso :=
  inferInstanceAs (IsEmpty Empty)

/-- `M.restrictComp c₀` is connected (`numComps = 1`). -/
theorem CombMap.restrictComp_numComps (M : CombMap) (c₀ : M.Dart) :
    (M.restrictComp c₀).numComps = 1 := by
  have hall : ∀ (x y : (M.restrictComp c₀).Dart), (M.restrictComp c₀).compSetoid.r x y := by
    intro x y
    have hxy : M.compSetoid.r x.val y.val :=
      Relation.EqvGen.trans _ _ _ x.property (Relation.EqvGen.symm _ _ y.property)
    have hgen : ∀ u v : M.Dart, M.compSetoid.r u v →
        ∀ (hu : M.compSetoid.r u c₀) (hv : M.compSetoid.r v c₀),
          (M.restrictComp c₀).compSetoid.r (⟨u, hu⟩ : (M.restrictComp c₀).Dart)
            (⟨v, hv⟩ : (M.restrictComp c₀).Dart) := by
      intro u v huv
      induction huv with
      | rel r s hrs =>
        intro hr hs
        rcases hrs with rfl | rfl
        · let a : (M.restrictComp c₀).Dart := ⟨r, hr⟩
          let b : (M.restrictComp c₀).Dart := ⟨M.α r, hs⟩
          exact Relation.EqvGen.rel a b (Or.inl (Subtype.ext rfl))
        · let a : (M.restrictComp c₀).Dart := ⟨r, hr⟩
          let b : (M.restrictComp c₀).Dart := ⟨M.σ r, hs⟩
          exact Relation.EqvGen.rel a b (Or.inr (Subtype.ext rfl))
      | refl u => intro hu hu'; exact Relation.EqvGen.refl _
      | symm u v _ ih => intro hu hv; exact Relation.EqvGen.symm _ _ (ih hv hu)
      | trans u v w _ hvw ih1 ih2 =>
        intro hu hw
        have hv : M.compSetoid.r v c₀ := Relation.EqvGen.trans _ _ _ hvw hw
        exact Relation.EqvGen.trans _ _ _ (ih1 hu hv) (ih2 hv hw)
    exact hgen x.val y.val hxy x.property y.property
  have hsub : Subsingleton (Quotient (M.restrictComp c₀).compSetoid) :=
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun x y ↦ Quotient.sound (hall x y)⟩
  have hne : Nonempty (Quotient (M.restrictComp c₀).compSetoid) :=
    ⟨Quotient.mk _ (⟨c₀, Relation.EqvGen.refl c₀⟩ : (M.restrictComp c₀).Dart)⟩
  change Nat.card (Quotient (M.restrictComp c₀).compSetoid) + Fintype.card Empty = 1
  rw [Nat.card_unique, Fintype.card_empty]

/-- Face cycle relation on `M.restrictComp c₀` matches `M.φ.SameCycle`. -/
theorem CombMap.restrictComp_φ_sameCycle (M : CombMap) (c₀ : M.Dart)
    (x y : (M.restrictComp c₀).Dart) :
    (M.restrictComp c₀).φ.SameCycle x y ↔ M.φ.SameCycle x.val y.val := by
  have hpow : ∀ (k : ℕ) (z : (M.restrictComp c₀).Dart),
      (((M.restrictComp c₀).φ ^ k) z).val = (M.φ ^ k) z.val := by
    intro k z
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, CombMap.restrictComp_φ_val, ih,
        pow_succ', Equiv.Perm.mul_apply]
  rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [← hpow, hk]⟩
  · rintro ⟨k, hk⟩; exact ⟨k, Subtype.ext (by rw [hpow, hk])⟩

/-- If `M` has empty `Iso`, `numComps = 2`, `eulerChar = 4`, and `c₁, c₂` lie in different
components, then both `M.restrictComp c₁` and `M.restrictComp c₂` have `eulerChar = 2`. -/
theorem CombMap.restrictComp_eulerChar_of_two_comps (M : CombMap) (hiso : IsEmpty M.Iso)
    (hC : M.numComps = 2) (hχ : M.eulerChar = 4) {c₁ c₂ : M.Dart}
    (hsep : ¬ M.compSetoid.r c₁ c₂) :
    (M.restrictComp c₁).eulerChar = 2 ∧ (M.restrictComp c₂).eulerChar = 2 ∧
      (∀ x : M.Dart, M.compSetoid.r x c₁ ∨ M.compSetoid.r x c₂) := by
  classical
  let Q := Quotient M.compSetoid
  have hi0 : Fintype.card M.Iso = 0 := Fintype.card_eq_zero
  have hQ2 : Fintype.card Q = 2 := by
    have : Nat.card Q + Fintype.card M.Iso = 2 := hC
    rw [Nat.card_eq_fintype_card] at this
    omega
  let q₁ : Q := Quotient.mk M.compSetoid c₁
  let q₂ : Q := Quotient.mk M.compSetoid c₂
  have hqne : q₁ ≠ q₂ := fun h ↦ hsep (Quotient.exact h)
  have hpair : ({q₁, q₂} : Finset Q) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hqne, hQ2]
  have hcover : ∀ x : M.Dart, M.compSetoid.r x c₁ ∨ M.compSetoid.r x c₂ := by
    intro x
    have hx : Quotient.mk M.compSetoid x ∈ ({q₁, q₂} : Finset Q) := by
      rw [hpair]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · exact Or.inl (Quotient.exact h)
    · exact Or.inr (Quotient.exact h)
  set M₁ := M.restrictComp c₁
  set M₂ := M.restrictComp c₂
  let e : M.Dart ≃ M₁.Dart ⊕ M₂.Dart :=
    { toFun := fun x ↦ if hx : M.compSetoid.r x c₁ then Sum.inl ⟨x, hx⟩
        else Sum.inr ⟨x, (hcover x).resolve_left hx⟩
      invFun := fun s ↦ match s with | Sum.inl x => x.val | Sum.inr x => x.val
      left_inv := fun x ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        cases s with
        | inl x =>
          dsimp only
          simp only [x.property, ↓reduceDIte]
          rfl
        | inr x =>
          have hnot : ¬ M.compSetoid.r x.val c₁ := fun h ↦
            hsep (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) x.property)
          dsimp only
          simp only [hnot, ↓reduceDIte]
          rfl }
  have hσ_eq : M.σ = e.trans ((Equiv.Perm.sumCongr M₁.σ M₂.σ).trans e.symm) := by
    ext x
    change M.σ x = e.symm ((Equiv.Perm.sumCongr M₁.σ M₂.σ) (e x))
    by_cases h1 : M.compSetoid.r x c₁
    · have he : e x = Sum.inl ⟨x, h1⟩ := by simp only [e, Equiv.coe_fn_mk, h1, ↓reduceDIte]
      rw [he]; rfl
    · have he : e x = Sum.inr ⟨x, (hcover x).resolve_left h1⟩ := by
        simp only [e, Equiv.coe_fn_mk, h1, ↓reduceDIte]
      rw [he]; rfl
  have hφ_eq : M.φ = e.trans ((Equiv.Perm.sumCongr M₁.φ M₂.φ).trans e.symm) := by
    ext x
    change M.φ x = e.symm ((Equiv.Perm.sumCongr M₁.φ M₂.φ) (e x))
    by_cases h1 : M.compSetoid.r x c₁
    · have he : e x = Sum.inl ⟨x, h1⟩ := by simp only [e, Equiv.coe_fn_mk, h1, ↓reduceDIte]
      rw [he]; rfl
    · have he : e x = Sum.inr ⟨x, (hcover x).resolve_left h1⟩ := by
        simp only [e, Equiv.coe_fn_mk, h1, ↓reduceDIte]
      rw [he]; rfl
  have hV : M.numVerts = M₁.numVerts + M₂.numVerts := by
    change numCycles M.σ + Fintype.card M.Iso =
      (numCycles M₁.σ + Fintype.card Empty) + (numCycles M₂.σ + Fintype.card Empty)
    rw [hσ_eq, numCycles_conj, numCycles_sumCongr, hi0]; simp
  have hF : M.numFaces = M₁.numFaces + M₂.numFaces := by
    change numCycles M.φ + Fintype.card M.Iso =
      (numCycles M₁.φ + Fintype.card Empty) + (numCycles M₂.φ + Fintype.card Empty)
    rw [hφ_eq, numCycles_conj, numCycles_sumCongr, hi0]; simp
  have hE : M.numEdges = M₁.numEdges + M₂.numEdges := by
    have h2 := M.two_mul_numEdges
    have h21 := M₁.two_mul_numEdges
    have h22 := M₂.two_mul_numEdges
    have hcard : Fintype.card M.Dart = Fintype.card M₁.Dart + Fintype.card M₂.Dart := by
      rw [Fintype.card_congr e, Fintype.card_sum]
    omega
  have hsum : M₁.eulerChar + M₂.eulerChar = 4 := by
    have h1 : M₁.eulerChar = (M₁.numVerts : ℤ) - (M₁.numEdges : ℤ) + (M₁.numFaces : ℤ) := rfl
    have h2 : M₂.eulerChar = (M₂.numVerts : ℤ) - (M₂.numEdges : ℤ) + (M₂.numFaces : ℤ) := rfl
    have hm : M.eulerChar = (M.numVerts : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) := rfl
    omega
  have hle1 := M₁.eulerChar_le_two_mul_numComps
  have hle2 := M₂.eulerChar_le_two_mul_numComps
  rw [M.restrictComp_numComps c₁] at hle1
  rw [M.restrictComp_numComps c₂] at hle2
  exact ⟨by omega, by omega, hcover⟩

end CombMapConstructors

section DeleteEdgeAction

/-- Underlying dart of `(M.deleteEdge d).α x`. -/
@[simp] theorem deleteEdge_α_val (M : CombMap) (d : M.Dart) (x : (M.deleteEdge d).Dart) :
    ((M.deleteEdge d).α x).val.val = M.α x.val.val := rfl

private def delEquiv (M : CombMap) (d : M.Dart) :
    (M.deleteEdge d).Dart ≃ {x : {y : M.Dart // y ≠ d} // x ≠ ⟨M.α d, M.α_no_fix d⟩} :=
  Equiv.subtypeEquivRight fun _ ↦
    ⟨fun h heq ↦ h (congrArg Subtype.val heq), fun h heq ↦ h (Subtype.ext heq)⟩

/-- Underlying dart of `(M.deleteEdge d).σ x`. -/
theorem deleteEdge_σ_val (M : CombMap) (d : M.Dart) (x : (M.deleteEdge d).Dart) :
    ((M.deleteEdge d).σ x).val.val =
      let s₁ := if M.σ x.val.val = d then M.σ d else M.σ x.val.val
      if s₁ = M.α d then (if M.σ (M.α d) = d then M.σ d else M.σ (M.α d)) else s₁ := by
  let σ₁ := puncturePerm M.σ d
  let ad : {y : M.Dart // y ≠ d} := ⟨M.α d, M.α_no_fix d⟩
  change ((puncturePerm σ₁ ad) (delEquiv M d x)).val.val = _
  have hdel : (delEquiv M d x).val = x.val := rfl
  rw [puncturePerm_val_apply, hdel]
  by_cases h : σ₁ x.val = ad
  · have hval : (if M.σ x.val.val = d then M.σ d else M.σ x.val.val) = M.α d := by
      have := congrArg Subtype.val h
      rwa [puncturePerm_val_apply] at this
    simp only [h, ↓reduceIte, hval]
    rw [puncturePerm_val_apply]
  · have hval : (if M.σ x.val.val = d then M.σ d else M.σ x.val.val) ≠ M.α d := by
      intro heq; apply h; apply Subtype.ext; rw [puncturePerm_val_apply]; exact heq
    simp only [h, ↓reduceIte, hval]
    rw [puncturePerm_val_apply]

private lemma deleteEdge_φ_eq_puncture_aux (M : CombMap) (d : M.Dart) :
    let ψ := M.φ * Equiv.swap d (M.α d)
    let ψ₁ := puncturePerm ψ d
    let ad : {y : M.Dart // y ≠ d} := ⟨M.α d, M.α_no_fix d⟩
    (M.deleteEdge d).φ =
      (delEquiv M d).trans ((puncturePerm ψ₁ ad).trans (delEquiv M d).symm) := by
  intro ψ ψ₁ ad
  ext x
  have hψd : ψ d = M.σ d := by
    simp [ψ, CombMap.φ_apply, Equiv.Perm.mul_apply, M.α_involution]
  have hψad : ψ (M.α d) = M.σ (M.α d) := by
    simp [ψ, CombMap.φ_apply, Equiv.Perm.mul_apply]
  have hψx : ψ x.val.val = M.σ (M.α x.val.val) := by
    simp [ψ, CombMap.φ_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne x.val.property
        x.property]
  have hαx_ne_d : M.α x.val.val ≠ d := fun h ↦ x.property (by
    have h' := congrArg M.α h; rwa [M.α_involution] at h')
  have hαx_ne_ad : M.α x.val.val ≠ M.α d := fun h ↦ x.val.property (M.α.injective h)
  apply Subtype.ext
  apply Subtype.ext
  change ((puncturePerm (puncturePerm M.σ d) ad)
      ⟨⟨M.α x.val.val, hαx_ne_d⟩, fun h ↦ hαx_ne_ad (congrArg Subtype.val h)⟩).val.val =
    ((puncturePerm ψ₁ ad) ⟨x.val, fun h ↦ x.property (congrArg Subtype.val h)⟩).val.val
  rw [puncturePerm_val_apply, puncturePerm_val_apply]
  have hL : puncturePerm M.σ d ⟨M.α x.val.val, hαx_ne_d⟩ = ψ₁ x.val := by
    apply Subtype.ext
    rw [puncturePerm_val_apply, puncturePerm_val_apply, hψx, hψd]
  rw [hL]
  by_cases h : ψ₁ x.val = ad
  · simp only [h, ↓reduceIte]
    rw [puncturePerm_val_apply, puncturePerm_val_apply]
    dsimp only [ad]
    rw [hψad, hψd]
  · simp only [h, ↓reduceIte]

/-- Explicit dart-level formula for `(M.deleteEdge d).φ`. -/
theorem deleteEdge_φ_val (M : CombMap) (d : M.Dart) (x : (M.deleteEdge d).Dart) :
    ((M.deleteEdge d).φ x).val.val =
      let p₁ := if M.φ x.val.val = d then M.φ (M.α d) else M.φ x.val.val
      if p₁ = M.α d then (if M.φ d = d then M.φ (M.α d) else M.φ d) else p₁ := by
  have hφ := congrArg (fun f ↦ (f x).val.val) (deleteEdge_φ_eq_puncture_aux M d)
  rw [hφ]
  let ψ := M.φ * Equiv.swap d (M.α d)
  let ψ₁ := puncturePerm ψ d
  let ad : {y : M.Dart // y ≠ d} := ⟨M.α d, M.α_no_fix d⟩
  have hψd : ψ d = M.φ (M.α d) := by simp [ψ, Equiv.Perm.mul_apply]
  have hψad : ψ (M.α d) = M.φ d := by simp [ψ, Equiv.Perm.mul_apply]
  have hψx : ψ x.val.val = M.φ x.val.val := by
    simp [ψ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne x.val.property x.property]
  change ((puncturePerm ψ₁ ad) (delEquiv M d x)).val.val = _
  have hdel : (delEquiv M d x).val = x.val := rfl
  rw [puncturePerm_val_apply, hdel]
  by_cases h : ψ₁ x.val = ad
  · have hval : (if M.φ x.val.val = d then M.φ (M.α d) else M.φ x.val.val) = M.α d := by
      have := congrArg Subtype.val h
      rwa [puncturePerm_val_apply, hψx, hψd] at this
    simp only [h, ↓reduceIte, hval]
    rw [puncturePerm_val_apply, hψad, hψd]
  · have hval : (if M.φ x.val.val = d then M.φ (M.α d) else M.φ x.val.val) ≠ M.α d := by
      intro heq; apply h; apply Subtype.ext; rw [puncturePerm_val_apply, hψx, hψd]; exact heq
    simp only [h, ↓reduceIte, hval]
    rw [puncturePerm_val_apply, hψx, hψd]

/-- `(M.deleteEdge d).φ x` agrees with `M.φ x` when `M.φ x ∉ {d, M.α d}`. -/
theorem deleteEdge_φ_eq_of_ne (M : CombMap) (d : M.Dart) (x : (M.deleteEdge d).Dart)
    (h1 : M.φ x.val.val ≠ d) (h2 : M.φ x.val.val ≠ M.α d) :
    ((M.deleteEdge d).φ x).val.val = M.φ x.val.val := by
  rw [deleteEdge_φ_val]
  simp only [h1, h2, ↓reduceIte]

/-- `(M.deleteEdge d).φ x` equals `M.φ (M.α d)` when `M.φ x = d` and `M.φ (M.α d) ≠ M.α d`. -/
theorem deleteEdge_φ_of_eq_d (M : CombMap) (d : M.Dart) (x : (M.deleteEdge d).Dart)
    (h1 : M.φ x.val.val = d) (h2 : M.φ (M.α d) ≠ M.α d) :
    ((M.deleteEdge d).φ x).val.val = M.φ (M.α d) := by
  rw [deleteEdge_φ_val]
  simp only [h1, h2, ↓reduceIte]

/-- `(M.deleteEdge d).φ x` equals `M.φ d` when `M.φ x = M.α d` and `M.φ d ≠ d`. -/
theorem deleteEdge_φ_of_eq_ad (M : CombMap) (d : M.Dart) (x : (M.deleteEdge d).Dart)
    (h1 : M.φ x.val.val = M.α d) (h2 : M.φ d ≠ d) :
    ((M.deleteEdge d).φ x).val.val = M.φ d := by
  rw [deleteEdge_φ_val]
  simp only [h1, M.α_no_fix d, h2, ↓reduceIte]

/-- Cycle relation for `(M.deleteEdge d).φ` in terms of `M.φ * Equiv.swap d (M.α d)`. -/
theorem deleteEdge_φ_sameCycle_iff (M : CombMap) (d : M.Dart) (x y : (M.deleteEdge d).Dart) :
    (M.deleteEdge d).φ.SameCycle x y ↔
        (M.φ * Equiv.swap d (M.α d)).SameCycle x.val.val y.val.val := by
  let ψ := M.φ * Equiv.swap d (M.α d)
  let ψ₁ := puncturePerm ψ d
  let ad : {y : M.Dart // y ≠ d} := ⟨M.α d, M.α_no_fix d⟩
  let e := delEquiv M d
  have hpow : ∀ (k : ℕ) (z : (M.deleteEdge d).Dart),
      ((M.deleteEdge d).φ ^ k) z = e.symm (((puncturePerm ψ₁ ad) ^ k) (e z)) := by
    intro k
    induction k with
    | zero => intro z; simp [e]
    | succ k ih =>
      intro z
      rw [pow_succ', Equiv.Perm.mul_apply, ih, deleteEdge_φ_eq_puncture_aux M d,
        pow_succ', Equiv.Perm.mul_apply]
      simp [e, ψ₁, ψ, ad]
  have h1 : (M.deleteEdge d).φ.SameCycle x y ↔ (puncturePerm ψ₁ ad).SameCycle (e x) (e y) := by
    rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, e.symm.injective (by rw [← hpow, hk, e.symm_apply_apply])⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hpow, hk, e.symm_apply_apply]⟩
  rw [h1, sameCycle_puncturePerm_iff, sameCycle_puncturePerm_iff]
  rfl

/-- Deleting an edge decreases the dart count by `2`. -/
theorem deleteEdge_card_dart (M : CombMap) (d : M.Dart) :
    Fintype.card (M.deleteEdge d).Dart + 2 = Fintype.card M.Dart := by
  have h1 := M.two_mul_numEdges
  have h2 := (M.deleteEdge d).two_mul_numEdges
  have h3 := M.deleteEdge_numEdges d
  omega

/-- `IsEmpty (M.deleteEdge d).Iso` when `M` has empty `Iso` and neither endpoint becomes
isolated. -/
theorem deleteEdge_isEmpty_iso (M : CombMap) (d : M.Dart) (hiso : IsEmpty M.Iso)
    (hd : M.σ d ≠ d) (had : M.σ (M.α d) ≠ M.α d)
    (h2 : ¬ (M.σ (M.α d) = d ∧ M.σ d = M.α d)) : IsEmpty (M.deleteEdge d).Iso := by
  let σ₁ := puncturePerm M.σ d
  let ad : {y : M.Dart // y ≠ d} := ⟨M.α d, M.α_no_fix d⟩
  have hfix2 : σ₁ ad ≠ ad := by
    intro heq
    have hval := congrArg Subtype.val heq
    rw [puncturePerm_val_apply] at hval
    by_cases h : M.σ (M.α d) = d
    · simp only [ad, h, ↓reduceIte] at hval
      exact h2 ⟨h, hval⟩
    · simp only [ad, h, ↓reduceIte] at hval
      exact had hval
  refine ⟨fun s ↦ ?_⟩
  rcases s with i | (u | v)
  · exact hiso.false i
  · have h : isFixUnit M.σ d = Empty := ite_eq_right_iff.mpr fun heq ↦ False.elim (hd heq)
    exact Empty.elim (cast h u)
  · have h : isFixUnit σ₁ ad = Empty := ite_eq_right_iff.mpr fun heq ↦ False.elim (hfix2 heq)
    exact Empty.elim (cast h v)

/-- When `M.σ (M.α d) = M.α d` (a spur) and `M.σ d ≠ d`, deleting `d` creates exactly `1` isolated
vertex. -/
theorem deleteEdge_card_iso_of_spur (M : CombMap) (d : M.Dart) (hiso : IsEmpty M.Iso)
    (hd : M.σ d ≠ d) (had : M.σ (M.α d) = M.α d) :
    Fintype.card (M.deleteEdge d).Iso = 1 := by
  let σ₁ := puncturePerm M.σ d
  let ad : {y : M.Dart // y ≠ d} := ⟨M.α d, M.α_no_fix d⟩
  have hfix2 : σ₁ ad = ad := by
    apply Subtype.ext
    rw [puncturePerm_val_apply]
    simp [ad, had, M.α_no_fix d]
  have he1 : IsEmpty (isFixUnit M.σ d) :=
    ⟨fun u ↦ Empty.elim (cast (ite_eq_right_iff.mpr fun heq ↦ False.elim (hd heq)) u)⟩
  have heq2 : isFixUnit σ₁ ad ≃ Unit :=
    Equiv.cast (ite_eq_left_iff.mpr fun hne ↦ False.elim (hne hfix2))
  change Fintype.card (M.Iso ⊕ isFixUnit M.σ d ⊕ isFixUnit σ₁ ad) = 1
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_eq_zero,
    @Fintype.card_eq_zero _ _ he1, Fintype.card_congr heq2, Fintype.card_unit]

end DeleteEdgeAction

section BasicMaps

private lemma numComps_eq_one_of_all (M : CombMap) (hiso : IsEmpty M.Iso) (c₀ : M.Dart)
    (hall : ∀ x : M.Dart, M.compSetoid.r x c₀) : M.numComps = 1 := by
  have hsub : Subsingleton (Quotient M.compSetoid) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦
      Quotient.sound (Relation.EqvGen.trans _ _ _ (hall x) (Relation.EqvGen.symm _ _ (hall y)))⟩
  have hne : Nonempty (Quotient M.compSetoid) := ⟨Quotient.mk _ c₀⟩
  have hi0 : Fintype.card M.Iso = 0 := Fintype.card_eq_zero
  change Nat.card (Quotient M.compSetoid) + Fintype.card M.Iso = 1
  rw [Nat.card_unique, hi0]

/-- In a connected combinatorial map with no isolated vertices, every pair of darts lies in the
same `compSetoid` class. -/
theorem compSetoid_all (M : CombMap) (hiso : IsEmpty M.Iso) (hconn : M.numComps = 1)
    (x y : M.Dart) : M.compSetoid.r x y := by
  have hi0 : Fintype.card M.Iso = 0 := Fintype.card_eq_zero
  have hq1 : Nat.card (Quotient M.compSetoid) = 1 := by
    have : Nat.card (Quotient M.compSetoid) + Fintype.card M.Iso = 1 := hconn
    omega
  have hsub : Subsingleton (Quotient M.compSetoid) :=
    Finite.card_le_one_iff_subsingleton.mp (by omega)
  exact Quotient.exact (Subsingleton.elim (Quotient.mk M.compSetoid x)
    (Quotient.mk M.compSetoid y))

/-- Cyclic successor permutation on `Fin m` for `0 < m`. -/
def nextFin {m : ℕ} (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun i := ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
  invFun i := ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    rcases Nat.lt_or_ge (i.val + 1) m with h | h
    · rw [Nat.mod_eq_of_lt h, show i.val + 1 + m - 1 = i.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have hi : i.val + 1 = m := by omega
      rw [hi, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  right_inv i := by
    apply Fin.ext; dsimp only
    rcases Nat.eq_zero_or_pos i.val with h0 | hpos
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (show m - 1 < m by omega),
        show m - 1 + 1 = m by omega, Nat.mod_self]
    · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show i.val - 1 < m by omega),
        show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]

/-- Iterating `nextFin hm` adds `k` modulo `m`. -/
theorem nextFin_pow {m : ℕ} (hm : 0 < m) (k : ℕ) (i : Fin m) :
    ((nextFin hm ^ k) i).val = (i.val + k) % m := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (((nextFin hm ^ k) i).val + 1) % m = (i.val + (k + 1)) % m
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

/-- Planar `m`-gon combinatorial map (`2m` darts `Fin m × Bool`, two faces, `m` vertices). -/
abbrev CombMap.polygon (m : ℕ) (hm : 0 < m) : CombMap :=
  let α : Equiv.Perm (Fin m × Bool) :=
    { toFun := fun x ↦ (x.1, !x.2)
      invFun := fun x ↦ (x.1, !x.2)
      left_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl
      right_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl }
  let φt : Equiv.Perm (Fin m × Bool) :=
    { toFun := fun x ↦ if x.2 then (nextFin hm x.1, true) else ((nextFin hm).symm x.1, false)
      invFun := fun x ↦ if x.2 then ((nextFin hm).symm x.1, true) else (nextFin hm x.1, false)
      left_inv := fun ⟨_, b⟩ ↦ by cases b <;> simp
      right_inv := fun ⟨_, b⟩ ↦ by cases b <;> simp }
  { Dart := Fin m × Bool
    Iso := Empty
    α := α
    σ := φt * α
    α_involution := fun ⟨_, b⟩ ↦ by cases b <;> rfl
    α_no_fix := fun ⟨_, b⟩ h ↦ by cases b <;> simp [α] at h }

/-- `CombMap.polygon` has empty `Iso`. -/
theorem CombMap.polygon_isEmpty_iso (m : ℕ) (hm : 0 < m) :
    IsEmpty (CombMap.polygon m hm).Iso :=
  inferInstanceAs (IsEmpty Empty)

/-- Face permutation action on `CombMap.polygon`. -/
theorem CombMap.polygon_φ_apply (m : ℕ) (hm : 0 < m) (x : Fin m × Bool) :
    (CombMap.polygon m hm).φ x =
      if x.2 then (nextFin hm x.1, true) else ((nextFin hm).symm x.1, false) := by
  rcases x with ⟨i, b⟩
  cases b <;> rfl

/-- Powers of `(CombMap.polygon m hm).φ` on `true`-darts. -/
theorem CombMap.polygon_φ_pow_true (m : ℕ) (hm : 0 < m) (k : ℕ) (i : Fin m) :
    ((CombMap.polygon m hm).φ ^ k) (i, true) = ((nextFin hm ^ k) i, true) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, CombMap.polygon_φ_apply]
    simp [pow_succ', Equiv.Perm.mul_apply]

/-- Two darts in `CombMap.polygon` lie in the same face iff their `Bool` coordinates agree. -/
theorem CombMap.polygon_φ_sameCycle_iff (m : ℕ) (hm : 0 < m) (x y : Fin m × Bool) :
    (CombMap.polygon m hm).φ.SameCycle x y ↔ x.2 = y.2 := by
  have hpowF : ∀ (k : ℕ) (i : Fin m),
      ((CombMap.polygon m hm).φ ^ k) (i, false) = (((nextFin hm).symm ^ k) i, false) := by
    intro k i
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, CombMap.polygon_φ_apply,
        pow_succ', Equiv.Perm.mul_apply]; rfl
  rcases x with ⟨i, b₁⟩; rcases y with ⟨j, b₂⟩
  rw [sameCycle_iff_exists_nat_pow]
  cases b₁ <;> cases b₂
  · simp only [iff_true]
    refine ⟨(i.val + m - j.val) % m, ?_⟩
    rw [hpowF]
    congr 1
    apply (nextFin hm ^ ((i.val + m - j.val) % m)).injective
    rw [← Equiv.Perm.mul_apply, show (nextFin hm).symm = (nextFin hm)⁻¹ from rfl, inv_pow,
      mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
    apply Fin.ext
    rw [nextFin_pow, Nat.add_mod_mod, show j.val + (i.val + m - j.val) = i.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · simp only [Bool.false_eq_true, iff_false, not_exists]
    intro k hk; rw [hpowF] at hk; cases hk
  · simp only [Bool.true_eq_false, iff_false, not_exists]
    intro k hk; rw [CombMap.polygon_φ_pow_true] at hk; cases hk
  · simp only [iff_true]
    refine ⟨(j.val + m - i.val) % m, ?_⟩
    rw [CombMap.polygon_φ_pow_true]
    congr 1; apply Fin.ext
    rw [nextFin_pow, Nat.add_mod_mod, show i.val + (j.val + m - i.val) = j.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- Connectivity, planarity, and exterior cycle length of `CombMap.polygon`. -/
theorem CombMap.polygon_invariants (m : ℕ) (hm : 0 < m) :
    (CombMap.polygon m hm).numComps = 1 ∧ (CombMap.polygon m hm).eulerChar = 2 ∧
      cycleLen (CombMap.polygon m hm).φ (⟨0, hm⟩, true) = m := by
  let M := CombMap.polygon m hm
  have hσ_sc : ∀ x y : Fin m × Bool,
      M.σ.SameCycle x y ↔
        (if x.2 then (nextFin hm).symm x.1 else x.1) =
        (if y.2 then (nextFin hm).symm y.1 else y.1) := by
    intro x y
    rw [sameCycle_iff_exists_nat_pow]
    constructor
    · rintro ⟨k, hk⟩
      rw [← hk]; clear hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases h : ((M.σ ^ k) x) with ⟨i, b⟩
        rw [h] at ih
        cases b
        · rw [ih]; change i = (nextFin hm).symm (nextFin hm i); rw [Equiv.symm_apply_apply]
        · exact ih
    · intro heq
      rcases x with ⟨i, b₁⟩; rcases y with ⟨j, b₂⟩
      cases b₁ <;> cases b₂
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq; exact ⟨0, by simp [heq]⟩
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq
        refine ⟨1, ?_⟩; change (nextFin hm i, true) = (j, true)
        congr 1; rw [heq, Equiv.apply_symm_apply]
      · simp only [↓reduceIte, Bool.false_eq_true] at heq
        refine ⟨1, ?_⟩; change ((nextFin hm).symm i, false) = (j, false)
        exact Prod.ext heq rfl
      · simp only [↓reduceIte] at heq; exact ⟨0, by simp [(nextFin hm).symm.injective heq]⟩
  have hF : M.numFaces = 2 := by
    let f : Quotient (orbitSetoid M.φ) → Bool :=
      Quotient.lift (fun d : Fin m × Bool ↦ d.2)
        fun x y h ↦ (CombMap.polygon_φ_sameCycle_iff m hm x y).mp h
    have hbij : Function.Bijective f :=
      ⟨fun a b hab ↦ Quotient.inductionOn₂ a b
          (fun x y h ↦ Quotient.sound ((CombMap.polygon_φ_sameCycle_iff m hm x y).mpr h)) hab,
        fun b ↦ ⟨Quotient.mk _ (⟨0, hm⟩, b), rfl⟩⟩
    change numCycles M.φ + Fintype.card Empty = 2
    rw [numCycles_def, Nat.card_congr (Equiv.ofBijective f hbij), Fintype.card_empty, add_zero]
    simp
  have hV : M.numVerts = m := by
    let g : Quotient (orbitSetoid M.σ) → Fin m :=
      Quotient.lift (fun d : Fin m × Bool ↦ if d.2 then (nextFin hm).symm d.1 else d.1)
        fun x y h ↦ (hσ_sc x y).mp h
    have hbij : Function.Bijective g :=
      ⟨fun a b hab ↦ Quotient.inductionOn₂ a b
          (fun x y h ↦ Quotient.sound ((hσ_sc x y).mpr h)) hab,
        fun i ↦ ⟨Quotient.mk _ (i, false), rfl⟩⟩
    change numCycles M.σ + Fintype.card Empty = m
    rw [numCycles_def, Nat.card_congr (Equiv.ofBijective g hbij), Fintype.card_empty, add_zero]
    simp
  have hE : M.numEdges = m := by
    have h2 := M.two_mul_numEdges
    have hc : Fintype.card M.Dart = 2 * m := by
      change Fintype.card (Fin m × Bool) = 2 * m
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
    omega
  have hconn : M.numComps = 1 := by
    refine numComps_eq_one_of_all M (CombMap.polygon_isEmpty_iso m hm) (⟨0, hm⟩, true) fun d ↦ ?_
    rcases d with ⟨i, b⟩
    have hT : M.compSetoid.r (i, true) (⟨0, hm⟩, true) :=
      comp_of_sameCycle_φ M ((CombMap.polygon_φ_sameCycle_iff m hm _ _).mpr rfl)
    cases b
    · exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel (i, false) (i, true) (Or.inl rfl)) hT
    · exact hT
  have hpl : M.eulerChar = 2 := by
    change (M.numVerts : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) = 2
    omega
  have hlen : cycleLen M.φ (⟨0, hm⟩, true) = m := by
    have hpow0 : ∀ k, (M.φ ^ k) (⟨0, hm⟩, true) = (⟨k % m, Nat.mod_lt k hm⟩, true) := by
      intro k
      rw [CombMap.polygon_φ_pow_true]
      congr 1; apply Fin.ext; rw [nextFin_pow]; simp
    have hle : cycleLen M.φ (⟨0, hm⟩, true) ≤ m := by
      by_contra hgt
      refine cycleLen_minimal M.φ (⟨0, hm⟩, true) hm (by omega) ?_
      rw [hpow0 m]
      exact Prod.ext (Fin.ext (Nat.mod_self m)) rfl
    have hge : m ≤ cycleLen M.φ (⟨0, hm⟩, true) := by
      by_contra hlt
      have h1 := pow_cycleLen M.φ (⟨0, hm⟩, true)
      rw [hpow0] at h1
      have h2 : cycleLen M.φ (⟨0, hm⟩, true) % m = 0 := congrArg (fun z : Fin m × Bool ↦ z.1.val) h1
      rw [Nat.mod_eq_of_lt (by omega)] at h2
      have hpos := cycleLen_pos M.φ (⟨0, hm⟩, true)
      omega
    omega
  exact ⟨hconn, hpl, hlen⟩

/-- Single-edge planar map (`2` darts `Bool`, `2` vertices, `1` edge, `1` face). -/
abbrev CombMap.singleEdgeMap : CombMap :=
  { Dart := Bool
    Iso := Empty
    α := Equiv.swap false true
    σ := 1
    α_involution := fun b ↦ by cases b <;> simp
    α_no_fix := fun b h ↦ by cases b <;> simp at h }

/-- Properties of `CombMap.singleEdgeMap`. -/
theorem CombMap.singleEdgeMap_invariants :
    IsEmpty CombMap.singleEdgeMap.Iso ∧ CombMap.singleEdgeMap.numComps = 1 ∧
      CombMap.singleEdgeMap.eulerChar = 2 ∧ CombMap.singleEdgeMap.φ = Equiv.swap false true ∧
      (∀ x y : Bool, CombMap.singleEdgeMap.φ.SameCycle x y) ∧
      cycleLen CombMap.singleEdgeMap.φ true = 2 := by
  let M := CombMap.singleEdgeMap
  have hφ : M.φ = Equiv.swap false true := by ext b; rfl
  have hsc : ∀ x y : Bool, M.φ.SameCycle x y := by
    intro x y; rw [sameCycle_iff_exists_nat_pow, hφ]
    cases x <;> cases y
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, rfl⟩
  have hF : M.numFaces = 1 := by
    have hsub : Subsingleton (Quotient (orbitSetoid M.φ)) :=
      ⟨fun x y ↦ Quotient.inductionOn₂ x y fun u v ↦ Quotient.sound (hsc u v)⟩
    have hne : Nonempty (Quotient (orbitSetoid M.φ)) := ⟨Quotient.mk _ true⟩
    change numCycles M.φ + Fintype.card Empty = 1
    rw [numCycles_def, Nat.card_unique, Fintype.card_empty]
  have hV : M.numVerts = 2 := by
    have hσ : ∀ x y : Bool, M.σ.SameCycle x y ↔ x = y := by
      intro x y; rw [sameCycle_iff_exists_nat_pow]
      change (∃ k : ℕ, ((1 : Equiv.Perm Bool) ^ k) x = y) ↔ x = y
      simp
    let f : Quotient (orbitSetoid M.σ) → Bool := Quotient.lift id fun x y h ↦ (hσ x y).mp h
    have hbij : Function.Bijective f :=
      ⟨fun a b h ↦ Quotient.inductionOn₂ a b (fun x y hxy ↦ Quotient.sound ((hσ x y).mpr hxy)) h,
        fun b ↦ ⟨Quotient.mk _ b, rfl⟩⟩
    change numCycles M.σ + Fintype.card Empty = 2
    rw [numCycles_def, Nat.card_congr (Equiv.ofBijective f hbij), Fintype.card_empty, add_zero]
    simp
  have hE : M.numEdges = 1 := by
    have h2 := M.two_mul_numEdges
    have hc : Fintype.card M.Dart = 2 := Fintype.card_bool
    omega
  have hconn : M.numComps = 1 := by
    refine numComps_eq_one_of_all M (inferInstanceAs (IsEmpty Empty)) true fun b ↦ ?_
    cases b
    · exact Relation.EqvGen.rel false true (Or.inl (by simp [M]))
    · exact Relation.EqvGen.refl true
  have hpl : M.eulerChar = 2 := by
    change (M.numVerts : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) = 2; omega
  have hlen : cycleLen M.φ true = 2 := by
    have h1 : (M.φ ^ 1) true ≠ true := by rw [hφ]; simp
    have h2 : (M.φ ^ 2) true = true := by rw [pow_two, Equiv.Perm.mul_apply, hφ]; simp
    have hle : cycleLen M.φ true ≤ 2 := by
      by_contra hgt; exact cycleLen_minimal M.φ true (by omega) (by omega) h2
    have hne1 : cycleLen M.φ true ≠ 1 := fun h ↦ h1 (h ▸ pow_cycleLen M.φ true)
    have hpos := cycleLen_pos M.φ true
    omega
  exact ⟨inferInstanceAs (IsEmpty Empty), hconn, hpl, hφ, hsc, hlen⟩

/-- Wedge of two combinatorial maps at base darts `d₁, d₂`. -/
abbrev CombMap.wedgeMap (M₁ M₂ : CombMap) (d₁ : M₁.Dart) (d₂ : M₂.Dart) : CombMap :=
  { Dart := M₁.Dart ⊕ M₂.Dart
    Iso := Empty
    α := Equiv.Perm.sumCongr M₁.α M₂.α
    σ := Equiv.swap (Sum.inl d₁) (Sum.inr d₂) * Equiv.Perm.sumCongr M₁.σ M₂.σ
    α_involution := fun d ↦ by cases d <;> simp [M₁.α_involution, M₂.α_involution]
    α_no_fix := fun d h ↦ by
      cases d with
      | inl x => exact M₁.α_no_fix x (Sum.inl.inj h)
      | inr y => exact M₂.α_no_fix y (Sum.inr.inj h) }

/-- `CombMap.wedgeMap` has empty `Iso`. -/
theorem CombMap.wedgeMap_isEmpty_iso (M₁ M₂ : CombMap) (d₁ : M₁.Dart) (d₂ : M₂.Dart) :
    IsEmpty (CombMap.wedgeMap M₁ M₂ d₁ d₂).Iso :=
  inferInstanceAs (IsEmpty Empty)

/-- Face permutation of `CombMap.wedgeMap`. -/
theorem CombMap.wedgeMap_φ (M₁ M₂ : CombMap) (d₁ : M₁.Dart) (d₂ : M₂.Dart) :
    (CombMap.wedgeMap M₁ M₂ d₁ d₂).φ =
      Equiv.swap (Sum.inl d₁) (Sum.inr d₂) * Equiv.Perm.sumCongr M₁.φ M₂.φ := by
  ext x
  cases x <;> rfl

/-- Planarity and connectivity of `CombMap.wedgeMap`. -/
theorem CombMap.wedgeMap_invariants (M₁ M₂ : CombMap) (d₁ : M₁.Dart) (d₂ : M₂.Dart)
    (hi1 : IsEmpty M₁.Iso) (hi2 : IsEmpty M₂.Iso)
    (hc1 : M₁.numComps = 1) (hc2 : M₂.numComps = 1)
    (hp1 : M₁.eulerChar = 2) (hp2 : M₂.eulerChar = 2) :
    (CombMap.wedgeMap M₁ M₂ d₁ d₂).numComps = 1 ∧
      (CombMap.wedgeMap M₁ M₂ d₁ d₂).eulerChar = 2 := by
  let a : M₁.Dart ⊕ M₂.Dart := Sum.inl d₁
  let b : M₁.Dart ⊕ M₂.Dart := Sum.inr d₂
  let M := CombMap.wedgeMap M₁ M₂ d₁ d₂
  have hσ_not : ¬ (Equiv.Perm.sumCongr M₁.σ M₂.σ).SameCycle a b :=
    (sameCycle_sumCongr_iff M₁.σ M₂.σ).2.2 d₁ d₂
  have hφ_not : ¬ (Equiv.Perm.sumCongr M₁.φ M₂.φ).SameCycle a b :=
    (sameCycle_sumCongr_iff M₁.φ M₂.φ).2.2 d₁ d₂
  have hi1c : Fintype.card M₁.Iso = 0 := Fintype.card_eq_zero
  have hi2c : Fintype.card M₂.Iso = 0 := Fintype.card_eq_zero
  have hV : M.numVerts + 1 = M₁.numVerts + M₂.numVerts := by
    change numCycles (Equiv.swap a b * Equiv.Perm.sumCongr M₁.σ M₂.σ) + Fintype.card Empty + 1 =
      (numCycles M₁.σ + Fintype.card M₁.Iso) + (numCycles M₂.σ + Fintype.card M₂.Iso)
    rw [Fintype.card_empty, add_zero, numCycles_swap_mul_of_not_sameCycle _ hσ_not,
      numCycles_sumCongr, hi1c, hi2c]; omega
  have hF : M.numFaces + 1 = M₁.numFaces + M₂.numFaces := by
    have hnc : numCycles M.φ = numCycles (Equiv.swap a b * Equiv.Perm.sumCongr M₁.φ M₂.φ) :=
      congrArg numCycles (CombMap.wedgeMap_φ M₁ M₂ d₁ d₂)
    change numCycles M.φ + Fintype.card Empty + 1 =
      (numCycles M₁.φ + Fintype.card M₁.Iso) + (numCycles M₂.φ + Fintype.card M₂.Iso)
    rw [hnc, Fintype.card_empty, add_zero, numCycles_swap_mul_of_not_sameCycle _ hφ_not,
      numCycles_sumCongr, hi1c, hi2c]; omega
  have hE : M.numEdges = M₁.numEdges + M₂.numEdges := by
    have h2 := M.two_mul_numEdges
    have h21 := M₁.two_mul_numEdges
    have h22 := M₂.two_mul_numEdges
    have hcard : Fintype.card M.Dart = Fintype.card M₁.Dart + Fintype.card M₂.Dart :=
      Fintype.card_sum
    omega
  have hpl : M.eulerChar = 2 := by
    have h1 : (M₁.numVerts : ℤ) - (M₁.numEdges : ℤ) + (M₁.numFaces : ℤ) = 2 := hp1
    have h2 : (M₂.numVerts : ℤ) - (M₂.numEdges : ℤ) + (M₂.numFaces : ℤ) = 2 := hp2
    change (M.numVerts : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) = 2
    omega
  have hmap : ∀ {N : CombMap} (f : N.Dart → M.Dart),
      (∀ r, M.compSetoid.r (f r) (f (N.α r))) → (∀ r, M.compSetoid.r (f r) (f (N.σ r))) →
      ∀ u v : N.Dart, N.compSetoid.r u v → M.compSetoid.r (f u) (f v) := by
    intro N f hα hσ u v huv
    induction huv with
    | rel r s hrs =>
      rcases hrs with rfl | rfl
      · exact hα r
      · exact hσ r
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have h12 : M.compSetoid.r a b :=
    comp_of_sameCycle_σ M ((sameCycle_swap_mul_iff_of_not_sameCycle _ hσ_not a b).mpr
      (Or.inr (Or.inl ⟨Equiv.Perm.SameCycle.refl _ _, Equiv.Perm.SameCycle.refl _ _⟩)))
  have hconn : M.numComps = 1 := by
    refine numComps_eq_one_of_all M (CombMap.wedgeMap_isEmpty_iso M₁ M₂ d₁ d₂) a fun x ↦ ?_
    cases x with
    | inl u =>
      refine hmap Sum.inl (fun r ↦ Relation.EqvGen.rel _ _ (Or.inl rfl)) (fun r ↦ ?_) u d₁
        (compSetoid_all M₁ hi1 hc1 u d₁)
      exact comp_of_sameCycle_σ M ((sameCycle_swap_mul_iff_of_not_sameCycle _ hσ_not _ _).mpr
        (Or.inl ((sameCycle_sumCongr_iff M₁.σ M₂.σ).1 r (M₁.σ r) |>.mpr
          ((sameCycle_iff_exists_nat_pow M₁.σ r (M₁.σ r)).mpr ⟨1, by simp⟩))))
    | inr v =>
      refine Relation.EqvGen.trans _ _ _ (hmap Sum.inr
        (fun r ↦ Relation.EqvGen.rel _ _ (Or.inl rfl)) (fun r ↦ ?_) v d₂
        (compSetoid_all M₂ hi2 hc2 v d₂)) (Relation.EqvGen.symm _ _ h12)
      exact comp_of_sameCycle_σ M ((sameCycle_swap_mul_iff_of_not_sameCycle _ hσ_not _ _).mpr
        (Or.inl ((sameCycle_sumCongr_iff M₁.σ M₂.σ).2.1 r (M₂.σ r) |>.mpr
          ((sameCycle_iff_exists_nat_pow M₂.σ r (M₂.σ r)).mpr ⟨1, by simp⟩))))
  exact ⟨hconn, hpl⟩

/-- Face cycle relation and exterior orbit steps for `CombMap.wedgeMap`. -/
theorem CombMap.wedgeMap_φ_orbit (M₁ M₂ : CombMap) (d₁ : M₁.Dart) (d₂ : M₂.Dart) :
    let W := CombMap.wedgeMap M₁ M₂ d₁ d₂
    let L₁ := cycleLen M₁.φ d₁
    let L₂ := cycleLen M₂.φ d₂
    (∀ x y : M₁.Dart ⊕ M₂.Dart, W.φ.SameCycle x y ↔
      (Equiv.Perm.sumCongr M₁.φ M₂.φ).SameCycle x y ∨
        ((Equiv.Perm.sumCongr M₁.φ M₂.φ).SameCycle x (Sum.inl d₁) ∧
          (Equiv.Perm.sumCongr M₁.φ M₂.φ).SameCycle y (Sum.inr d₂)) ∨
        ((Equiv.Perm.sumCongr M₁.φ M₂.φ).SameCycle x (Sum.inr d₂) ∧
          (Equiv.Perm.sumCongr M₁.φ M₂.φ).SameCycle y (Sum.inl d₁))) ∧
    (∀ k < L₁, (W.φ ^ k) (Sum.inl d₁) = Sum.inl ((M₁.φ ^ k) d₁)) ∧
    (∀ j < L₂, (W.φ ^ (L₁ + j)) (Sum.inl d₁) = Sum.inr ((M₂.φ ^ j) d₂)) ∧
    cycleLen W.φ (Sum.inl d₁) = L₁ + L₂ := by
  intro W L₁ L₂
  have hφ_not : ¬ (Equiv.Perm.sumCongr M₁.φ M₂.φ).SameCycle (Sum.inl d₁) (Sum.inr d₂) :=
    (sameCycle_sumCongr_iff M₁.φ M₂.φ).2.2 d₁ d₂
  have hsc : ∀ x y : M₁.Dart ⊕ M₂.Dart, W.φ.SameCycle x y ↔
      (Equiv.Perm.sumCongr M₁.φ M₂.φ).SameCycle x y ∨
        ((Equiv.Perm.sumCongr M₁.φ M₂.φ).SameCycle x (Sum.inl d₁) ∧
          (Equiv.Perm.sumCongr M₁.φ M₂.φ).SameCycle y (Sum.inr d₂)) ∨
        ((Equiv.Perm.sumCongr M₁.φ M₂.φ).SameCycle x (Sum.inr d₂) ∧
          (Equiv.Perm.sumCongr M₁.φ M₂.φ).SameCycle y (Sum.inl d₁)) := by
    intro x y
    rw [CombMap.wedgeMap_φ]
    exact sameCycle_swap_mul_iff_of_not_sameCycle (Equiv.Perm.sumCongr M₁.φ M₂.φ) hφ_not x y
  have h1 : ∀ k < L₁, (W.φ ^ k) (Sum.inl d₁) = Sum.inl ((M₁.φ ^ k) d₁) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), CombMap.wedgeMap_φ,
        Equiv.Perm.mul_apply]
      change Equiv.swap (Sum.inl d₁) (Sum.inr d₂) (Sum.inl (M₁.φ ((M₁.φ ^ k) d₁))) = _
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
      have hne1 : Sum.inl ((M₁.φ ^ (k + 1)) d₁) ≠ (Sum.inl d₁ : M₁.Dart ⊕ M₂.Dart) := fun h ↦
        cycleLen_minimal M₁.φ d₁ (by omega) hk (Sum.inl.inj h)
      exact Equiv.swap_apply_of_ne_of_ne hne1 Sum.inl_ne_inr
  have hL1 : (W.φ ^ L₁) (Sum.inl d₁) = Sum.inr d₂ := by
    have hpos := cycleLen_pos M₁.φ d₁
    have hL1' : L₁ = (L₁ - 1) + 1 := by omega
    rw [hL1', pow_succ', Equiv.Perm.mul_apply, h1 (L₁ - 1) (by omega), CombMap.wedgeMap_φ,
      Equiv.Perm.mul_apply]
    change Equiv.swap (Sum.inl d₁) (Sum.inr d₂) (Sum.inl (M₁.φ ((M₁.φ ^ (L₁ - 1)) d₁))) = _
    rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hL1', pow_cycleLen]
    exact Equiv.swap_apply_left _ _
  have h2 : ∀ j < L₂, (W.φ ^ (L₁ + j)) (Sum.inl d₁) = Sum.inr ((M₂.φ ^ j) d₂) := by
    intro j hj
    induction j with
    | zero => simpa using hL1
    | succ j ih =>
      rw [← Nat.add_assoc, pow_succ', Equiv.Perm.mul_apply, ih (by omega), CombMap.wedgeMap_φ,
        Equiv.Perm.mul_apply]
      change Equiv.swap (Sum.inl d₁) (Sum.inr d₂) (Sum.inr (M₂.φ ((M₂.φ ^ j) d₂))) = _
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
      have hne2 : Sum.inr ((M₂.φ ^ (j + 1)) d₂) ≠ (Sum.inr d₂ : M₁.Dart ⊕ M₂.Dart) := fun h ↦
        cycleLen_minimal M₂.φ d₂ (by omega) hj (Sum.inr.inj h)
      exact Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne2
  have hL12 : (W.φ ^ (L₁ + L₂)) (Sum.inl d₁) = Sum.inl d₁ := by
    have hpos := cycleLen_pos M₂.φ d₂
    have hL2' : L₂ = (L₂ - 1) + 1 := by omega
    rw [hL2', ← Nat.add_assoc, pow_succ', Equiv.Perm.mul_apply, h2 (L₂ - 1) (by omega),
      CombMap.wedgeMap_φ, Equiv.Perm.mul_apply]
    change Equiv.swap (Sum.inl d₁) (Sum.inr d₂) (Sum.inr (M₂.φ ((M₂.φ ^ (L₂ - 1)) d₂))) = _
    rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hL2', pow_cycleLen]
    exact Equiv.swap_apply_right _ _
  have hlen : cycleLen W.φ (Sum.inl d₁) = L₁ + L₂ := by
    have hpos1 := cycleLen_pos M₁.φ d₁
    have hpos2 := cycleLen_pos M₂.φ d₂
    have hle : cycleLen W.φ (Sum.inl d₁) ≤ L₁ + L₂ := by
      by_contra hgt; exact cycleLen_minimal W.φ (Sum.inl d₁) (by omega) (by omega) hL12
    have hge : L₁ + L₂ ≤ cycleLen W.φ (Sum.inl d₁) := by
      by_contra hlt
      have heq := pow_cycleLen W.φ (Sum.inl d₁)
      have hposW := cycleLen_pos W.φ (Sum.inl d₁)
      by_cases hc : cycleLen W.φ (Sum.inl d₁) < L₁
      · rw [h1 _ hc] at heq
        exact cycleLen_minimal M₁.φ d₁ hposW hc (Sum.inl.inj heq)
      · have hsub : cycleLen W.φ (Sum.inl d₁) = L₁ + (cycleLen W.φ (Sum.inl d₁) - L₁) := by omega
        rw [hsub, h2 _ (by omega)] at heq
        exact Sum.inr_ne_inl heq
    omega
  exact ⟨hsc, h1, h2, hlen⟩

end BasicMaps

end Group
