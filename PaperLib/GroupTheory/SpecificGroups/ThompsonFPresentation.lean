module

public import PaperLib.GroupTheory.SpecificGroups.ThompsonF
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Order.MonotoneContinuity

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Faithfulness of the Finite Presentation of Thompson's Group $F$ and Dyadic Bump Functions

This module proves that the standard two-generator, two-relator presentation
`ThompsonFPresented` of Richard Thompson's group $F$ is canonically isomorphic to both the
real-line realization `ThompsonGroupFReal` and the open unit-interval realization
`ThompsonGroupFUnit`, and builds the closed unit-interval representation on $[0, 1]$ together
with compactly supported dyadic bump functions.

Specifically, working strictly inside the presented group `ThompsonFPresented`, we deduce the
full family of Cannon–Floyd–Parry conjugation relations $x_k^{-1} x_n x_k = x_{n+1}$ ($k < n$)
from the two defining commutator relators, establish the existence of seminormal forms
$x_{i_1} \cdots x_{i_r} x_{j_s}^{-1} \cdots x_{j_1}^{-1}$ with nondecreasing index sequences,
and use seminormal forms together with evaluation of the real-line action to prove injectivity
of `ThompsonGroupFReal.presentedLift`. We then extend order automorphisms of $(0, 1)$ to
endpoint-fixing order automorphisms and homeomorphisms of $[0, 1]$, construct localized positive
and negative dyadic bumps inside `ThompsonFPresented` on arbitrary dyadic subintervals
$(a, b) \subseteq (0, 1)$, and construct an explicit piecewise-linear dyadic bump on each
elementary dyadic interval $(p / 2^q, (p + 1) / 2^q) \subseteq [0, 1]$.

## Main declarations

- `ThompsonFPresented.genA`, `ThompsonFPresented.genB`, `ThompsonFPresented.gen`,
  `ThompsonGroupFReal.presentedLift_gen`, `ThompsonFPresented.gen_conj_eq`,
  `ThompsonFPresented.posWord`, `ThompsonFPresented.exists_seminormalForm`
- `ThompsonGroupFReal.presentedLift_injective`, `ThompsonFPresented.mulEquivReal`,
  `ThompsonFPresented.mulEquivUnit`, `ThompsonFPresented.instCountable`,
  `ThompsonFPresented.instNontrivial`, `ThompsonFPresented.instInfinite`
- `OrderIso.extendIooToIcc`, `OrderIso.extendIooToIcc_injective`,
  `ThompsonFPresented.toIccOrderIso`, `ThompsonFPresented.toIccOrderIso_injective`,
  `ThompsonFPresented.toIccOrderIso_zero`, `ThompsonFPresented.toIccOrderIso_one`,
  `ThompsonFPresented.toIccHomeomorph`, `ThompsonFPresented.toIccHomeomorph_injective`
- `ThompsonGroupFReal.bumpZeroThree`, `ThompsonFPresented.exists_bump_pos_on_Ioo`,
  `ThompsonFPresented.exists_bump_neg_on_Ioo`, `ThompsonFPresented.dyadicBumpPos`

## References

* Filippo Calderoni, Adam Clay, *Condensation and left-orderable groups*, arXiv:2312.04993
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped commutatorElement

/-! ### 1. Cannon–Floyd–Parry infinite relations and seminormal form in `ThompsonFPresented` -/

namespace ThompsonFPresented

/-- First standard generator $A = x_0$ of the finite presentation `ThompsonFPresented`. -/
def genA : ThompsonFPresented := PresentedGroup.of (0 : Fin 2)

/-- Second standard generator $B = x_1$ of the finite presentation `ThompsonFPresented`. -/
def genB : ThompsonFPresented := PresentedGroup.of (1 : Fin 2)

theorem genA_def : genA = PresentedGroup.of (0 : Fin 2) := rfl

theorem genB_def : genB = PresentedGroup.of (1 : Fin 2) := rfl

/-- Cannon–Floyd–Parry infinite generating sequence $x_0 = A$ and
$x_n = A^{1-n} B A^{n-1}$ ($n \ge 1$) inside `ThompsonFPresented`. -/
def gen : ℕ → ThompsonFPresented
  | 0 => genA
  | n + 1 => genA ^ (1 - ((n + 1 : ℕ) : ℤ)) * genB * genA ^ (((n + 1 : ℕ) : ℤ) - 1)

@[simp, grind =] theorem gen_zero : gen 0 = genA := rfl

/-- Explicit conjugation formula for `gen n` when `n > 0`. -/
theorem gen_of_pos {n : ℕ} (hn : 0 < n) :
    gen n = genA ^ (1 - (n : ℤ)) * genB * genA ^ ((n : ℤ) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; rfl

@[simp, grind =] theorem gen_one : gen 1 = genB := by rw [gen_of_pos Nat.one_pos]; norm_num

/-- Explicit formula `gen 2 = genA⁻¹ * genB * genA`. -/
theorem gen_two : gen 2 = genA⁻¹ * genB * genA := by rw [gen_of_pos (by omega)]; norm_num

/-- Explicit formula `gen 3 = genA ^ (-2) * genB * genA ^ 2`. -/
theorem gen_three : gen 3 = genA ^ (-2 : ℤ) * genB * genA ^ (2 : ℤ) := by
  rw [gen_of_pos (by omega)]; norm_num

private theorem gen_conj_zero {n : ℕ} (hn : 0 < n) :
    (gen 0)⁻¹ * gen n * gen 0 = gen (n + 1) := by
  rw [gen_zero, gen_of_pos hn, gen_of_pos (Nat.succ_pos n),
    show (1 : ℤ) - ((n + 1 : ℕ) : ℤ) = (-1 : ℤ) + (1 - (n : ℤ)) by push_cast; omega,
    show (((n + 1 : ℕ) : ℤ) - 1) = ((n : ℤ) - 1) + 1 by push_cast; omega,
    zpow_add, zpow_add, zpow_neg_one, zpow_one]; group

private theorem gen_conj_zero_pow {n : ℕ} (hn : 0 < n) (j : ℕ) :
    ((gen 0) ^ j)⁻¹ * gen n * (gen 0) ^ j = gen (n + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hcalc : ((gen 0) ^ (j + 1))⁻¹ * gen n * (gen 0) ^ (j + 1) =
        (gen 0)⁻¹ * (((gen 0) ^ j)⁻¹ * gen n * (gen 0) ^ j) * gen 0 := by
      rw [pow_succ, mul_inv_rev]; group
    rw [hcalc, ih, gen_conj_zero (by omega), Nat.add_assoc]

private theorem gen_conj_shift {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (h : (gen k)⁻¹ * gen n * gen k = gen (n + 1)) (j : ℕ) :
    (gen (k + j))⁻¹ * gen (n + j) * gen (k + j) = gen (n + j + 1) := by
  rw [← gen_conj_zero_pow hk j, ← gen_conj_zero_pow hn j,
    show n + j + 1 = (n + 1) + j by omega, ← gen_conj_zero_pow (Nat.succ_pos n) j, ← h]
  group

private theorem commutator_rel_one : ⁅genA * genB⁻¹, gen 2⁆ = 1 := by
  have h : PresentedGroup.mk
      ({thompsonRelatorOne, thompsonRelatorTwo} : Set (FreeGroup (Fin 2)))
      thompsonRelatorOne = 1 :=
    PresentedGroup.one_of_mem (Set.mem_insert _ _)
  change PresentedGroup.mk _
    ⁅FreeGroup.of (0 : Fin 2) * (FreeGroup.of (1 : Fin 2))⁻¹,
      (FreeGroup.of (0 : Fin 2))⁻¹ * FreeGroup.of (1 : Fin 2) * FreeGroup.of (0 : Fin 2)⁆ = 1 at h
  rw [gen_two]
  simpa [commutatorElement_def, genA, genB, PresentedGroup.of] using h

private theorem commutator_rel_two : ⁅genA * genB⁻¹, gen 3⁆ = 1 := by
  have h : PresentedGroup.mk
      ({thompsonRelatorOne, thompsonRelatorTwo} : Set (FreeGroup (Fin 2)))
      thompsonRelatorTwo = 1 :=
    PresentedGroup.one_of_mem (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  change PresentedGroup.mk _
    ⁅FreeGroup.of (0 : Fin 2) * (FreeGroup.of (1 : Fin 2))⁻¹,
      (FreeGroup.of (0 : Fin 2)) ^ (-2 : ℤ) * FreeGroup.of (1 : Fin 2) *
        (FreeGroup.of (0 : Fin 2)) ^ (2 : ℤ)⁆ = 1 at h
  rw [gen_three]
  simpa [commutatorElement_def, genA, genB, PresentedGroup.of] using h

private theorem gen_conj_one_of_commutator {n : ℕ} (hn : 0 < n)
    (hcomm : ⁅genA * genB⁻¹, gen n⁆ = 1) :
    (gen 1)⁻¹ * gen n * gen 1 = gen (n + 1) := by
  rw [commutatorElement_def, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hcomm
  have hstep : genB⁻¹ * gen n * genB = genA⁻¹ * gen n * genA := by
    simpa [mul_assoc] using congrArg (fun x ↦ genA⁻¹ * x * genB) hcomm
  rw [gen_one, hstep]
  simpa [gen_zero] using gen_conj_zero hn

private theorem gen_conj_one_two : (gen 1)⁻¹ * gen 2 * gen 1 = gen 3 :=
  gen_conj_one_of_commutator (by omega) commutator_rel_one

private theorem gen_conj_one_three : (gen 1)⁻¹ * gen 3 * gen 1 = gen 4 :=
  gen_conj_one_of_commutator (by omega) commutator_rel_two

private theorem gen_conj_one : ∀ n : ℕ, 2 ≤ n → (gen 1)⁻¹ * gen n * gen 1 = gen (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 2 => exact gen_conj_one_two
    | 3 => exact gen_conj_one_three
    | m + 4 =>
      have hm2 : 2 ≤ m + 2 := by omega
      have h1m : (gen 1)⁻¹ * gen (m + 2) * gen 1 = gen (m + 3) := ih (m + 2) (by omega) hm2
      have h1m1 : (gen 1)⁻¹ * gen (m + 3) * gen 1 = gen (m + 4) := ih (m + 3) (by omega) (by omega)
      have h2 : (gen 2)⁻¹ * gen (m + 3) * gen 2 = gen (m + 4) := by
        simpa [Nat.add_assoc] using gen_conj_shift (by omega) (by omega) h1m 1
      have h3 : (gen 3)⁻¹ * gen (m + 4) * gen 3 = gen (m + 5) := by
        simpa [Nat.add_assoc] using gen_conj_shift (by omega) (by omega) h1m 2
      calc (gen 1)⁻¹ * gen (m + 4) * gen 1
          = (gen 1)⁻¹ * ((gen 2)⁻¹ * gen (m + 3) * gen 2) * gen 1 := by rw [h2]
        _ = ((gen 1)⁻¹ * gen 2 * gen 1)⁻¹ * ((gen 1)⁻¹ * gen (m + 3) * gen 1) *
              ((gen 1)⁻¹ * gen 2 * gen 1) := by group
        _ = (gen 3)⁻¹ * gen (m + 4) * gen 3 := by rw [gen_conj_one_two, h1m1]
        _ = gen (m + 5) := h3

/-- **Cannon–Floyd–Parry infinite relations inside `ThompsonFPresented`**:
$x_k^{-1} x_n x_k = x_{n+1}$ for all $k < n$ in $\mathbb{N}$. -/
theorem gen_conj_eq {k n : ℕ} (h : k < n) :
    (gen k)⁻¹ * gen n * gen k = gen (n + 1) := by
  cases k with
  | zero => exact gen_conj_zero h
  | succ j =>
    have hr : 2 ≤ n - j := by omega
    have h1 := gen_conj_one (n - j) hr
    have hshift := gen_conj_shift (by omega) (by omega) h1 j
    have hk : 1 + j = j + 1 := by omega
    have hn : n - j + j = n := by omega
    rw [hk, hn] at hshift
    exact hshift

/-- Rewriting rule moving a smaller generator to the left: $x_n x_k = x_k x_{n+1}$ for $k < n$. -/
theorem gen_mul_gen_of_lt {k n : ℕ} (h : k < n) :
    gen n * gen k = gen k * gen (n + 1) := by
  rw [← gen_conj_eq h]; group

/-- Rewriting rule moving a larger positive generator past a smaller inverse:
$x_k^{-1} x_n = x_{n+1} x_k^{-1}$ for $k < n$. -/
theorem gen_inv_mul_gen_of_lt {k n : ℕ} (h : k < n) :
    (gen k)⁻¹ * gen n = gen (n + 1) * (gen k)⁻¹ := by
  rw [← gen_conj_eq h]; group

/-- Rewriting rule moving a smaller positive generator past a larger inverse:
$x_n^{-1} x_k = x_k x_{n+1}^{-1}$ for $k < n$. -/
theorem gen_inv_mul_gen_of_gt {k n : ℕ} (h : k < n) :
    (gen n)⁻¹ * gen k = gen k * (gen (n + 1))⁻¹ := by
  have h1 := gen_mul_gen_of_lt h
  calc (gen n)⁻¹ * gen k
      = (gen n)⁻¹ * (gen k * gen (n + 1)) * (gen (n + 1))⁻¹ := by group
    _ = (gen n)⁻¹ * (gen n * gen k) * (gen (n + 1))⁻¹ := by rw [← h1]
    _ = gen k * (gen (n + 1))⁻¹ := by group

/-- Product of Cannon–Floyd–Parry generators indexed by a list `l : List ℕ`:
`posWord [i₁, ..., iᵣ] = x_{i₁} * ... * x_{iᵣ}`. -/
def posWord (l : List ℕ) : ThompsonFPresented := (l.map gen).prod

theorem posWord_def (l : List ℕ) : posWord l = (l.map gen).prod := rfl

@[simp, grind =] theorem posWord_nil : posWord [] = 1 := rfl

@[simp, grind =] theorem posWord_cons (m : ℕ) (l : List ℕ) :
    posWord (m :: l) = gen m * posWord l := rfl

@[simp, grind =] theorem posWord_append (l₁ l₂ : List ℕ) :
    posWord (l₁ ++ l₂) = posWord l₁ * posWord l₂ := by simp [posWord]

private def consPos (m : ℕ) : List ℕ → List ℕ
  | [] => [m]
  | a :: r => if m ≤ a then m :: a :: r else a :: consPos (m + 1) r

private theorem posWord_consPos (m : ℕ) (l : List ℕ) :
    posWord (consPos m l) = gen m * posWord l := by
  induction l generalizing m with
  | nil => simp [consPos]
  | cons a r ih =>
    dsimp only [consPos]
    split_ifs with hma
    · simp
    · rw [posWord_cons, ih (m + 1), posWord_cons, ← mul_assoc,
        ← gen_mul_gen_of_lt (Nat.lt_of_not_ge hma), mul_assoc]

private theorem mem_consPos_ge {b m : ℕ} {l : List ℕ} (hbm : b ≤ m) (hbl : ∀ y ∈ l, b ≤ y) :
    ∀ y ∈ consPos m l, b ≤ y := by
  induction l generalizing m with
  | nil => intro y hy; simp only [consPos, List.mem_singleton] at hy; omega
  | cons a r ih =>
    intro y hy
    dsimp only [consPos] at hy
    split_ifs at hy with hma
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact hbm
      · exact hbl y hy'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact hbl _ (List.mem_cons_self ..)
      · exact ih (by omega) (fun z hz ↦ hbl z (List.mem_cons_of_mem a hz)) y hy'

private theorem pairwise_consPos (m : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (consPos m l).Pairwise (· ≤ ·) := by
  induction l generalizing m with
  | nil => simp [consPos]
  | cons a r ih =>
    rw [List.pairwise_cons] at hl
    dsimp only [consPos]
    split_ifs with hma
    · rw [List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, List.pairwise_cons.mpr hl⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hma
      · exact hma.trans (hl.1 y hy')
    · rw [List.pairwise_cons]
      exact ⟨mem_consPos_ge (by omega) hl.1, ih (m + 1) hl.2⟩

private theorem posWord_mul_gen_of_lt {m : ℕ} {l : List ℕ} (h : ∀ y ∈ l, m < y) :
    posWord l * gen m = gen m * posWord (l.map (· + 1)) := by
  induction l with
  | nil => simp
  | cons a r ih =>
    have ha : m < a := h a (List.mem_cons_self ..)
    have hr : ∀ y ∈ r, m < y := fun y hy ↦ h y (List.mem_cons_of_mem a hy)
    simp only [posWord_cons, List.map_cons, mul_assoc, ih hr]
    rw [← mul_assoc, gen_mul_gen_of_lt ha, mul_assoc]

private def insertPos : List ℕ → ℕ → List ℕ
  | [], m => [m]
  | a :: r, m => if m < a then m :: (a + 1) :: r.map (· + 1) else a :: insertPos r m

private theorem posWord_insertPos {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) (m : ℕ) :
    posWord (insertPos l m) = posWord l * gen m := by
  induction l with
  | nil => simp [insertPos]
  | cons a r ih =>
    rw [List.pairwise_cons] at hl
    dsimp only [insertPos]
    split_ifs with hma
    · have hall : ∀ y ∈ a :: r, m < y := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hma
        · exact lt_of_lt_of_le hma (hl.1 y hy')
      simpa [posWord_cons, List.map_cons] using (posWord_mul_gen_of_lt hall).symm
    · rw [posWord_cons, ih hl.2, posWord_cons, mul_assoc]

private theorem mem_insertPos_ge {b m : ℕ} {l : List ℕ} (hbm : b ≤ m) (hbl : ∀ y ∈ l, b ≤ y) :
    ∀ y ∈ insertPos l m, b ≤ y := by
  induction l with
  | nil => intro y hy; simp only [insertPos, List.mem_singleton] at hy; omega
  | cons a r ih =>
    intro y hy
    dsimp only [insertPos] at hy
    split_ifs at hy with hma
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact hbm
      · rcases List.mem_cons.mp hy' with rfl | hy''
        · have := hbl a (List.mem_cons_self ..); omega
        · rcases List.mem_map.mp hy'' with ⟨z, hz, rfl⟩
          have := hbl z (List.mem_cons_of_mem a hz); omega
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact hbl _ (List.mem_cons_self ..)
      · exact ih (fun z hz ↦ hbl z (List.mem_cons_of_mem a hz)) y hy'

private theorem pairwise_insertPos {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) (m : ℕ) :
    (insertPos l m).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertPos]
  | cons a r ih =>
    rw [List.pairwise_cons] at hl
    dsimp only [insertPos]
    split_ifs with hma
    · have hmap : ((a :: r).map (· + 1)).Pairwise (· ≤ ·) :=
        List.pairwise_map.mpr ((List.pairwise_cons.mpr hl).imp fun h ↦ Nat.add_le_add_right h 1)
      rw [List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, hmap⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · rcases List.mem_map.mp hy' with ⟨z, hz, rfl⟩
        have := hl.1 z hz; omega
    · rw [List.pairwise_cons]
      exact ⟨mem_insertPos_ge (Nat.le_of_not_lt hma) hl.1, ih hl.2⟩

private theorem posWord_inv_mul_gen_of_lt {m : ℕ} {l : List ℕ} (h : ∀ y ∈ l, m < y) :
    (posWord l)⁻¹ * gen m = gen m * (posWord (l.map (· + 1)))⁻¹ := by
  induction l with
  | nil => simp
  | cons a r ih =>
    have ha : m < a := h a (List.mem_cons_self ..)
    have hr : ∀ y ∈ r, m < y := fun y hy ↦ h y (List.mem_cons_of_mem a hy)
    simp only [posWord_cons, List.map_cons, mul_inv_rev, mul_assoc]
    rw [gen_inv_mul_gen_of_gt ha, ← mul_assoc, ih hr, mul_assoc]

private theorem posWord_inv_mul_gen {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) (m : ℕ) :
    ∃ (o : Option ℕ) (l' : List ℕ),
      l'.Pairwise (· ≤ ·) ∧
      (∀ b : ℕ, (∀ y ∈ l, b ≤ y) → ∀ y ∈ l', b ≤ y) ∧
      (posWord l)⁻¹ * gen m = (o.elim (1 : ThompsonFPresented) gen) * (posWord l')⁻¹ := by
  induction l generalizing m with
  | nil => exact ⟨some m, [], List.Pairwise.nil, fun _ _ _ h ↦ absurd h (List.not_mem_nil), by simp⟩
  | cons a r ih =>
    rw [List.pairwise_cons] at hl
    rcases lt_trichotomy m a with hlt | rfl | hgt
    · have hall : ∀ y ∈ a :: r, m < y := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hlt
        · exact lt_of_lt_of_le hlt (hl.1 y hy')
      refine ⟨some m, (a :: r).map (· + 1), ?_, ?_, ?_⟩
      · exact List.pairwise_map.mpr
          ((List.pairwise_cons.mpr hl).imp fun h ↦ Nat.add_le_add_right h 1)
      · intro b hb y hy
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        exact (hb z hz).trans (Nat.le_succ z)
      · simpa using posWord_inv_mul_gen_of_lt hall
    · refine ⟨none, r, hl.2, fun b hb y hy ↦ hb y (List.mem_cons_of_mem m hy), ?_⟩
      simp [posWord_cons, mul_inv_rev, mul_assoc]
    · obtain ⟨o, r', hr', hge', heq'⟩ := ih hl.2 (m + 1)
      refine ⟨o, a :: r', List.pairwise_cons.mpr ⟨hge' a hl.1, hr'⟩, ?_, ?_⟩
      · intro b hb y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hb _ (List.mem_cons_self ..)
        · exact hge' b (fun z hz ↦ hb z (List.mem_cons_of_mem a hz)) y hy'
      · simp only [posWord_cons, mul_inv_rev, mul_assoc]
        rw [gen_inv_mul_gen_of_lt hgt, ← mul_assoc, heq', mul_assoc]

/-- **Existence of seminormal forms in `ThompsonFPresented`**: every element $g$ can be written
as `posWord l₁ * (posWord l₂)⁻¹` with both `l₁` and `l₂` nondecreasing (`List.Pairwise (· ≤ ·)`). -/
theorem exists_seminormalForm (g : ThompsonFPresented) :
    ∃ l₁ l₂ : List ℕ,
      l₁.Pairwise (· ≤ ·) ∧ l₂.Pairwise (· ≤ ·) ∧ g = posWord l₁ * (posWord l₂)⁻¹ := by
  let S : Set ThompsonFPresented :=
    {x | ∃ l₁ l₂ : List ℕ,
      l₁.Pairwise (· ≤ ·) ∧ l₂.Pairwise (· ≤ ·) ∧ x = posWord l₁ * (posWord l₂)⁻¹}
  have h1S : (1 : ThompsonFPresented) ∈ S := ⟨[], [], List.Pairwise.nil, List.Pairwise.nil, by simp⟩
  have hmul_gen : ∀ x ∈ S, ∀ m : ℕ, x * gen m ∈ S := by
    rintro x ⟨l₁, l₂, hl₁, hl₂, rfl⟩ m
    obtain ⟨o, l₂', hl₂', -, heq⟩ := posWord_inv_mul_gen hl₂ m
    cases o with
    | none =>
      refine ⟨l₁, l₂', hl₁, hl₂', ?_⟩
      rw [mul_assoc, heq, Option.elim_none, one_mul]
    | some k =>
      refine ⟨insertPos l₁ k, l₂', pairwise_insertPos hl₁ k, hl₂', ?_⟩
      rw [mul_assoc, heq, Option.elim_some, ← mul_assoc, posWord_insertPos hl₁ k]
  have hmul_gen_inv : ∀ x ∈ S, ∀ m : ℕ, x * (gen m)⁻¹ ∈ S := by
    rintro x ⟨l₁, l₂, hl₁, hl₂, rfl⟩ m
    refine ⟨l₁, consPos m l₂, hl₁, pairwise_consPos m hl₂, ?_⟩
    rw [posWord_consPos, mul_inv_rev, mul_assoc]
  let H : Subgroup ThompsonFPresented :=
    { carrier := {y | (∀ x ∈ S, x * y ∈ S) ∧ (∀ x ∈ S, x * y⁻¹ ∈ S)}
      one_mem' := ⟨fun x hx ↦ by simpa using hx, fun x hx ↦ by simpa using hx⟩
      mul_mem' := by
        rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
        refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · rw [← mul_assoc]; exact hz _ (hy x hx)
        · rw [mul_inv_rev, ← mul_assoc]; exact hy' _ (hz' x hx)
      inv_mem' := by
        rintro y ⟨hy, hy'⟩
        exact ⟨hy', fun x hx ↦ by simpa using hy x hx⟩ }
  have hgenH : ∀ i : Fin 2, PresentedGroup.of i ∈ H := by
    intro i; fin_cases i
    · exact ⟨fun x hx ↦ hmul_gen x hx 0, fun x hx ↦ hmul_gen_inv x hx 0⟩
    · exact ⟨fun x hx ↦ by simpa [gen_one, genB] using hmul_gen x hx 1,
        fun x hx ↦ by simpa [gen_one, genB] using hmul_gen_inv x hx 1⟩
  have hgH : g ∈ H := PresentedGroup.generated_by _ H hgenH g
  have hmem : g ∈ S := by simpa using hgH.1 1 h1S
  exact hmem

end ThompsonFPresented

/-! ### 2. Faithfulness of `presentedLift` and canonical isomorphisms -/

namespace ThompsonGroupFReal

@[simp, grind =] theorem presentedLift_genA :
    presentedLift ThompsonFPresented.genA = sigma :=
  presentedLift_of_zero

@[simp, grind =] theorem presentedLift_genB :
    presentedLift ThompsonFPresented.genB = tau :=
  presentedLift_of_one

/-- `presentedLift` sends the Cannon–Floyd–Parry generator `gen n` to `gamma n`. -/
@[simp, grind =] theorem presentedLift_gen (n : ℕ) :
    presentedLift (ThompsonFPresented.gen n) = gamma n := by
  cases n with
  | zero => exact presentedLift_of_zero
  | succ k =>
    rw [ThompsonFPresented.gen_of_pos (Nat.succ_pos k), gamma_of_pos (Nat.succ_pos k),
      map_mul, map_mul, map_zpow, map_zpow, presentedLift_genA, presentedLift_genB]

private theorem gamma_apply_le (n : ℕ) (x : ℝ) : (gamma n : ℝ ≃o ℝ) x ≤ x := by
  cases n with
  | zero =>
    rw [gamma_zero, coe_sigma, thompsonSigmaReal_apply]; linarith
  | succ k =>
    rw [gamma_apply_of_pos (Nat.succ_pos k), thompsonTauReal_apply]
    split_ifs <;> linarith

private theorem gamma_apply_eq_of_le {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ≤ (n : ℝ) - 1) :
    (gamma n : ℝ ≃o ℝ) x = x := by
  rw [gamma_apply_of_pos hn, thompsonTauReal_of_nonpos (by linarith)]; ring

private theorem gamma_apply_lt_of_gt {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : (n : ℝ) - 1 < x) :
    (gamma n : ℝ ≃o ℝ) x < x := by
  rw [gamma_apply_of_pos hn, thompsonTauReal_apply]
  split_ifs <;> linarith

private theorem presentedLift_posWord_apply_le (l : List ℕ) (x : ℝ) :
    (presentedLift (ThompsonFPresented.posWord l) : ℝ ≃o ℝ) x ≤ x := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [ThompsonFPresented.posWord_cons, map_mul, presentedLift_gen,
      Subgroup.coe_mul, RelIso.mul_apply]
    exact (gamma_apply_le a _).trans ih

private theorem presentedLift_posWord_apply_eq {l : List ℕ} {x : ℝ}
    (h : ∀ n ∈ l, 0 < n ∧ x ≤ (n : ℝ) - 1) :
    (presentedLift (ThompsonFPresented.posWord l) : ℝ ≃o ℝ) x = x := by
  induction l with
  | nil => simp
  | cons a r ih =>
    have ha := h a (List.mem_cons_self ..)
    have hr := ih (fun n hn ↦ h n (List.mem_cons_of_mem a hn))
    simp only [ThompsonFPresented.posWord_cons, map_mul, presentedLift_gen,
      Subgroup.coe_mul, RelIso.mul_apply, hr]
    exact gamma_apply_eq_of_le ha.1 ha.2

private theorem presentedLift_posWord_apply_gt {m : ℕ} (hm : 0 < m) {l : List ℕ}
    (hl : ∀ k ∈ l, m ≤ k) {x : ℝ} (hx : (m : ℝ) - 1 < x) :
    (m : ℝ) - 1 < (presentedLift (ThompsonFPresented.posWord l) : ℝ ≃o ℝ) x := by
  induction l with
  | nil => simpa using hx
  | cons a r ih =>
    have ha : m ≤ a := hl a (List.mem_cons_self ..)
    have hr : (m : ℝ) - 1 < (presentedLift (ThompsonFPresented.posWord r) : ℝ ≃o ℝ) x :=
      ih (fun k hk ↦ hl k (List.mem_cons_of_mem a hk))
    have hfix : (gamma a : ℝ ≃o ℝ) ((m : ℝ) - 1) = (m : ℝ) - 1 := by
      have hma : (m : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      exact gamma_apply_eq_of_le (by omega) (by linarith)
    simp only [ThompsonFPresented.posWord_cons, map_mul, presentedLift_gen,
      Subgroup.coe_mul, RelIso.mul_apply]
    rw [← hfix]
    exact (gamma a : ℝ ≃o ℝ).strictMono hr

private theorem presentedLift_posWord_ne_of_head_lt {m : ℕ} {r₁ l₂ : List ℕ}
    (hr₁ : ∀ k ∈ r₁, m ≤ k) (hl₂ : ∀ n ∈ l₂, m < n) :
    presentedLift (ThompsonFPresented.posWord (m :: r₁)) ≠
      presentedLift (ThompsonFPresented.posWord l₂) := by
  intro heq
  cases m with
  | zero =>
    have heval := DFunLike.congr_fun (congrArg Subtype.val heq) (-1 : ℝ)
    have hrhs : (presentedLift (ThompsonFPresented.posWord l₂) : ℝ ≃o ℝ) (-1 : ℝ) = -1 :=
      presentedLift_posWord_apply_eq fun n hn ↦ by
        have hpos : 0 < n := hl₂ n hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
        exact ⟨hpos, by linarith⟩
    have hlhs_le := presentedLift_posWord_apply_le r₁ (-1 : ℝ)
    simp only [ThompsonFPresented.posWord_cons, map_mul, presentedLift_gen, gamma_zero,
      Subgroup.coe_mul, coe_sigma, RelIso.mul_apply, thompsonSigmaReal_apply] at heval
    linarith
  | succ k =>
    let x : ℝ := ((k + 1 : ℕ) : ℝ) - 1 / 2
    have heval := DFunLike.congr_fun (congrArg Subtype.val heq) x
    have hrhs : (presentedLift (ThompsonFPresented.posWord l₂) : ℝ ≃o ℝ) x = x :=
      presentedLift_posWord_apply_eq fun n hn ↦ by
        have hlt : k + 1 < n := hl₂ n hn
        have hle : ((k + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
        exact ⟨by omega, by dsimp only [x]; linarith⟩
    have hy_gt : ((k + 1 : ℕ) : ℝ) - 1 <
        (presentedLift (ThompsonFPresented.posWord r₁) : ℝ ≃o ℝ) x :=
      presentedLift_posWord_apply_gt (Nat.succ_pos k) hr₁ (by dsimp only [x]; linarith)
    have hy_le : (presentedLift (ThompsonFPresented.posWord r₁) : ℝ ≃o ℝ) x ≤ x :=
      presentedLift_posWord_apply_le r₁ x
    have hlhs_lt : (gamma (k + 1) : ℝ ≃o ℝ)
        ((presentedLift (ThompsonFPresented.posWord r₁) : ℝ ≃o ℝ) x) <
        (presentedLift (ThompsonFPresented.posWord r₁) : ℝ ≃o ℝ) x :=
      gamma_apply_lt_of_gt (Nat.succ_pos k) hy_gt
    simp only [ThompsonFPresented.posWord_cons, map_mul, presentedLift_gen,
      Subgroup.coe_mul, RelIso.mul_apply] at heval
    linarith

private theorem seminormal_eq_one_of_presentedLift_eq_one :
    ∀ (N : ℕ) (l₁ l₂ : List ℕ), l₁.length + l₂.length = N →
      l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) →
      presentedLift (ThompsonFPresented.posWord l₁ * (ThompsonFPresented.posWord l₂)⁻¹) = 1 →
      ThompsonFPresented.posWord l₁ * (ThompsonFPresented.posWord l₂)⁻¹ = 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro l₁ l₂ hlen hl₁ hl₂ hker
    have hpeq : presentedLift (ThompsonFPresented.posWord l₁) =
        presentedLift (ThompsonFPresented.posWord l₂) := by
      rw [map_mul, map_inv, mul_inv_eq_one] at hker; exact hker
    match l₁, l₂ with
    | [], [] => simp
    | a :: r₁, [] =>
      rw [List.pairwise_cons] at hl₁
      exact absurd hpeq
        (presentedLift_posWord_ne_of_head_lt hl₁.1 (fun _ h ↦ absurd h (List.not_mem_nil)))
    | [], b :: r₂ =>
      rw [List.pairwise_cons] at hl₂
      exact absurd hpeq.symm
        (presentedLift_posWord_ne_of_head_lt hl₂.1 (fun _ h ↦ absurd h (List.not_mem_nil)))
    | a :: r₁, b :: r₂ =>
      rw [List.pairwise_cons] at hl₁ hl₂
      rcases lt_trichotomy a b with hab | rfl | hba
      · refine absurd hpeq (presentedLift_posWord_ne_of_head_lt hl₁.1 ?_)
        intro n hn
        rcases List.mem_cons.mp hn with rfl | hn'
        · exact hab
        · exact lt_of_lt_of_le hab (hl₂.1 n hn')
      · have hker' : presentedLift
            (ThompsonFPresented.posWord r₁ * (ThompsonFPresented.posWord r₂)⁻¹) = 1 := by
          rw [map_mul, map_inv, mul_inv_eq_one]
          simp only [ThompsonFPresented.posWord_cons, map_mul] at hpeq
          exact mul_left_cancel hpeq
        have hr_eq : ThompsonFPresented.posWord r₁ * (ThompsonFPresented.posWord r₂)⁻¹ = 1 :=
          ih (r₁.length + r₂.length) (by simp only [List.length_cons] at hlen; omega)
            r₁ r₂ rfl hl₁.2 hl₂.2 hker'
        simp only [ThompsonFPresented.posWord_cons, mul_inv_rev]
        calc ThompsonFPresented.gen a * ThompsonFPresented.posWord r₁ *
              ((ThompsonFPresented.posWord r₂)⁻¹ * (ThompsonFPresented.gen a)⁻¹)
            = ThompsonFPresented.gen a *
                (ThompsonFPresented.posWord r₁ * (ThompsonFPresented.posWord r₂)⁻¹) *
                (ThompsonFPresented.gen a)⁻¹ := by group
          _ = ThompsonFPresented.gen a * 1 * (ThompsonFPresented.gen a)⁻¹ := by rw [hr_eq]
          _ = 1 := by group
      · refine absurd hpeq.symm (presentedLift_posWord_ne_of_head_lt hl₂.1 ?_)
        intro n hn
        rcases List.mem_cons.mp hn with rfl | hn'
        · exact hba
        · exact lt_of_lt_of_le hba (hl₁.1 n hn')

/-- **Faithfulness of the finite presentation**: the canonical homomorphism
`ThompsonGroupFReal.presentedLift : ThompsonFPresented →* ThompsonGroupFReal` is injective. -/
theorem presentedLift_injective : Function.Injective presentedLift := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨l₁, l₂, hl₁, hl₂, rfl⟩ := ThompsonFPresented.exists_seminormalForm g
  exact seminormal_eq_one_of_presentedLift_eq_one (l₁.length + l₂.length) l₁ l₂ rfl hl₁ hl₂ hg

end ThompsonGroupFReal

namespace ThompsonFPresented

/-- Canonical group isomorphism `ThompsonFPresented ≃* ThompsonGroupFReal` from the finite
presentation onto the real-line realization of Thompson's group $F$. -/
noncomputable def mulEquivReal : ThompsonFPresented ≃* ThompsonGroupFReal :=
  MulEquiv.ofBijective ThompsonGroupFReal.presentedLift
    ⟨ThompsonGroupFReal.presentedLift_injective, ThompsonGroupFReal.presentedLift_surjective⟩

@[simp, grind =] theorem mulEquivReal_apply (g : ThompsonFPresented) :
    mulEquivReal g = ThompsonGroupFReal.presentedLift g := rfl

theorem mulEquivReal_genA : mulEquivReal genA = ThompsonGroupFReal.sigma :=
  ThompsonGroupFReal.presentedLift_genA

theorem mulEquivReal_genB : mulEquivReal genB = ThompsonGroupFReal.tau :=
  ThompsonGroupFReal.presentedLift_genB

theorem mulEquivReal_gen (n : ℕ) :
    mulEquivReal (gen n) = ThompsonGroupFReal.gamma n :=
  ThompsonGroupFReal.presentedLift_gen n

/-- Canonical group isomorphism `ThompsonFPresented ≃* ThompsonGroupFUnit` from the finite
presentation onto the open unit-interval realization of Thompson's group $F$. -/
noncomputable def mulEquivUnit : ThompsonFPresented ≃* ThompsonGroupFUnit :=
  mulEquivReal.trans ThompsonGroupFUnit.mulEquivReal.symm

@[simp, grind =] theorem mulEquivUnit_genA : mulEquivUnit genA = ThompsonGroupFUnit.sigma := by
  apply ThompsonGroupFUnit.mulEquivReal.injective
  simp [mulEquivUnit]

@[simp, grind =] theorem mulEquivUnit_genB : mulEquivUnit genB = ThompsonGroupFUnit.tau := by
  apply ThompsonGroupFUnit.mulEquivReal.injective
  simp [mulEquivUnit]

/-- `ThompsonFPresented` is countable, inheriting countability from `ThompsonGroupFReal`. -/
instance instCountable : Countable ThompsonFPresented :=
  Function.Injective.countable mulEquivReal.injective

/-- `ThompsonFPresented` is nontrivial since `genA ≠ 1`. -/
instance instNontrivial : Nontrivial ThompsonFPresented := by
  refine ⟨⟨genA, 1, fun h ↦ ?_⟩⟩
  have h0 := DFunLike.congr_fun (congrArg (fun g : ThompsonGroupFReal ↦ (g : ℝ ≃o ℝ))
    (congrArg mulEquivReal h)) 0
  simp only [mulEquivReal_genA, map_one, OneMemClass.coe_one, ThompsonGroupFReal.coe_sigma,
    thompsonSigmaReal_apply] at h0
  change (0 : ℝ) - 1 = (0 : ℝ) at h0
  linarith

/-- `ThompsonFPresented` is infinite since the powers `genA ^ n` ($n \in \mathbb{N}$) are
pairwise distinct. -/
instance instInfinite : Infinite ThompsonFPresented := by
  refine Infinite.of_injective (fun n : ℕ ↦ genA ^ n) fun m n hmn ↦ ?_
  have h0 := DFunLike.congr_fun (congrArg (fun g : ThompsonGroupFReal ↦ (g : ℝ ≃o ℝ))
    (congrArg mulEquivReal hmn)) 0
  have hpow : ∀ k : ℕ, ((mulEquivReal (genA ^ k) : ThompsonGroupFReal) : ℝ ≃o ℝ) 0 = -(k : ℝ) := by
    intro k
    rw [map_pow, mulEquivReal_genA, Subgroup.coe_pow, ThompsonGroupFReal.coe_sigma,
      ← zpow_natCast, thompsonSigmaReal_zpow_apply]
    simp
  rw [hpow m, hpow n] at h0
  exact Nat.cast_injective (neg_inj.mp h0)

end ThompsonFPresented

/-! ### 3. Closed unit-interval representation $[0, 1]$ and compactly supported dyadic bumps -/

namespace OrderIso

private theorem eq_zero_or_one_of_not_mem_Ioo {t : Set.Icc (0 : ℝ) 1}
    (ht : (t : ℝ) ∉ Set.Ioo (0 : ℝ) 1) : (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  rcases t with ⟨x, hx0, hx1⟩
  rcases eq_or_lt_of_le hx0 with rfl | h0
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le hx1 with rfl | h1
    · exact Or.inr rfl
    · exact absurd ⟨h0, h1⟩ ht

/-- Endpoint-fixing extension of a single order automorphism of $(0, 1)$ to $[0, 1]$. -/
noncomputable def extendIooToIccOrderIso (f : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1 where
  toFun t :=
    if h : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1 then
      ⟨(f ⟨t.val, h⟩).val, Set.Ioo_subset_Icc_self (f ⟨t.val, h⟩).property⟩
    else t
  invFun t :=
    if h : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1 then
      ⟨(f.symm ⟨t.val, h⟩).val, Set.Ioo_subset_Icc_self (f.symm ⟨t.val, h⟩).property⟩
    else t
  left_inv t := by
    dsimp only
    by_cases h1 : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    · rw [dite_eq_left h1]
      have h2 : (f ⟨t.val, h1⟩ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := (f ⟨t.val, h1⟩).property
      rw [dite_eq_left h2]
      exact Subtype.ext (show (f.symm (f ⟨t.val, h1⟩) : ℝ) = t.val from
        congrArg Subtype.val (f.symm_apply_apply ⟨t.val, h1⟩))
    · rw [dite_eq_right h1, dite_eq_right h1]
  right_inv t := by
    dsimp only
    by_cases h1 : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    · rw [dite_eq_left h1]
      have h2 : (f.symm ⟨t.val, h1⟩ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := (f.symm ⟨t.val, h1⟩).property
      rw [dite_eq_left h2]
      exact Subtype.ext (show (f (f.symm ⟨t.val, h1⟩) : ℝ) = t.val from
        congrArg Subtype.val (f.apply_symm_apply ⟨t.val, h1⟩))
    · rw [dite_eq_right h1, dite_eq_right h1]
  map_rel_iff' := by
    intro a b
    change (if h : (a : ℝ) ∈ Set.Ioo (0 : ℝ) 1 then
      ⟨(f ⟨a.val, h⟩).val, Set.Ioo_subset_Icc_self (f ⟨a.val, h⟩).property⟩ else a) ≤
      (if h : (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1 then
        ⟨(f ⟨b.val, h⟩).val, Set.Ioo_subset_Icc_self (f ⟨b.val, h⟩).property⟩ else b) ↔ a ≤ b
    by_cases ha : (a : ℝ) ∈ Set.Ioo (0 : ℝ) 1 <;> by_cases hb : (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    · rw [dite_eq_left ha, dite_eq_left hb]
      exact f.map_rel_iff (a := ⟨a.val, ha⟩) (b := ⟨b.val, hb⟩)
    · rw [dite_eq_left ha, dite_eq_right hb]
      rcases eq_zero_or_one_of_not_mem_Ioo hb with hb0 | hb1 <;>
        change (f ⟨a.val, ha⟩ : ℝ) ≤ (b : ℝ) ↔ (a : ℝ) ≤ (b : ℝ)
      · rw [hb0]; exact iff_of_false (not_le.mpr (f ⟨a.val, ha⟩).property.1) (not_le.mpr ha.1)
      · rw [hb1]; exact iff_of_true (f ⟨a.val, ha⟩).property.2.le ha.2.le
    · rw [dite_eq_right ha, dite_eq_left hb]
      rcases eq_zero_or_one_of_not_mem_Ioo ha with ha0 | ha1 <;>
        change (a : ℝ) ≤ (f ⟨b.val, hb⟩ : ℝ) ↔ (a : ℝ) ≤ (b : ℝ)
      · rw [ha0]; exact iff_of_true (f ⟨b.val, hb⟩).property.1.le hb.1.le
      · rw [ha1]; exact iff_of_false (not_le.mpr (f ⟨b.val, hb⟩).property.2) (not_le.mpr hb.2)
    · rw [dite_eq_right ha, dite_eq_right hb]

/-- Canonical endpoint-fixing extension homomorphism from order automorphisms of $(0, 1)$
to order automorphisms of $[0, 1]$. -/
noncomputable def extendIooToIcc :
    (Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1) →* (Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) where
  toFun := extendIooToIccOrderIso
  map_one' := by
    apply RelIso.ext; intro t
    change extendIooToIccOrderIso 1 t = t
    dsimp only [extendIooToIccOrderIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    by_cases ht : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    · rw [dite_eq_left ht]; rfl
    · rw [dite_eq_right ht]
  map_mul' f g := by
    apply RelIso.ext; intro t
    rw [RelIso.mul_apply]
    change extendIooToIccOrderIso (f * g) t =
      extendIooToIccOrderIso f (extendIooToIccOrderIso g t)
    dsimp only [extendIooToIccOrderIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    by_cases ht : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    · rw [dite_eq_left ht, dite_eq_left ht, dite_eq_left (g ⟨t.val, ht⟩).property]; rfl
    · rw [dite_eq_right ht, dite_eq_right ht, dite_eq_right ht]

@[simp, grind =] theorem extendIooToIcc_zero (f : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1) :
    extendIooToIcc f 0 = 0 := by
  dsimp only [extendIooToIcc, extendIooToIccOrderIso, MonoidHom.coe_mk, OneHom.coe_mk,
    RelIso.coe_fn_mk, Equiv.coe_fn_mk]
  rw [dite_eq_right (by simp)]

@[simp, grind =] theorem extendIooToIcc_one (f : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1) :
    extendIooToIcc f 1 = 1 := by
  dsimp only [extendIooToIcc, extendIooToIccOrderIso, MonoidHom.coe_mk, OneHom.coe_mk,
    RelIso.coe_fn_mk, Equiv.coe_fn_mk]
  rw [dite_eq_right (by simp)]

/-- On interior points $t \in (0, 1)$, `OrderIso.extendIooToIcc f` agrees with `f`. -/
theorem extendIooToIcc_of_mem_Ioo (f : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1)
    {t : Set.Icc (0 : ℝ) 1} (ht : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    (extendIooToIcc f t : ℝ) = (f ⟨t.val, ht⟩ : ℝ) := by
  dsimp only [extendIooToIcc, extendIooToIccOrderIso, MonoidHom.coe_mk, OneHom.coe_mk,
    RelIso.coe_fn_mk, Equiv.coe_fn_mk]
  rw [dite_eq_left ht]

/-- `OrderIso.extendIooToIcc` is injective. -/
theorem extendIooToIcc_injective : Function.Injective extendIooToIcc := by
  intro f g hfg; ext x
  have hx := congrArg Subtype.val
    (DFunLike.congr_fun hfg ⟨x.val, Set.Ioo_subset_Icc_self x.property⟩)
  rw [extendIooToIcc_of_mem_Ioo f x.property, extendIooToIcc_of_mem_Ioo g x.property] at hx
  exact hx

end OrderIso

namespace ThompsonFPresented

/-- Canonical faithful representation of `ThompsonFPresented` by order automorphisms of
the closed unit interval $[0, 1]$. -/
noncomputable def toIccOrderIso :
    ThompsonFPresented →* (Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) :=
  (OrderIso.extendIooToIcc.comp ThompsonGroupFUnit.subtype).comp mulEquivUnit.toMonoidHom

theorem toIccOrderIso_def :
    toIccOrderIso =
      (OrderIso.extendIooToIcc.comp ThompsonGroupFUnit.subtype).comp mulEquivUnit.toMonoidHom :=
  rfl

/-- `ThompsonFPresented.toIccOrderIso` is injective. -/
theorem toIccOrderIso_injective : Function.Injective toIccOrderIso :=
  (OrderIso.extendIooToIcc_injective.comp Subtype.val_injective).comp mulEquivUnit.injective

@[simp, grind =] theorem toIccOrderIso_zero (g : ThompsonFPresented) :
    toIccOrderIso g 0 = 0 :=
  OrderIso.extendIooToIcc_zero _

@[simp, grind =] theorem toIccOrderIso_one (g : ThompsonFPresented) :
    toIccOrderIso g 1 = 1 :=
  OrderIso.extendIooToIcc_one _

/-- On interior points $t \in (0, 1)$, `toIccOrderIso g` agrees with `mulEquivUnit g`. -/
theorem toIccOrderIso_of_mem_Ioo (g : ThompsonFPresented) {t : Set.Icc (0 : ℝ) 1}
    (ht : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    (toIccOrderIso g t : ℝ) = ((mulEquivUnit g).val ⟨t.val, ht⟩ : ℝ) :=
  OrderIso.extendIooToIcc_of_mem_Ioo (mulEquivUnit g).val ht

/-- Canonical faithful representation of `ThompsonFPresented` by homeomorphisms of $[0, 1]$. -/
noncomputable def toIccHomeomorph :
    ThompsonFPresented →* (Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) where
  toFun g := (toIccOrderIso g).toHomeomorph
  map_one' := by ext t; simp
  map_mul' f g := by ext t; simp [RelIso.mul_apply, Homeomorph.mul_apply]

@[simp, grind =] theorem toIccHomeomorph_apply (g : ThompsonFPresented) (t : Set.Icc (0 : ℝ) 1) :
    toIccHomeomorph g t = toIccOrderIso g t := rfl

/-- `ThompsonFPresented.toIccHomeomorph` is injective. -/
theorem toIccHomeomorph_injective : Function.Injective toIccHomeomorph := fun _ _ h ↦
  toIccOrderIso_injective (RelIso.ext fun t ↦ DFunLike.congr_fun h t)

end ThompsonFPresented

namespace ThompsonGroupFReal

/-- Compactly supported positive bump element $\tau^{-1} \gamma_2 \in F_{\mathbb{R}}$,
fixing $(-\infty, 0] \cup [3, \infty)$ pointwise and strictly increasing points in $(0, 3)$. -/
noncomputable def bumpZeroThree : ThompsonGroupFReal := tau⁻¹ * gamma 2

theorem bumpZeroThree_def : bumpZeroThree = tau⁻¹ * gamma 2 := rfl

private theorem bumpZeroThree_apply_aux (x : ℝ) :
    (bumpZeroThree : ℝ ≃o ℝ) x = thompsonTauReal.symm (thompsonTauReal (x - 1) + 1) := by
  rw [bumpZeroThree_def, Subgroup.coe_mul, InvMemClass.coe_inv, coe_tau, RelIso.mul_apply,
    gamma_apply_of_pos (by omega : 0 < 2)]
  change thompsonTauReal.symm _ = _
  norm_num

/-- `bumpZeroThree` fixes every $x \le 0$. -/
theorem bumpZeroThree_eq_self_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    (bumpZeroThree : ℝ ≃o ℝ) x = x := by
  rw [bumpZeroThree_apply_aux, thompsonTauReal_of_nonpos (by linarith),
    show x - 1 + 1 = x by ring, thompsonTauReal_symm_apply, ite_eq_left hx]

/-- `bumpZeroThree` fixes every $x \ge 3$. -/
theorem bumpZeroThree_eq_self_of_three_le {x : ℝ} (hx : 3 ≤ x) :
    (bumpZeroThree : ℝ ≃o ℝ) x = x := by
  rw [bumpZeroThree_apply_aux, thompsonTauReal_of_two_le (by linarith),
    thompsonTauReal_symm_apply]
  split_ifs <;> linarith

/-- `bumpZeroThree` strictly increases every $x \in (0, 3)$. -/
theorem lt_bumpZeroThree_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx3 : x < 3) :
    x < (bumpZeroThree : ℝ ≃o ℝ) x := by
  rw [bumpZeroThree_apply_aux, thompsonTauReal_apply, thompsonTauReal_symm_apply]
  split_ifs <;> linarith

end ThompsonGroupFReal

namespace ThompsonFPresented

private theorem toIccOrderIso_eq_kappa_conj (g : ThompsonFPresented) {t : Set.Icc (0 : ℝ) 1}
    (ht : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    (toIccOrderIso g t : ℝ) =
      (thompsonKappa.symm ((mulEquivReal g : ℝ ≃o ℝ) (thompsonKappa ⟨t.val, ht⟩)) : ℝ) := by
  rw [toIccOrderIso_of_mem_Ioo g ht]
  have hconj : (mulEquivReal g : ℝ ≃o ℝ) =
      (thompsonKappa.symm.trans (mulEquivUnit g).val).trans thompsonKappa := by
    have h1 := ThompsonGroupFUnit.mulEquivReal_apply_coe (mulEquivUnit g)
    have h2 : ThompsonGroupFUnit.mulEquivReal (mulEquivUnit g) = mulEquivReal g := by
      simp [mulEquivUnit]
    rw [h2] at h1
    exact h1
  rw [hconj, OrderIso.trans_apply, OrderIso.trans_apply,
    thompsonKappa.symm_apply_apply, thompsonKappa.symm_apply_apply]

/-- **Localized positive dyadic bump in `ThompsonFPresented`**: for any unit dyadic rationals
$a < b$ in $(0, 1)$, there exists $g \in \text{ThompsonFPresented}$ whose action on $[0, 1]$
fixes $[0, a] \cup [b, 1]$ pointwise and strictly increases every point in $(a, b)$. -/
theorem exists_bump_pos_on_Ioo {a b : UnitDyadicRational} (hab : a < b) :
    ∃ g : ThompsonFPresented,
      (∀ t : Set.Icc (0 : ℝ) 1, (t : ℝ) ≤ a.val ∨ b.val ≤ (t : ℝ) → toIccOrderIso g t = t) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, a.val < (t : ℝ) ∧ (t : ℝ) < b.val → t < toIccOrderIso g t) := by
  let x : Fin 2 → DyadicRational := ![thompsonKappaDyadic a, thompsonKappaDyadic b]
  let y : Fin 2 → DyadicRational := ![(0 : DyadicRational), (3 : DyadicRational)]
  have hx : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x, thompsonKappaDyadic.strictMono hab]
  have hy : StrictMono y := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · change ((0 : DyadicRational) : ℝ) < ((3 : DyadicRational) : ℝ)
      rw [ZeroMemClass.coe_zero,
        show (3 : DyadicRational) = (1 : DyadicRational) + 1 + 1 by norm_num,
        AddMemClass.coe_add, AddMemClass.coe_add, OneMemClass.coe_one]
      norm_num
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  obtain ⟨h, hh⟩ := ThompsonGroupFReal.exists_smul_strictMono_eq hx hy
  have hha : (h : ℝ ≃o ℝ) (thompsonKappa a.toIoo) = 0 := by
    have h0 := congrArg Subtype.val (hh 0)
    simpa [x, y, ThompsonGroupFReal.val_smul_dyadic] using h0
  have hhb : (h : ℝ ≃o ℝ) (thompsonKappa b.toIoo) = 3 := by
    have h1 := congrArg Subtype.val (hh 1)
    have h3 : ((y 1 : DyadicRational) : ℝ) = 3 := by
      change ((3 : DyadicRational) : ℝ) = 3
      rw [show (3 : DyadicRational) = (1 : DyadicRational) + 1 + 1 by norm_num,
        AddMemClass.coe_add, AddMemClass.coe_add, OneMemClass.coe_one]
      norm_num
    simpa [x, ThompsonGroupFReal.val_smul_dyadic, h3] using h1
  let fR : ThompsonGroupFReal := h⁻¹ * ThompsonGroupFReal.bumpZeroThree * h
  refine ⟨mulEquivReal.symm fR, ?_, ?_⟩
  · intro t ht
    by_cases hIoo : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    · apply Subtype.ext
      rw [toIccOrderIso_eq_kappa_conj _ hIoo, MulEquiv.apply_symm_apply]
      have hfixR : (fR : ℝ ≃o ℝ) (thompsonKappa ⟨t.val, hIoo⟩) = thompsonKappa ⟨t.val, hIoo⟩ := by
        simp only [fR, Subgroup.coe_mul, InvMemClass.coe_inv, RelIso.mul_apply]
        rcases ht with hta | hbt
        · have hle : (h : ℝ ≃o ℝ) (thompsonKappa ⟨t.val, hIoo⟩) ≤ 0 :=
            (h.val.monotone (thompsonKappa.monotone (show (⟨t.val, hIoo⟩ : Set.Ioo (0 : ℝ) 1) ≤
                a.toIoo
              from hta))).trans_eq hha
          rw [ThompsonGroupFReal.bumpZeroThree_eq_self_of_nonpos hle]
          exact h.val.symm_apply_apply _
        · have hge : 3 ≤ (h : ℝ ≃o ℝ) (thompsonKappa ⟨t.val, hIoo⟩) :=
            hhb.symm.trans_le (h.val.monotone (thompsonKappa.monotone
              (show b.toIoo ≤ (⟨t.val, hIoo⟩ : Set.Ioo (0 : ℝ) 1) from hbt)))
          rw [ThompsonGroupFReal.bumpZeroThree_eq_self_of_three_le hge]
          exact h.val.symm_apply_apply _
      rw [hfixR]
      exact congrArg Subtype.val (thompsonKappa.symm_apply_apply ⟨t.val, hIoo⟩)
    · rcases OrderIso.eq_zero_or_one_of_not_mem_Ioo hIoo with ht0 | ht1
      · have hteq : t = 0 := Subtype.ext ht0
        rw [hteq, toIccOrderIso_zero]
      · have hteq : t = 1 := Subtype.ext ht1
        rw [hteq, toIccOrderIso_one]
  · intro t ⟨hta, htb⟩
    have hIoo : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_trans a.mem_Ioo.1 hta, lt_trans htb b.mem_Ioo.2⟩
    change (t : ℝ) < (toIccOrderIso (mulEquivReal.symm fR) t : ℝ)
    rw [toIccOrderIso_eq_kappa_conj _ hIoo, MulEquiv.apply_symm_apply]
    have hltR : thompsonKappa ⟨t.val, hIoo⟩ < (fR : ℝ ≃o ℝ) (thompsonKappa ⟨t.val, hIoo⟩) := by
      simp only [fR, Subgroup.coe_mul, InvMemClass.coe_inv, RelIso.mul_apply]
      have hgt0 : 0 < (h : ℝ ≃o ℝ) (thompsonKappa ⟨t.val, hIoo⟩) :=
        hha.symm.trans_lt (h.val.strictMono (thompsonKappa.strictMono
          (show a.toIoo < (⟨t.val, hIoo⟩ : Set.Ioo (0 : ℝ) 1) from hta)))
      have hlt3 : (h : ℝ ≃o ℝ) (thompsonKappa ⟨t.val, hIoo⟩) < 3 :=
        (h.val.strictMono (thompsonKappa.strictMono
          (show (⟨t.val, hIoo⟩ : Set.Ioo (0 : ℝ) 1) < b.toIoo from htb))).trans_eq hhb
      have hbump := ThompsonGroupFReal.lt_bumpZeroThree_of_mem_Ioo hgt0 hlt3
      have hstep := h.val.symm.strictMono hbump
      rwa [h.val.symm_apply_apply] at hstep
    have hstep : (⟨t.val, hIoo⟩ : Set.Ioo (0 : ℝ) 1) <
        thompsonKappa.symm ((fR : ℝ ≃o ℝ) (thompsonKappa ⟨t.val, hIoo⟩)) := by
      have h1 := thompsonKappa.symm.strictMono hltR
      rwa [thompsonKappa.symm_apply_apply] at h1
    exact hstep

/-- **Localized negative dyadic bump in `ThompsonFPresented`**: for any unit dyadic rationals
$a < b$ in $(0, 1)$, there exists $g \in \text{ThompsonFPresented}$ whose action on $[0, 1]$
fixes $[0, a] \cup [b, 1]$ pointwise and strictly decreases every point in $(a, b)$. -/
theorem exists_bump_neg_on_Ioo {a b : UnitDyadicRational} (hab : a < b) :
    ∃ g : ThompsonFPresented,
      (∀ t : Set.Icc (0 : ℝ) 1, (t : ℝ) ≤ a.val ∨ b.val ≤ (t : ℝ) → toIccOrderIso g t = t) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, a.val < (t : ℝ) ∧ (t : ℝ) < b.val → toIccOrderIso g t < t) := by
  obtain ⟨g, hfix, hpos⟩ := exists_bump_pos_on_Ioo hab
  refine ⟨g⁻¹, ?_, ?_⟩
  · intro t ht
    rw [map_inv]
    exact (toIccOrderIso g).symm_apply_eq.mpr (hfix t ht).symm
  · intro t ⟨hta, htb⟩
    rw [map_inv]
    set s : Set.Icc (0 : ℝ) 1 := (toIccOrderIso g)⁻¹ t
    have haIcc : a.val ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self a.mem_Ioo
    have hbIcc : b.val ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self b.mem_Ioo
    have hfix_a : (toIccOrderIso g)⁻¹ ⟨a.val, haIcc⟩ = ⟨a.val, haIcc⟩ :=
      (toIccOrderIso g).symm_apply_eq.mpr (hfix ⟨a.val, haIcc⟩ (Or.inl le_rfl)).symm
    have hfix_b : (toIccOrderIso g)⁻¹ ⟨b.val, hbIcc⟩ = ⟨b.val, hbIcc⟩ :=
      (toIccOrderIso g).symm_apply_eq.mpr (hfix ⟨b.val, hbIcc⟩ (Or.inr le_rfl)).symm
    have hsa : a.val < (s : ℝ) := by
      have h1 : (⟨a.val, haIcc⟩ : Set.Icc (0 : ℝ) 1) < t := hta
      have h2 : (toIccOrderIso g)⁻¹ ⟨a.val, haIcc⟩ < s := (toIccOrderIso g).symm.strictMono h1
      rw [hfix_a] at h2
      exact Subtype.mk_lt_mk.mp h2
    have hsb : (s : ℝ) < b.val := by
      have h1 : t < (⟨b.val, hbIcc⟩ : Set.Icc (0 : ℝ) 1) := htb
      have h2 : s < (toIccOrderIso g)⁻¹ ⟨b.val, hbIcc⟩ := (toIccOrderIso g).symm.strictMono h1
      rw [hfix_b] at h2
      exact Subtype.mk_lt_mk.mp h2
    have hlt := hpos s ⟨hsa, hsb⟩
    simpa [s, OrderIso.apply_symm_apply] using hlt

end ThompsonFPresented

namespace ThompsonFPresented

/-! ### 4. Explicit piecewise-linear dyadic bump on $[p / 2^q, (p + 1) / 2^q]$ -/

private noncomputable def unitBumpVal (u : ℝ) : ℝ :=
  if u ≤ 0 then u
  else if u ≤ 1 / 4 then 2 * u
  else if u ≤ 1 / 2 then u + 1 / 4
  else if u ≤ 1 then u / 2 + 1 / 2
  else u

private noncomputable def unitBumpInvVal (v : ℝ) : ℝ :=
  if v ≤ 0 then v
  else if v ≤ 1 / 2 then v / 2
  else if v ≤ 3 / 4 then v - 1 / 4
  else if v ≤ 1 then 2 * v - 1
  else v

private theorem unitBumpVal_left_inv (u : ℝ) : unitBumpInvVal (unitBumpVal u) = u := by
  dsimp only [unitBumpVal, unitBumpInvVal]
  by_cases h1 : u ≤ 0
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1]; by_cases h2 : u ≤ 1 / 4
    · rw [ite_eq_left h2, ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring
    · rw [ite_eq_right h2]; by_cases h3 : u ≤ 1 / 2
      · rw [ite_eq_left h3, ite_eq_right (by linarith), ite_eq_right (by linarith),
          ite_eq_left (by linarith)]; ring
      · rw [ite_eq_right h3]; by_cases h4 : u ≤ 1
        · rw [ite_eq_left h4, ite_eq_right (by linarith), ite_eq_right (by linarith),
            ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring
        · rw [ite_eq_right h4, ite_eq_right (by linarith), ite_eq_right (by linarith),
            ite_eq_right (by linarith), ite_eq_right (by linarith)]

private theorem unitBumpVal_right_inv (v : ℝ) : unitBumpVal (unitBumpInvVal v) = v := by
  dsimp only [unitBumpVal, unitBumpInvVal]
  by_cases h1 : v ≤ 0
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1]; by_cases h2 : v ≤ 1 / 2
    · rw [ite_eq_left h2, ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring
    · rw [ite_eq_right h2]; by_cases h3 : v ≤ 3 / 4
      · rw [ite_eq_left h3, ite_eq_right (by linarith), ite_eq_right (by linarith),
          ite_eq_left (by linarith)]; ring
      · rw [ite_eq_right h3]; by_cases h4 : v ≤ 1
        · rw [ite_eq_left h4, ite_eq_right (by linarith), ite_eq_right (by linarith),
            ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring
        · rw [ite_eq_right h4, ite_eq_right (by linarith), ite_eq_right (by linarith),
            ite_eq_right (by linarith), ite_eq_right (by linarith)]

private theorem unitBumpVal_strictMono : StrictMono unitBumpVal := by
  intro x y hxy; dsimp only [unitBumpVal]
  by_cases hx1 : x ≤ 0 <;> by_cases hy1 : y ≤ 0
  · rw [ite_eq_left hx1, ite_eq_left hy1]; exact hxy
  · rw [ite_eq_left hx1, ite_eq_right hy1]; split_ifs <;> linarith
  · linarith
  · rw [ite_eq_right hx1, ite_eq_right hy1]
    by_cases hx2 : x ≤ 1 / 4 <;> by_cases hy2 : y ≤ 1 / 4
    · rw [ite_eq_left hx2, ite_eq_left hy2]; linarith
    · rw [ite_eq_left hx2, ite_eq_right hy2]; split_ifs <;> linarith
    · linarith
    · rw [ite_eq_right hx2, ite_eq_right hy2]
      by_cases hx3 : x ≤ 1 / 2 <;> by_cases hy3 : y ≤ 1 / 2
      · rw [ite_eq_left hx3, ite_eq_left hy3]; linarith
      · rw [ite_eq_left hx3, ite_eq_right hy3]; split_ifs <;> linarith
      · linarith
      · rw [ite_eq_right hx3, ite_eq_right hy3]; split_ifs <;> linarith

/-- Piecewise-linear real formula for the positive dyadic bump on $[p / 2^q, (p + 1) / 2^q]$. -/
noncomputable def dyadicBumpPosVal (p q : ℕ) (t : ℝ) : ℝ :=
  if t ≤ (p : ℝ) / (2 : ℝ) ^ q then t
  else if t ≤ (p : ℝ) / (2 : ℝ) ^ q + 1 / (2 : ℝ) ^ (q + 2) then 2 * t - (p : ℝ) / (2 : ℝ) ^ q
  else if t ≤ (p : ℝ) / (2 : ℝ) ^ q + 1 / (2 : ℝ) ^ (q + 1) then t + 1 / (2 : ℝ) ^ (q + 2)
  else if t ≤ ((p : ℝ) + 1) / (2 : ℝ) ^ q then (1 / 2) * t + ((p : ℝ) + 1) / (2 : ℝ) ^ (q + 1)
  else t

/-- Explicit piecewise-linear inverse formula for `dyadicBumpPosVal`. -/
noncomputable def dyadicBumpPosInvVal (p q : ℕ) (y : ℝ) : ℝ :=
  if y ≤ (p : ℝ) / (2 : ℝ) ^ q then y
  else if y ≤ (p : ℝ) / (2 : ℝ) ^ q + 1 / (2 : ℝ) ^ (q + 1) then (y + (p : ℝ) / (2 : ℝ) ^ q) / 2
  else if y ≤ (p : ℝ) / (2 : ℝ) ^ q + 3 / (2 : ℝ) ^ (q + 2) then y - 1 / (2 : ℝ) ^ (q + 2)
  else if y ≤ ((p : ℝ) + 1) / (2 : ℝ) ^ q then 2 * y - ((p : ℝ) + 1) / (2 : ℝ) ^ q
  else y

private theorem le_shift_iff {c t p k : ℝ} (hc : 0 < c) :
    t ≤ p / c + k / c ↔ c * t - p ≤ k := by
  have h : t ≤ (p + k) / c ↔ t * c ≤ p + k := le_div_iff₀ hc
  rw [← add_div, h, mul_comm]; constructor <;> intro hk <;> linarith

private theorem dyadicBumpPosVal_eq_unit (p q : ℕ) (t : ℝ) :
    dyadicBumpPosVal p q t =
      (p : ℝ) / (2 : ℝ) ^ q + unitBumpVal ((2 : ℝ) ^ q * t - p) / (2 : ℝ) ^ q := by
  have h2q : (0 : ℝ) < (2 : ℝ) ^ q := pow_pos (by norm_num) q
  have h2q1 : (1 : ℝ) / (2 : ℝ) ^ (q + 1) = (1 / 2) / (2 : ℝ) ^ q := by rw [pow_succ]; field_simp
  have h2q2 : (1 : ℝ) / (2 : ℝ) ^ (q + 2) = (1 / 4) / (2 : ℝ) ^ q := by
    rw [pow_succ, pow_succ]; field_simp; norm_num
  have h4 : ((p : ℝ) + 1) / (2 : ℝ) ^ q = (p : ℝ) / (2 : ℝ) ^ q + 1 / (2 : ℝ) ^ q := by
    rw [add_div]
  have h0 : t ≤ (p : ℝ) / (2 : ℝ) ^ q ↔ (2 : ℝ) ^ q * t - p ≤ 0 := by
    simpa using le_shift_iff (k := 0) h2q
  dsimp only [dyadicBumpPosVal, unitBumpVal]
  rw [h2q1, h2q2, h4]
  simp only [h0, le_shift_iff h2q]
  split_ifs <;> (try rw [pow_succ]) <;> field_simp <;> ring

private theorem dyadicBumpPosInvVal_eq_unit (p q : ℕ) (y : ℝ) :
    dyadicBumpPosInvVal p q y =
      (p : ℝ) / (2 : ℝ) ^ q + unitBumpInvVal ((2 : ℝ) ^ q * y - p) / (2 : ℝ) ^ q := by
  have h2q : (0 : ℝ) < (2 : ℝ) ^ q := pow_pos (by norm_num) q
  have h2q1 : (1 : ℝ) / (2 : ℝ) ^ (q + 1) = (1 / 2) / (2 : ℝ) ^ q := by rw [pow_succ]; field_simp
  have h2q2 : (1 : ℝ) / (2 : ℝ) ^ (q + 2) = (1 / 4) / (2 : ℝ) ^ q := by
    rw [pow_succ, pow_succ]; field_simp; norm_num
  have h3q2 : (3 : ℝ) / (2 : ℝ) ^ (q + 2) = (3 / 4) / (2 : ℝ) ^ q := by
    rw [pow_succ, pow_succ]; field_simp; norm_num
  have h4 : ((p : ℝ) + 1) / (2 : ℝ) ^ q = (p : ℝ) / (2 : ℝ) ^ q + 1 / (2 : ℝ) ^ q := by
    rw [add_div]
  have h0 : y ≤ (p : ℝ) / (2 : ℝ) ^ q ↔ (2 : ℝ) ^ q * y - p ≤ 0 := by
    simpa using le_shift_iff (k := 0) h2q
  dsimp only [dyadicBumpPosInvVal, unitBumpInvVal]
  rw [h2q1, h2q2, h3q2, h4]
  simp only [h0, le_shift_iff h2q]
  split_ifs <;> field_simp <;> ring

private theorem unitBumpVal_bounds (u : ℝ) :
    (0 ≤ u → 0 ≤ unitBumpVal u) ∧ (u ≤ 1 → unitBumpVal u ≤ 1) ∧
    (u ≤ 0 → unitBumpVal u = u) ∧ (1 ≤ u → unitBumpVal u = u) := by
  dsimp only [unitBumpVal]; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hu <;> split_ifs <;> linarith

private theorem unitBumpInvVal_bounds (v : ℝ) :
    (0 ≤ v → 0 ≤ unitBumpInvVal v) ∧ (v ≤ 1 → unitBumpInvVal v ≤ 1) ∧
    (v ≤ 0 → unitBumpInvVal v = v) ∧ (1 ≤ v → unitBumpInvVal v = v) := by
  dsimp only [unitBumpInvVal]; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hv <;> split_ifs <;> linarith

/-- Explicit piecewise-linear dyadic bump order automorphism on $[0, 1]$ supported on
$(p / 2^q, (p + 1) / 2^q)$, with slopes $2, 1, 1/2$ on the three subintervals of
$[p / 2^q, (p + 1) / 2^q]$ and fourth branch $(1 / 2) t + (p + 1) / 2^{q + 1}$. -/
noncomputable def dyadicBumpPos (p q : ℕ) (hp : p < 2 ^ q) :
    Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1 where
  toFun t := ⟨dyadicBumpPosVal p q t.val, by
    have h2q : (0 : ℝ) < (2 : ℝ) ^ q := pow_pos (by norm_num) q
    have hp1 : ((p : ℝ) + 1) ≤ (2 : ℝ) ^ q := by exact_mod_cast hp
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    rw [dyadicBumpPosVal_eq_unit, ← add_div]
    set u := (2 : ℝ) ^ q * t.val - p
    obtain ⟨h0, h1, hle, hge⟩ := unitBumpVal_bounds u
    have hu_lo : 0 ≤ p + u := by dsimp only [u]; nlinarith [t.property.1]
    have hu_hi : p + u ≤ (2 : ℝ) ^ q := by dsimp only [u]; nlinarith [t.property.2]
    constructor
    · refine div_nonneg ?_ h2q.le
      rcases le_or_gt u 0 with h | h
      · rw [hle h]; linarith
      · linarith [h0 h.le]
    · refine (div_le_one h2q).mpr ?_
      rcases le_or_gt u 1 with h | h
      · linarith [h1 h]
      · rw [hge h.le]; linarith⟩
  invFun y := ⟨dyadicBumpPosInvVal p q y.val, by
    have h2q : (0 : ℝ) < (2 : ℝ) ^ q := pow_pos (by norm_num) q
    have hp1 : ((p : ℝ) + 1) ≤ (2 : ℝ) ^ q := by exact_mod_cast hp
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    rw [dyadicBumpPosInvVal_eq_unit, ← add_div]
    set v := (2 : ℝ) ^ q * y.val - p
    obtain ⟨h0, h1, hle, hge⟩ := unitBumpInvVal_bounds v
    have hv_lo : 0 ≤ p + v := by dsimp only [v]; nlinarith [y.property.1]
    have hv_hi : p + v ≤ (2 : ℝ) ^ q := by dsimp only [v]; nlinarith [y.property.2]
    constructor
    · refine div_nonneg ?_ h2q.le
      rcases le_or_gt v 0 with h | h
      · rw [hle h]; linarith
      · linarith [h0 h.le]
    · refine (div_le_one h2q).mpr ?_
      rcases le_or_gt v 1 with h | h
      · linarith [h1 h]
      · rw [hge h.le]; linarith⟩
  left_inv t := by
    apply Subtype.ext; dsimp only
    have h2q : (2 : ℝ) ^ q ≠ 0 := pow_ne_zero q two_ne_zero
    rw [dyadicBumpPosInvVal_eq_unit, dyadicBumpPosVal_eq_unit]
    have harg : (2 : ℝ) ^ q * ((p : ℝ) / (2 : ℝ) ^ q +
        unitBumpVal ((2 : ℝ) ^ q * t.val - p) / (2 : ℝ) ^ q) - p =
        unitBumpVal ((2 : ℝ) ^ q * t.val - p) := by field_simp; ring
    rw [harg, unitBumpVal_left_inv]; field_simp; ring
  right_inv y := by
    apply Subtype.ext; dsimp only
    have h2q : (2 : ℝ) ^ q ≠ 0 := pow_ne_zero q two_ne_zero
    rw [dyadicBumpPosVal_eq_unit, dyadicBumpPosInvVal_eq_unit]
    have harg : (2 : ℝ) ^ q * ((p : ℝ) / (2 : ℝ) ^ q +
        unitBumpInvVal ((2 : ℝ) ^ q * y.val - p) / (2 : ℝ) ^ q) - p =
        unitBumpInvVal ((2 : ℝ) ^ q * y.val - p) := by field_simp; ring
    rw [harg, unitBumpVal_right_inv]; field_simp; ring
  map_rel_iff' := by
    intro a b
    have h2q : (0 : ℝ) < (2 : ℝ) ^ q := pow_pos (by norm_num) q
    have hsm : StrictMono (dyadicBumpPosVal p q) := fun x y hxy ↦ by
      rw [dyadicBumpPosVal_eq_unit, dyadicBumpPosVal_eq_unit]
      have harg : (2 : ℝ) ^ q * x - p < (2 : ℝ) ^ q * y - p := by nlinarith
      have hlt := unitBumpVal_strictMono harg
      linarith [div_lt_div_of_pos_right hlt h2q]
    exact hsm.le_iff_le

theorem dyadicBumpPos_apply (p q : ℕ) (hp : p < 2 ^ q) (t : Set.Icc (0 : ℝ) 1) :
    (dyadicBumpPos p q hp t : ℝ) =
      if (t : ℝ) ≤ (p : ℝ) / (2 : ℝ) ^ q then (t : ℝ)
      else if (t : ℝ) ≤ (p : ℝ) / (2 : ℝ) ^ q + 1 / (2 : ℝ) ^ (q + 2) then
        2 * (t : ℝ) - (p : ℝ) / (2 : ℝ) ^ q
      else if (t : ℝ) ≤ (p : ℝ) / (2 : ℝ) ^ q + 1 / (2 : ℝ) ^ (q + 1) then
        (t : ℝ) + 1 / (2 : ℝ) ^ (q + 2)
      else if (t : ℝ) ≤ ((p : ℝ) + 1) / (2 : ℝ) ^ q then
        (1 / 2) * (t : ℝ) + ((p : ℝ) + 1) / (2 : ℝ) ^ (q + 1)
      else (t : ℝ) := rfl

/-- `dyadicBumpPos p q hp` fixes every point outside $(p / 2^q, (p + 1) / 2^q)$. -/
theorem dyadicBumpPos_eq_self_of_not_mem_Ioo (p q : ℕ) (hp : p < 2 ^ q)
    {t : Set.Icc (0 : ℝ) 1}
    (ht : (t : ℝ) ≤ (p : ℝ) / (2 : ℝ) ^ q ∨ ((p : ℝ) + 1) / (2 : ℝ) ^ q ≤ (t : ℝ)) :
    dyadicBumpPos p q hp t = t := by
  apply Subtype.ext
  have h2q : (0 : ℝ) < (2 : ℝ) ^ q := pow_pos (by norm_num) q
  change dyadicBumpPosVal p q t.val = t.val
  rw [dyadicBumpPosVal_eq_unit]; dsimp only [unitBumpVal]
  rcases ht with hle | hge
  · have hu : (2 : ℝ) ^ q * t.val - p ≤ 0 := by
      have := (le_div_iff₀ h2q).mp hle; linarith
    rw [ite_eq_left hu]; field_simp; ring
  · have hu : 1 ≤ (2 : ℝ) ^ q * t.val - p := by
      have := (div_le_iff₀ h2q).mp hge; linarith
    split_ifs <;> field_simp <;> linarith

/-- `dyadicBumpPos p q hp` strictly increases every point in $(p / 2^q, (p + 1) / 2^q)$. -/
theorem lt_dyadicBumpPos_of_mem_Ioo (p q : ℕ) (hp : p < 2 ^ q)
    {t : Set.Icc (0 : ℝ) 1}
    (ht1 : (p : ℝ) / (2 : ℝ) ^ q < (t : ℝ))
    (ht2 : (t : ℝ) < ((p : ℝ) + 1) / (2 : ℝ) ^ q) :
    t < dyadicBumpPos p q hp t := by
  have h2q : (0 : ℝ) < (2 : ℝ) ^ q := pow_pos (by norm_num) q
  change (t : ℝ) < dyadicBumpPosVal p q t.val
  rw [dyadicBumpPosVal_eq_unit]
  have hu0 : 0 < (2 : ℝ) ^ q * t.val - p := by
    have := (div_lt_iff₀ h2q).mp ht1; linarith
  have hu1 : (2 : ℝ) ^ q * t.val - p < 1 := by
    have := (lt_div_iff₀ h2q).mp ht2; linarith
  have hlt : (2 : ℝ) ^ q * t.val - p < unitBumpVal ((2 : ℝ) ^ q * t.val - p) := by
    dsimp only [unitBumpVal]; split_ifs <;> linarith
  have hdiv := div_lt_div_of_pos_right hlt h2q
  have hident : (p : ℝ) / (2 : ℝ) ^ q + ((2 : ℝ) ^ q * t.val - p) / (2 : ℝ) ^ q = t.val := by
    field_simp; ring
  linarith

/-- Exact characterization of the open support of `dyadicBumpPos p q hp`:
`dyadicBumpPos p q hp t ≠ t` if and only if $t \in (p / 2^q, (p + 1) / 2^q)$. -/
@[simp] theorem dyadicBumpPos_ne_self_iff (p q : ℕ) (hp : p < 2 ^ q)
    (t : Set.Icc (0 : ℝ) 1) :
    dyadicBumpPos p q hp t ≠ t ↔
      (p : ℝ) / (2 : ℝ) ^ q < (t : ℝ) ∧ (t : ℝ) < ((p : ℝ) + 1) / (2 : ℝ) ^ q := by
  constructor
  · intro hne
    by_contra hnot
    rw [not_and_or, not_lt, not_lt] at hnot
    exact hne (dyadicBumpPos_eq_self_of_not_mem_Ioo p q hp hnot)
  · rintro ⟨h1, h2⟩
    exact (lt_dyadicBumpPos_of_mem_Ioo p q hp h1 h2).ne'

@[simp, grind =] theorem dyadicBumpPos_zero (p q : ℕ) (hp : p < 2 ^ q) :
    dyadicBumpPos p q hp 0 = 0 :=
  dyadicBumpPos_eq_self_of_not_mem_Ioo p q hp
    (Or.inl (div_nonneg (Nat.cast_nonneg p) (pow_nonneg (by norm_num) q)))

@[simp, grind =] theorem dyadicBumpPos_one (p q : ℕ) (hp : p < 2 ^ q) :
    dyadicBumpPos p q hp 1 = 1 :=
  dyadicBumpPos_eq_self_of_not_mem_Ioo p q hp
    (Or.inr ((div_le_one (pow_pos (by norm_num) q)).mpr (by exact_mod_cast hp)))

end ThompsonFPresented
