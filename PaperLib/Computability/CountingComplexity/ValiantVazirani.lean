module

public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Valiant--Vazirani Isolation Lemma over $\mathbb{F}_2$

This module establishes the combinatorial Valiant--Vazirani isolation theorem over $\mathbb{F}_2$
via pairwise-independent affine linear hash families:

- **Affine $\mathbb{F}_2$-linear hashes**: `Computability.boolDot` and
  `Computability.affineHashEval`, with unapplied definitional lemmas `Computability.boolDot_def`
  and `Computability.affineHashEval_def`.
- **Exact uniformity and pairwise independence**: `Computability.affineHashEval_uniform` and
  `Computability.affineHashEval_pairwise`.
- **Quantitative and existential $1/8$-isolation**: `Computability.valiantVazirani_isolation` and
  `Computability.valiantVazirani_isolation_exists`.

All results are proved directly under standard Lean axioms using elementary finite counting.

## Main declarations

- `Computability.boolDot`, `Computability.boolDot_def`
- `Computability.affineHashEval`, `Computability.affineHashEval_def`
- `Computability.affineHashEval_uniform`, `Computability.affineHashEval_pairwise`
- `Computability.valiantVazirani_isolation`, `Computability.valiantVazirani_isolation_exists`

## References

* Christian Ikenmeyer, Igor Pak, Greta Panova, *Positivity of the Symmetric Group Characters Is
  as Hard as the Polynomial Time Hierarchy*, arXiv:2207.05423 (2023) (source licensed under CC
  BY 4.0).
-/

public section

namespace Computability

/-! ### Affine $\mathbb{F}_2$-Linear Hash Family -/

/-- $\mathbb{F}_2$ inner product of two Boolean vectors `a, w : Fin m → Bool`, defined as the parity
of the number of coordinates where both vectors are `true`. -/
def boolDot {m : ℕ} (a w : Fin m → Bool) : Bool :=
  decide ((Finset.univ.filter fun j : Fin m ↦ (a j && w j) = true).card % 2 = 1)

/-- Definitional unfolding of `boolDot`. -/
lemma boolDot_def {m : ℕ} (a w : Fin m → Bool) :
    boolDot a w =
      decide ((Finset.univ.filter fun j : Fin m ↦ (a j && w j) = true).card % 2 = 1) := by
  rfl

/-- Evaluation of a `k`-equation affine $\mathbb{F}_2$-linear hash
`h : Fin k → (Fin m → Bool) × Bool` at `w : Fin m → Bool`: returns `true` iff every affine
equation `boolDot (h i).1 w = (h i).2` holds. -/
def affineHashEval (k m : ℕ) (h : Fin k → (Fin m → Bool) × Bool) (w : Fin m → Bool) : Bool :=
  decide (∀ i : Fin k, boolDot (h i).1 w = (h i).2)

/-- Definitional unfolding of `affineHashEval`. -/
lemma affineHashEval_def (k m : ℕ) (h : Fin k → (Fin m → Bool) × Bool) (w : Fin m → Bool) :
    affineHashEval k m h w = decide (∀ i : Fin k, boolDot (h i).1 w = (h i).2) := by
  rfl

private lemma boolDot_update_not {m : ℕ} (a w : Fin m → Bool) (j₀ : Fin m) :
    boolDot (Function.update a j₀ (!a j₀)) w = xor (boolDot a w) (w j₀) := by
  simp only [boolDot]
  cases hw : w j₀
  · simp only [Bool.xor_false]
    have hfilt : (Finset.univ.filter fun j : Fin m ↦
        (Function.update a j₀ (!a j₀) j && w j) = true) =
        Finset.univ.filter fun j : Fin m ↦ (a j && w j) = true := by
      ext j; by_cases hj : j = j₀
      · subst hj; simp [hw]
      · simp [hj]
    rw [hfilt]
  · simp only [Bool.xor_true]
    set S := Finset.univ.filter fun j : Fin m ↦ (a j && w j) = true
    set S' := Finset.univ.filter fun j : Fin m ↦ (Function.update a j₀ (!a j₀) j && w j) = true
    cases ha : a j₀
    · have hj₀ : j₀ ∉ S := by simp [S, ha]
      have hS' : S' = insert j₀ S := by
        ext j; by_cases hj : j = j₀
        · subst hj; simp [S', ha, hw]
        · simp [S, S', hj]
      rw [hS', Finset.card_insert_of_notMem hj₀]
      rcases Nat.mod_two_eq_zero_or_one S.card with h | h <;> simp [Nat.add_mod, h]
    · have hj₀ : j₀ ∉ S' := by simp [S', ha]
      have hS : S = insert j₀ S' := by
        ext j; by_cases hj : j = j₀
        · subst hj; simp [S, ha, hw]
        · simp [S, S', hj]
      rw [hS, Finset.card_insert_of_notMem hj₀]
      rcases Nat.mod_two_eq_zero_or_one S'.card with h | h <;> simp [Nat.add_mod, h]

private def extendCoord {m : ℕ} (j₀ : Fin m) (r : {j : Fin m // j ≠ j₀} → Bool) (c : Bool) :
    Fin m → Bool :=
  fun j ↦ if h : j = j₀ then c else r ⟨j, h⟩

private lemma boolDot_extendCoord {m : ℕ} (j₀ : Fin m)
    (r : {j : Fin m // j ≠ j₀} → Bool) (c : Bool) (w : Fin m → Bool) :
    boolDot (extendCoord j₀ r c) w = xor (boolDot (extendCoord j₀ r false) w) (c && w j₀) := by
  cases c
  · simp
  · have hupd : extendCoord j₀ r true =
        Function.update (extendCoord j₀ r false) j₀ (!(extendCoord j₀ r false j₀)) := by
      funext j; by_cases hj : j = j₀
      · subst hj; simp [extendCoord]
      · simp [extendCoord, hj]
    rw [hupd, boolDot_update_not, Bool.true_and]

/-! ### Uniformity, Pairwise Independence, and Isolation -/

/-- Uniformity of the affine $\mathbb{F}_2$-linear hash family: for every `w : Fin m → Bool`,
exactly a $2^{-k}$ fraction of `k`-equation affine hashes satisfy
`affineHashEval k m h w = true`. -/
theorem affineHashEval_uniform (k m : ℕ) (w : Fin m → Bool) :
    (Finset.univ.filter fun h : Fin k → (Fin m → Bool) × Bool ↦
      affineHashEval k m h w = true).card * 2 ^ k =
      Fintype.card (Fin k → (Fin m → Bool) × Bool) := by
  have hcard : (Finset.univ.filter fun h : Fin k → (Fin m → Bool) × Bool ↦
      affineHashEval k m h w = true).card = Fintype.card (Fin k → Fin m → Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun h _ i ↦ (h i).1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro h₁ hh₁ h₂ hh₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, affineHashEval,
        decide_eq_true_eq] at hh₁ hh₂
      funext i
      have h1 : (h₁ i).1 = (h₂ i).1 := congrFun heq i
      exact Prod.ext h1 (by rw [← hh₁ i, ← hh₂ i, h1])
    · intro A _
      refine ⟨fun i ↦ (A i, boolDot (A i) w), ?_, rfl⟩
      simp [affineHashEval]
  rw [hcard, Fintype.card_pi, Fintype.card_pi]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, mul_pow]

/-- Pairwise independence of the affine $\mathbb{F}_2$-linear hash family: for any two distinct
vectors `w₁ ≠ w₂ : Fin m → Bool`, exactly a $2^{-2k}$ fraction of `k`-equation affine hashes
simultaneously satisfy `affineHashEval k m h w₁ = true` and `affineHashEval k m h w₂ = true`. -/
theorem affineHashEval_pairwise (k m : ℕ) {w₁ w₂ : Fin m → Bool} (hne : w₁ ≠ w₂) :
    (Finset.univ.filter fun h : Fin k → (Fin m → Bool) × Bool ↦
      affineHashEval k m h w₁ = true ∧ affineHashEval k m h w₂ = true).card * 2 ^ (2 * k) =
      Fintype.card (Fin k → (Fin m → Bool) × Bool) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, w₁ j₀ ≠ w₂ j₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hm : 1 ≤ m := Nat.zero_lt_of_lt j₀.isLt
  have hcard : (Finset.univ.filter fun h : Fin k → (Fin m → Bool) × Bool ↦
      affineHashEval k m h w₁ = true ∧ affineHashEval k m h w₂ = true).card =
      Fintype.card (Fin k → ({j : Fin m // j ≠ j₀} → Bool)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun h _ i j ↦ (h i).1 j.val) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro h₁ hh₁ h₂ hh₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, affineHashEval,
        decide_eq_true_eq] at hh₁ hh₂
      funext i
      let r : {j : Fin m // j ≠ j₀} → Bool := fun j ↦ (h₁ i).1 j.val
      have hrow : ∀ (h : Fin k → (Fin m → Bool) × Bool),
          (∀ j : {j : Fin m // j ≠ j₀}, (h i).1 j.val = r j) →
          (h i).1 = extendCoord j₀ r ((h i).1 j₀) := fun h hr ↦ by
        funext j; by_cases hj : j = j₀
        · subst hj; simp [extendCoord]
        · simp [extendCoord, hj, hr ⟨j, hj⟩]
      have h1eq : (h₁ i).1 = extendCoord j₀ r ((h₁ i).1 j₀) := hrow h₁ fun _ ↦ rfl
      have h2eq : (h₂ i).1 = extendCoord j₀ r ((h₂ i).1 j₀) :=
        hrow h₂ fun j ↦ (congrFun (congrFun heq i) j).symm
      have heq1 := hh₁.1 i; have heq2 := hh₁.2 i
      have hfq1 := hh₂.1 i; have hfq2 := hh₂.2 i
      rw [h1eq, boolDot_extendCoord] at heq1 heq2
      rw [h2eq, boolDot_extendCoord] at hfq1 hfq2
      set d₁ := boolDot (extendCoord j₀ r false) w₁
      set d₂ := boolDot (extendCoord j₀ r false) w₂
      have hcb : (h₁ i).1 j₀ = (h₂ i).1 j₀ ∧ (h₁ i).2 = (h₂ i).2 := by
        cases hw1 : w₁ j₀ <;> cases hw2 : w₂ j₀
        · exact (hj₀ (hw1.trans hw2.symm)).elim
        · simp only [hw1, hw2] at heq1 heq2 hfq1 hfq2
          cases hc1 : (h₁ i).1 j₀ <;> cases hc2 : (h₂ i).1 j₀ <;>
            cases hd1 : d₁ <;> cases hd2 : d₂ <;> simp_all
        · simp only [hw1, hw2] at heq1 heq2 hfq1 hfq2
          cases hc1 : (h₁ i).1 j₀ <;> cases hc2 : (h₂ i).1 j₀ <;>
            cases hd1 : d₁ <;> cases hd2 : d₂ <;> simp_all
        · exact (hj₀ (hw1.trans hw2.symm)).elim
      exact Prod.ext (by rw [h1eq, h2eq, hcb.1]) hcb.2
    · intro R _
      let h : Fin k → (Fin m → Bool) × Bool := fun i ↦
        let d₁ := boolDot (extendCoord j₀ (R i) false) w₁
        let d₂ := boolDot (extendCoord j₀ (R i) false) w₂
        (extendCoord j₀ (R i) (xor d₁ d₂), if w₁ j₀ then d₂ else d₁)
      refine ⟨h, ?_, funext fun i ↦ funext fun j ↦ by simp [h, extendCoord, j.property]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, affineHashEval, decide_eq_true_eq]
      constructor <;> intro i <;>
        (dsimp only [h]; rw [boolDot_extendCoord]
         cases hw1 : w₁ j₀ <;> cases hw2 : w₂ j₀
         · exact (hj₀ (hw1.trans hw2.symm)).elim
         · cases boolDot (extendCoord j₀ (R i) false) w₁ <;>
             cases boolDot (extendCoord j₀ (R i) false) w₂ <;> rfl
         · cases boolDot (extendCoord j₀ (R i) false) w₁ <;>
             cases boolDot (extendCoord j₀ (R i) false) w₂ <;> rfl
         · exact (hj₀ (hw1.trans hw2.symm)).elim)
  have hne_card : Fintype.card {j : Fin m // j ≠ j₀} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  rw [hcard, Fintype.card_pi, Fintype.card_pi]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, hne_card,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [← pow_mul, ← pow_add, ← pow_succ, ← pow_mul]
  congr 1
  have hm' : m - 1 + 2 = m + 1 := by omega
  calc (m - 1) * k + 2 * k = (m - 1 + 2) * k := by ring
    _ = (m + 1) * k := by rw [hm']

/-- Combinatorial Valiant--Vazirani isolation theorem: if `S ⊆ (Fin m → Bool)` and `k : ℕ`
satisfies `2 * S.card ≤ 2 ^ k ≤ 4 * S.card`, then at least a $1/8$ fraction of `k`-equation affine
$\mathbb{F}_2$-linear hashes isolate a unique element of `S`. -/
theorem valiantVazirani_isolation (k m : ℕ) (S : Finset (Fin m → Bool))
    (hlo : 2 * S.card ≤ 2 ^ k) (hhi : 2 ^ k ≤ 4 * S.card) :
    Fintype.card (Fin k → (Fin m → Bool) × Bool) ≤
      8 * (Finset.univ.filter fun h : Fin k → (Fin m → Bool) × Bool ↦
        (S.filter fun w ↦ affineHashEval k m h w = true).card = 1).card := by
  let H := Fin k → (Fin m → Bool) × Bool
  let c : H → ℕ := fun h ↦ (S.filter fun w ↦ affineHashEval k m h w = true).card
  set U := (Finset.univ.filter fun h : H ↦ c h = 1).card
  set N := 2 ^ k
  set M := Fintype.card H
  have hpt : ∀ h : H, c h ≤ (if c h = 1 then 1 else 0) + c h * (c h - 1) := fun h ↦ by
    cases hn : c h with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add, Nat.add_sub_cancel]
        exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have hsum_le : ∑ h : H, c h ≤ U + ∑ h : H, c h * (c h - 1) := by
    calc ∑ h : H, c h
        ≤ ∑ h : H, ((if c h = 1 then 1 else 0) + c h * (c h - 1)) :=
          Finset.sum_le_sum fun h _ ↦ hpt h
      _ = (∑ h : H, if c h = 1 then 1 else 0) + ∑ h : H, c h * (c h - 1) :=
          Finset.sum_add_distrib
      _ = U + ∑ h : H, c h * (c h - 1) := by
          simp [U, Finset.sum_boole]
  have hfirst : (∑ h : H, c h) * N = S.card * M := by
    have h1 : ∑ h : H, c h =
        ∑ w ∈ S, (Finset.univ.filter fun h : H ↦ affineHashEval k m h w = true).card := by
      simp_rw [c, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h1, Finset.sum_mul]
    calc ∑ w ∈ S, (Finset.univ.filter fun h : H ↦ affineHashEval k m h w = true).card * N
        = ∑ _w ∈ S, M := Finset.sum_congr rfl fun w _ ↦ affineHashEval_uniform k m w
      _ = S.card * M := by simp
  have hsecond : (∑ h : H, c h * (c h - 1)) * (N * N) = S.card * (S.card - 1) * M := by
    have hpair : ∀ h : H, c h * (c h - 1) =
        ∑ w₁ ∈ S, ∑ w₂ ∈ S.erase w₁,
          if affineHashEval k m h w₁ = true ∧ affineHashEval k m h w₂ = true then 1 else 0 := by
      intro h
      let Sh := S.filter fun w ↦ affineHashEval k m h w = true
      have hSh : c h * (c h - 1) = ∑ w₁ ∈ Sh, (Sh.erase w₁).card := by
        calc c h * (c h - 1) = ∑ _w₁ ∈ Sh, (Sh.card - 1) := by simp [c, Sh]
          _ = ∑ w₁ ∈ Sh, (Sh.erase w₁).card :=
            Finset.sum_congr rfl fun w₁ hw₁ ↦ (Finset.card_erase_of_mem hw₁).symm
      rw [hSh]
      have hinner : ∀ w₁ ∈ S,
          (if affineHashEval k m h w₁ = true then (Sh.erase w₁).card else 0) =
            ∑ w₂ ∈ S.erase w₁,
              if affineHashEval k m h w₁ = true ∧ affineHashEval k m h w₂ = true
                then 1 else 0 := by
        intro w₁ _
        by_cases h1 : affineHashEval k m h w₁ = true
        · simp only [h1, ↓reduceIte, true_and, ← Finset.card_filter]
          congr 1; ext w₂; simp only [Sh, Finset.mem_erase, Finset.mem_filter]; tauto
        · simp [h1]
      calc ∑ w₁ ∈ Sh, (Sh.erase w₁).card
          = ∑ w₁ ∈ S, if affineHashEval k m h w₁ = true then (Sh.erase w₁).card else 0 := by
            rw [Finset.sum_filter]
        _ = _ := Finset.sum_congr rfl hinner
    have h2 : ∑ h : H, c h * (c h - 1) =
        ∑ w₁ ∈ S, ∑ w₂ ∈ S.erase w₁,
          (Finset.univ.filter fun h : H ↦
            affineHashEval k m h w₁ = true ∧ affineHashEval k m h w₂ = true).card := by
      simp_rw [hpair]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₂ _ ↦ by rw [Finset.card_filter]
    rw [h2, Finset.sum_mul]
    have hN2 : N * N = 2 ^ (2 * k) := by rw [two_mul, pow_add]
    calc ∑ w₁ ∈ S, (∑ w₂ ∈ S.erase w₁, (Finset.univ.filter fun h : H ↦
            affineHashEval k m h w₁ = true ∧ affineHashEval k m h w₂ = true).card) * (N * N)
        = ∑ w₁ ∈ S, ∑ w₂ ∈ S.erase w₁, (Finset.univ.filter fun h : H ↦
            affineHashEval k m h w₁ = true ∧ affineHashEval k m h w₂ = true).card * 2 ^ (2 * k) :=
          Finset.sum_congr rfl fun w₁ _ ↦ by rw [Finset.sum_mul, hN2]
      _ = ∑ w₁ ∈ S, ∑ _w₂ ∈ S.erase w₁, M :=
          Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun w₂ hw₂ ↦
            affineHashEval_pairwise k m (Finset.ne_of_mem_erase hw₂).symm
      _ = ∑ w₁ ∈ S, (S.card - 1) * M :=
          Finset.sum_congr rfl fun w₁ hw₁ ↦ by simp [Finset.card_erase_of_mem hw₁]
      _ = S.card * (S.card - 1) * M := by simp [mul_assoc]
  have hmul : S.card * M * N ≤ U * (N * N) + S.card * S.card * M := by
    have hle1 := Nat.mul_le_mul_right (N * N) hsum_le
    rw [add_mul, ← mul_assoc, hfirst, hsecond] at hle1
    have hsub : S.card * (S.card - 1) * M ≤ S.card * S.card * M :=
      Nat.mul_le_mul_right M (Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1))
    exact hle1.trans (Nat.add_le_add_left hsub _)
  have hq1 : N * N ≤ 4 * S.card * N := Nat.mul_le_mul_right N hhi
  have hq2 : 8 * S.card * S.card ≤ 4 * S.card * N := by
    calc 8 * S.card * S.card = 4 * S.card * (2 * S.card) := by ring
      _ ≤ 4 * S.card * N := Nat.mul_le_mul_left (4 * S.card) hlo
  have hquad : N * N + 8 * S.card * S.card ≤ 8 * S.card * N := by linarith
  have hbig :
      M * (N * N) + 8 * S.card * S.card * M ≤ 8 * U * (N * N) + 8 * S.card * S.card * M := by
    calc M * (N * N) + 8 * S.card * S.card * M
        = (N * N + 8 * S.card * S.card) * M := by ring
      _ ≤ (8 * S.card * N) * M := Nat.mul_le_mul_right M hquad
      _ = 8 * (S.card * M * N) := by ring
      _ ≤ 8 * (U * (N * N) + S.card * S.card * M) := Nat.mul_le_mul_left 8 hmul
      _ = 8 * U * (N * N) + 8 * S.card * S.card * M := by ring
  have hcancel : M * (N * N) ≤ 8 * U * (N * N) := Nat.le_of_add_le_add_right hbig
  exact Nat.le_of_mul_le_mul_right hcancel (Nat.mul_pos (Nat.two_pow_pos k) (Nat.two_pow_pos k))

private lemma exists_pow_two_bracket {s m : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ 2 ^ m) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m + 1 ∧ 2 * s ≤ 2 ^ k ∧ 2 ^ k ≤ 4 * s := by
  induction m with
  | zero =>
    refine ⟨1, le_rfl, le_rfl, ?_, ?_⟩ <;> simp at hsm <;> omega
  | succ m ih =>
    by_cases hle : s ≤ 2 ^ m
    · rcases ih hle with ⟨k, hk1, hkm, hlo, hhi⟩
      exact ⟨k, hk1, by omega, hlo, hhi⟩
    · refine ⟨m + 2, by omega, le_rfl, ?_, ?_⟩
      · rw [pow_succ']; exact Nat.mul_le_mul_left 2 hsm
      · rw [show m + 2 = m + 1 + 1 by omega, pow_succ', pow_succ']; omega

/-- Existential form of the Valiant--Vazirani isolation theorem: for every nonempty
`S : Finset (Fin m → Bool)`, there exists a hash dimension `k ∈ {1, ..., m + 1}` such that at
least a $1/8$ fraction of `k`-equation affine $\mathbb{F}_2$-linear hashes isolate a unique element
of `S`. -/
theorem valiantVazirani_isolation_exists (m : ℕ) (S : Finset (Fin m → Bool)) (hS : S.Nonempty) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m + 1 ∧
      Fintype.card (Fin k → (Fin m → Bool) × Bool) ≤
        8 * (Finset.univ.filter fun h : Fin k → (Fin m → Bool) × Bool ↦
          (S.filter fun w ↦ affineHashEval k m h w = true).card = 1).card := by
  have hs1 : 1 ≤ S.card := Finset.one_le_card.mpr hS
  have hsm : S.card ≤ 2 ^ m := by
    calc S.card ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_le_univ S
      _ = 2 ^ m := by simp
  rcases exists_pow_two_bracket hs1 hsm with ⟨k, hk1, hkm, hlo, hhi⟩
  exact ⟨k, hk1, hkm, valiantVazirani_isolation k m S hlo hhi⟩

end Computability
