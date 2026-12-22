module

public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicPartition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Gowers Box Norm and Hypergraph Simplex Counting

Analytical engine for the Rödl–Skokan–Gowers hypergraph regularity lemma:

* `TauCeti.rawBoxSum` and generalized Gowers–Cauchy–Schwarz
  (`TauCeti.abs_sum_mul_prod_pow_le_rawBoxSum`) via elementary coordinate peeling.
* Multilinear extreme-point lemma (`TauCeti.exists_sign_ge_of_coord_affine`) and converse from
  `(δ, d, 1)`-polyad regularity (`TauCeti.rawBoxSum_le_of_isPolyadRegular`).
* `K_m`-simplex counting lower bound (`TauCeti.card_polyadSupportedCliques_ge_of_regular`) via
  `TauCeti.strengthenDeltaF` without `Real.rpow`.
-/

public section

open Finset

namespace TauCeti

/-! ### Generalized Gowers box norm and Gowers–Cauchy–Schwarz -/

section BoxNorm

/-- Unnormalized Gowers octahedral box sum of a `j`-partite real tensor `f`. -/
def rawBoxSum {j : ℕ} {α : Fin j → Type*} [∀ i, Fintype (α i)]
    (f : (∀ i : Fin j, α i) → ℝ) : ℝ :=
  ∑ x₀ : ∀ i, α i, ∑ x₁ : ∀ i, α i,
    ∏ ε : Fin j → Bool, f (fun i ↦ if ε i then x₁ i else x₀ i)

/-- The raw box sum of the identically zero tensor vanishes for `j ≥ 1`. -/
@[simp] lemma rawBoxSum_zero {m : ℕ} {α : Fin (m + 1) → Type*} [∀ i, Fintype (α i)] :
    rawBoxSum (fun (_ : ∀ i : Fin (m + 1), α i) ↦ (0 : ℝ)) = 0 := by
  simp only [rawBoxSum]
  refine sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ ?_
  exact prod_eq_zero (mem_univ (fun _ ↦ false)) rfl

/-- Iterated Cauchy–Schwarz (`2 ^ p`-power Jensen) on an arbitrary finite set. -/
lemma pow_two_pow_sum_le {ι : Type*} (s : Finset ι) (h : ι → ℝ) :
    ∀ p : ℕ, (∑ a ∈ s, h a) ^ (2 ^ p) ≤
      (#s : ℝ) ^ (2 ^ p - 1) * ∑ a ∈ s, h a ^ (2 ^ p)
  | 0 => by simp
  | p + 1 => by
    have hsq : (∑ a ∈ s, h a) ^ 2 ≤ (#s : ℝ) * ∑ a ∈ s, h a ^ 2 := sq_sum_le_card_mul_sum_sq
    have hpow_le : ((∑ a ∈ s, h a) ^ 2) ^ (2 ^ p) ≤ ((#s : ℝ) * ∑ a ∈ s, h a ^ 2) ^ (2 ^ p) :=
      pow_le_pow_left₀ (sq_nonneg _) hsq _
    have hih := pow_two_pow_sum_le s (fun a ↦ h a ^ 2) p
    have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have hexp : 2 ^ p + (2 ^ p - 1) = 2 ^ (p + 1) - 1 := by
      rw [pow_succ]; omega
    calc (∑ a ∈ s, h a) ^ (2 ^ (p + 1))
        = ((∑ a ∈ s, h a) ^ 2) ^ (2 ^ p) := by rw [← pow_mul, mul_comm, ← pow_succ]
      _ ≤ (#s : ℝ) ^ (2 ^ p) * (∑ a ∈ s, h a ^ 2) ^ (2 ^ p) := by rwa [mul_pow] at hpow_le
      _ ≤ (#s : ℝ) ^ (2 ^ p) * ((#s : ℝ) ^ (2 ^ p - 1) * ∑ a ∈ s, (h a ^ 2) ^ (2 ^ p)) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
      _ = (#s : ℝ) ^ (2 ^ (p + 1) - 1) * ∑ a ∈ s, h a ^ (2 ^ (p + 1)) := by
          rw [← mul_assoc, ← pow_add, hexp]
          congr 1
          refine sum_congr rfl fun a _ ↦ ?_
          rw [← pow_mul, mul_comm, ← pow_succ]

/-- Splitting equivalence `(α 0 × Π i : Fin m, α i.succ) ≃ (Π i : Fin (m + 1), α i)`. -/
def piConsEquiv {m : ℕ} (α : Fin (m + 1) → Type*) :
    α 0 × (∀ i : Fin m, α i.succ) ≃ (∀ i : Fin (m + 1), α i) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, fun i ↦ x i.succ)
  left_inv p := Prod.ext rfl (funext fun i ↦ Fin.cons_succ p.1 p.2 i)
  right_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

/-- Coordinate-0 peeling identity for `rawBoxSum` on `Fin (m + 1)`. -/
lemma rawBoxSum_succ {m : ℕ} {α : Fin (m + 1) → Type*} [∀ i, Fintype (α i)]
    (f : (∀ i : Fin (m + 1), α i) → ℝ) :
    rawBoxSum f =
      ∑ u₀ : α 0, ∑ u₁ : α 0,
        rawBoxSum (fun y : ∀ i : Fin m, α i.succ ↦
          f (Fin.cons u₀ y) * f (Fin.cons u₁ y)) := by
  let ePi := piConsEquiv α
  let eB : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) := piConsEquiv (fun _ ↦ Bool)
  have hprod : ∀ (u₀ u₁ : α 0) (y₀ y₁ : ∀ i : Fin m, α i.succ),
      (∏ ε : Fin (m + 1) → Bool,
        f (fun i ↦ if ε i then Fin.cons u₁ y₁ i else Fin.cons u₀ y₀ i)) =
      ∏ ε' : Fin m → Bool,
        (f (Fin.cons u₀ fun i ↦ if ε' i then y₁ i else y₀ i) *
         f (Fin.cons u₁ fun i ↦ if ε' i then y₁ i else y₀ i)) := fun u₀ u₁ y₀ y₁ ↦ by
    rw [← Equiv.prod_comp eB, Fintype.prod_prod_type, Fintype.prod_bool, prod_mul_distrib, mul_comm]
    congr 1 <;> refine prod_congr rfl fun ε' _ ↦ congrArg f (funext fun i ↦ ?_)
    · refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [eB, piConsEquiv]
    · refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [eB, piConsEquiv]
  unfold rawBoxSum
  rw [← Equiv.sum_comp ePi]
  simp_rw [← Equiv.sum_comp ePi, Fintype.sum_prod_type]
  trans ∑ u₀ : α 0, ∑ y₀ : ∀ i : Fin m, α i.succ, ∑ u₁ : α 0, ∑ y₁ : ∀ i : Fin m, α i.succ,
      ∏ ε' : Fin m → Bool,
        (f (Fin.cons u₀ fun i ↦ if ε' i then y₁ i else y₀ i) *
         f (Fin.cons u₁ fun i ↦ if ε' i then y₁ i else y₀ i))
  · refine sum_congr rfl fun u₀ _ ↦ sum_congr rfl fun y₀ _ ↦
      sum_congr rfl fun u₁ _ ↦ sum_congr rfl fun y₁ _ ↦ hprod u₀ u₁ y₀ y₁
  · refine sum_congr rfl fun u₀ _ ↦ ?_
    rw [sum_comm]

/-- Nonnegativity of `rawBoxSum f` for any `j = m + 1 ≥ 1`. -/
lemma rawBoxSum_nonneg {m : ℕ} {α : Fin (m + 1) → Type*} [∀ i, Fintype (α i)]
    (f : (∀ i : Fin (m + 1), α i) → ℝ) : 0 ≤ rawBoxSum f := by
  rw [rawBoxSum_succ]
  unfold rawBoxSum
  simp_rw [prod_mul_distrib]
  have hsq_eq : (∑ y₀ : ∀ i : Fin m, α i.succ, ∑ y₁ : ∀ i : Fin m, α i.succ,
      (∑ u : α 0, ∏ ε : Fin m → Bool,
        f (Fin.cons u fun i ↦ if ε i then y₁ i else y₀ i)) ^ 2) =
      ∑ u₀ : α 0, ∑ u₁ : α 0, ∑ y₀ : ∀ i : Fin m, α i.succ, ∑ y₁ : ∀ i : Fin m, α i.succ,
        (∏ x : Fin m → Bool, f (Fin.cons u₀ fun i ↦ if x i then y₁ i else y₀ i)) *
        (∏ x : Fin m → Bool, f (Fin.cons u₁ fun i ↦ if x i then y₁ i else y₀ i)) := by
    simp_rw [sq, sum_mul_sum]
    trans ∑ y₀ : ∀ i : Fin m, α i.succ, ∑ u₀ : α 0, ∑ y₁ : ∀ i : Fin m, α i.succ, ∑ u₁ : α 0,
        (∏ x : Fin m → Bool, f (Fin.cons u₀ fun i ↦ if x i then y₁ i else y₀ i)) *
        (∏ x : Fin m → Bool, f (Fin.cons u₁ fun i ↦ if x i then y₁ i else y₀ i))
    · exact sum_congr rfl fun y₀ _ ↦ sum_comm
    trans ∑ u₀ : α 0, ∑ y₀ : ∀ i : Fin m, α i.succ, ∑ y₁ : ∀ i : Fin m, α i.succ, ∑ u₁ : α 0,
        (∏ x : Fin m → Bool, f (Fin.cons u₀ fun i ↦ if x i then y₁ i else y₀ i)) *
        (∏ x : Fin m → Bool, f (Fin.cons u₁ fun i ↦ if x i then y₁ i else y₀ i))
    · exact sum_comm
    · refine sum_congr rfl fun u₀ _ ↦ ?_
      trans ∑ y₀ : ∀ i : Fin m, α i.succ, ∑ u₁ : α 0, ∑ y₁ : ∀ i : Fin m, α i.succ,
          (∏ x : Fin m → Bool, f (Fin.cons u₀ fun i ↦ if x i then y₁ i else y₀ i)) *
          (∏ x : Fin m → Bool, f (Fin.cons u₁ fun i ↦ if x i then y₁ i else y₀ i))
      · exact sum_congr rfl fun y₀ _ ↦ sum_comm
      · exact sum_comm
  rw [← hsq_eq]
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Generalized Gowers–Cauchy–Schwarz inequality for `j = m + 1 ≥ 1`: if each `g k` is bounded
in absolute value by `1` and independent of coordinate `k`, then
`|∑ x, f x * ∏ k, g k x| ^ (2 ^ (m + 1)) ≤ (∏ i, |α i|) ^ (2 ^ (m + 1) - 2) * rawBoxSum f`. -/
theorem abs_sum_mul_prod_pow_le_rawBoxSum :
    ∀ {m : ℕ} {α : Fin (m + 1) → Type*} [∀ i, Fintype (α i)]
      (f : (∀ i : Fin (m + 1), α i) → ℝ)
      (g : (k : Fin (m + 1)) → (∀ i : Fin (m + 1), α i) → ℝ),
      (∀ k x y, (∀ i, i ≠ k → x i = y i) → g k x = g k y) →
      (∀ k x, |g k x| ≤ 1) →
      |∑ x : ∀ i, α i, f x * ∏ k : Fin (m + 1), g k x| ^ (2 ^ (m + 1)) ≤
        (∏ i : Fin (m + 1), (Fintype.card (α i) : ℝ)) ^ (2 ^ (m + 1) - 2) * rawBoxSum f
  | 0, α, _, f, g, hg_ind, hg_bd => by
    simp only [Nat.zero_add, pow_one, Nat.sub_self, pow_zero, one_mul]
    by_cases hne : Nonempty (α 0)
    · obtain ⟨u₀⟩ := hne
      let x₀ : ∀ i : Fin 1, α i := fun i ↦ Fin.cases u₀ (fun j ↦ j.elim0) i
      have hconst : ∀ x : ∀ i : Fin 1, α i, g 0 x = g 0 x₀ := fun x ↦
        hg_ind 0 x x₀ fun i hi ↦ (hi (Fin.ext (by omega))).elim
      have hsum : (∑ x : ∀ i : Fin 1, α i, f x * ∏ k : Fin 1, g k x) =
          g 0 x₀ * ∑ x : ∀ i : Fin 1, α i, f x := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [Fin.prod_univ_one, hconst x, mul_comm]
      have hbox : rawBoxSum f = (∑ x : ∀ i : Fin 1, α i, f x) ^ 2 := by
        rw [sq, sum_mul_sum]
        unfold rawBoxSum
        refine sum_congr rfl fun y₀ _ ↦ sum_congr rfl fun y₁ _ ↦ ?_
        let eB : Bool ≃ (Fin 1 → Bool) :=
          { toFun := fun b _ ↦ b
            invFun := fun ε ↦ ε 0
            left_inv := fun _ ↦ rfl
            right_inv := fun ε ↦ funext fun i ↦ by
              rw [Fin.ext (by omega : i.val = (0 : Fin 1).val)] }
        rw [← Equiv.prod_comp eB, Fintype.prod_bool, mul_comm]
        simp [eB]
      rw [hsum, hbox, abs_mul, mul_pow, sq_abs, sq_abs]
      have hg2 : g 0 x₀ ^ 2 ≤ 1 := by
        have h := hg_bd 0 x₀
        rw [← sq_abs]
        nlinarith [abs_nonneg (g 0 x₀)]
      nlinarith [sq_nonneg (∑ x : ∀ i : Fin 1, α i, f x)]
    · have hemp : IsEmpty (∀ i : Fin 1, α i) := ⟨fun x ↦ hne ⟨x 0⟩⟩
      simp [rawBoxSum]
  | m + 1, α, _, f, g, hg_ind, hg_bd => by
    by_cases hne : Nonempty (α 0)
    · obtain ⟨u₀⟩ := hne
      let ePi := piConsEquiv α
      set N₀ : ℝ := (Fintype.card (α 0) : ℝ)
      set N' : ℝ := ∏ i : Fin (m + 1), (Fintype.card (α i.succ) : ℝ)
      have hN : (∏ i : Fin (m + 2), (Fintype.card (α i) : ℝ)) = N₀ * N' := Fin.prod_univ_succ _
      let c : (∀ i : Fin (m + 1), α i.succ) → ℝ := fun y ↦ g 0 (Fin.cons u₀ y)
      have hg0 : ∀ u y, g 0 (Fin.cons u y) = c y := fun u y ↦
        hg_ind 0 (Fin.cons u y) (Fin.cons u₀ y) fun i hi ↦ by
          refine Fin.cases (fun h ↦ (h rfl).elim) (fun _ _ ↦ rfl) i hi
      let inner : (∀ i : Fin (m + 1), α i.succ) → ℝ := fun y ↦
        ∑ u : α 0, f (Fin.cons u y) * ∏ k : Fin (m + 1), g k.succ (Fin.cons u y)
      have hS_eq : (∑ x : ∀ i : Fin (m + 2), α i, f x * ∏ k : Fin (m + 2), g k x) =
          ∑ y : ∀ i : Fin (m + 1), α i.succ, c y * inner y := by
        rw [← Equiv.sum_comp ePi, Fintype.sum_prod_type, sum_comm]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun u _ ↦ ?_
        simp only [ePi, piConsEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, hg0 u y]
        ring
      have hcard_y : (#(univ : Finset (∀ i : Fin (m + 1), α i.succ)) : ℝ) = N' := by
        rw [card_univ, Fintype.card_pi, Nat.cast_prod]
      have hS2 : (∑ x : ∀ i : Fin (m + 2), α i, f x * ∏ k : Fin (m + 2), g k x) ^ 2 ≤
          N' * ∑ y : ∀ i : Fin (m + 1), α i.succ, inner y ^ 2 := by
        rw [hS_eq]
        calc (∑ y, c y * inner y) ^ 2
            ≤ (#(univ : Finset (∀ i : Fin (m + 1), α i.succ)) : ℝ) *
                ∑ y, (c y * inner y) ^ 2 := sq_sum_le_card_mul_sum_sq
          _ = N' * ∑ y, c y ^ 2 * inner y ^ 2 := by rw [hcard_y]; simp_rw [mul_pow]
          _ ≤ N' * ∑ y, inner y ^ 2 := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ ?_) (by positivity)
              have hc2 : c y ^ 2 ≤ 1 := by
                have h := hg_bd 0 (Fin.cons u₀ y)
                rw [← sq_abs]
                nlinarith [abs_nonneg (c y)]
              nlinarith [sq_nonneg (inner y)]
      let H : α 0 × α 0 → ℝ := fun p ↦
        ∑ y : ∀ i : Fin (m + 1), α i.succ,
          (f (Fin.cons p.1 y) * f (Fin.cons p.2 y)) *
            ∏ k : Fin (m + 1), (g k.succ (Fin.cons p.1 y) * g k.succ (Fin.cons p.2 y))
      have hinner_eq : (∑ y : ∀ i : Fin (m + 1), α i.succ, inner y ^ 2) =
          ∑ p : α 0 × α 0, H p := by
        simp_rw [inner, sq, sum_mul_sum, Fintype.sum_prod_type, H]
        rw [sum_comm]
        refine sum_congr rfl fun u₀ _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun u₁ _ ↦ sum_congr rfl fun y _ ↦ ?_
        rw [prod_mul_distrib]
        ring
      have hih_H : ∀ p : α 0 × α 0,
          H p ^ (2 ^ (m + 1)) ≤
            N' ^ (2 ^ (m + 1) - 2) *
              rawBoxSum (fun y : ∀ i : Fin (m + 1), α i.succ ↦
                f (Fin.cons p.1 y) * f (Fin.cons p.2 y)) := fun p ↦ by
        have hstep := abs_sum_mul_prod_pow_le_rawBoxSum
          (fun y : ∀ i : Fin (m + 1), α i.succ ↦ f (Fin.cons p.1 y) * f (Fin.cons p.2 y))
          (fun k y ↦ g k.succ (Fin.cons p.1 y) * g k.succ (Fin.cons p.2 y))
          (fun k y₁ y₂ hy ↦ by
            congr 1
            · exact hg_ind k.succ _ _ fun i hi ↦
                Fin.cases (fun _ ↦ rfl) (fun j hj ↦ hy j fun h ↦ hj (congrArg Fin.succ h)) i hi
            · exact hg_ind k.succ _ _ fun i hi ↦
                Fin.cases (fun _ ↦ rfl) (fun j hj ↦ hy j fun h ↦ hj (congrArg Fin.succ h)) i hi)
          (fun k y ↦ by
            rw [abs_mul]
            nlinarith [hg_bd k.succ (Fin.cons p.1 y), hg_bd k.succ (Fin.cons p.2 y),
              abs_nonneg (g k.succ (Fin.cons p.1 y)), abs_nonneg (g k.succ (Fin.cons p.2 y))])
        have heven : Even (2 ^ (m + 1)) := ⟨2 ^ m, by rw [pow_succ]; ring⟩
        rwa [heven.pow_abs] at hstep
      have hpow_even : Even (2 ^ (m + 2)) := ⟨2 ^ (m + 1), by rw [pow_succ]; ring⟩
      have hcard_p : (#(univ : Finset (α 0 × α 0)) : ℝ) = N₀ ^ 2 := by
        rw [card_univ, Fintype.card_prod, Nat.cast_mul, sq]
      have hexp0 : 2 * (2 ^ (m + 1) - 1) = 2 ^ (m + 2) - 2 := by
        have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
        rw [show 2 ^ (m + 2) = 2 * 2 ^ (m + 1) by ring]; omega
      have hexp' : 2 ^ (m + 1) + (2 ^ (m + 1) - 2) = 2 ^ (m + 2) - 2 := by
        have : 2 ≤ 2 ^ (m + 1) := by
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          rw [pow_succ]; omega
        rw [show 2 ^ (m + 2) = 2 * 2 ^ (m + 1) by ring]; omega
      rw [hpow_even.pow_abs, hN, mul_pow]
      calc (∑ x : ∀ i : Fin (m + 2), α i, f x * ∏ k : Fin (m + 2), g k x) ^ (2 ^ (m + 2))
          = ((∑ x : ∀ i : Fin (m + 2), α i, f x * ∏ k : Fin (m + 2), g k x) ^ 2) ^
              (2 ^ (m + 1)) := by rw [← pow_mul, mul_comm, ← pow_succ]
        _ ≤ (N' * ∑ p : α 0 × α 0, H p) ^ (2 ^ (m + 1)) := by
            rw [← hinner_eq]
            exact pow_le_pow_left₀ (sq_nonneg _) hS2 _
        _ = N' ^ (2 ^ (m + 1)) * (∑ p : α 0 × α 0, H p) ^ (2 ^ (m + 1)) := mul_pow _ _ _
        _ ≤ N' ^ (2 ^ (m + 1)) *
              ((N₀ ^ 2) ^ (2 ^ (m + 1) - 1) * ∑ p : α 0 × α 0, H p ^ (2 ^ (m + 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simpa only [hcard_p] using pow_two_pow_sum_le univ H (m + 1)
        _ ≤ N' ^ (2 ^ (m + 1)) *
              ((N₀ ^ 2) ^ (2 ^ (m + 1) - 1) *
                ∑ p : α 0 × α 0, N' ^ (2 ^ (m + 1) - 2) *
                  rawBoxSum (fun y : ∀ i : Fin (m + 1), α i.succ ↦
                    f (Fin.cons p.1 y) * f (Fin.cons p.2 y))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ ↦ hih_H p) (by positivity))
              (by positivity)
        _ = N₀ ^ (2 ^ (m + 2) - 2) * N' ^ (2 ^ (m + 2) - 2) * rawBoxSum f := by
            rw [← mul_sum, ← pow_mul, hexp0, Fintype.sum_prod_type, ← rawBoxSum_succ]
            have hpow' : N' ^ (2 ^ (m + 1)) * N' ^ (2 ^ (m + 1) - 2) = N' ^ (2 ^ (m + 2) - 2) := by
              rw [← pow_add, hexp']
            calc N' ^ (2 ^ (m + 1)) *
                  (N₀ ^ (2 ^ (m + 2) - 2) * (N' ^ (2 ^ (m + 1) - 2) * rawBoxSum f))
                = N₀ ^ (2 ^ (m + 2) - 2) *
                  (N' ^ (2 ^ (m + 1)) * N' ^ (2 ^ (m + 1) - 2)) * rawBoxSum f := by ring
              _ = N₀ ^ (2 ^ (m + 2) - 2) * N' ^ (2 ^ (m + 2) - 2) * rawBoxSum f := by rw [hpow']
    · have hemp : IsEmpty (∀ i : Fin (m + 2), α i) := ⟨fun x ↦ hne ⟨x 0⟩⟩
      simp [rawBoxSum]

private lemma abs_sum_mul_prod_le_of_box {s : ℕ} (hs : 1 ≤ s)
    {α : Fin s → Type*} [∀ i, Fintype (α i)]
    (f : (∀ i : Fin s, α i) → ℝ)
    (g : (k : Fin s) → (∀ i : Fin s, α i) → ℝ)
    (hg_ind : ∀ k x y, (∀ i, i ≠ k → x i = y i) → g k x = g k y)
    (hg_bd : ∀ k x, |g k x| ≤ 1)
    {eps : ℝ} (heps : 0 ≤ eps)
    (hbox : rawBoxSum f ≤ eps ^ (2 ^ s) * (∏ i : Fin s, (Fintype.card (α i) : ℝ)) ^ 2) :
    |∑ x : ∀ i, α i, f x * ∏ k : Fin s, g k x| ≤
      eps * ∏ i : Fin s, (Fintype.card (α i) : ℝ) := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  set N : ℝ := ∏ i : Fin (s' + 1), (Fintype.card (α i) : ℝ)
  have hN0 : 0 ≤ N := prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hgcs := abs_sum_mul_prod_pow_le_rawBoxSum f g hg_ind hg_bd
  have h2ge : 2 ≤ 2 ^ (s' + 1) := by
    have : 1 ≤ 2 ^ s' := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have hpow_le : |∑ x : ∀ i, α i, f x * ∏ k : Fin (s' + 1), g k x| ^ (2 ^ (s' + 1)) ≤
      (eps * N) ^ (2 ^ (s' + 1)) := by
    calc |∑ x, f x * ∏ k, g k x| ^ (2 ^ (s' + 1))
        ≤ N ^ (2 ^ (s' + 1) - 2) * rawBoxSum f := hgcs
      _ ≤ N ^ (2 ^ (s' + 1) - 2) * (eps ^ (2 ^ (s' + 1)) * N ^ 2) :=
          mul_le_mul_of_nonneg_left hbox (pow_nonneg hN0 _)
      _ = (eps * N) ^ (2 ^ (s' + 1)) := by
          rw [mul_pow]
          have hexp : (2 ^ (s' + 1) - 2) + 2 = 2 ^ (s' + 1) := by omega
          calc N ^ (2 ^ (s' + 1) - 2) * (eps ^ (2 ^ (s' + 1)) * N ^ 2)
              = eps ^ (2 ^ (s' + 1)) * (N ^ (2 ^ (s' + 1) - 2) * N ^ 2) := by ring
            _ = eps ^ (2 ^ (s' + 1)) * N ^ (2 ^ (s' + 1)) := by rw [← pow_add, hexp]
  exact le_of_pow_le_pow_left₀ (by positivity : 2 ^ (s' + 1) ≠ 0) (mul_nonneg heps hN0) hpow_le

end BoxNorm

/-! ### Multilinear extreme points and converse from polyad regularity -/

section RegularityToBoxNorm

/-- If `Φ : (ι → ℝ) → ℝ` is affine in each coordinate separately, then for every `v : ι → [-1, 1]`
there exists a sign vector `s : ι → Bool` with `Φ v ≤ Φ (fun i ↦ if s i then 1 else -1)`. -/
lemma exists_sign_ge_of_coord_affine {ι : Type*} [Finite ι] [DecidableEq ι]
    (Φ : (ι → ℝ) → ℝ)
    (haff : ∀ (v : ι → ℝ) (i : ι), ∃ a b : ℝ, ∀ t : ℝ, Φ (Function.update v i t) = a * t + b)
    (v : ι → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    ∃ s : ι → Bool, Φ v ≤ Φ (fun i ↦ if s i then 1 else -1) := by
  cases nonempty_fintype ι
  suffices h : ∀ S : Finset ι, ∃ w : ι → ℝ,
      (∀ i ∈ S, w i = 1 ∨ w i = -1) ∧ (∀ i ∉ S, w i = v i) ∧ Φ v ≤ Φ w by
    obtain ⟨w, hw1, _, hle⟩ := h univ
    refine ⟨fun i ↦ decide (w i = 1), hle.trans (le_of_eq (congrArg Φ (funext fun i ↦ ?_)))⟩
    rcases hw1 i (mem_univ i) with hi | hi <;> simp [hi]
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨v, fun _ h ↦ absurd h (notMem_empty _), fun _ _ ↦ rfl, le_rfl⟩
  | @insert i S hi ih =>
    obtain ⟨w, hwS, hw_out, hle⟩ := ih
    obtain ⟨a, b, hab⟩ := haff w i
    have hwi : |w i| ≤ 1 := by rw [hw_out i hi]; exact hv i
    have hwi_lo : -1 ≤ w i := (abs_le.mp hwi).1
    have hwi_hi : w i ≤ 1 := (abs_le.mp hwi).2
    have hw_eq : Φ w = a * w i + b := by simpa using hab (w i)
    by_cases ha : 0 ≤ a
    · refine ⟨Function.update w i 1, fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
      · rcases mem_insert.mp hj with rfl | hjS
        · exact Or.inl (Function.update_self j 1 w)
        · rw [Function.update_of_ne (fun h ↦ by subst h; exact hi hjS)]; exact hwS j hjS
      · rw [Function.update_of_ne (fun h ↦ by subst h; exact hj (mem_insert_self j S))]
        exact hw_out j (fun h ↦ hj (mem_insert_of_mem h))
      · exact hle.trans (by rw [hab 1, hw_eq]; nlinarith)
    · refine ⟨Function.update w i (-1), fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
      · rcases mem_insert.mp hj with rfl | hjS
        · exact Or.inr (Function.update_self j (-1) w)
        · rw [Function.update_of_ne (fun h ↦ by subst h; exact hi hjS)]; exact hwS j hjS
      · rw [Function.update_of_ne (fun h ↦ by subst h; exact hj (mem_insert_self j S))]
        exact hw_out j (fun h ↦ hj (mem_insert_of_mem h))
      · exact hle.trans (by rw [hab (-1), hw_eq]; nlinarith)

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma partTuple_toEdge_injective {P₁ : Finpartition (univ : Finset V)} {j : ℕ}
    {I : Finset (Finset V)} (hIsub : I ⊆ P₁.parts) (eI : Fin j ≃ I) :
    Function.Injective (fun x : ∀ i : Fin j, {v : V // v ∈ (eI i).val} ↦
      univ.image fun i ↦ (x i).val) := fun x y hxy ↦ funext fun i ↦ by
  have hmem : (x i).val ∈ univ.image (fun k ↦ (y k).val) := by
    dsimp only at hxy
    rw [← hxy]; exact mem_image_of_mem _ (mem_univ i)
  rcases mem_image.mp hmem with ⟨k, _, hkx⟩
  have hki : k = i := eI.injective (Subtype.ext <|
    P₁.eq_of_mem_parts (hIsub (eI k).property) (hIsub (eI i).property) (y k).property (hkx.symm ▸
        (x i).property))
  subst hki; exact Subtype.ext hkx.symm

private lemma partTuple_toEdge_mem {P₁ : Finpartition (univ : Finset V)} {j : ℕ}
    {I : Finset (Finset V)} (hIsub : I ⊆ P₁.parts) (eI : Fin j ≃ I)
    (x : ∀ i : Fin j, {v : V // v ∈ (eI i).val}) :
    (univ.image fun i ↦ (x i).val) ∈ partCrossEdges I j := by
  have hfinj : Function.Injective (fun i : Fin j ↦ (x i).val) := fun i k hik ↦ by
    dsimp only at hik
    exact eI.injective (Subtype.ext <|
      P₁.eq_of_mem_parts (hIsub (eI i).property) (hIsub (eI k).property) (x i).property (hik ▸
          (x k).property))
  refine mem_partCrossEdges.mpr ⟨mem_powersetCard.mpr ⟨fun v hv ↦ ?_, ?_⟩, fun A hA ↦ ?_⟩
  · rcases mem_image.mp hv with ⟨i, _, rfl⟩
    exact mem_biUnion.mpr ⟨(eI i).val, (eI i).property, (x i).property⟩
  · rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
  · obtain ⟨i, hi⟩ : ∃ i, (eI i).val = A := ⟨eI.symm ⟨A, hA⟩, by simp⟩
    have hinter : (univ.image fun k ↦ (x k).val) ∩ A = {(x i).val} := by
      ext v; simp only [mem_inter, mem_image, mem_univ, true_and, mem_singleton]
      refine ⟨fun ⟨⟨k, hkv⟩, hvA⟩ ↦ ?_, fun h ↦ ⟨⟨i, h.symm⟩, h ▸ hi ▸ (x i).property⟩⟩
      have hki : k = i := eI.injective (Subtype.ext <|
        (P₁.eq_of_mem_parts (hIsub (eI k).property) (hIsub hA) (x k).property
            (hkv.symm ▸ hvA)).trans hi.symm)
      subst hki; exact hkv.symm
    rw [hinter, card_singleton]

private lemma partTuple_toEdge_surj {j : ℕ}
    {I : Finset (Finset V)} (eI : Fin j ≃ I) {e : Finset V} (he : e ∈ partCrossEdges I j) :
    ∃ x : ∀ i : Fin j, {v : V // v ∈ (eI i).val}, (univ.image fun i ↦ (x i).val) = e := by
  classical
  rcases mem_partCrossEdges.mp he with ⟨heP, htrans⟩
  have hex : ∀ i : Fin j, ∃ v, e ∩ (eI i).val = {v} := fun i ↦
    card_eq_one.mp (htrans (eI i).val (eI i).property)
  let x : ∀ i : Fin j, {v : V // v ∈ (eI i).val} := fun i ↦
    ⟨(hex i).choose, (mem_inter.mp ((hex i).choose_spec ▸ mem_singleton_self _)).2⟩
  refine ⟨x, ?_⟩
  ext v; simp only [mem_image, mem_univ, true_and]
  refine ⟨fun ⟨i, hiv⟩ ↦ hiv ▸ (mem_inter.mp ((hex i).choose_spec ▸ mem_singleton_self _)).1,
    fun hv ↦ ?_⟩
  rcases mem_biUnion.mp ((mem_powersetCard.mp heP).1 hv) with ⟨A, hAI, hvA⟩
  let i := eI.symm ⟨A, hAI⟩
  have hv' : v ∈ ({(x i).val} : Finset V) := by
    have : (eI i).val = A := by simp [i]
    rw [show ({(x i).val} : Finset V) = e ∩ (eI i).val from (hex i).choose_spec.symm]
    exact mem_inter.mpr ⟨hv, this.symm ▸ hvA⟩
  exact ⟨i, (mem_singleton.mp hv').symm⟩

private lemma abs_sum_mul_ind_le_of_isPolyadRegular {P₁ : Finpartition (univ : Finset V)} {j : ℕ}
    (hj : 1 ≤ j) {I : Finset (Finset V)} (hI : I ∈ P₁.parts.powersetCard j)
    (eI : Fin j ≃ I) {δ d : ℝ} (hδ : 0 ≤ δ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {H Phat : Finset (Finset V)}
    (hsubP : polyadSupportedCliques P₁ j Phat ⊆ partCrossEdges I j)
    (hreg : IsPolyadRegular P₁ j δ d 1 H Phat)
    (s : ((k : Fin j) × (∀ i : {i : Fin j // i ≠ k}, {v : V // v ∈ (eI i.val).val})) → Bool)
    (σ : Fin j → Bool) :
    let α : Fin j → Type _ := fun i ↦ {v : V // v ∈ (eI i).val}
    let toEdge : (∀ i : Fin j, α i) → Finset V := fun x ↦ univ.image fun i ↦ (x i).val
    let f : (∀ i : Fin j, α i) → ℝ := fun x ↦
      if toEdge x ∈ polyadSupportedCliques P₁ j Phat then
        (if toEdge x ∈ H then 1 else 0) - d
      else 0
    |∑ x₀ : ∀ i : Fin j, α i,
      f x₀ * ∏ k : Fin j, if s ⟨k, fun i ↦ x₀ i.val⟩ = σ k then (1 : ℝ) else 0| ≤
      δ * ∏ i : Fin j, (Fintype.card (α i) : ℝ) := by
  dsimp only
  set α : Fin j → Type _ := fun i ↦ {v : V // v ∈ (eI i).val}
  set toEdge : (∀ i : Fin j, α i) → Finset V := fun x ↦ univ.image fun i ↦ (x i).val
  set f : (∀ i : Fin j, α i) → ℝ := fun x ↦
    if toEdge x ∈ polyadSupportedCliques P₁ j Phat then
      (if toEdge x ∈ H then 1 else 0) - d
    else 0
  set N : ℝ := ∏ i : Fin j, (Fintype.card (α i) : ℝ)
  have hIsub : I ⊆ P₁.parts := (mem_powersetCard.mp hI).1
  have hIcard : #I = j := (mem_powersetCard.mp hI).2
  have htoEdge_inj := partTuple_toEdge_injective hIsub eI
  have htoEdge_mem := partTuple_toEdge_mem hIsub eI
  have htoEdge_surj : ∀ e ∈ partCrossEdges I j, ∃ x, toEdge x = e :=
    fun _ he ↦ partTuple_toEdge_surj eI he
  have hcard_K_le : (#(polyadSupportedCliques P₁ j Phat) : ℝ) ≤ N := by
    have h1 : #(polyadSupportedCliques P₁ j Phat) ≤ #(partCrossEdges I j) := card_le_card hsubP
    have h2 : #(partCrossEdges I j) = Fintype.card (∀ i : Fin j, α i) := by
      rw [card_partCrossEdges hIsub hIcard, Fintype.card_pi]
      refine (prod_coe_sort I fun A ↦ #A).symm.trans ?_
      rw [← Equiv.prod_comp eI]
      exact prod_congr rfl fun i _ ↦ (Fintype.card_coe (eI i).val).symm
    have h3 : (#(polyadSupportedCliques P₁ j Phat) : ℝ) ≤ (Fintype.card (∀ i : Fin j, α i) : ℝ) :=
      by exact_mod_cast h1.trans_eq h2
    rwa [Fintype.card_pi, Nat.cast_prod] at h3
  let proj (k : Fin j) (x : ∀ i : Fin j, α i) : ∀ i : {i : Fin j // i ≠ k}, α i.val :=
    fun i ↦ x i.val
  let ind (x₀ : ∀ i : Fin j, α i) : ℝ :=
    ∏ k : Fin j, if s ⟨k, proj k x₀⟩ = σ k then (1 : ℝ) else 0
  let faceEdge (k : Fin j) (y : ∀ i : {i : Fin j // i ≠ k}, α i.val) : Finset V :=
    univ.image fun i : {i : Fin j // i ≠ k} ↦ (y i).val
  let goodFaces (k : Fin j) : Finset (Finset V) :=
    (univ.filter fun y : ∀ i : {i : Fin j // i ≠ k}, α i.val ↦ s ⟨k, y⟩ = σ k).image (faceEdge k)
  let Q : Finset (Finset V) :=
    Phat.filter fun e ↦ ∀ k : Fin j, partsOfEdge P₁ e = I.erase (eI k).val → e ∈ goodFaces k
  have hQsub : Q ⊆ Phat := filter_subset _ _
  have hface_inj : ∀ k : Fin j, Function.Injective (faceEdge k) := fun k y₁ y₂ hEq ↦
    funext fun i ↦ by
      have hmem : (y₁ i).val ∈ faceEdge k y₂ := hEq ▸ mem_image_of_mem _ (mem_univ i)
      rcases mem_image.mp hmem with ⟨i', _, hi'⟩
      have hEqI : eI i'.val = eI i.val := Subtype.ext <|
        P₁.eq_of_mem_parts (hIsub (eI i'.val).property) (hIsub (eI i.val).property)
            (y₂ i').property (hi'.symm ▸ (y₁ i).property)
      have hii' : i' = i := Subtype.ext (eI.injective hEqI)
      subst hii'; exact Subtype.ext hi'.symm
  have hface_erase : ∀ (x₀ : ∀ i : Fin j, α i) (k : Fin j),
      (toEdge x₀).erase (x₀ k).val = faceEdge k (proj k x₀) := fun x₀ k ↦ by
    ext v
    simp only [mem_erase, toEdge, faceEdge, proj, mem_image, mem_univ, true_and, Subtype.exists]
    constructor
    · rintro ⟨hne, ⟨i, rfl⟩⟩
      exact ⟨i, fun hik ↦ hne (by subst hik; rfl), rfl⟩
    · rintro ⟨i, hik, rfl⟩
      refine ⟨fun hEq ↦ hik ?_, ⟨i, rfl⟩⟩
      exact eI.injective (Subtype.ext <|
        P₁.eq_of_mem_parts (hIsub (eI i).property) (hIsub (eI k).property) (x₀ i).property (hEq ▸
            (x₀ k).property))
  have hface_parts : ∀ (x₀ : ∀ i : Fin j, α i) (k : Fin j),
      partsOfEdge P₁ (faceEdge k (proj k x₀)) = I.erase (eI k).val := fun x₀ k ↦ by
    ext A
    simp only [mem_partsOfEdge, mem_erase, faceEdge, proj]
    constructor
    · rintro ⟨hAP, ⟨v, hv⟩⟩
      rcases mem_image.mp (mem_inter.mp hv).1 with ⟨i, _, rfl⟩
      have hAE : A = (eI i.val).val :=
        P₁.eq_of_mem_parts hAP (hIsub (eI i.val).property) (mem_inter.mp hv).2 (x₀ i.val).property
      rw [hAE]
      exact ⟨fun h ↦ i.property (eI.injective (Subtype.ext h)), (eI i.val).property⟩
    · rintro ⟨hneA, hAI⟩
      let i := eI.symm ⟨A, hAI⟩
      have hik : i ≠ k := fun h ↦ hneA (by rw [← h]; simp [i])
      have hiA : (eI i).val = A := by simp [i]
      refine ⟨hIsub hAI, ⟨(x₀ i).val, mem_inter.mpr ⟨?_, hiA ▸ (x₀ i).property⟩⟩⟩
      exact mem_image_of_mem (fun r : {r : Fin j // r ≠ k} ↦ (x₀ r.val).val) (mem_univ ⟨i, hik⟩)
  have hK_iff : ∀ x₀ : ∀ i : Fin j, α i,
      toEdge x₀ ∈ polyadSupportedCliques P₁ j Q ↔
        toEdge x₀ ∈ polyadSupportedCliques P₁ j Phat ∧
        ∀ k : Fin j, s ⟨k, proj k x₀⟩ = σ k := fun x₀ ↦ by
    constructor
    · intro hxQ
      refine ⟨polyadSupportedCliques_mono hQsub hxQ, fun k ↦ ?_⟩
      have hcarde : #(toEdge x₀) = j :=
        (mem_powersetCard.mp (mem_partCrossEdges.mp (htoEdge_mem x₀)).1).2
      have hferase : faceEdge k (proj k x₀) ∈ (toEdge x₀).powersetCard (j - 1) := by
        rw [← hface_erase x₀ k]
        exact mem_powersetCard.mpr ⟨erase_subset _ _, by
          rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ k)), hcarde]⟩
      have hmemQ : faceEdge k (proj k x₀) ∈ Q :=
        (mem_supportedCliques.mp (mem_polyadSupportedCliques.mp hxQ).1).2 hferase
      have hgood := (mem_filter.mp hmemQ).2 k (hface_parts x₀ k)
      rcases mem_image.mp hgood with ⟨y, hy, hyEq⟩
      have : y = proj k x₀ := hface_inj k hyEq
      exact this ▸ (mem_filter.mp hy).2
    · rintro ⟨hxP, hall⟩
      refine mem_polyadSupportedCliques.mpr ⟨mem_supportedCliques.mpr
        ⟨(mem_supportedCliques.mp (mem_polyadSupportedCliques.mp hxP).1).1, fun e he ↦ ?_⟩,
        (mem_polyadSupportedCliques.mp hxP).2⟩
      have hePhat : e ∈ Phat :=
        (mem_supportedCliques.mp (mem_polyadSupportedCliques.mp hxP).1).2 he
      have hesub : e ⊆ toEdge x₀ := (mem_powersetCard.mp he).1
      have hcarde : #(toEdge x₀) = j :=
        (mem_powersetCard.mp (mem_partCrossEdges.mp (htoEdge_mem x₀)).1).2
      have hne_diff : (toEdge x₀ \ e).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hesub, hcarde, (mem_powersetCard.mp he).2]; omega
      obtain ⟨v, hv⟩ := hne_diff
      rcases mem_image.mp (mem_sdiff.mp hv).1 with ⟨k, _, rfl⟩
      have heq : e = faceEdge k (proj k x₀) := by
        rw [← hface_erase x₀ k]
        refine eq_of_subset_of_card_le (subset_erase.mpr ⟨hesub, (mem_sdiff.mp hv).2⟩) ?_
        rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ k)), hcarde, (mem_powersetCard.mp he).2]
      refine mem_filter.mpr ⟨hePhat, fun k' hk' ↦ ?_⟩
      have hkk' : k = k' := by
        rw [heq, hface_parts x₀ k] at hk'
        by_contra hne
        have hmem : (eI k').val ∈ I.erase (eI k).val :=
          mem_erase.mpr ⟨fun h ↦ hne (eI.injective (Subtype.ext h.symm)), (eI k').property⟩
        rw [hk'] at hmem
        exact (mem_erase.mp hmem).1 rfl
      subst hkk'; rw [heq]
      exact mem_image.mpr ⟨proj k x₀, mem_filter.mpr ⟨mem_univ _, hall k⟩, rfl⟩
  have hind_eq : ∀ x₀, f x₀ * ind x₀ =
      if toEdge x₀ ∈ polyadSupportedCliques P₁ j Q then
        (if toEdge x₀ ∈ H then (1 : ℝ) else 0) - d
      else 0 := fun x₀ ↦ by
    by_cases hall : ∀ k : Fin j, s ⟨k, proj k x₀⟩ = σ k
    · have hi1 : ind x₀ = 1 := prod_eq_one fun k _ ↦ by simp [hall k]
      rw [hi1, mul_one]
      by_cases hxP : toEdge x₀ ∈ polyadSupportedCliques P₁ j Phat
      · have hxQ := (hK_iff x₀).mpr ⟨hxP, hall⟩
        simp only [f, hxP, hxQ, ite_true]
      · have hxQ : toEdge x₀ ∉ polyadSupportedCliques P₁ j Q := fun h ↦ hxP ((hK_iff x₀).mp h).1
        simp only [f, hxP, hxQ, ite_false]
    · push Not at hall
      obtain ⟨k, hk⟩ := hall
      have hi0 : ind x₀ = 0 := prod_eq_zero (mem_univ k) (by simp [hk])
      have hxQ : toEdge x₀ ∉ polyadSupportedCliques P₁ j Q := fun h ↦ hk (((hK_iff x₀).mp h).2 k)
      simp only [hi0, mul_zero, hxQ, ite_false]
  have hcard_sum : (∑ x₀ : ∀ i : Fin j, α i, f x₀ * ind x₀) =
      (#(H ∩ polyadSupportedCliques P₁ j Q) : ℝ) -
        d * (#(polyadSupportedCliques P₁ j Q) : ℝ) := by
    simp_rw [hind_eq]
    have hsum_ite : ∀ (T : Finset (Finset V)) (hT : T ⊆ partCrossEdges I j),
        (∑ x₀ : ∀ i : Fin j, α i, if toEdge x₀ ∈ T then (1 : ℝ) else 0) = (#T : ℝ) := by
      intro T hT
      rw [sum_boole]; congr 1
      refine card_bij (fun x₀ _ ↦ toEdge x₀) (fun _ h ↦ (mem_filter.mp h).2)
        (fun _ _ _ _ h ↦ htoEdge_inj h) fun e he ↦ ?_
      obtain ⟨x₀, rfl⟩ := htoEdge_surj e (hT he)
      exact ⟨x₀, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
    have hKQ_sub : polyadSupportedCliques P₁ j Q ⊆ partCrossEdges I j :=
      (polyadSupportedCliques_mono hQsub).trans hsubP
    have hHKQ_sub : H ∩ polyadSupportedCliques P₁ j Q ⊆ partCrossEdges I j :=
      inter_subset_right.trans hKQ_sub
    have hrew : ∀ x₀,
        (if toEdge x₀ ∈ polyadSupportedCliques P₁ j Q then
          (if toEdge x₀ ∈ H then (1 : ℝ) else 0) - d else 0) =
        (if toEdge x₀ ∈ H ∩ polyadSupportedCliques P₁ j Q then (1 : ℝ) else 0) -
          d * (if toEdge x₀ ∈ polyadSupportedCliques P₁ j Q then (1 : ℝ) else 0) := fun x₀ ↦ by
      by_cases h1 : toEdge x₀ ∈ polyadSupportedCliques P₁ j Q <;>
        by_cases h2 : toEdge x₀ ∈ H <;> simp [h1, h2]
    simp_rw [hrew, sum_sub_distrib, ← mul_sum, hsum_ite _ hHKQ_sub, hsum_ite _ hKQ_sub]
  change |∑ x₀ : ∀ i : Fin j, α i, f x₀ * ind x₀| ≤ δ * N
  rw [hcard_sum]
  set mQ : ℕ := #(polyadSupportedCliques P₁ j Q)
  set mHQ : ℕ := #(H ∩ polyadSupportedCliques P₁ j Q)
  have hmle : mHQ ≤ mQ := card_le_card inter_subset_right
  have hmQ_le_P : (mQ : ℝ) ≤ (#(polyadSupportedCliques P₁ j Phat) : ℝ) := by
    exact_mod_cast card_le_card (polyadSupportedCliques_mono hQsub)
  by_cases hpos : 0 < mQ
  · by_cases hbig : δ * (#(polyadSupportedCliques P₁ j Phat) : ℝ) ≤ (mQ : ℝ)
    · have hr := (isPolyadRegular_one_iff.mp hreg) Q hQsub hpos hbig
      have hmpos : (0 : ℝ) < (mQ : ℝ) := Nat.cast_pos.mpr hpos
      rw [show ((mHQ : ℝ) / (mQ : ℝ) - d) = ((mHQ : ℝ) - d * (mQ : ℝ)) / (mQ : ℝ) by
          rw [sub_div, mul_div_cancel_right₀ _ hmpos.ne'],
        abs_div, abs_of_pos hmpos, div_le_iff₀ hmpos] at hr
      calc |(mHQ : ℝ) - d * (mQ : ℝ)| ≤ δ * (mQ : ℝ) := hr
        _ ≤ δ * (#(polyadSupportedCliques P₁ j Phat) : ℝ) := mul_le_mul_of_nonneg_left hmQ_le_P hδ
        _ ≤ δ * N := mul_le_mul_of_nonneg_left hcard_K_le hδ
    · push Not at hbig
      have habs : |(mHQ : ℝ) - d * (mQ : ℝ)| ≤ (mQ : ℝ) := by
        have hleR : (mHQ : ℝ) ≤ (mQ : ℝ) := by exact_mod_cast hmle
        rw [abs_le]; constructor <;> nlinarith
      exact habs.trans (hbig.le.trans (mul_le_mul_of_nonneg_left hcard_K_le hδ))
  · have hmQ0 : mQ = 0 := by omega
    have hmHQ0 : mHQ = 0 := by omega
    rw [hmQ0, hmHQ0]; simp only [Nat.cast_zero, mul_zero, sub_self, abs_zero]; positivity

private lemma rawBoxSum_inner_le_signs {j : ℕ} {α : Fin j → Type*} [∀ i, Fintype (α i)]
    (f : (∀ i : Fin j, α i) → ℝ) (hf_bd : ∀ x, |f x| ≤ 1) (x₁ : ∀ i : Fin j, α i) :
    ∃ s : ((k : Fin j) × (∀ i : {i : Fin j // i ≠ k}, α i.val)) → Bool,
      (∑ x₀ : ∀ i : Fin j, α i,
          ∏ ε : Fin j → Bool, f (fun i ↦ if ε i then x₁ i else x₀ i)) ≤
        ∑ σ : Fin j → Bool,
          |∑ x₀ : ∀ i : Fin j, α i,
            f x₀ * ∏ k : Fin j, if s ⟨k, fun i ↦ x₀ i.val⟩ = σ k then (1 : ℝ) else 0| := by
  let firstTrue : (Fin j → Bool) → Option (Fin j) := fun ε ↦
    if h : ∃ i, ε i = true then
      some ((Finset.univ.filter fun i ↦ ε i = true).min'
        (by obtain ⟨i, hi⟩ := h; exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩))
    else none
  have hfirst_spec : ∀ {ε : Fin j → Bool} {k : Fin j}, firstTrue ε = some k → ε k = true := by
    intro ε k hfk
    simp only [firstTrue] at hfk
    split_ifs at hfk with hex
    · have hk : (Finset.univ.filter fun i ↦ ε i = true).min' _ = k := Option.some.inj hfk
      rw [← hk]
      exact (mem_filter.mp (min'_mem (Finset.univ.filter fun i ↦ ε i = true) _)).2
  let ι := Σ k : Fin j, (∀ i : {i : Fin j // i ≠ k}, α i.val)
  let proj : (k : Fin j) → (∀ i : Fin j, α i) → (∀ i : {i : Fin j // i ≠ k}, α i.val) :=
    fun k x i ↦ x i.val
  let fill (k : Fin j) (y : ∀ i : {i : Fin j // i ≠ k}, α i.val) : ∀ i : Fin j, α i :=
    fun i ↦ if h : i = k then h ▸ x₁ k else y ⟨i, h⟩
  let v : ι → ℝ := fun p ↦
    ∏ ε ∈ univ.filter (fun ε : Fin j → Bool ↦ firstTrue ε = some p.1),
      f (fun i ↦ if ε i then x₁ i else fill p.1 p.2 i)
  have hv_bd : ∀ p : ι, |v p| ≤ 1 := fun p ↦ by
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ hf_bd _
  have hprod_split : ∀ x₀ : ∀ i : Fin j, α i,
      (∏ ε : Fin j → Bool, f (fun i ↦ if ε i then x₁ i else x₀ i)) =
        f x₀ * ∏ k : Fin j, v ⟨k, proj k x₀⟩ := fun x₀ ↦ by
    let ε₀ : Fin j → Bool := fun _ ↦ false
    rw [← mul_prod_erase univ _ (mem_univ ε₀)]
    have h0 : f (fun i ↦ if ε₀ i then x₁ i else x₀ i) = f x₀ := by simp [ε₀]
    rw [h0]
    congr 1
    have hpart : (univ.erase ε₀ : Finset (Fin j → Bool)) =
        univ.biUnion fun k : Fin j ↦ univ.filter fun ε : Fin j → Bool ↦
          firstTrue ε = some k := by
      ext ε
      simp only [mem_erase, mem_univ, and_true, mem_biUnion, mem_filter, true_and]
      constructor
      · intro hne
        have hex : ∃ i, ε i = true := by
          by_contra hall; push Not at hall
          exact hne (funext fun i ↦ Bool.eq_false_iff.mpr (hall i))
        refine ⟨(Finset.univ.filter fun i ↦ ε i = true).min'
          (by obtain ⟨i, hi⟩ := hex; exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩), ?_⟩
        simp [firstTrue, hex]
      · rintro ⟨k, hfk⟩ hEq
        have hk := hfirst_spec hfk
        have : ε k = false := congrFun hEq k
        rw [hk] at this; exact Bool.noConfusion this
    have hdisj : ((univ : Finset (Fin j)) : Set (Fin j)).PairwiseDisjoint fun k : Fin j ↦
        univ.filter fun ε : Fin j → Bool ↦ firstTrue ε = some k := by
      intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun ε h₁ h₂ ↦ hne ?_
      exact Option.some.inj ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
    rw [hpart, prod_biUnion hdisj]
    refine prod_congr rfl fun k _ ↦ prod_congr rfl fun ε hε ↦ ?_
    have hfk : firstTrue ε = some k := (mem_filter.mp hε).2
    refine congrArg f (funext fun i ↦ ?_)
    by_cases hi : i = k
    · subst hi; simp [hfirst_spec hfk]
    · simp [fill, proj, hi]
  let Φ : (ι → ℝ) → ℝ := fun u ↦ ∑ x₀ : ∀ i : Fin j, α i, f x₀ * ∏ k : Fin j, u ⟨k, proj k x₀⟩
  have hex_s : ∃ s : ι → Bool, Φ v ≤ Φ (fun p ↦ if s p then 1 else -1) := by
    classical
    have haff : ∀ (u : ι → ℝ) (p : ι), ∃ a b : ℝ,
        ∀ t : ℝ, Φ (Function.update u p t) = a * t + b := fun u ⟨k₀, y₀⟩ ↦ by
      refine ⟨∑ x₀ ∈ univ.filter (fun x₀ ↦ proj k₀ x₀ = y₀),
                f x₀ * ∏ k ∈ univ.erase k₀, u ⟨k, proj k x₀⟩,
              ∑ x₀ ∈ univ.filter (fun x₀ ↦ proj k₀ x₀ ≠ y₀),
                f x₀ * ∏ k : Fin j, u ⟨k, proj k x₀⟩, fun t ↦ ?_⟩
      simp only [Φ]
      rw [← sum_filter_add_sum_filter_not univ (fun x₀ ↦ proj k₀ x₀ = y₀), sum_mul]
      congr 1
      · refine sum_congr rfl fun x₀ hx₀ ↦ ?_
        have hpy : proj k₀ x₀ = y₀ := (mem_filter.mp hx₀).2
        rw [← mul_prod_erase univ _ (mem_univ k₀)]
        have hself : Function.update u ⟨k₀, y₀⟩ t ⟨k₀, proj k₀ x₀⟩ = t := by
          rw [hpy, Function.update_self]
        have hrest : (∏ k ∈ univ.erase k₀, Function.update u ⟨k₀, y₀⟩ t ⟨k, proj k x₀⟩) =
            ∏ k ∈ univ.erase k₀, u ⟨k, proj k x₀⟩ :=
          prod_congr rfl fun k hk ↦ Function.update_of_ne (fun h ↦
            (mem_erase.mp hk).1 (congrArg Sigma.fst h)) _ _
        rw [hself, hrest]; ring
      · refine sum_congr rfl fun x₀ hx₀ ↦ ?_
        have hpy : proj k₀ x₀ ≠ y₀ := (mem_filter.mp hx₀).2
        congr 1
        refine prod_congr rfl fun k _ ↦ Function.update_of_ne (fun h ↦ ?_) _ _
        have hk : k = k₀ := congrArg Sigma.fst h
        subst hk
        exact hpy (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    exact exists_sign_ge_of_coord_affine Φ haff v hv_bd
  obtain ⟨s, hs⟩ := hex_s
  refine ⟨s, ?_⟩
  have hsum_le : (∑ x₀ : ∀ i : Fin j, α i,
        ∏ ε : Fin j → Bool, f (fun i ↦ if ε i then x₁ i else x₀ i)) ≤
      Φ (fun p ↦ if s p then 1 else -1) := by
    simpa only [Φ, hprod_split] using hs
  let ind (σ : Fin j → Bool) (x₀ : ∀ i : Fin j, α i) : ℝ :=
    ∏ k : Fin j, if s ⟨k, proj k x₀⟩ = σ k then (1 : ℝ) else 0
  have hexpand : ∀ x₀ : ∀ i : Fin j, α i,
      (∏ k : Fin j, (if s ⟨k, proj k x₀⟩ then (1 : ℝ) else -1)) =
        ∑ σ : Fin j → Bool, (∏ k : Fin j, if σ k then (1 : ℝ) else -1) * ind σ x₀ := fun x₀ ↦ by
    have hterm : ∀ k : Fin j, (if s ⟨k, proj k x₀⟩ then (1 : ℝ) else -1) =
        ∑ b : Bool, (if b then (1 : ℝ) else -1) *
          (if s ⟨k, proj k x₀⟩ = b then (1 : ℝ) else 0) := fun k ↦ by
      rw [Fintype.sum_bool]
      cases s ⟨k, proj k x₀⟩ <;> norm_num
    simp_rw [hterm, Fintype.prod_sum, prod_mul_distrib, ind]
  have hPhi_eq : Φ (fun p ↦ if s p then 1 else -1) =
      ∑ σ : Fin j → Bool, (∏ k : Fin j, if σ k then (1 : ℝ) else -1) *
        ∑ x₀ : ∀ i : Fin j, α i, f x₀ * ind σ x₀ := by
    simp only [Φ, hexpand, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ ↦ sum_congr rfl fun x₀ _ ↦ by ring
  refine hsum_le.trans ?_
  rw [hPhi_eq]
  refine (sum_le_sum fun σ _ ↦ le_abs_self _).trans_eq ?_
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [abs_mul, abs_prod]
  have h1 : (∏ k : Fin j, |if σ k then (1 : ℝ) else -1|) = 1 :=
    prod_eq_one fun k _ ↦ by cases σ k <;> norm_num
  rw [h1, one_mul]

/-- Converse from `(δ, d, 1)`-polyad regularity to the Gowers box sum:
`rawBoxSum f ≤ 2 ^ j * δ * (∏ i, |α i|) ^ 2`. -/
theorem rawBoxSum_le_of_isPolyadRegular {P₁ : Finpartition (univ : Finset V)} {j : ℕ}
    (hj : 1 ≤ j) {I : Finset (Finset V)} (hI : I ∈ P₁.parts.powersetCard j)
    (eI : Fin j ≃ I) {δ d : ℝ} (hδ : 0 ≤ δ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {H Phat : Finset (Finset V)}
    (hsubP : polyadSupportedCliques P₁ j Phat ⊆ partCrossEdges I j)
    (hreg : IsPolyadRegular P₁ j δ d 1 H Phat) :
    let α : Fin j → Type _ := fun i ↦ {v : V // v ∈ (eI i).val}
    let toEdge : (∀ i : Fin j, α i) → Finset V := fun x ↦ univ.image fun i ↦ (x i).val
    let f : (∀ i : Fin j, α i) → ℝ := fun x ↦
      if toEdge x ∈ polyadSupportedCliques P₁ j Phat then
        (if toEdge x ∈ H then 1 else 0) - d
      else 0
    rawBoxSum f ≤ (2 : ℝ) ^ j * δ * (∏ i : Fin j, (Fintype.card (α i) : ℝ)) ^ 2 := by
  dsimp only
  set α : Fin j → Type _ := fun i ↦ {v : V // v ∈ (eI i).val}
  set toEdge : (∀ i : Fin j, α i) → Finset V := fun x ↦ univ.image fun i ↦ (x i).val
  set f : (∀ i : Fin j, α i) → ℝ := fun x ↦
    if toEdge x ∈ polyadSupportedCliques P₁ j Phat then
      (if toEdge x ∈ H then 1 else 0) - d
    else 0
  have hf_bd : ∀ x, |f x| ≤ 1 := fun x ↦ by
    simp only [f]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  set N : ℝ := ∏ i : Fin j, (Fintype.card (α i) : ℝ)
  have hcard_pi : (Fintype.card (∀ i : Fin j, α i) : ℝ) = N := by
    rw [Fintype.card_pi, Nat.cast_prod]
  have hinner : ∀ x₁ : ∀ i : Fin j, α i,
      (∑ x₀ : ∀ i : Fin j, α i, ∏ ε : Fin j → Bool, f (fun i ↦ if ε i then x₁ i else x₀ i)) ≤
        (2 : ℝ) ^ j * δ * N := fun x₁ ↦ by
    obtain ⟨s, hs⟩ := rawBoxSum_inner_le_signs f hf_bd x₁
    refine hs.trans ?_
    refine (sum_le_sum fun σ _ ↦
      abs_sum_mul_ind_le_of_isPolyadRegular hj hI eI hδ hd0 hd1 hsubP hreg s σ).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  unfold rawBoxSum
  rw [sum_comm]
  refine (sum_le_sum fun x₁ _ ↦ hinner x₁).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, hcard_pi]; ring

end RegularityToBoxNorm

/-! ### Simplex counting lower bound via `strengthenDeltaF` -/

section SimplexCounting

/-- Strengthens `δF` so that every `strengthenDeltaF`-regular polyadic partition family satisfies
the `K_m`-simplex counting lower bound for all `m ∈ Icc 2 k` without using `Real.rpow`. -/
noncomputable def strengthenDeltaF (k : ℕ) (δF : ℕ → (ℕ → ℕ) → ℝ) (j : ℕ) (a : ℕ → ℕ) : ℝ :=
  let prodDens : ℝ := ∏ s ∈ Icc 2 (k - 1), (1 / (max 1 (a s) : ℝ)) ^ (k.choose s)
  let eps : ℝ := prodDens / (2 : ℝ) ^ (k + 1)
  min (δF j a) (eps ^ (2 ^ j) / (2 : ℝ) ^ j)

/-- `strengthenDeltaF` is bounded above by `δF`. -/
lemma strengthenDeltaF_le (k : ℕ) (δF : ℕ → (ℕ → ℕ) → ℝ) (j : ℕ) (a : ℕ → ℕ) :
    strengthenDeltaF k δF j a ≤ δF j a :=
  min_le_left _ _

/-- `strengthenDeltaF` is strictly positive and at most `1` whenever `δF` is. -/
lemma strengthenDeltaF_pos_le_one {k : ℕ} {δF : ℕ → (ℕ → ℕ) → ℝ}
    (hδF : ∀ j ∈ Icc 2 (k - 1), ∀ a : ℕ → ℕ, (∀ i ∈ Icc 1 (k - 1), 1 ≤ a i) →
      0 < δF j a ∧ δF j a ≤ 1)
    {j : ℕ} (hj : j ∈ Icc 2 (k - 1)) {a : ℕ → ℕ} (ha : ∀ i ∈ Icc 1 (k - 1), 1 ≤ a i) :
    0 < strengthenDeltaF k δF j a ∧ strengthenDeltaF k δF j a ≤ 1 := by
  have hprod : 0 < ∏ s ∈ Icc 2 (k - 1), (1 / (max 1 (a s) : ℝ)) ^ (k.choose s) :=
    prod_pos fun s _ ↦ by
      have : (0 : ℝ) < (max 1 (a s) : ℝ) := by exact_mod_cast (le_max_left 1 (a s))
      positivity
  have horig := hδF j hj a ha
  refine ⟨lt_min horig.1 ?_, (strengthenDeltaF_le k δF j a).trans horig.2⟩
  positivity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `K_m`-Simplex Counting Lower Bound: for any `(strengthenDeltaF k δF)`-regular polyadic
partition family `(P₁, cell)` and any `m ∈ Icc 2 k` and `Phat ∈ polyads P₁ cell a (m - 1)` whose
supported clique family is nonempty,
`#(polyadSupportedCliques P₁ m Phat) ≥ (1 / 2) * (∏ A ∈ I, #A) *`
`∏ s ∈ Icc 2 (m - 1), (1 / a s)^(m.choose s)`. -/
theorem card_polyadSupportedCliques_ge_of_regular {k : ℕ} {a : ℕ → ℕ}
    {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    {δF : ℕ → (ℕ → ℕ) → ℝ}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell)
    (hreg : ∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1), ∀ c < a j,
      IsPolyadRegular P₁ j (strengthenDeltaF k δF j a) (1 / (a j : ℝ)) 1 (cell j Phat c) Phat)
    {m : ℕ} (hm2 : 2 ≤ m) (hmk : m ≤ k)
    {Phat : Finset (Finset V)} (hPhat : Phat ∈ polyads P₁ cell a (m - 1))
    (hne : (polyadSupportedCliques P₁ m Phat).Nonempty) :
    ∃ I ∈ P₁.parts.powersetCard m,
      polyadSupportedCliques P₁ m Phat ⊆ partCrossEdges I m ∧
      (1 / 2 : ℝ) * (∏ A ∈ I, (#A : ℝ)) *
          (∏ s ∈ Icc 2 (m - 1), (1 / (a s : ℝ)) ^ (m.choose s)) ≤
        (#(polyadSupportedCliques P₁ m Phat) : ℝ) := by
  classical
  have hFam' := isPolyadicPartitionFamily_iff.mp hFam
  obtain ⟨I, hI, C, hC_cell, hPhat_eq, hmem_iff⟩ :=
    exists_complex_of_nonempty_polyadSupportedCliques hFam hm2 hmk hPhat hne
  have hIsub : I ⊆ P₁.parts := (mem_powersetCard.mp hI).1
  have hIcard : #I = m := (mem_powersetCard.mp hI).2
  have hsub_part : polyadSupportedCliques P₁ m Phat ⊆ partCrossEdges I m := by
    obtain ⟨I', hI', hsub'⟩ := polyadSupportedCliques_subset_partCrossEdges hm2 hPhat
    obtain ⟨e₀, he₀⟩ := hne
    have hIeq : I' = I := by
      have he₀' := hsub' he₀
      have he₀I : e₀ ∈ partCrossEdges I m := by
        have hpe := mem_partCrossEdges_partsOfEdge (mem_polyadSupportedCliques.mp he₀).2
        have hIsub_parts : partsOfEdge P₁ e₀ = I := by
          by_cases hm_eq : m = 2
          · subst hm_eq
            simp only [hPhat_eq, ite_true, polyadSupportedCliques_two_eq_partCrossEdges hI] at he₀
            exact partsOfEdge_eq_of_mem_partCrossEdges hIsub he₀
          · simp only [hPhat_eq, hm_eq, ite_false] at he₀
            have hve : e₀ ⊆ I.biUnion id := fun v hv ↦ by
              have hcarde : #e₀ = m :=
                (mem_powersetCard.mp (mem_supportedCliques.mp
                  (mem_polyadSupportedCliques.mp he₀).1).1).2
              obtain ⟨w, hw⟩ : (e₀.erase v).Nonempty := by
                rw [← card_pos, card_erase_of_mem hv, hcarde]; omega
              have hf : e₀.erase w ∈ e₀.powersetCard (m - 1) :=
                mem_powersetCard.mpr ⟨erase_subset w e₀,
                  by rw [card_erase_of_mem (mem_erase.mp hw).2, hcarde]⟩
              rcases mem_biUnion.mp ((mem_supportedCliques.mp
                (mem_polyadSupportedCliques.mp he₀).1).2 hf) with ⟨T, hT, hCT⟩
              have hsubT := (hC_cell T (mem_powersetCard.mp hT).1
                (by rw [(mem_powersetCard.mp hT).2]; omega)
                (le_of_eq (mem_powersetCard.mp hT).2)).2.2 hCT
              have hvw : v ∈ e₀.erase w := mem_erase.mpr ⟨(mem_erase.mp hw).1.symm, hv⟩
              rcases mem_biUnion.mp ((mem_powersetCard.mp (mem_partCrossEdges.mp hsubT).1).1 hvw)
                with ⟨A, hAT, hvA⟩
              exact mem_biUnion.mpr ⟨A, (mem_powersetCard.mp hT).1 hAT, hvA⟩
            have hsub0 : partsOfEdge P₁ e₀ ⊆ I := fun A hA ↦ by
              rcases mem_partsOfEdge.mp hA with ⟨hAP, ⟨v, hv⟩⟩
              rcases mem_biUnion.mp (hve (mem_inter.mp hv).1) with ⟨B, hBI, hvB⟩
              rwa [P₁.eq_of_mem_parts hAP (hIsub hBI) (mem_inter.mp hv).2 hvB]
            exact eq_of_subset_of_card_le hsub0 (by rw [(mem_powersetCard.mp hpe.1).2, hIcard])
        exact hIsub_parts ▸ hpe.2
      exact (partsOfEdge_eq_of_mem_partCrossEdges (mem_powersetCard.mp hI').1 he₀').symm.trans
        (partsOfEdge_eq_of_mem_partCrossEdges hIsub he₀I)
    exact hIeq ▸ hsub'
  refine ⟨I, hI, hsub_part, ?_⟩
  -- Identify `I` with `Fin m`.
  have hcard_coe : Fintype.card I = m := by rw [Fintype.card_coe, hIcard]
  let eI : Fin m ≃ I := (Fintype.equivFinOfCardEq hcard_coe).symm
  let α : Fin m → Type _ := fun i ↦ {v : V // v ∈ (eI i).val}
  let toEdge : (∀ i : Fin m, α i) → Finset V := fun x ↦ univ.image fun i ↦ (x i).val
  set N : ℝ := ∏ A ∈ I, (#A : ℝ)
  have hN_eq : (∏ i : Fin m, (Fintype.card (α i) : ℝ)) = N := by
    have h1 : (∏ i : Fin m, (Fintype.card (α i) : ℝ)) = ∏ A : I, (#A.val : ℝ) := by
      rw [← Equiv.prod_comp eI]
      refine prod_congr rfl fun i _ ↦ ?_
      exact_mod_cast Fintype.card_coe (eI i).val
    exact h1.trans (prod_coe_sort I fun A ↦ (#A : ℝ))
  have hN_pos : 0 < N := by
    refine prod_pos fun A hA ↦ ?_
    exact Nat.cast_pos.mpr (card_pos.mpr (P₁.nonempty_of_mem_parts (hIsub hA)))
  -- Set up densities `d s = 1 / a s` and `eps`.
  have ha_pos : ∀ s ∈ Icc 1 (k - 1), (0 : ℝ) < (a s : ℝ) := fun s hs ↦
    Nat.cast_pos.mpr (hFam'.2.1 s hs)
  have hmax_a : ∀ s ∈ Icc 2 (k - 1), max 1 (a s) = a s := fun s hs ↦
    max_eq_right (hFam'.2.1 s (mem_Icc.mpr ⟨by have := (mem_Icc.mp hs).1; omega,
      (mem_Icc.mp hs).2⟩))
  set prodK : ℝ := ∏ s ∈ Icc 2 (k - 1), (1 / (max 1 (a s) : ℝ)) ^ (k.choose s)
  have hpk : 0 < prodK := prod_pos fun s _ ↦ by
    have : (0 : ℝ) < (max 1 (a s) : ℝ) := by exact_mod_cast le_max_left 1 (a s)
    positivity
  set eps : ℝ := prodK / (2 : ℝ) ^ (k + 1)
  have heps_pos : 0 < eps := by positivity
  set prodM : ℝ := ∏ s ∈ Icc 2 (m - 1), (1 / (a s : ℝ)) ^ (m.choose s)
  have hprodK_le : prodK ≤ prodM := by
    have hIcc_sub : Icc 2 (m - 1) ⊆ Icc 2 (k - 1) := Icc_subset_Icc_right (by omega)
    have hle1 : ∀ s ∈ Icc 2 (k - 1), (1 / (max 1 (a s) : ℝ)) ^ (k.choose s) ≤ 1 := fun s _ ↦ by
      have hge1 : (1 : ℝ) ≤ (max 1 (a s) : ℝ) := by exact_mod_cast le_max_left 1 (a s)
      exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ hge1 (by positivity))
    calc prodK ≤ ∏ s ∈ Icc 2 (m - 1), (1 / (max 1 (a s) : ℝ)) ^ (k.choose s) := by
          rw [show prodK = (∏ s ∈ Icc 2 (k - 1) \ Icc 2 (m - 1),
              (1 / (max 1 (a s) : ℝ)) ^ (k.choose s)) *
            (∏ s ∈ Icc 2 (m - 1), (1 / (max 1 (a s) : ℝ)) ^ (k.choose s)) from
              (prod_sdiff hIcc_sub).symm]
          exact mul_le_of_le_one_left (prod_nonneg fun _ _ ↦ by positivity)
            (prod_le_one₀ (fun _ _ ↦ by positivity) fun s hs ↦ hle1 s (sdiff_subset hs))
      _ ≤ prodM := by
          refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun s hs ↦ ?_
          have hsK : s ∈ Icc 2 (k - 1) := hIcc_sub hs
          have hge1 : (1 : ℝ) ≤ (a s : ℝ) := by
            exact_mod_cast hFam'.2.1 s (mem_Icc.mpr ⟨by have := (mem_Icc.mp hsK).1; omega,
              (mem_Icc.mp hsK).2⟩)
          rw [max_eq_right hge1]
          have hinv_le : 1 / (a s : ℝ) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
          exact pow_le_pow_of_le_one (by positivity) hinv_le (Nat.choose_le_choose s hmk)
  -- Enumerate all subsets `T ⊆ Fin m` with `2 ≤ #T ≤ m - 1` sorted by nondecreasing cardinality.
  let subFin : Finset (Finset (Fin m)) :=
    (univ : Finset (Fin m)).powerset.filter fun T ↦ 2 ≤ #T ∧ #T ≤ m - 1
  let L : List (Finset (Fin m)) :=
    (subFin.toList).mergeSort (fun T₁ T₂ ↦ decide (#T₁ ≤ #T₂))
  have hL_nodup : L.Nodup := (subFin.nodup_toList).perm (List.mergeSort_perm _ _).symm
  have hL_mem : ∀ T, T ∈ L ↔ T ∈ subFin := fun T ↦ by
    rw [(List.mergeSort_perm _ _).mem_iff, mem_toList]
  have hL_len : L.length = #subFin := by
    rw [List.length_mergeSort, length_toList]
  have hL_sorted : ∀ {p q : ℕ} (hp : p < L.length) (hq : q < L.length),
      p ≤ q → #(L[p]) ≤ #(L[q]) := fun {p q} hp hq hpq ↦ by
    have hpwise : L.Pairwise (fun T₁ T₂ ↦ decide (#T₁ ≤ #T₂) = true) :=
      List.pairwise_mergeSort (fun a b c hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
        (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact le_rfl
    · exact decide_eq_true_eq.mp (List.pairwise_iff_getElem.mp hpwise p q hp hq hlt)
  -- Indicator of `T` on `x : Π i : Fin m, α i`.
  let mapT (T : Finset (Fin m)) : Finset (Finset V) := T.image fun i ↦ (eI i).val
  have hmapT_card : ∀ T : Finset (Fin m), #(mapT T) = #T := fun T ↦
    card_image_of_injective _ fun i₁ i₂ h ↦ eI.injective (Subtype.ext h)
  have hmapT_sub : ∀ T : Finset (Fin m), mapT T ⊆ I := fun T _ h ↦ by
    rcases mem_image.mp h with ⟨i, _, rfl⟩; exact (eI i).property
  let indT (T : Finset (Fin m)) (x : ∀ i : Fin m, α i) : ℝ :=
    if (T.image fun i ↦ (x i).val) ∈ C (mapT T) then 1 else 0
  let densT (T : Finset (Fin m)) : ℝ := 1 / (a #T : ℝ)
  have htoEdge_inj : Function.Injective toEdge := partTuple_toEdge_injective hIsub eI
  have htoEdge_mem : ∀ x, toEdge x ∈ partCrossEdges I m := partTuple_toEdge_mem hIsub eI
  have htoEdge_surj : ∀ e ∈ partCrossEdges I m, ∃ x, toEdge x = e :=
    fun _ he ↦ partTuple_toEdge_surj eI he
  have hinter_T : ∀ (x : ∀ i : Fin m, α i) (T : Finset (Fin m)),
      toEdge x ∩ (mapT T).biUnion id = T.image fun i ↦ (x i).val := fun x T ↦ by
    ext v
    simp only [toEdge, mapT, mem_inter, mem_image, mem_univ, true_and, mem_biUnion, id_eq]
    constructor
    · rintro ⟨⟨i, rfl⟩, ⟨A, ⟨k, hkT, rfl⟩, hvk⟩⟩
      have hik : i = k := eI.injective (Subtype.ext <|
        P₁.eq_of_mem_parts (hIsub (eI i).property) (hIsub (eI k).property) (x i).property hvk)
      exact ⟨k, hkT, by subst hik; rfl⟩
    · rintro ⟨i, hiT, rfl⟩
      exact ⟨⟨i, rfl⟩, ⟨(eI i).val, ⟨i, hiT, rfl⟩, (x i).property⟩⟩
  have hprod_ind_eq : ∀ x : ∀ i : Fin m, α i,
      (∏ T ∈ subFin, indT T x) =
        if toEdge x ∈ polyadSupportedCliques P₁ m Phat then (1 : ℝ) else 0 := fun x ↦ by
    have hiff := hmem_iff I Subset.rfl (by omega) (by omega)
    dsimp only at hiff
    rw [hIcard, ← hPhat_eq] at hiff
    have hmem := hiff (toEdge x) (htoEdge_mem x)
    by_cases hxK : toEdge x ∈ polyadSupportedCliques P₁ m Phat
    · simp only [hxK, ite_true]
      refine prod_eq_one fun T hT ↦ ?_
      rcases (mem_filter.mp hT).2 with ⟨hT2, hTm⟩
      have hCT := hmem.mp hxK (mapT T) (hmapT_sub T) (by rw [hmapT_card]; omega)
        (by rw [hmapT_card]; omega)
      rw [hinter_T x T] at hCT
      simp [indT, hCT]
    · simp only [hxK, ite_false]
      have hnot : ¬ ∀ S ⊆ I, 2 ≤ #S → #S ≤ m - 1 → toEdge x ∩ S.biUnion id ∈ C S :=
        fun h ↦ hxK (hmem.mpr h)
      push Not at hnot
      obtain ⟨S, hSI, hS2, hSm, hSnot⟩ := hnot
      let T : Finset (Fin m) := univ.filter fun i ↦ (eI i).val ∈ S
      have hmap_eq : mapT T = S := by
        ext A; simp only [mapT, T, mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun hAS ↦ ⟨eI.symm ⟨A, hSI hAS⟩, by simpa, by simp⟩⟩
      have hTmem : T ∈ subFin := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_, ?_⟩ <;>
          rw [← hmapT_card, hmap_eq] <;> assumption
      refine prod_eq_zero hTmem ?_
      dsimp only [indT]
      rw [hmap_eq, ← hinter_T x T, hmap_eq]
      simp [hSnot]
  have hsum_top : (∑ x : ∀ i : Fin m, α i, ∏ T ∈ subFin, indT T x) =
      (#(polyadSupportedCliques P₁ m Phat) : ℝ) := by
    simp_rw [hprod_ind_eq, sum_boole]
    congr 1
    refine card_bij (fun x _ ↦ toEdge x) (fun _ h ↦ (mem_filter.mp h).2)
      (fun _ _ _ _ h ↦ htoEdge_inj h) fun e he ↦ ?_
    obtain ⟨x, rfl⟩ := htoEdge_surj e (hsub_part he)
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
  have hprod_dens : (∏ T ∈ subFin, densT T) = prodM := by
    have hpart : subFin = (Icc 2 (m - 1)).biUnion fun s ↦
        (univ : Finset (Fin m)).powersetCard s := by
      ext T; simp only [subFin, mem_filter, mem_powerset, subset_univ, true_and, mem_biUnion,
        mem_Icc, mem_powersetCard]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨#T, ⟨h1, h2⟩, rfl⟩, fun ⟨s, ⟨h1, h2⟩, hs⟩ ↦ hs ▸ ⟨h1, h2⟩⟩
    have hdisj : (Icc 2 (m - 1) : Set ℕ).PairwiseDisjoint
        fun s ↦ (univ : Finset (Fin m)).powersetCard s := fun s₁ _ s₂ _ hne ↦
      Finset.disjoint_left.mpr fun T h₁ h₂ ↦
        hne ((mem_powersetCard.mp h₁).2.symm.trans (mem_powersetCard.mp h₂).2)
    rw [hpart, prod_biUnion hdisj]
    refine prod_congr rfl fun s _ ↦ ?_
    rw [prod_congr rfl fun T hT ↦ show densT T = 1 / (a s : ℝ) by
        simp [densT, (mem_powersetCard.mp hT).2], prod_const, card_powersetCard, card_univ,
      Fintype.card_fin]
  -- Telescope along `r = 0, 1, ..., L.length`!
  let tailVal (r : ℕ) : ℝ :=
    ∑ x : ∀ i : Fin m, α i,
      (∏ p ∈ range r, if hp : p < L.length then indT (L[p]) x else 1) *
      (∏ p ∈ Ico r L.length, if hp : p < L.length then densT (L[p]) else 1)
  have htail_zero : tailVal 0 = N * prodM := by
    simp only [tailVal, range_zero, prod_empty, one_mul, sum_const, card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (∀ i : Fin m, α i) : ℝ) = N := by
      rw [Fintype.card_pi, Nat.cast_prod, hN_eq]
    rw [hcard]
    congr 1
    rw [← hprod_dens]
    refine prod_bij (fun p hp ↦ L[p]'((mem_Ico.mp hp).2))
      (fun p hp ↦ (hL_mem _).mp (List.getElem_mem _))
      (fun p₁ hp₁ p₂ hp₂ hEq ↦ (List.Nodup.getElem_inj_iff hL_nodup).mp hEq)
      (fun T hT ↦ ?_)
      (fun p hp ↦ by simp [(mem_Ico.mp hp).2])
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ((hL_mem T).mpr hT)
    exact ⟨p, mem_Ico.mpr ⟨Nat.zero_le _, hp⟩, rfl⟩
  have htail_end : tailVal L.length = (#(polyadSupportedCliques P₁ m Phat) : ℝ) := by
    rw [← hsum_top]
    simp only [tailVal, Ico_self, prod_empty, mul_one]
    refine sum_congr rfl fun x _ ↦ ?_
    refine prod_bij (fun p hp ↦ L[p]'(mem_range.mp hp))
      (fun p hp ↦ (hL_mem _).mp (List.getElem_mem _))
      (fun p₁ hp₁ p₂ hp₂ hEq ↦ (List.Nodup.getElem_inj_iff hL_nodup).mp hEq)
      (fun T hT ↦ ?_)
      (fun p hp ↦ by simp [mem_range.mp hp])
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ((hL_mem T).mpr hT)
    exact ⟨p, mem_range.mpr hp, rfl⟩
  -- Key telescoping step bound: `|tailVal (r + 1) - tailVal r| ≤ eps * N`.
  have hstep_bd : ∀ r < L.length, |tailVal (r + 1) - tailVal r| ≤ eps * N := fun r hr ↦ by
    set T₀ := L[r]'hr
    have hT₀_mem : T₀ ∈ subFin := (hL_mem T₀).mp (List.getElem_mem hr)
    rcases (mem_filter.mp hT₀_mem).2 with ⟨hT₀_2, hT₀_m⟩
    set s := #T₀
    have hs_Icc : s ∈ Icc 2 (k - 1) := mem_Icc.mpr ⟨hT₀_2, by omega⟩
    have hdens_le : ∀ p ∈ Ico (r + 1) L.length,
        0 ≤ (if hp : p < L.length then densT (L[p]) else 1) ∧
        (if hp : p < L.length then densT (L[p]) else 1) ≤ 1 := fun p hp ↦ by
      have hp' : p < L.length := (mem_Ico.mp hp).2
      simp only [hp', dite_true, densT]
      have hpmem := (mem_filter.mp ((hL_mem _).mp (List.getElem_mem hp'))).2
      have hge1 : (1 : ℝ) ≤ (a #(L[p]) : ℝ) := by
        exact_mod_cast hFam'.2.1 #(L[p]) (mem_Icc.mpr ⟨by omega, by omega⟩)
      exact ⟨by positivity, div_le_one_of_le₀ hge1 (by positivity)⟩
    set restDens : ℝ := ∏ p ∈ Ico (r + 1) L.length, if hp : p < L.length then densT (L[p]) else 1
    have hrest_bd : 0 ≤ restDens ∧ restDens ≤ 1 :=
      ⟨prod_nonneg fun p hp ↦ (hdens_le p hp).1, prod_le_one₀ (fun p hp ↦ (hdens_le p hp).1)
        (fun p hp ↦ (hdens_le p hp).2)⟩
    have hdiff_eq : tailVal (r + 1) - tailVal r =
        restDens * ∑ x : ∀ i : Fin m, α i,
          (indT T₀ x - densT T₀) *
            ∏ p ∈ range r, if hp : p < L.length then indT (L[p]) x else 1 := by
      simp only [tailVal, restDens, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      have hIco : Ico r L.length = insert r (Ico (r + 1) L.length) := by
        ext p; simp only [mem_Ico, mem_insert]; omega
      rw [prod_range_succ, hIco, prod_insert (by simp)]
      simp only [hr, dite_true]
      ring
    -- Split coordinates into `T₀` (identified with `Fin s`) and `T₀ᶜ`.
    have hs_card : Fintype.card T₀ = s := Fintype.card_coe T₀
    let eT : Fin s ≃ T₀ := (Fintype.equivFinOfCardEq hs_card).symm
    let eS : Fin s ≃ mapT T₀ :=
      { toFun := fun i ↦ ⟨(eI (eT i).val).val, mem_image.mpr ⟨(eT i).val, (eT i).property, rfl⟩⟩
        invFun := fun A ↦ eT.symm ⟨eI.symm ⟨A.val, hmapT_sub T₀ A.property⟩, by
          rcases mem_image.mp A.property with ⟨j, hj, hEq⟩
          have : eI.symm ⟨A.val, hmapT_sub T₀ A.property⟩ = j := by
            apply eI.injective; exact Subtype.ext (by simp [hEq])
          rwa [this]⟩
        left_inv := fun i ↦ by
          apply eT.injective; apply Subtype.ext; apply eI.injective; exact Subtype.ext (by simp)
        right_inv := fun A ↦ Subtype.ext (by simp) }
    let αT : Fin s → Type _ := fun i ↦ {v : V // v ∈ (eS i).val}
    let β : Type _ := ∀ i : {i : Fin m // i ∉ T₀}, α i.val
    let splitEquiv : (∀ i : Fin s, αT i) × β ≃ (∀ i : Fin m, α i) :=
      { toFun := fun p i ↦
          if hi : i ∈ T₀ then
            ⟨(p.1 (eT.symm ⟨i, hi⟩)).val, by
              have h := (p.1 (eT.symm ⟨i, hi⟩)).property
              simpa [eS] using h⟩
          else p.2 ⟨i, hi⟩
        invFun := fun x ↦ (fun i ↦ x (eT i).val, fun i ↦ x i.val)
        left_inv := fun ⟨u, w⟩ ↦ Prod.ext
          (funext fun i ↦ Subtype.ext <| by
            simp only [(eT i).property, dite_true]
            exact congrArg (fun k ↦ (u k).val) (eT.symm_apply_apply i))
          (funext fun i ↦ Subtype.ext (by simp [i.property]))
        right_inv := fun x ↦ funext fun i ↦ by
          by_cases hi : i ∈ T₀
          · exact Subtype.ext <| by
              simp only [hi, dite_true]
              exact congrArg (fun p : T₀ ↦ (x p.val).val) (eT.apply_symm_apply ⟨i, hi⟩)
          · simp [hi] }
    -- Extract the `(s - 1)`-polyad `PhatS` and regularity of `C (mapT T₀)` on `PhatS`.
    have hcellS := hC_cell (mapT T₀) (hmapT_sub T₀) (by rw [hmapT_card]; omega)
      (by rw [hmapT_card]; omega)
    dsimp only at hcellS
    have hcard_mapS : #(mapT T₀) = s := hmapT_card T₀
    rw [hcard_mapS] at hcellS
    let PhatS := if s = 2 then ((mapT T₀).biUnion id).powersetCard 1
      else ((mapT T₀).powersetCard (s - 1)).biUnion C
    rcases hcellS.2.1 with ⟨cS, hcS, hCS_eq⟩
    have hPhatS_mem : PhatS ∈ polyads P₁ cell a (s - 1) := hcellS.1
    have hregS : IsPolyadRegular P₁ s (strengthenDeltaF k δF s a) (1 / (a s : ℝ)) 1
        (C (mapT T₀)) PhatS := by
      have hreg' := hreg s hs_Icc PhatS hPhatS_mem cS hcS
      rwa [← hCS_eq] at hreg'
    have hsubPhatS : polyadSupportedCliques P₁ s PhatS ⊆ partCrossEdges (mapT T₀) s := by
      obtain ⟨J', hJ', hsubJ'⟩ := polyadSupportedCliques_subset_partCrossEdges hT₀_2 hPhatS_mem
      by_cases hneS : (polyadSupportedCliques P₁ s PhatS).Nonempty
      · obtain ⟨e₁, he₁⟩ := hneS
        have he₁_part : e₁ ∈ partCrossEdges (mapT T₀) s := by
          by_cases hs2 : s = 2
          · have hP2 : PhatS = ((mapT T₀).biUnion id).powersetCard 1 := by
              simp only [PhatS, hs2, ite_true]
            rw [hP2, hs2, polyadSupportedCliques_two_eq_partCrossEdges
              (mem_powersetCard.mpr ⟨(hmapT_sub T₀).trans hIsub, by rw [hcard_mapS, hs2]⟩)] at he₁
            rwa [hs2]
          · have hP3 : PhatS = ((mapT T₀).powersetCard (s - 1)).biUnion C := by
              simp only [PhatS, hs2, ite_false]
            rw [hP3] at he₁
            have hcarde : #e₁ = s :=
              (mem_powersetCard.mp (mem_supportedCliques.mp
                (mem_polyadSupportedCliques.mp he₁).1).1).2
            have hve : e₁ ⊆ (mapT T₀).biUnion id := fun v hv ↦ by
              obtain ⟨w, hw⟩ : (e₁.erase v).Nonempty := by
                rw [← card_pos, card_erase_of_mem hv, hcarde]; omega
              have hf : e₁.erase w ∈ e₁.powersetCard (s - 1) :=
                mem_powersetCard.mpr ⟨erase_subset w e₁,
                  by rw [card_erase_of_mem (mem_erase.mp hw).2, hcarde]⟩
              rcases mem_biUnion.mp ((mem_supportedCliques.mp
                (mem_polyadSupportedCliques.mp he₁).1).2 hf) with ⟨U, hU, hCU⟩
              have hsubU := (hC_cell U ((mem_powersetCard.mp hU).1.trans (hmapT_sub T₀))
                (by rw [(mem_powersetCard.mp hU).2]; omega)
                (by rw [(mem_powersetCard.mp hU).2]; omega)).2.2 hCU
              have hvw : v ∈ e₁.erase w := mem_erase.mpr ⟨(mem_erase.mp hw).1.symm, hv⟩
              rcases mem_biUnion.mp ((mem_powersetCard.mp (mem_partCrossEdges.mp hsubU).1).1 hvw)
                with ⟨A, hAU, hvA⟩
              exact mem_biUnion.mpr ⟨A, (mem_powersetCard.mp hU).1 hAU, hvA⟩
            have hsub0 : partsOfEdge P₁ e₁ ⊆ mapT T₀ := fun A hA ↦ by
              rcases mem_partsOfEdge.mp hA with ⟨hAP, ⟨v, hv⟩⟩
              rcases mem_biUnion.mp (hve (mem_inter.mp hv).1) with ⟨B, hBT, hvB⟩
              rwa [P₁.eq_of_mem_parts hAP (hIsub (hmapT_sub T₀ hBT)) (mem_inter.mp hv).2 hvB]
            have hpe := mem_partCrossEdges_partsOfEdge (mem_polyadSupportedCliques.mp he₁).2
            have hpeq : partsOfEdge P₁ e₁ = mapT T₀ :=
              eq_of_subset_of_card_le hsub0 (by rw [(mem_powersetCard.mp hpe.1).2, hcard_mapS])
            exact hpeq ▸ hpe.2
        have hJeq : J' = mapT T₀ :=
          (partsOfEdge_eq_of_mem_partCrossEdges (mem_powersetCard.mp hJ').1 (hsubJ' he₁)).symm.trans
            (partsOfEdge_eq_of_mem_partCrossEdges ((hmapT_sub T₀).trans hIsub) he₁_part)
        exact hJeq ▸ hsubJ'
      · rw [not_nonempty_iff_eq_empty.mp hneS]; exact empty_subset _
    -- Apply `rawBoxSum_le_of_isPolyadRegular` to `fS` on `αT`!
    let toEdgeS : (∀ i : Fin s, αT i) → Finset V := fun u ↦ univ.image fun i ↦ (u i).val
    let fS : (∀ i : Fin s, αT i) → ℝ := fun u ↦
      if toEdgeS u ∈ polyadSupportedCliques P₁ s PhatS then
        (if toEdgeS u ∈ C (mapT T₀) then 1 else 0) - densT T₀
      else 0
    set NT : ℝ := ∏ i : Fin s, (Fintype.card (αT i) : ℝ)
    have hNT_pos : 0 < NT := prod_pos fun i _ ↦ by
      have : Nonempty (αT i) := by
        obtain ⟨v, hv⟩ := P₁.nonempty_of_mem_parts (hIsub (hmapT_sub T₀ (eS i).property))
        exact ⟨⟨v, hv⟩⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    have hbox_le : rawBoxSum fS ≤ (2 : ℝ) ^ s * strengthenDeltaF k δF s a * NT ^ 2 := by
      have hda1 : (1 : ℝ) ≤ (a s : ℝ) := by
        exact_mod_cast hFam'.2.1 s (mem_Icc.mpr ⟨by omega, by omega⟩)
      have hδpos : 0 ≤ strengthenDeltaF k δF s a := by
        by_cases hδ0 : 0 ≤ strengthenDeltaF k δF s a
        · exact hδ0
        · exfalso
          have hneK : (polyadSupportedCliques P₁ s PhatS).Nonempty := by
            obtain ⟨e₀, he₀⟩ := hne
            have he₀I : e₀ ∈ partCrossEdges I m := hsub_part he₀
            have hmem_m := hmem_iff I Subset.rfl (by omega) (by omega)
            dsimp only at hmem_m
            rw [hIcard, ← hPhat_eq] at hmem_m
            have hall0 := (hmem_m e₀ he₀I).mp he₀
            have hfS := inter_biUnion_mem_partCrossEdges hIsub (hmapT_sub T₀) he₀I
            have hmem_s := hmem_iff (mapT T₀) (hmapT_sub T₀) (by rw [hcard_mapS]; omega)
              (by rw [hcard_mapS]; omega)
            dsimp only at hmem_s
            rw [hcard_mapS] at hmem_s hfS
            exact ⟨e₀ ∩ (mapT T₀).biUnion id, (hmem_s _ hfS).mpr fun U hUS hU2 hUle ↦ by
              rw [inter_assoc,
                inter_eq_right.mpr (biUnion_subset_biUnion_of_subset_left id hUS)]
              exact hall0 U (hUS.trans (hmapT_sub T₀)) hU2 (by omega)⟩
          have hposK : 0 < #(polyadSupportedCliques P₁ s PhatS) := card_pos.mpr hneK
          have hbad := (isPolyadRegular_one_iff.mp hregS) PhatS Subset.rfl hposK (by nlinarith)
          linarith [abs_nonneg ((#(C (mapT T₀) ∩ polyadSupportedCliques P₁ s PhatS) : ℝ) /
            (#(polyadSupportedCliques P₁ s PhatS) : ℝ) - 1 / (a s : ℝ))]
      exact rawBoxSum_le_of_isPolyadRegular (by omega)
        (mem_powersetCard.mpr ⟨(hmapT_sub T₀).trans hIsub, hcard_mapS⟩) eS
        hδpos (by positivity) (div_le_one_of_le₀ hda1 (by positivity)) hsubPhatS hregS
    have h2delta : (2 : ℝ) ^ s * strengthenDeltaF k δF s a ≤ eps ^ (2 ^ s) := by
      have hmin : strengthenDeltaF k δF s a ≤ eps ^ (2 ^ s) / (2 : ℝ) ^ s := min_le_right _ _
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      calc (2 : ℝ) ^ s * strengthenDeltaF k δF s a
          ≤ (2 : ℝ) ^ s * (eps ^ (2 ^ s) / (2 : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left hmin hpos2.le
        _ = eps ^ (2 ^ s) := mul_div_cancel₀ _ hpos2.ne'
    -- Bound the inner sum over `u : ∀ i : Fin s, αT i` for EVERY fixed `w : β`!
    have hinner_w : ∀ w : β,
        |∑ u : ∀ i : Fin s, αT i,
          (indT T₀ (splitEquiv (u, w)) - densT T₀) *
            ∏ p ∈ range r,
              if hp : p < L.length then indT (L[p]) (splitEquiv (u, w)) else 1| ≤
          eps * NT := fun w ↦ by
      let properR : Finset ℕ := (range r).filter fun p ↦
        ∃ hp : p < L.length, L[p] ⊂ T₀
      let otherR : Finset ℕ := (range r).filter fun p ↦
        ¬ ∃ hp : p < L.length, L[p] ⊂ T₀
      have hex_omit : ∀ (p : ℕ) (hp : p ∈ otherR), ∃ i : Fin s, (eT i).val ∉ L[p]'(by
          have := mem_range.mp (mem_filter.mp hp).1; omega) := fun p hp ↦ by
        have hpr : p < r := mem_range.mp (mem_filter.mp hp).1
        have hplen : p < L.length := lt_trans hpr hr
        have hnot_ssub : ¬ L[p] ⊂ T₀ := fun h ↦ (mem_filter.mp hp).2 ⟨hplen, h⟩
        have hne_T : L[p] ≠ T₀ := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff hL_nodup).mp h
          omega
        have hnot_sub : ¬ L[p] ⊆ T₀ := fun h ↦
          hnot_ssub (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne_T⟩)
        have hcard_le : #(L[p]) ≤ #T₀ := hL_sorted hplen hr hpr.le
        have hnot_sup : ¬ T₀ ⊆ L[p] := fun h ↦ hne_T (eq_of_subset_of_card_le h hcard_le).symm
        obtain ⟨j, hjT, hjnot⟩ := not_subset.mp hnot_sup
        exact ⟨eT.symm ⟨j, hjT⟩, by simpa using hjnot⟩
      let pick (p : ℕ) : Fin s :=
        if hp : p ∈ otherR then (hex_omit p hp).choose else ⟨0, by omega⟩
      let g (i : Fin s) (u : ∀ t : Fin s, αT t) : ℝ :=
        ∏ p ∈ otherR.filter (fun p ↦ pick p = i),
          if hp : p < L.length then indT (L[p]) (splitEquiv (u, w)) else 1
      have hg_bd : ∀ i u, |g i u| ≤ 1 := fun i u ↦ by
        rw [abs_prod]
        refine prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun p _ ↦ ?_
        split_ifs
        · simp only [indT]; split_ifs <;> norm_num
        · norm_num
      have hg_ind : ∀ i u₁ u₂, (∀ t, t ≠ i → u₁ t = u₂ t) → g i u₁ = g i u₂ := fun i u₁ u₂ hu ↦ by
        refine prod_congr rfl fun p hp ↦ ?_
        have hp_other : p ∈ otherR := (mem_filter.mp hp).1
        have hpick : pick p = i := (mem_filter.mp hp).2
        have hplen : p < L.length := lt_trans (mem_range.mp (mem_filter.mp hp_other).1) hr
        have hnot_mem : (eT i).val ∉ L[p]'hplen := by
          have hspec := (hex_omit p hp_other).choose_spec
          have hpEq : pick p = (hex_omit p hp_other).choose := by simp [pick, hp_other]
          rwa [← hpick, hpEq]
        simp only [hplen, dite_true, indT]
        have himg : ((L[p]'hplen).image fun j ↦ (splitEquiv (u₁, w) j).val) =
            (L[p]'hplen).image fun j ↦ (splitEquiv (u₂, w) j).val := by
          refine image_congr fun j hj ↦ ?_
          by_cases hjT : j ∈ T₀
          · have hne : eT.symm ⟨j, hjT⟩ ≠ i := fun hEq ↦ hnot_mem (by
              have : (eT i).val = j := by rw [← hEq]; simp
              rwa [this])
            simp only [splitEquiv, Equiv.coe_fn_mk, hjT, dite_true]
            exact congrArg Subtype.val (hu _ hne)
          · simp [splitEquiv, hjT]
        rw [himg]
      have hfact : ∀ u : ∀ i : Fin s, αT i,
          (indT T₀ (splitEquiv (u, w)) - densT T₀) *
            (∏ p ∈ range r, if hp : p < L.length then indT (L[p]) (splitEquiv (u, w)) else 1) =
          fS u * ∏ i : Fin s, g i u := fun u ↦ by
        rw [← prod_filter_mul_prod_filter_not (range r) (fun p ↦ ∃ hp : p < L.length, L[p] ⊂ T₀)]
        have hother_prod :
            (∏ p ∈ otherR, if hp : p < L.length then indT (L[p]) (splitEquiv (u, w)) else 1) =
            ∏ i : Fin s, g i u := by
          have hpart_o : otherR = univ.biUnion fun i : Fin s ↦
              otherR.filter fun p ↦ pick p = i := by
            ext p; simp [mem_biUnion, mem_filter]
          have hdisj_o : ((univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint
              fun i : Fin s ↦ otherR.filter fun p ↦ pick p = i := fun i₁ _ i₂ _ hne ↦
            Finset.disjoint_left.mpr fun p h₁ h₂ ↦ hne ((mem_filter.mp h₁).2.symm.trans
              (mem_filter.mp h₂).2)
          rw [hpart_o, prod_biUnion hdisj_o]
        rw [show (range r).filter (fun p ↦ ∃ hp : p < L.length, L[p] ⊂ T₀) = properR from rfl,
          show (range r).filter (fun p ↦ ¬∃ hp : p < L.length, L[p] ⊂ T₀) = otherR from rfl,
          hother_prod, ← mul_assoc]
        congr 1
        have htoS : toEdgeS u = T₀.image fun j ↦ (splitEquiv (u, w) j).val := by
          ext v; simp only [toEdgeS, mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            refine ⟨(eT i).val, (eT i).property, ?_⟩
            simp only [splitEquiv, Equiv.coe_fn_mk, (eT i).property, dite_true]
            exact congrArg (fun k ↦ (u k).val) (eT.symm_apply_apply i)
          · rintro ⟨j, hj, rfl⟩
            exact ⟨eT.symm ⟨j, hj⟩, by simp [splitEquiv, hj]⟩
        have htoS_part : toEdgeS u ∈ partCrossEdges (mapT T₀) s := by
          rw [htoS, ← hinter_T (splitEquiv (u, w)) T₀]
          simpa only [hcard_mapS] using
            inter_biUnion_mem_partCrossEdges hIsub (hmapT_sub T₀) (htoEdge_mem (splitEquiv (u, w)))
        have hproper_eq :
            (∏ p ∈ properR, if hp : p < L.length then indT (L[p]) (splitEquiv (u, w)) else 1) =
            if toEdgeS u ∈ polyadSupportedCliques P₁ s PhatS then (1 : ℝ) else 0 := by
          have hmemS := hmem_iff (mapT T₀) (hmapT_sub T₀) (by rw [hcard_mapS]; omega)
            (by rw [hcard_mapS]; omega)
          dsimp only at hmemS
          rw [hcard_mapS] at hmemS
          have hiffS := hmemS (toEdgeS u) htoS_part
          by_cases huK : toEdgeS u ∈ polyadSupportedCliques P₁ s PhatS
          · simp only [huK, ite_true]
            refine prod_eq_one fun p hp ↦ ?_
            rcases (mem_filter.mp hp).2 with ⟨hplen, hssub⟩
            have hpmem := (mem_filter.mp ((hL_mem _).mp (List.getElem_mem hplen))).2
            have hcard_lt : #(L[p]'hplen) < #T₀ := card_lt_card hssub
            have hCU := hiffS.mp huK (mapT (L[p]'hplen))
              (image_subset_image hssub.subset) (by rw [hmapT_card]; omega)
              (by rw [hmapT_card]; omega)
            have hinterU : toEdgeS u ∩ (mapT (L[p]'hplen)).biUnion id =
                (L[p]'hplen).image fun j ↦ (splitEquiv (u, w) j).val := by
              rw [htoS, ← hinter_T (splitEquiv (u, w)) T₀, inter_assoc,
                inter_eq_right.mpr (biUnion_subset_biUnion_of_subset_left id
                  (image_subset_image hssub.subset)), hinter_T]
            rw [hinterU] at hCU
            simp [hplen, indT, hCU]
          · simp only [huK, ite_false]
            have hnot : ¬ ∀ U ⊆ mapT T₀, 2 ≤ #U → #U ≤ s - 1 → toEdgeS u ∩ U.biUnion id ∈ C U :=
              fun h ↦ huK (hiffS.mpr h)
            push Not at hnot
            obtain ⟨U, hUsub, hU2, hUle, hUnot⟩ := hnot
            let T' : Finset (Fin m) := univ.filter fun j ↦ (eI j).val ∈ U
            have hmapT' : mapT T' = U := by
              ext A; simp only [mapT, T', mem_image, mem_filter, mem_univ, true_and]
              exact ⟨fun ⟨j, hj, hEq⟩ ↦ hEq ▸ hj, fun hAU ↦
                ⟨eI.symm ⟨A, hmapT_sub T₀ (hUsub hAU)⟩, by simpa, by simp⟩⟩
            have hT'ssub : T' ⊂ T₀ := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ ?_, fun hEq ↦ ?_⟩
              · have hA : (eI j).val ∈ mapT T₀ := hUsub (mem_filter.mp hj).2
                rcases mem_image.mp hA with ⟨j', hj', hEq⟩
                have : j = j' := eI.injective (Subtype.ext hEq.symm)
                rwa [this]
              · have : #U = s := by rw [← hmapT', hmapT_card, hEq]
                omega
            have hT'mem : T' ∈ subFin := by
              refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_, ?_⟩ <;>
                rw [← hmapT_card, hmapT'] <;> omega
            obtain ⟨p, hp, hLp⟩ := List.getElem_of_mem ((hL_mem T').mpr hT'mem)
            have hpr : p < r := by
              by_contra hge; push Not at hge
              have hcard_ge : #T₀ ≤ #T' := by
                have h1 := hL_sorted hr hp hge
                rwa [hLp] at h1
              have : #T' < #T₀ := card_lt_card hT'ssub
              omega
            have hp_prop : p ∈ properR :=
              mem_filter.mpr ⟨mem_range.mpr hpr, hp, hLp.symm ▸ hT'ssub⟩
            refine prod_eq_zero hp_prop ?_
            simp only [hp, dite_true, hLp, indT, hmapT']
            have hinterU : toEdgeS u ∩ U.biUnion id =
                T'.image fun j ↦ (splitEquiv (u, w) j).val := by
              rw [htoS, ← hinter_T (splitEquiv (u, w)) T₀, inter_assoc,
                inter_eq_right.mpr (biUnion_subset_biUnion_of_subset_left id
                  (hmapT' ▸ image_subset_image hT'ssub.subset)), ← hmapT', hinter_T]
            rw [← hinterU]
            simp [hUnot]
        rw [hproper_eq]
        by_cases huK : toEdgeS u ∈ polyadSupportedCliques P₁ s PhatS
        · simp only [fS, huK, ite_true, indT, ← htoS, mul_one]
        · simp only [fS, huK, ite_false, mul_zero]
      simp_rw [hfact]
      exact abs_sum_mul_prod_le_of_box (by omega) fS g hg_ind hg_bd heps_pos.le
        (hbox_le.trans (mul_le_mul_of_nonneg_right h2delta (sq_nonneg NT)))
    -- Average `hinner_w` over all `w : β`!
    have hN_split : (Fintype.card β : ℝ) * NT = N := by
      have h1 : (∏ i : Fin s, Fintype.card (αT i)) * Fintype.card β =
          ∏ i : Fin m, Fintype.card (α i) := by
        rw [← Fintype.card_pi, ← Fintype.card_prod, Fintype.card_congr splitEquiv, Fintype.card_pi]
      have h2 : (Fintype.card β : ℝ) * NT = ∏ i : Fin m, (Fintype.card (α i) : ℝ) := by
        rw [mul_comm, show NT = ((∏ i : Fin s, Fintype.card (αT i) : ℕ) : ℝ) from
          (Nat.cast_prod _ _).symm, ← Nat.cast_mul, h1, Nat.cast_prod]
      rwa [hN_eq] at h2
    rw [hdiff_eq, abs_mul, abs_of_nonneg hrest_bd.1]
    calc restDens * |∑ x, (indT T₀ x - densT T₀) *
            ∏ p ∈ range r, if hp : p < L.length then indT (L[p]) x else 1|
        ≤ 1 * |∑ x, (indT T₀ x - densT T₀) *
            ∏ p ∈ range r, if hp : p < L.length then indT (L[p]) x else 1| :=
          mul_le_mul_of_nonneg_right hrest_bd.2 (abs_nonneg _)
      _ = |∑ w : β, ∑ u : ∀ i : Fin s, αT i,
            (indT T₀ (splitEquiv (u, w)) - densT T₀) *
              ∏ p ∈ range r,
                if hp : p < L.length then indT (L[p]) (splitEquiv (u, w)) else 1| := by
          rw [one_mul, ← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type, sum_comm]
      _ ≤ ∑ w : β, |∑ u : ∀ i : Fin s, αT i,
            (indT T₀ (splitEquiv (u, w)) - densT T₀) *
              ∏ p ∈ range r,
                if hp : p < L.length then indT (L[p]) (splitEquiv (u, w)) else 1| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w : β, eps * NT := sum_le_sum fun w _ ↦ hinner_w w
      _ = eps * N := by
          rw [sum_const, card_univ, nsmul_eq_mul, ← hN_split]; ring
  -- Sum the telescoping bounds!
  have htele : |tailVal L.length - tailVal 0| ≤ (L.length : ℝ) * (eps * N) := by
    have hsum_eq : tailVal L.length - tailVal 0 =
        ∑ r ∈ range L.length, (tailVal (r + 1) - tailVal r) := by
      induction L.length with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ← ih]; ring
    rw [hsum_eq]
    calc |∑ r ∈ range L.length, (tailVal (r + 1) - tailVal r)|
        ≤ ∑ r ∈ range L.length, |tailVal (r + 1) - tailVal r| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ range L.length, (eps * N) :=
          sum_le_sum fun r hr ↦ hstep_bd r (mem_range.mp hr)
      _ = (L.length : ℝ) * (eps * N) := by rw [sum_const, card_range, nsmul_eq_mul]
  have hL_le : (L.length : ℝ) ≤ (2 : ℝ) ^ m := by
    have hnat : L.length ≤ 2 ^ m := by
      rw [hL_len]
      calc #subFin ≤ #((univ : Finset (Fin m)).powerset) := card_le_card (filter_subset _ _)
        _ = 2 ^ m := by rw [card_powerset, card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  have herr_le : (L.length : ℝ) * (eps * N) ≤ (1 / 2 : ℝ) * N * prodM := by
    have h2mk : (2 : ℝ) ^ m / (2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))]
      have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) hmk
      rw [pow_succ]; linarith
    calc (L.length : ℝ) * (eps * N)
        ≤ (2 : ℝ) ^ m * (eps * N) :=
          mul_le_mul_of_nonneg_right hL_le (mul_nonneg heps_pos.le hN_pos.le)
      _ = ((2 : ℝ) ^ m / (2 : ℝ) ^ (k + 1)) * prodK * N := by dsimp only [eps]; ring
      _ ≤ (1 / 2 : ℝ) * prodM * N := by
          have h1 : ((2 : ℝ) ^ m / (2 : ℝ) ^ (k + 1)) * prodK ≤ (1 / 2 : ℝ) * prodM :=
            mul_le_mul h2mk hprodK_le hpk.le (by norm_num)
          exact mul_le_mul_of_nonneg_right h1 hN_pos.le
      _ = (1 / 2 : ℝ) * N * prodM := by ring
  rw [htail_end, htail_zero] at htele
  have hlow := (abs_le.mp htele).1
  linarith

end SimplexCounting

end TauCeti
