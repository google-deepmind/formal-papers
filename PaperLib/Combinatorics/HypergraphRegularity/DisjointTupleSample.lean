module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Disjoint-Tuple Extraction

Measure-free probabilistic extraction of pairwise vertex-disjoint tuples over
`Fin m → (Fin L → V)` via a discrete Chernoff lower tail and pairwise-collision Markov bound.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-- Elementary discrete Chernoff lower tail over `Fin m → α`. -/
theorem card_filter_hits_le_quarter_mean {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 0 < Fintype.card α) (S : Finset α) (m : ℕ) :
    let p : ℝ := (#S : ℝ) / (Fintype.card α : ℝ)
    (#(univ.filter fun f : Fin m → α ↦
      (#(univ.filter fun i : Fin m ↦ f i ∈ S) : ℝ) ≤ (m : ℝ) * p / 4) : ℝ) ≤
      (Fintype.card α : ℝ) ^ m * Real.exp (- (m : ℝ) * p / 4) := by
  intro p
  let N : ℝ := (Fintype.card α : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hα
  let X (f : Fin m → α) := #(univ.filter fun i ↦ f i ∈ S)
  let B := univ.filter fun f : Fin m → α ↦ (X f : ℝ) ≤ m * p / 4
  have h1 : ∑ f : Fin m → α, Real.exp (-(X f : ℝ)) =
      (∑ a : α, if a ∈ S then Real.exp (-1) else (1 : ℝ)) ^ m := by
    simp_rw [show ∀ f, Real.exp (-(X f : ℝ)) =
        ∏ i : Fin m, if f i ∈ S then Real.exp (-1) else 1 from fun f ↦ by
      simp only [X, card_filter, Nat.cast_sum, ← sum_neg_distrib, Real.exp_sum]
      exact prod_congr rfl fun _ _ ↦ by split_ifs <;> simp]
    rw [← Fintype.prod_sum (fun (_ : Fin m) a ↦ if a ∈ S then Real.exp (-1) else (1 : ℝ)),
      prod_const, card_univ, Fintype.card_fin]
  have h2 :
      ∑ a : α, (if a ∈ S then Real.exp (-1) else (1 : ℝ)) ≤ N * Real.exp (-p / 2) := by
    have : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have : Real.exp (-1) ≤ 1 / 2 := by
      nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos (-1)]
    have h3 := sum_le_sum (s := (univ : Finset α)) fun a _ ↦
      show (if a ∈ S then Real.exp (-1) else (1 : ℝ)) ≤ 1 - if a ∈ S then 1 / 2 else 0 by
        split_ifs <;> linarith
    have h4 : ∑ a : α, ((1 : ℝ) - if a ∈ S then 1 / 2 else 0) = N * (1 + -p / 2) := by
      simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← sum_filter,
        filter_mem_eq_inter, univ_inter]
      have := mul_div_cancel₀ (#S : ℝ) hN.ne'; simp only [N, p] at this ⊢; linarith
    nlinarith [Real.add_one_le_exp (-p / 2)]
  have h3 : (#B : ℝ) * Real.exp (-(m : ℝ) * p / 4) ≤ (N * Real.exp (-p / 2)) ^ m :=
    (by rw [sum_const, nsmul_eq_mul] : _ = ∑ _f ∈ B, _).trans_le <|
      (sum_le_sum fun f h ↦ Real.exp_le_exp.mpr (by linarith [(mem_filter.mp h).2])).trans <|
      (sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le).trans <|
      h1 ▸ pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) h2 m
  have h4 : (N * Real.exp (-p / 2)) ^ m =
      N ^ m * (Real.exp (-(m : ℝ) * p / 4) * Real.exp (-(m : ℝ) * p / 4)) := by
    rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 2; ring
  nlinarith [Real.exp_pos (-(m : ℝ) * p / 4)]

/-- Total number of coordinate-level collisions between distinct tuples in
`T : Fin m → (Fin L → V)`. -/
def tupleCollisions {V : Type*} [DecidableEq V] {m L : ℕ} (T : Fin m → (Fin L → V)) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then
    ∑ a : Fin L, ∑ b : Fin L, if T i a = T j b then 1 else 0
  else 0

/-- First-moment bound on `tupleCollisions`. -/
theorem card_mul_sum_tupleCollisions_le {V : Type*} [Fintype V] [DecidableEq V] (m L : ℕ) :
    Fintype.card V * (∑ T : Fin m → (Fin L → V), tupleCollisions T) ≤
      m * m * L * L * (Fintype.card V) ^ (m * L) := by
  have hbij {i j : Fin m} (hij : i ≠ j) (a b : Fin L) :
      Fintype.card V * #{T : Fin m → Fin L → V | T i a = T j b} = Fintype.card V ^ (m * L) := by
    simpa [Fintype.card_fun, ← pow_mul, mul_comm L m] using card_bij
      (s := (univ : Finset V) ×ˢ univ.filter fun T : Fin m → Fin L → V ↦ T i a = T j b)
      (t := univ) (fun p _ ↦ Function.update p.2 i (Function.update (p.2 i) a p.1))
      (fun _ _ ↦ mem_univ _)
      (fun p₁ h1 p₂ h2 hE ↦ Prod.ext (by simpa using congrFun (congrFun hE i) a) <| by
        funext i' a'
        by_cases hi : i' = i
        · subst hi; by_cases ha : a' = a
          · subst ha; have h5 := congrFun (congrFun hE j) b
            simp only [Function.update_of_ne hij.symm] at h5
            simp only [mem_product, mem_filter] at h1 h2; rw [h1.2.2, h2.2.2, h5]
          · simpa [ha] using congrFun (congrFun hE i') a'
        · simpa [hi] using congrFun (congrFun hE i') a')
      (fun T _ ↦ ⟨(T i a, Function.update T i (Function.update (T i) a (T j b))),
        by simp [hij.symm], by funext i' a'; by_cases h : i' = i <;> simp [h]⟩)
  simp only [tupleCollisions]
  rw [sum_comm, mul_sum]
  refine (sum_le_sum fun i _ ↦ ?_).trans_eq (by simp; ring :
      ∑ _i : Fin m, ∑ _j : Fin m, ∑ _a : Fin L, ∑ _b : Fin L, Fintype.card V ^ (m * L) = _)
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [ne_eq, hij, not_false_eq_true, ite_true]
    rw [sum_comm, mul_sum]
    refine le_of_eq (sum_congr rfl fun a _ ↦ ?_)
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun b _ ↦ by rw [← sum_filter, ← card_eq_sum_ones, hbij hij a b]

/-- For `a > 0`, `C : ℝ`, `d : ℕ`, eventually `C * n ^ d < (1 / 2) * exp (a * n)`. -/
theorem exists_nat_mul_pow_lt_half_exp {a C : ℝ} (ha : 0 < a) (d : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      C * (n : ℝ) ^ d < (1 / 2 : ℝ) * Real.exp (a * (n : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C * ((d + 1).factorial : ℝ) / a ^ (d + 1))
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 1).trans hn
  have h1 : 2 * C * ((d + 1).factorial : ℝ) < n * a ^ (d + 1) :=
    (div_lt_iff₀ (pow_pos ha _)).mp (hN.trans_le (by exact_mod_cast (le_max_left N 1).trans hn))
  have h2 : 2 * C * (n : ℝ) ^ d < (a * n) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
    rw [lt_div_iff₀ (by positivity), mul_pow, pow_succ' (n : ℝ) d]
    nlinarith [pow_pos (show (0 : ℝ) < n by linarith) d]
  linarith [Real.pow_div_factorial_le_exp (a * n) (by positivity) (d + 1)]

/-- Probabilistic disjoint-tuple extraction theorem over `Fin m → (Fin L → V)`. -/
theorem exists_disjoint_tuple_sample {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m) (hV : 0 < Fintype.card V)
    (Good : ι → Finset (Fin L → V)) {c ρ : ℝ}
    (hρ : ρ ≤ c / (16 * (L : ℝ)))
    (hGood : ∀ q : ι, c * (Fintype.card V : ℝ) ^ L ≤ (#(Good q) : ℝ))
    (hm_le : (m : ℝ) ≤ ρ * (Fintype.card V : ℝ) / (L : ℝ))
    (hunion : (Fintype.card ι : ℝ) * Real.exp (- (m : ℝ) * c / 4) < 1 / 2) :
    ∃ (T : Fin m → (Fin L → V)) (I : Finset (Fin m)),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (univ.image (T i)) (univ.image (T j))) ∧
      (∀ i ∈ I, ∃ q : ι, T i ∈ Good q) ∧
      (∀ q : ι, (m : ℝ) * c / 8 ≤ (#(I.filter fun i ↦ T i ∈ Good q) : ℝ)) := by
  classical
  let Ω := Fin m → Fin L → V
  let N : ℝ := (Fintype.card V : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hV
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let B₁ (q : ι) : Finset Ω :=
    univ.filter fun T ↦ (#(univ.filter fun i ↦ T i ∈ Good q) : ℝ) ≤ m * c / 4
  let B₂ : Finset Ω := univ.filter fun T ↦ 2 * m * m * L * L ≤ N * (tupleCollisions T : ℝ)
  have hB1 (q : ι) : (#(B₁ q) : ℝ) ≤ N ^ (m * L) * Real.exp (-(m : ℝ) * c / 4) := by
    let p : ℝ := (#(Good q) : ℝ) / (Fintype.card (Fin L → V) : ℝ)
    have hcard : (Fintype.card (Fin L → V) : ℝ) = N ^ L := by simp [N]
    have hp : c ≤ p := by
      dsimp only [p]; rw [hcard]; exact (le_div_iff₀ (pow_pos hN L)).mpr (hGood q)
    have hsub : (#(B₁ q) : ℝ) ≤ (#(univ.filter fun T : Ω ↦
        (#(univ.filter fun i ↦ T i ∈ Good q) : ℝ) ≤ m * p / 4) : ℝ) :=
      Nat.cast_le.mpr (card_le_card fun _ h ↦
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.trans (by nlinarith)⟩)
    refine (hsub.trans (card_filter_hits_le_quarter_mean (α := Fin L → V)
      (by simp [hV]) (Good q) m)).trans ?_
    rw [show (Fintype.card (Fin L → V) : ℝ) ^ m = N ^ (m * L) by rw [hcard, ← pow_mul, mul_comm]]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (pow_nonneg hN.le _)
  have hB2 : (#B₂ : ℝ) ≤ 1 / 2 * N ^ (m * L) := by
    have h1 : N * ∑ T : Ω, (tupleCollisions T : ℝ) ≤ m * m * L * L * N ^ (m * L) := by
      simpa [N] using (Nat.cast_le (α := ℝ)).mpr (card_mul_sum_tupleCollisions_le (V := V) m L)
    have h2 : (#B₂ : ℝ) * (2 * m * m * L * L) ≤ ∑ T : Ω, N * (tupleCollisions T : ℝ) :=
      (by rw [sum_const, nsmul_eq_mul] : _ = ∑ _T ∈ B₂, _).trans_le <|
        (sum_le_sum fun _ h ↦ (mem_filter.mp h).2).trans
        (sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
    rw [← mul_sum] at h2; nlinarith [show (0 : ℝ) < m * m * L * L by positivity]
  have ⟨T, hT⟩ : ∃ T : Ω, T ∉ univ.biUnion B₁ ∪ B₂ := by
    by_contra h; push Not at h
    have h1 : (Fintype.card Ω : ℝ) ≤ (#(univ.biUnion B₁ ∪ B₂) : ℝ) := by
      exact_mod_cast (card_le_card fun x _ ↦ h x).trans_eq' card_univ.symm
    have h2 : (#(univ.biUnion B₁ ∪ B₂) : ℝ) ≤ (∑ q, (#(B₁ q) : ℝ)) + #B₂ := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)
    have h3 := (sum_le_sum fun q (_ : q ∈ univ) ↦ hB1 q).trans_eq
      (by rw [sum_const, card_univ, nsmul_eq_mul])
    have h4 : (Fintype.card Ω : ℝ) = N ^ (m * L) := by simp [Ω, N, pow_mul, mul_comm]
    nlinarith [pow_pos hN (m * L)]
  let D : Finset (Fin m) := univ.filter fun i ↦
    ∃ j, i ≠ j ∧ ¬Disjoint (univ.image (T i)) (univ.image (T j))
  have hDc : #D ≤ tupleCollisions T :=
    (by simp : #D = ∑ _i ∈ D, 1).trans_le <| (sum_le_sum fun i hi ↦
      Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
        simp only [sum_eq_zero_iff, mem_univ, true_implies, ite_eq_right_iff, one_ne_zero,
          imp_false] at h0
        rcases (mem_filter.mp hi).2 with ⟨j, hij, hnd⟩
        obtain ⟨_, h1, h2⟩ := not_disjoint_iff.mp hnd
        obtain ⟨a, _, rfl⟩ := mem_image.mp h1
        obtain ⟨b, _, hab⟩ := mem_image.mp h2
        exact h0 j hij a b hab.symm).trans (sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
  have hDs : (#D : ℝ) < m * c / 8 := by
    have h1 : N * (tupleCollisions T : ℝ) < 2 * m * m * L * L := by
      simpa [B₂] using mt (fun h ↦ mem_union_right _ (mem_filter.mpr ⟨mem_univ T, h⟩)) hT
    have h2 := (le_div_iff₀ hL').mp hm_le
    have h3 : ρ * L ≤ c / 16 := by
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 16 * L)).mp hρ]
    have h4 : (#D : ℝ) ≤ tupleCollisions T := by exact_mod_cast hDc
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * m * L),
      mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * m * N)]
  let I : Finset (Fin m) := (univ \ D).filter fun i ↦ ∃ q, T i ∈ Good q
  refine ⟨T, I, fun i hi j _ hij ↦ by_contra fun h ↦
    (mem_sdiff.mp (mem_filter.mp hi).1).2 (mem_filter.mpr ⟨mem_univ _, j, hij, h⟩),
    fun _ h ↦ (mem_filter.mp h).2, fun q ↦ ?_⟩
  let F := univ.filter fun i : Fin m ↦ T i ∈ Good q
  have h1 : (m : ℝ) * c / 4 < #F := by
    simpa [B₁, F] using mt (fun h ↦
      mem_union_left _ (mem_biUnion.mpr ⟨q, mem_univ _, mem_filter.mpr ⟨mem_univ T, h⟩⟩)) hT
  have hsub : F \ D ⊆ I.filter fun i ↦ T i ∈ Good q := by
    intro i; simp only [F, I, mem_sdiff, mem_filter, mem_univ, true_and]
    exact fun ⟨h, hd⟩ ↦ ⟨⟨hd, q, h⟩, h⟩
  have h2 := card_sdiff_add_card_inter F D
  have h3 := card_le_card (inter_subset_right (s₁ := F) (s₂ := D))
  have h4 := card_le_card hsub
  have h5 : (#F : ℝ) ≤ #(I.filter fun i ↦ T i ∈ Good q) + #D := by
    exact_mod_cast (show #F ≤ _ by omega)
  linarith

end TauCeti.UniformHypergraph
