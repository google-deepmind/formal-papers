module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.InformationTheory.Hamming

import Mathlib.Data.Nat.Choose.Sum

/-!
# Frankl–Rödl Forbidden Intersection Theorem and Boolean Orthogonality Graphs

This file proves the Frankl–Rödl forbidden intersection theorem by an elementary sum-of-squares
induction and derives exponential independence-number, chromatic-number, and Cartesian-product
bounds for the Boolean orthogonality graph `SimpleGraph.orthogonalityGraph`.

## Main declarations

* `Finset.sq_card_mul_card_div_four_pow_le_of_not_card_inter_mem_Ico`: elementary parametric
  Frankl–Rödl bound for pairs of set families avoiding a nonempty interval `[ℓ, ℓ + k)` of
  intersection sizes (`1 ≤ k`).
* `Finset.sq_card_mul_card_div_four_pow_le_of_card_inter_ne`: specialization avoiding a single
  intersection size `ℓ` in the central band `6 * n ≤ 25 * ℓ ≤ 7 * n`.
* `Finset.sum_choose_upper_tail_le`, `Finset.sum_choose_lower_tail_le`: exponential binomial
  tail bounds outside the central `[0.49 n, 0.51 n]` band.
* `Finset.card_le_of_forall_card_symmDiff_ne_two_mul`,
  `Finset.exists_pos_card_le_pow_of_forall_card_symmDiff_ne`: exponential bound `(2 - ε) ^ (4 * m)`
  for families on `Fin (4 * m)` avoiding symmetric-difference cardinality `2 * m`.
* `SimpleGraph.orthogonalityGraph`, `SimpleGraph.orthogonalityGraph_adj_iff_sum_sign_eq_zero`,
  `SimpleGraph.orthogonalityGraph_zero`, `SimpleGraph.orthogonalityGraph_eq_bot_of_not_even`,
  `SimpleGraph.orthogonalityGraph_eq_bot_of_odd`: the Boolean orthogonality graph `Ω(n)` and its
  basic structural API.
* `SimpleGraph.exists_pos_indepNum_orthogonalityGraph_le`,
  `SimpleGraph.exists_one_lt_pow_le_chromaticNumber_orthogonalityGraph`,
  `SimpleGraph.exists_lt_chromaticNumber_orthogonalityGraph_four_mul`: exponential independence-
  and chromatic-number bounds for `Ω(n)` on positive multiples of `4`.
* `SimpleGraph.indepNum_boxProd_le`, `SimpleGraph.indepNum_boxProd_top_le`,
  `SimpleGraph.exists_pos_indepNum_orthogonalityGraph_boxProd_top_le`,
  `SimpleGraph.exists_indepNum_orthogonalityGraph_boxProd_top_lt_two_pow`: Cartesian-product
  independence-number bounds for `Ω(n) □ K_n`.
-/

@[expose] public section

open Finset
open scoped symmDiff

namespace Finset

/-! ### Part 1: Elementary Frankl–Rödl Forbidden Intersection Theorem -/

private lemma franklRodl_four_square_ineq {a b c u v w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (((a + b + 2 * c) * (u + v + 2 * w)) / 4) ^ 2 ≤
      (1 / 4) * ((a + c) * (u + v + w)) ^ 2 + (1 / 4) * ((a + b + c) * (u + w)) ^ 2 +
      (1 / 5) * ((b + c) * (v + w)) ^ 2 + (3 / 20) * (c * (v + w)) ^ 2 +
      (3 / 20) * ((b + c) * w) ^ 2 := by
  let R : ℝ :=
    32 * (c * v - b * w) ^ 2 + 20 * (2 * c * v - b * u) ^ 2 + 20 * (2 * b * w - a * v) ^ 2 +
    10 * (2 * c * u + 2 * a * w + 3 * a * u + b * u + a * v - 2 * b * v) ^ 2 +
    (64 * c ^ 2 * v * w + 40 * c ^ 2 * u ^ 2 + 64 * b * c * w ^ 2 + 48 * b * c * v ^ 2 +
     40 * b * c * u ^ 2 + 48 * b ^ 2 * v * w + 4 * b ^ 2 * v ^ 2 + 80 * b ^ 2 * u * w +
     30 * b ^ 2 * u ^ 2 + 80 * a * c * v ^ 2 + 240 * a * c * u * w + 120 * a * c * u * v +
     120 * a * c * u ^ 2 + 120 * a * b * u * w + 20 * a * b * u * v + 60 * a * b * u ^ 2 +
     40 * a ^ 2 * w ^ 2 + 40 * a ^ 2 * v * w + 30 * a ^ 2 * v ^ 2 + 120 * a ^ 2 * u * w +
     60 * a ^ 2 * u * v + 50 * a ^ 2 * u ^ 2)
  have hR : 0 ≤ R := by positivity
  have hid : 320 * ((1 / 4) * ((a + c) * (u + v + w)) ^ 2 + (1 / 4) * ((a + b + c) * (u + w)) ^ 2 +
      (1 / 5) * ((b + c) * (v + w)) ^ 2 + (3 / 20) * (c * (v + w)) ^ 2 +
      (3 / 20) * ((b + c) * w) ^ 2 - (((a + b + 2 * c) * (u + v + 2 * w)) / 4) ^ 2) = R := by
    simp only [R]; ring
  linarith

private lemma last_notMem_map_castSucc {n : ℕ} (A : Finset (Fin n)) :
    Fin.last n ∉ A.map Fin.castSuccEmb := by
  simp [Fin.castSucc_ne_last]

private lemma card_split_last {n : ℕ} (𝒜 : Finset (Finset (Fin (n + 1)))) :
    #𝒜 =
      #(Finset.univ.filter fun A : Finset (Fin n) ↦ A.map Fin.castSuccEmb ∈ 𝒜) +
      #(Finset.univ.filter fun A : Finset (Fin n) ↦
          insert (Fin.last n) (A.map Fin.castSuccEmb) ∈ 𝒜) := by
  let e : Finset (Fin n) × Bool ≃ Finset (Fin (n + 1)) :=
    { toFun := fun p ↦ if p.2 then insert (Fin.last n) (p.1.map Fin.castSuccEmb)
        else p.1.map Fin.castSuccEmb
      invFun := fun S ↦ (Finset.univ.filter fun i ↦ Fin.castSucc i ∈ S, decide (Fin.last n ∈ S))
      left_inv := fun ⟨A, b⟩ ↦ by
        cases b <;> ext <;> simp [Fin.castSucc_ne_last]
      right_inv := fun S ↦ by
        ext x; refine Fin.lastCases ?_ ?_ x
        · by_cases h : Fin.last n ∈ S <;> simp [h, Fin.castSucc_ne_last]
        · intro i; by_cases h : Fin.last n ∈ S <;> simp [h, Fin.castSucc_ne_last] }
  calc #𝒜 = ∑ S : Finset (Fin (n + 1)), if S ∈ 𝒜 then 1 else 0 := by simp
    _ = ∑ p : Finset (Fin n) × Bool, if e p ∈ 𝒜 then 1 else 0 :=
        (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    _ = ∑ A : Finset (Fin n),
          ((if e (A, true) ∈ 𝒜 then 1 else 0) + (if e (A, false) ∈ 𝒜 then 1 else 0)) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun A _ ↦ Fintype.sum_bool _
    _ = _ := by
        rw [Finset.sum_add_distrib, add_comm, ← Finset.card_filter, ← Finset.card_filter]
        simp [e]

private lemma card_split_three {α : Type*} [DecidableEq α] (X Y : Finset α) :
    #X = #(X \ Y) + #(X ∩ Y) ∧ #Y = #(Y \ X) + #(X ∩ Y) ∧
      #(X ∪ Y) = #(X \ Y) + #(Y \ X) + #(X ∩ Y) := by
  have h1 := Finset.card_sdiff_add_card_inter X Y
  have h2 := Finset.card_sdiff_add_card_inter Y X
  have h3 := Finset.card_union_add_card_inter X Y
  rw [Finset.inter_comm] at h2
  omega

private lemma franklRodl_step {n k : ℕ} {ℓ : ℤ} {a₁ b₂ : ℝ}
    (hk : 1 ≤ k) (ha₁ : 1 ≤ a₁) (hb₂_pos : 0 < b₂)
    (ih : ∀ {k' : ℕ} {ℓ' : ℤ}, 1 ≤ k' → ∀ {𝒜' ℬ' : Finset (Finset (Fin n))},
      (∀ A ∈ 𝒜', ∀ B ∈ ℬ', ¬ (ℓ' ≤ (#(A ∩ B) : ℤ) ∧ (#(A ∩ B) : ℤ) < ℓ' + k')) →
      (((#𝒜' : ℝ) * (#ℬ' : ℝ)) / (4 : ℝ) ^ n) ^ 2 ≤
        (4 / 5 + (1 / 5) * a₁) ^ n * a₁ ^ (-(ℓ' + (k' : ℤ) - 1)) +
          (1 / 2 + (1 / 2) * b₂) ^ n * b₂ ^ (-ℓ'))
    {𝒜 ℬ : Finset (Finset (Fin (n + 1)))}
    (hforb : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ (ℓ ≤ (#(A ∩ B) : ℤ) ∧ (#(A ∩ B) : ℤ) < ℓ + k)) :
    (((#𝒜 : ℝ) * (#ℬ : ℝ)) / (4 : ℝ) ^ (n + 1)) ^ 2 ≤
      (4 / 5 + (1 / 5) * a₁) ^ (n + 1) * a₁ ^ (-(ℓ + (k : ℤ) - 1)) +
        (1 / 2 + (1 / 2) * b₂) ^ (n + 1) * b₂ ^ (-ℓ) := by
  have ha₁_pos : 0 < a₁ := lt_of_lt_of_le zero_lt_one ha₁
  let 𝒜₀ := Finset.univ.filter fun A : Finset (Fin n) ↦ A.map Fin.castSuccEmb ∈ 𝒜
  let 𝒜₁ := Finset.univ.filter fun A : Finset (Fin n) ↦
    insert (Fin.last n) (A.map Fin.castSuccEmb) ∈ 𝒜
  let ℬ₀ := Finset.univ.filter fun B : Finset (Fin n) ↦ B.map Fin.castSuccEmb ∈ ℬ
  let ℬ₁ := Finset.univ.filter fun B : Finset (Fin n) ↦
    insert (Fin.last n) (B.map Fin.castSuccEmb) ∈ ℬ
  have h𝒜_card : #𝒜 = #𝒜₀ + #𝒜₁ := card_split_last 𝒜
  have hℬ_card : #ℬ = #ℬ₀ + #ℬ₁ := card_split_last ℬ
  rcases card_split_three 𝒜₀ 𝒜₁ with ⟨h𝒜₀s, h𝒜₁s, h𝒜us⟩
  rcases card_split_three ℬ₀ ℬ₁ with ⟨hℬ₀s, hℬ₁s, hℬus⟩
  have hci00 (A B : Finset (Fin n)) :
      #(A.map Fin.castSuccEmb ∩ B.map Fin.castSuccEmb) = #(A ∩ B) := by
    rw [← Finset.map_inter, Finset.card_map]
  have hci01 (A B : Finset (Fin n)) :
      #(A.map Fin.castSuccEmb ∩ insert (Fin.last n) (B.map Fin.castSuccEmb)) = #(A ∩ B) := by
    rw [Finset.inter_insert_of_notMem (last_notMem_map_castSucc A), hci00]
  have hci10 (A B : Finset (Fin n)) :
      #(insert (Fin.last n) (A.map Fin.castSuccEmb) ∩ B.map Fin.castSuccEmb) = #(A ∩ B) := by
    rw [Finset.insert_inter_of_notMem (last_notMem_map_castSucc B), hci00]
  have hci11 (A B : Finset (Fin n)) :
      #(insert (Fin.last n) (A.map Fin.castSuccEmb) ∩
        insert (Fin.last n) (B.map Fin.castSuccEmb)) = #(A ∩ B) + 1 := by
    rw [← Finset.insert_inter_distrib,
      Finset.card_insert_of_notMem (by
        rw [← Finset.map_inter]; exact last_notMem_map_castSucc (A ∩ B)), hci00]
  have hf0 : ∀ A ∈ 𝒜₀, ∀ B ∈ ℬ₀ ∪ ℬ₁, ¬ (ℓ ≤ (#(A ∩ B) : ℤ) ∧ (#(A ∩ B) : ℤ) < ℓ + k) := by
    intro A hA B hB
    rcases Finset.mem_union.mp hB with hB₀ | hB₁
    · simpa [hci00] using hforb _ (Finset.mem_filter.mp hA).2 _ (Finset.mem_filter.mp hB₀).2
    · have := hforb _ (Finset.mem_filter.mp hA).2 _ (Finset.mem_filter.mp hB₁).2
      rwa [hci01] at this
  have hf0' : ∀ A ∈ 𝒜₀ ∪ 𝒜₁, ∀ B ∈ ℬ₀, ¬ (ℓ ≤ (#(A ∩ B) : ℤ) ∧ (#(A ∩ B) : ℤ) < ℓ + k) := by
    intro A hA B hB
    rcases Finset.mem_union.mp hA with hA₀ | hA₁
    · simpa [hci00] using hforb _ (Finset.mem_filter.mp hA₀).2 _ (Finset.mem_filter.mp hB).2
    · have := hforb _ (Finset.mem_filter.mp hA₁).2 _ (Finset.mem_filter.mp hB).2
      rwa [hci10] at this
  have hf1 : ∀ A ∈ 𝒜₁, ∀ B ∈ ℬ₁,
      ¬ (ℓ - 1 ≤ (#(A ∩ B) : ℤ) ∧ (#(A ∩ B) : ℤ) < ℓ - 1 + k) := fun A hA B hB hmem ↦
    hforb _ (Finset.mem_filter.mp hA).2 _ (Finset.mem_filter.mp hB).2 (by have := hci11 A B; omega)
  have hf2 : ∀ A ∈ 𝒜₀ ∩ 𝒜₁, ∀ B ∈ ℬ₁,
      ¬ (ℓ - 1 ≤ (#(A ∩ B) : ℤ) ∧ (#(A ∩ B) : ℤ) < ℓ - 1 + ((k + 1 : ℕ) : ℤ)) := by
    intro A hA B hB hmem
    rcases Finset.mem_inter.mp hA with ⟨hA₀, hA₁⟩
    by_cases hlt : (#(A ∩ B) : ℤ) < ℓ
    · exact hf1 A hA₁ B hB ⟨hmem.1, by omega⟩
    · exact hf0 A hA₀ B (Finset.mem_union_right _ hB) ⟨by omega, by omega⟩
  have hf2' : ∀ A ∈ 𝒜₁, ∀ B ∈ ℬ₀ ∩ ℬ₁,
      ¬ (ℓ - 1 ≤ (#(A ∩ B) : ℤ) ∧ (#(A ∩ B) : ℤ) < ℓ - 1 + ((k + 1 : ℕ) : ℤ)) := by
    intro A hA B hB hmem
    rcases Finset.mem_inter.mp hB with ⟨hB₀, hB₁⟩
    by_cases hlt : (#(A ∩ B) : ℤ) < ℓ
    · exact hf1 A hA B hB₁ ⟨hmem.1, by omega⟩
    · exact hf0' A (Finset.mem_union_right _ hA) B hB₀ ⟨by omega, by omega⟩
  have ih0 := ih hk hf0; have ih0' := ih hk hf0'; have ih1 := ih hk hf1
  have ih2 := ih (by omega : 1 ≤ k + 1) hf2; have ih2' := ih (by omega : 1 ≤ k + 1) hf2'
  have hexp_a1 : a₁ ^ (-(ℓ - 1 + (k : ℤ) - 1)) = a₁ ^ (-(ℓ + (k : ℤ) - 1)) * a₁ := by
    rw [show -(ℓ - 1 + (k : ℤ) - 1) = -(ℓ + (k : ℤ) - 1) + 1 by ring, zpow_add_one₀ ha₁_pos.ne']
  have hexp_a2 : a₁ ^ (-(ℓ - 1 + ((k + 1 : ℕ) : ℤ) - 1)) = a₁ ^ (-(ℓ + (k : ℤ) - 1)) := by
    congr 1; push_cast; ring
  have hexp_b : b₂ ^ (-(ℓ - 1)) = b₂ ^ (-ℓ) * b₂ := by
    rw [show -(ℓ - 1) = -ℓ + 1 by ring, zpow_add_one₀ hb₂_pos.ne']
  rw [hexp_a1, hexp_b] at ih1; rw [hexp_a2, hexp_b] at ih2 ih2'
  set a : ℝ := (#(𝒜₀ \ 𝒜₁) : ℝ) / (2 : ℝ) ^ n; set b : ℝ := (#(𝒜₁ \ 𝒜₀) : ℝ) / (2 : ℝ) ^ n
  set c : ℝ := (#(𝒜₀ ∩ 𝒜₁) : ℝ) / (2 : ℝ) ^ n; set u : ℝ := (#(ℬ₀ \ ℬ₁) : ℝ) / (2 : ℝ) ^ n
  set v : ℝ := (#(ℬ₁ \ ℬ₀) : ℝ) / (2 : ℝ) ^ n; set w : ℝ := (#(ℬ₀ ∩ ℬ₁) : ℝ) / (2 : ℝ) ^ n
  have h4eq : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have hS : ((#𝒜 : ℝ) * (#ℬ : ℝ)) / (4 : ℝ) ^ (n + 1) =
      ((a + b + 2 * c) * (u + v + 2 * w)) / 4 := by
    rw [pow_succ, h4eq,
      show (#𝒜 : ℝ) = (#(𝒜₀ \ 𝒜₁) : ℝ) + (#(𝒜₁ \ 𝒜₀) : ℝ) + 2 * (#(𝒜₀ ∩ 𝒜₁) : ℝ) by
        exact_mod_cast (by omega : #𝒜 = #(𝒜₀ \ 𝒜₁) + #(𝒜₁ \ 𝒜₀) + 2 * #(𝒜₀ ∩ 𝒜₁)),
      show (#ℬ : ℝ) = (#(ℬ₀ \ ℬ₁) : ℝ) + (#(ℬ₁ \ ℬ₀) : ℝ) + 2 * (#(ℬ₀ ∩ ℬ₁) : ℝ) by
        exact_mod_cast (by omega : #ℬ = #(ℬ₀ \ ℬ₁) + #(ℬ₁ \ ℬ₀) + 2 * #(ℬ₀ ∩ ℬ₁))]
    simp only [a, b, c, u, v, w]; ring
  have hx0 : ((#𝒜₀ : ℝ) * (#(ℬ₀ ∪ ℬ₁) : ℝ)) / (4 : ℝ) ^ n = (a + c) * (u + v + w) := by
    rw [show (#𝒜₀ : ℝ) = (#(𝒜₀ \ 𝒜₁) : ℝ) + (#(𝒜₀ ∩ 𝒜₁) : ℝ) by exact_mod_cast h𝒜₀s,
      show (#(ℬ₀ ∪ ℬ₁) : ℝ) = (#(ℬ₀ \ ℬ₁) : ℝ) + (#(ℬ₁ \ ℬ₀) : ℝ) + (#(ℬ₀ ∩ ℬ₁) : ℝ) by
        exact_mod_cast hℬus, h4eq]
    simp only [a, c, u, v, w]; ring
  have hx0' : ((#(𝒜₀ ∪ 𝒜₁) : ℝ) * (#ℬ₀ : ℝ)) / (4 : ℝ) ^ n = (a + b + c) * (u + w) := by
    rw [show (#(𝒜₀ ∪ 𝒜₁) : ℝ) = (#(𝒜₀ \ 𝒜₁) : ℝ) + (#(𝒜₁ \ 𝒜₀) : ℝ) + (#(𝒜₀ ∩ 𝒜₁) : ℝ) by
        exact_mod_cast h𝒜us,
      show (#ℬ₀ : ℝ) = (#(ℬ₀ \ ℬ₁) : ℝ) + (#(ℬ₀ ∩ ℬ₁) : ℝ) by exact_mod_cast hℬ₀s, h4eq]
    simp only [a, b, c, u, w]; ring
  have hx1 : ((#𝒜₁ : ℝ) * (#ℬ₁ : ℝ)) / (4 : ℝ) ^ n = (b + c) * (v + w) := by
    rw [show (#𝒜₁ : ℝ) = (#(𝒜₁ \ 𝒜₀) : ℝ) + (#(𝒜₀ ∩ 𝒜₁) : ℝ) by exact_mod_cast h𝒜₁s,
      show (#ℬ₁ : ℝ) = (#(ℬ₁ \ ℬ₀) : ℝ) + (#(ℬ₀ ∩ ℬ₁) : ℝ) by exact_mod_cast hℬ₁s, h4eq]
    simp only [b, c, v, w]; ring
  have hx2 : ((#(𝒜₀ ∩ 𝒜₁) : ℝ) * (#ℬ₁ : ℝ)) / (4 : ℝ) ^ n = c * (v + w) := by
    rw [show (#ℬ₁ : ℝ) = (#(ℬ₁ \ ℬ₀) : ℝ) + (#(ℬ₀ ∩ ℬ₁) : ℝ) by exact_mod_cast hℬ₁s, h4eq]
    simp only [c, v, w]; ring
  have hx2' : ((#𝒜₁ : ℝ) * (#(ℬ₀ ∩ ℬ₁) : ℝ)) / (4 : ℝ) ^ n = (b + c) * w := by
    rw [show (#𝒜₁ : ℝ) = (#(𝒜₁ \ 𝒜₀) : ℝ) + (#(𝒜₀ ∩ 𝒜₁) : ℝ) by exact_mod_cast h𝒜₁s, h4eq]
    simp only [b, c, w]; ring
  rw [hx0] at ih0; rw [hx0'] at ih0'; rw [hx1] at ih1; rw [hx2] at ih2; rw [hx2'] at ih2'
  have h4sq := franklRodl_four_square_ineq (a := a) (b := b) (c := c) (u := u) (v := v) (w := w)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  set P₁ : ℝ := (4 / 5 + (1 / 5) * a₁) ^ n * a₁ ^ (-(ℓ + (k : ℤ) - 1))
  set P₂ : ℝ := (1 / 2 + (1 / 2) * b₂) ^ n * b₂ ^ (-ℓ)
  have hmul1 : (4 / 5 + (1 / 5) * a₁) ^ n * (a₁ ^ (-(ℓ + (k : ℤ) - 1)) * a₁) = P₁ * a₁ := by
    simp only [P₁]; ring
  have hmul2 : (1 / 2 + (1 / 2) * b₂) ^ n * (b₂ ^ (-ℓ) * b₂) = P₂ * b₂ := by simp only [P₂]; ring
  rw [hmul1, hmul2] at ih1; rw [hmul2] at ih2 ih2'
  have hrhs : (4 / 5 + (1 / 5) * a₁) ^ (n + 1) * a₁ ^ (-(ℓ + (k : ℤ) - 1)) +
      (1 / 2 + (1 / 2) * b₂) ^ (n + 1) * b₂ ^ (-ℓ) =
      (4 / 5) * P₁ + (1 / 5) * (P₁ * a₁) + (1 / 2) * P₂ + (1 / 2) * (P₂ * b₂) := by
    simp only [P₁, P₂, pow_succ]; ring
  rw [hS, hrhs]
  linarith

/-- **Elementary Frankl–Rödl forbidden-intersection theorem** for pairs of set families avoiding
a nonempty contiguous interval `[ℓ, ℓ + k)` of intersection cardinalities (`1 ≤ k`). -/
theorem sq_card_mul_card_div_four_pow_le_of_not_card_inter_mem_Ico {n k : ℕ} {ℓ : ℤ}
    {a₁ b₂ : ℝ} (hk : 1 ≤ k) (ha₁ : 1 ≤ a₁) (hb₂_pos : 0 < b₂) (hb₂_le : b₂ ≤ 1)
    {𝒜 ℬ : Finset (Finset (Fin n))}
    (hforb : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ (ℓ ≤ (#(A ∩ B) : ℤ) ∧ (#(A ∩ B) : ℤ) < ℓ + k)) :
    (((#𝒜 : ℝ) * (#ℬ : ℝ)) / (4 : ℝ) ^ n) ^ 2 ≤
      (4 / 5 + (1 / 5) * a₁) ^ n * a₁ ^ (-(ℓ + (k : ℤ) - 1)) +
        (1 / 2 + (1 / 2) * b₂) ^ n * b₂ ^ (-ℓ) := by
  induction n generalizing k ℓ with
  | zero =>
    have hM₁_nonneg : 0 ≤ a₁ ^ (-(ℓ + (k : ℤ) - 1)) := zpow_nonneg (by linarith) _
    have hM₂_nonneg : 0 ≤ b₂ ^ (-ℓ) := zpow_nonneg hb₂_pos.le _
    simp only [pow_zero, div_one, one_mul]
    by_cases h0 : ℓ ≤ 0 ∧ (0 : ℤ) < ℓ + k
    · have hempty : 𝒜 = ∅ ∨ ℬ = ∅ := by
        by_contra h; push Not at h
        rcases h.1 with ⟨A, hA⟩; rcases h.2 with ⟨B, hB⟩
        have hAB : #(A ∩ B) = 0 :=
          Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x ↦ Fin.elim0 x)
        exact hforb A hA B hB (by rw [hAB, Nat.cast_zero]; exact h0)
      rcases hempty with rfl | rfl <;>
        simpa only [Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
            add_nonneg hM₁_nonneg hM₂_nonneg
    · have h𝒜_le : (#𝒜 : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_le_univ 𝒜).trans_eq (by decide : #(Finset.univ :
          Finset (Finset (Fin 0))) = 1)
      have hℬ_le : (#ℬ : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_le_univ ℬ).trans_eq (by decide : #(Finset.univ :
          Finset (Finset (Fin 0))) = 1)
      have h0ab : 0 ≤ (#𝒜 : ℝ) * (#ℬ : ℝ) := by positivity
      have hab : (#𝒜 : ℝ) * (#ℬ : ℝ) ≤ 1 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) #𝒜, Nat.cast_nonneg (α := ℝ) #ℬ]
      have hlhs_le : ((#𝒜 : ℝ) * (#ℬ : ℝ)) ^ 2 ≤ 1 := by nlinarith
      rcases (by omega : 0 < ℓ ∨ ℓ + (k : ℤ) ≤ 0) with hℓ_pos | hℓk_nonpos
      · have : (1 : ℝ) ≤ b₂ ^ (-ℓ) := by
          rw [zpow_neg, ← inv_zpow]
          exact one_le_zpow₀ ((one_le_inv₀ hb₂_pos).mpr hb₂_le) hℓ_pos.le
        linarith
      · have : (1 : ℝ) ≤ a₁ ^ (-(ℓ + (k : ℤ) - 1)) := one_le_zpow₀ ha₁ (by omega)
        linarith
  | succ n ih => exact franklRodl_step hk ha₁ hb₂_pos ih hforb

/-- Specialization of `sq_card_mul_card_div_four_pow_le_of_not_card_inter_mem_Ico` to a single
forbidden intersection size `ℓ` in the central band `6 * n ≤ 25 * ℓ ≤ 7 * n`, yielding an
exponential decay bound. -/
theorem sq_card_mul_card_div_four_pow_le_of_card_inter_ne {n : ℕ} {ℓ : ℤ}
    (hℓ_lo : (6 : ℤ) * n ≤ 25 * ℓ) (hℓ_hi : 25 * ℓ ≤ (7 : ℤ) * n)
    {𝒜 ℬ : Finset (Finset (Fin n))} (hforb : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, (#(A ∩ B) : ℤ) ≠ ℓ) :
    (((#𝒜 : ℝ) * (#ℬ : ℝ)) / (4 : ℝ) ^ n) ^ 2 ≤
      2 * ((9 / 10 : ℝ) ^ ((1 : ℝ) / 25)) ^ n := by
  have hfr := sq_card_mul_card_div_four_pow_le_of_not_card_inter_mem_Ico (k := 1) (ℓ := ℓ)
    (a₁ := 5 / 4) (b₂ := 3 / 5) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (fun A hA B hB hmem ↦ hforb A hA B hB (by omega))
  lift ℓ to ℕ using (by omega : 0 ≤ ℓ) with l
  have hl_lo : 6 * n ≤ 25 * l := by exact_mod_cast hℓ_lo
  have hl_hi : 25 * l ≤ 7 * n := by exact_mod_cast hℓ_hi
  have hsimp1 : (4 / 5 + 1 / 5 * (5 / 4 : ℝ)) ^ n * (5 / 4 : ℝ) ^ (-((l : ℤ) + (1 : ℕ) - 1)) =
      (21 / 20 : ℝ) ^ n * (4 / 5 : ℝ) ^ l := by
    rw [show -((l : ℤ) + ((1 : ℕ) : ℤ) - 1) = -(l : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, ← inv_pow]; norm_num
  have hsimp2 : (1 / 2 + 1 / 2 * (3 / 5 : ℝ)) ^ n * (3 / 5 : ℝ) ^ (-(l : ℤ)) =
      (4 / 5 : ℝ) ^ n * (5 / 3 : ℝ) ^ l := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
  have h25 : ((9 / 10 : ℝ) ^ ((1 : ℝ) / 25)) ^ 25 = 9 / 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9 / 10)]; norm_num
  have hrpow_pow : (((9 / 10 : ℝ) ^ ((1 : ℝ) / 25)) ^ n) ^ 25 = (9 / 10 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm n 25, pow_mul, h25]
  have hM₁_le : (21 / 20 : ℝ) ^ n * (4 / 5 : ℝ) ^ l ≤ ((9 / 10 : ℝ) ^ ((1 : ℝ) / 25)) ^ n := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 25 ≠ 0) (by positivity) ?_
    rw [hrpow_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 25, mul_comm l 25]
    calc (21 / 20 : ℝ) ^ (25 * n) * (4 / 5 : ℝ) ^ (25 * l)
        ≤ (21 / 20 : ℝ) ^ (25 * n) * (4 / 5 : ℝ) ^ (6 * n) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl_lo) (by positivity)
      _ = ((21 / 20 : ℝ) ^ 25 * (4 / 5 : ℝ) ^ 6) ^ n := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (9 / 10 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (by norm_num) n
  have hM₂_le : (4 / 5 : ℝ) ^ n * (5 / 3 : ℝ) ^ l ≤ ((9 / 10 : ℝ) ^ ((1 : ℝ) / 25)) ^ n := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 25 ≠ 0) (by positivity) ?_
    rw [hrpow_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 25, mul_comm l 25]
    calc (4 / 5 : ℝ) ^ (25 * n) * (5 / 3 : ℝ) ^ (25 * l)
        ≤ (4 / 5 : ℝ) ^ (25 * n) * (5 / 3 : ℝ) ^ (7 * n) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hl_hi) (by positivity)
      _ = ((4 / 5 : ℝ) ^ 25 * (5 / 3 : ℝ) ^ 7) ^ n := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (9 / 10 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (by norm_num) n
  rw [hsimp1, hsimp2] at hfr; linarith

/-! ### Exponential Binomial Tail Bounds and Forbidden Symmetric Differences -/

private lemma bernoulli_sub_bound :
    ((50 : ℝ) / 49) ^ 100 / ((51 : ℝ) / 49) ^ 51 ≤ 99 / 100 := by
  have hbern : (2451 : ℝ) / 2500 ≤ ((2499 : ℝ) / 2500) ^ 49 := by
    have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ -(1 / 2500)) 49
    rw [show (1 : ℝ) + (49 : ℕ) * -(1 / 2500) = 2451 / 2500 by norm_num,
      show (1 : ℝ) + -(1 / 2500) = 2499 / 2500 by norm_num] at h
    exact h
  have hpow49 : ((2500 : ℝ) / 2499) ^ 49 ≤ 2500 / 2451 := by
    rw [show ((2499 : ℝ) / 2500) ^ 49 = (((2500 : ℝ) / 2499) ^ 49)⁻¹ by
      rw [← inv_pow]; norm_num] at hbern
    simpa [inv_inv] using
      (inv_le_inv₀ (by positivity) (by norm_num : (0 : ℝ) < 2451 / 2500)).mpr hbern
  have hid : ((50 : ℝ) / 49) ^ 100 / ((51 : ℝ) / 49) ^ 51 =
      ((2500 : ℝ) / 2499) ^ 49 * ((50 : ℝ) / 51) ^ 2 := by
    rw [show ((50 : ℝ) / 49) ^ 100 = (((50 : ℝ) / 49) ^ 2) ^ 49 * ((50 : ℝ) / 49) ^ 2 by
        rw [← pow_mul, ← pow_add],
      show ((51 : ℝ) / 49) ^ 51 = ((51 : ℝ) / 49) ^ 49 * ((51 : ℝ) / 49) ^ 2 by rw [← pow_add],
      mul_div_mul_comm, ← div_pow, ← div_pow]; norm_num
  rw [hid]
  exact (mul_le_mul_of_nonneg_right hpow49 (by positivity)).trans (by norm_num)

/-- Exponential upper binomial tail bound: the sum of `n.choose j` over `51 * n < 100 * j`
is at most `(2 * (99 / 100) ^ (1 / 100)) ^ n`. -/
theorem sum_choose_upper_tail_le (n : ℕ) :
    (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ 51 * n < 100 * j), (n.choose j : ℝ)) ≤
      (2 * (99 / 100 : ℝ) ^ ((1 : ℝ) / 100)) ^ n := by
  let r : ℝ := 51 / 49
  have hr1 : (1 : ℝ) ≤ r := by norm_num [r]
  have hr0 : (0 : ℝ) < r := by norm_num [r]
  let S : ℝ := ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ 51 * n < 100 * j), (n.choose j : ℝ)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hS_mul : S * r ^ ((51 * n : ℝ) / 100) ≤ (1 + r) ^ n := by
    rw [Finset.sum_mul]
    calc ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ 51 * n < 100 * j),
            (n.choose j : ℝ) * r ^ ((51 * n : ℝ) / 100)
        ≤ ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ 51 * n < 100 * j),
            (n.choose j : ℝ) * r ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hlt : (51 * n : ℝ) ≤ 100 * (j : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hj).2.le
          rw [← Real.rpow_natCast r j]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * r ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = (1 + r) ^ n := by
          rw [add_comm 1 r, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmul100 : S ^ 100 * r ^ (51 * n) ≤ (1 + r) ^ (n * 100) := by
    have h1 := pow_le_pow_left₀ (by positivity) hS_mul 100
    have h2 : (r ^ ((51 * n : ℝ) / 100)) ^ 100 = r ^ (51 * n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le,
        show (51 * (n : ℝ)) / 100 * (100 : ℕ) = ((51 * n : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rwa [mul_pow, h2, ← pow_mul] at h1
  have h99 : ((99 / 100 : ℝ) ^ ((1 : ℝ) / 100)) ^ 100 = 99 / 100 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 99 / 100)]; norm_num
  refine le_of_pow_le_pow_left₀ (by norm_num : 100 ≠ 0) (by positivity) ?_
  rw [← pow_mul, mul_comm n 100, pow_mul, mul_pow, h99]
  refine (show S ^ 100 ≤ ((1 + r) ^ 100 / r ^ 51) ^ n by
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm 100 n, le_div_iff₀ (by positivity)]
    exact hmul100).trans (pow_le_pow_left₀ (by positivity) ?_ n)
  rw [show 1 + r = 2 * ((50 : ℝ) / 49) by norm_num [r], mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left bernoulli_sub_bound (by positivity)

/-- Exponential lower binomial tail bound: the sum of `n.choose j` over `100 * j < 49 * n`
is at most `(2 * (99 / 100) ^ (1 / 100)) ^ n`. -/
theorem sum_choose_lower_tail_le (n : ℕ) :
    (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ 100 * j < 49 * n), (n.choose j : ℝ)) ≤
      (2 * (99 / 100 : ℝ) ^ ((1 : ℝ) / 100)) ^ n := by
  have heq :
      (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ 100 * j < 49 * n), (n.choose j : ℝ)) =
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ 51 * n < 100 * k), (n.choose k : ℝ)) := by
    refine Finset.sum_nbij (fun j ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      dsimp only at h; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      exact ⟨n - k, by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; omega,
        by dsimp only; omega⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj; rw [Nat.choose_symm (by omega)]
  rw [heq]; exact sum_choose_upper_tail_le n

/-- Quantitative Frankl–Rödl bound for set families on `Fin (4 * m)` avoiding symmetric-difference
cardinality `2 * m`. -/
theorem card_le_of_forall_card_symmDiff_ne_two_mul {m : ℕ}
    {S : Finset (Finset (Fin (4 * m)))} (hS : ∀ A ∈ S, ∀ B ∈ S, #(A ∆ B) ≠ 2 * m) :
    (#S : ℝ) ≤
      (2 * ((4 * m : ℕ) : ℝ) + 4) * (2 * (99 / 100 : ℝ) ^ ((1 : ℝ) / 100)) ^ (4 * m) := by
  let n : ℕ := 4 * m
  let θ : ℝ := (99 / 100 : ℝ) ^ ((1 : ℝ) / 100)
  have hpart_real : (#S : ℝ) = ∑ j ∈ Finset.range (n + 1), (#(S.filter fun A ↦ #A = j) : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := Finset.card) (s := S)
      (t := Finset.range (n + 1)) (fun A _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (by simpa [n] using Finset.card_le_univ A)))
  let L := (Finset.range (n + 1)).filter fun j ↦ 100 * j < 49 * n
  let U := (Finset.range (n + 1)).filter fun j ↦ 51 * n < 100 * j
  let M := (Finset.range (n + 1)).filter fun j ↦ 49 * n ≤ 100 * j ∧ 100 * j ≤ 51 * n
  have hsum_split :
      ∑ j ∈ Finset.range (n + 1), (#(S.filter fun A ↦ #A = j) : ℝ) =
        (∑ j ∈ L, (#(S.filter fun A ↦ #A = j) : ℝ)) +
        (∑ j ∈ U, (#(S.filter fun A ↦ #A = j) : ℝ)) +
        (∑ j ∈ M, (#(S.filter fun A ↦ #A = j) : ℝ)) := by
    have hLU : Disjoint L U := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hLUM : Disjoint (L ∪ U) M := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, L, U, M] at hj₁ hj₂; omega
    have hunion : Finset.range (n + 1) = (L ∪ U) ∪ M := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, L, U, M]; omega
    rw [hunion, Finset.sum_union hLUM, Finset.sum_union hLU]
  have hlayer_le (j : ℕ) : (#(S.filter fun A ↦ #A = j) : ℝ) ≤ (n.choose j : ℝ) := by
    have hle := Finset.card_le_card (s := S.filter fun A ↦ #A = j)
      (t := (Finset.univ : Finset (Fin n)).powersetCard j) fun A hA ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hA).2⟩
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle; exact_mod_cast hle
  have hL_le : ∑ j ∈ L, (#(S.filter fun A ↦ #A = j) : ℝ) ≤ (2 * θ) ^ n :=
    (Finset.sum_le_sum fun j _ ↦ hlayer_le j).trans (sum_choose_lower_tail_le n)
  have hU_le : ∑ j ∈ U, (#(S.filter fun A ↦ #A = j) : ℝ) ≤ (2 * θ) ^ n :=
    (Finset.sum_le_sum fun j _ ↦ hlayer_le j).trans (sum_choose_upper_tail_le n)
  have hM_each : ∀ j ∈ M, (#(S.filter fun A ↦ #A = j) : ℝ) ≤ 2 * (2 * θ) ^ n := by
    intro j hj
    have hjM : 49 * (4 * m) ≤ 100 * j ∧ 100 * j ≤ 51 * (4 * m) := (Finset.mem_filter.mp hj).2
    let Sj := S.filter fun A ↦ #A = j
    have hforb : ∀ A ∈ Sj, ∀ B ∈ Sj, (#(A ∩ B) : ℤ) ≠ (j : ℤ) - (m : ℤ) := by
      intro A hA B hB heq
      have hsd : #(A ∆ B) + 2 * #(A ∩ B) = #A + #B := by
        have h2 := Finset.card_sdiff_add_card_inter A B
        have h3 := Finset.card_sdiff_add_card_inter B A
        rw [Finset.inter_comm] at h3
        rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]; omega
      have hA' := Finset.mem_filter.mp hA; have hB' := Finset.mem_filter.mp hB
      exact hS A hA'.1 B hB'.1 (by omega)
    have hfr := sq_card_mul_card_div_four_pow_le_of_card_inter_ne (n := 4 * m)
      (ℓ := (j : ℤ) - (m : ℤ)) (by omega) (by omega) hforb
    have hθ4 : (θ ^ n) ^ 4 = ((99 / 100 : ℝ) ^ ((1 : ℝ) / 25)) ^ n := by
      have hθ4_base : θ ^ 4 = (99 / 100 : ℝ) ^ ((1 : ℝ) / 25) := by
        dsimp only [θ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 99 / 100)]; norm_num
      rw [← pow_mul, mul_comm n 4, pow_mul, hθ4_base]
    have hpow4 : ((#Sj : ℝ) / (2 : ℝ) ^ n) ^ 4 ≤ (2 * θ ^ n) ^ 4 := by
      rw [show ((#Sj : ℝ) / (2 : ℝ) ^ n) ^ 4 = (((#Sj : ℝ) * (#Sj : ℝ)) / (4 : ℝ) ^ n) ^ 2 by
        rw [show (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]]; ring]
      refine hfr.trans ?_
      rw [mul_pow, hθ4]
      exact mul_le_mul (by norm_num : (2 : ℝ) ≤ 2 ^ 4)
        (pow_le_pow_left₀ (by positivity)
          (Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)) n)
        (by positivity) (by positivity)
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp
      (le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hpow4)
    rw [mul_pow]; linarith
  have hM_le : ∑ j ∈ M, (#(S.filter fun A ↦ #A = j) : ℝ) ≤ ((n : ℝ) + 1) * (2 * (2 * θ) ^ n) := by
    calc ∑ j ∈ M, (#(S.filter fun A ↦ #A = j) : ℝ)
        ≤ ∑ _j ∈ M, (2 * (2 * θ) ^ n) := Finset.sum_le_sum hM_each
      _ = (#M : ℝ) * (2 * (2 * θ) ^ n) := by simp
      _ ≤ ((n : ℝ) + 1) * (2 * (2 * θ) ^ n) := by
          gcongr
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
            (Finset.card_range _)
  rw [hpart_real, hsum_split]; linarith

private lemma two_pow_sub_pow_le (ε : ℝ) (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2) (n : ℕ) :
    (2 : ℝ) ^ n - (2 - ε) ^ n ≤ ε * (n : ℝ) * (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (2 - ε) ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have h1 : (2 : ℝ) ^ (n + 1) - (2 - ε) ^ (n + 1) =
        2 * ((2 : ℝ) ^ n - (2 - ε) ^ n) + ε * (2 - ε) ^ n := by rw [pow_succ, pow_succ]; ring
    have h2 : ε * (2 - ε) ^ n ≤ ε * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hpow hε0
    have h3 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
    have h4 : 0 ≤ ε * (2 : ℝ) ^ n := by positivity
    push_cast; rw [h1, h3]; linarith

private lemma quadratic_le_one_add_pow {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlin : 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
      simpa [add_comm] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) n
    have hstep : (1 + δ) ^ (n + 1) = (1 + δ) ^ n + (1 + δ) ^ n * δ := by rw [pow_succ]; ring
    have hmul : (1 + (n : ℝ) * δ) * δ ≤ (1 + δ) ^ n * δ := mul_le_mul_of_nonneg_right hlin hδ
    have hgoal : (((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) / 2) * δ ^ 2 =
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 + (n : ℝ) * δ ^ 2 := by ring
    push_cast; rw [hgoal, hstep]; nlinarith

/-- **Frankl–Rödl forbidden symmetric-difference theorem**: there exists `0 < ε < 2` such that for
every `m ≥ 1`, any family of subsets of `Fin (4 * m)` with no pair at symmetric-difference
cardinality `2 * m` has size at most `(2 - ε) ^ (4 * m)`. -/
theorem exists_pos_card_le_pow_of_forall_card_symmDiff_ne :
    ∃ ε : ℝ, 0 < ε ∧ ε < 2 ∧ ∀ m : ℕ, 0 < m →
      ∀ S : Finset (Finset (Fin (4 * m))),
        (∀ A ∈ S, ∀ B ∈ S, #(A ∆ B) ≠ 2 * m) → (#S : ℝ) ≤ (2 - ε) ^ (4 * m) := by
  let θ : ℝ := (99 / 100 : ℝ) ^ ((1 : ℝ) / 100)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  let θ' : ℝ := (θ + 1) / 2
  have hθ'_eq : θ' = (θ + 1) / 2 := rfl
  have hθ_lt_θ' : θ < θ' := by linarith
  have hθ'_lt : θ' < 1 := by linarith
  have hθ'_pos : 0 < θ' := by linarith
  let δ : ℝ := θ' / θ - 1
  have hδ_eq : δ = θ' / θ - 1 := rfl
  have hδ_pos : 0 < δ := by have : 1 < θ' / θ := (one_lt_div hθ_pos).mpr hθ_lt_θ'; linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (12 / δ ^ 2 + 2)
  have hN₀_ge : 2 ≤ N₀ := by
    have : (0 : ℝ) ≤ 12 / δ ^ 2 := by positivity
    exact_mod_cast (by linarith : (2 : ℝ) < (N₀ : ℝ)).le
  let ε : ℝ := min (2 - 2 * θ') (1 / (((N₀ : ℝ) + 1) * (2 : ℝ) ^ N₀))
  have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
  have hε_le1 : ε ≤ 2 - 2 * θ' := min_le_left _ _
  have hε_le2 : ε ≤ 1 / (((N₀ : ℝ) + 1) * (2 : ℝ) ^ N₀) := min_le_right _ _
  have hε_lt2 : ε < 2 := lt_of_le_of_lt hε_le1 (by linarith)
  refine ⟨ε, hε_pos, hε_lt2, fun m hm S hS ↦ ?_⟩
  let n : ℕ := 4 * m
  by_cases hn : N₀ ≤ n
  · have hpoly : (2 * (n : ℝ) + 4) ≤ (θ' / θ) ^ n := by
      rw [show θ' / θ = 1 + δ by rw [hδ_eq]; ring]
      have hn_real : 12 / δ ^ 2 + 2 < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hn)
      have h12 : 12 < ((n : ℝ) - 1) * δ ^ 2 := (div_lt_iff₀ (by positivity)).mp (by linarith)
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hN₀_ge.trans hn)
      exact (by nlinarith : 2 * (n : ℝ) + 4 ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2).trans
        (quadratic_le_one_add_pow hδ_pos.le n)
    have hmul : (2 * (n : ℝ) + 4) * (2 * θ) ^ n ≤ (2 * θ') ^ n := by
      rw [show (2 * θ') ^ n = (θ' / θ) ^ n * (2 * θ) ^ n by rw [← mul_pow]; congr 1; field_simp]
      exact mul_le_mul_of_nonneg_right hpoly (by positivity)
    exact (card_le_of_forall_card_symmDiff_ne_two_mul hS).trans
      (hmul.trans (pow_le_pow_left₀ (by positivity) (by linarith) n))
  · have hlt : n < N₀ := not_le.mp hn
    let B : Finset (Fin (4 * m)) :=
      Finset.univ.image (Fin.castLE (by omega : 2 * m ≤ 4 * m))
    have hB_card : #B = 2 * m := by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective _),
        Finset.card_univ, Fintype.card_fin]
    have hS_lt : #S < 2 ^ n := by
      rw [← show #(Finset.univ : Finset (Finset (Fin n))) = 2 ^ n by
        simp [Fintype.card_finset, Fintype.card_fin]]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
      intro heq
      have hsd : #(∅ ∆ B) = 2 * m := by rw [Finset.symmDiff_def]; simpa using hB_card
      exact hS ∅ (heq ▸ Finset.mem_univ ∅) B (heq ▸ Finset.mem_univ B) hsd
    have hS_le : (#S : ℝ) ≤ (2 : ℝ) ^ n - 1 := by
      have : (#S : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast hS_lt
      linarith
    have hdiff := two_pow_sub_pow_le ε hε_pos.le hε_lt2.le n
    have hsmall : ε * (n : ℝ) * (2 : ℝ) ^ n ≤ 1 := by
      have hn_le : (n : ℝ) ≤ (N₀ : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ N₀ + 1)
      have hpow_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N₀ := pow_le_pow_right₀ (by norm_num) hlt.le
      calc ε * (n : ℝ) * (2 : ℝ) ^ n
          ≤ (1 / (((N₀ : ℝ) + 1) * (2 : ℝ) ^ N₀)) * (((N₀ : ℝ) + 1) * (2 : ℝ) ^ N₀) := by
            rw [mul_assoc]
            exact mul_le_mul hε_le2 (mul_le_mul hn_le hpow_le (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = 1 := by field_simp
    linarith

end Finset

/-! ### Part 2: Boolean Orthogonality Graph `Ω(n)` -/

namespace SimpleGraph

/-- The Boolean orthogonality graph `Ω(n)` on `Fin n → Bool`, where two distinct Boolean vectors
are adjacent iff they differ in half of the coordinates (`2 * hammingDist u v = n`), equivalently
their `±1` encodings are orthogonal. -/
def orthogonalityGraph (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := u ≠ v ∧ 2 * hammingDist u v = n
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [hammingDist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.orthogonalityGraph`. -/
theorem orthogonalityGraph_def (n : ℕ) :
    orthogonalityGraph n =
      { Adj := fun u v ↦ u ≠ v ∧ 2 * hammingDist u v = n
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [hammingDist_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Adjacency characterization of `SimpleGraph.orthogonalityGraph`. -/
@[simp, grind =]
theorem orthogonalityGraph_adj {n : ℕ} {u v : Fin n → Bool} :
    (orthogonalityGraph n).Adj u v ↔ u ≠ v ∧ 2 * hammingDist u v = n :=
  Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.orthogonalityGraph`. -/
instance instDecidableRelOrthogonalityGraphAdj (n : ℕ) :
    DecidableRel (orthogonalityGraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ 2 * hammingDist u v = n))

/-- For distinct `u, v : Fin n → Bool`, adjacency in `orthogonalityGraph n` is equivalent to
vanishing of the `±1` inner product. -/
theorem orthogonalityGraph_adj_iff_sum_sign_eq_zero {n : ℕ} {u v : Fin n → Bool} (huv : u ≠ v) :
    (orthogonalityGraph n).Adj u v ↔
      ∑ i : Fin n, (if u i then (1 : ℤ) else -1) * (if v i then (1 : ℤ) else -1) = 0 := by
  have hsum : ∑ i : Fin n, (if u i then (1 : ℤ) else -1) * (if v i then (1 : ℤ) else -1) =
      (n : ℤ) - 2 * (hammingDist u v : ℤ) := by
    simp_rw [show ∀ i : Fin n, (if u i then (1 : ℤ) else -1) * (if v i then (1 : ℤ) else -1) =
      if u i ≠ v i then -1 else 1 by intro i; cases u i <;> cases v i <;> simp]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hcast : (#(Finset.univ.filter fun i : Fin n ↦ ¬ u i ≠ v i) : ℤ) +
        (hammingDist u v : ℤ) = (n : ℤ) := by
      exact_mod_cast (by
        simpa [hammingDist, Fintype.card_fin] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ ¬ u i ≠ v i) :
        #(Finset.univ.filter fun i : Fin n ↦ ¬ u i ≠ v i) + hammingDist u v = n)
    have hhd : (#(Finset.univ.filter fun i : Fin n ↦ u i ≠ v i) : ℤ) = (hammingDist u v : ℤ) := rfl
    linarith
  rw [orthogonalityGraph_adj, hsum, and_iff_right huv]; omega

/-- `orthogonalityGraph 0` has no edges. -/
@[simp]
theorem orthogonalityGraph_zero : orthogonalityGraph 0 = ⊥ := by
  ext u v; simp only [orthogonalityGraph_adj, bot_adj, iff_false, not_and]
  exact fun huv _ ↦ huv (Subsingleton.elim u v)

/-- Whenever `n` is not even, `orthogonalityGraph n` has no edges. -/
theorem orthogonalityGraph_eq_bot_of_not_even {n : ℕ} (hn : ¬ Even n) :
    orthogonalityGraph n = ⊥ := by
  ext u v; simp only [orthogonalityGraph_adj, bot_adj, iff_false, not_and]
  exact fun _ h ↦ hn ⟨hammingDist u v, by omega⟩

/-- Whenever `n` is odd, `orthogonalityGraph n` has no edges. -/
theorem orthogonalityGraph_eq_bot_of_odd {n : ℕ} (hn : Odd n) :
    orthogonalityGraph n = ⊥ :=
  orthogonalityGraph_eq_bot_of_not_even (Nat.not_even_iff_odd.mpr hn)

/-- `orthogonalityGraph 1` has no edges. -/
@[simp]
theorem orthogonalityGraph_one : orthogonalityGraph 1 = ⊥ :=
  orthogonalityGraph_eq_bot_of_odd odd_one

/-! #### Concrete Non-Vacuity Witnesses (`n = 2, 4`) -/

/-- Positive adjacency witness in `orthogonalityGraph 2`: `(false, false)` is adjacent to
`(true, false)`. -/
theorem orthogonalityGraph_two_adj_witness :
    (orthogonalityGraph 2).Adj (fun _ ↦ false) (fun i ↦ decide (i = 0)) := by decide

/-- Negative adjacency witness in `orthogonalityGraph 2`: `(false, false)` and `(true, true)`
are distinct non-adjacent vertices. -/
theorem orthogonalityGraph_two_not_adj_witness :
    (fun _ : Fin 2 ↦ false) ≠ (fun _ ↦ true) ∧
      ¬ (orthogonalityGraph 2).Adj (fun _ ↦ false) (fun _ ↦ true) := by decide

/-- The independence number of `orthogonalityGraph 2` (a 4-cycle) is `2`. -/
theorem indepNum_orthogonalityGraph_two : (orthogonalityGraph 2).indepNum = 2 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (orthogonalityGraph 2).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    have hdec : ∀ t : Finset (Fin 2 → Bool),
        (∀ x ∈ t, ∀ y ∈ t, x ≠ y → ¬ (orthogonalityGraph 2).Adj x y) → #t ≤ 2 := by decide
    exact hdec s fun x hx y hy hxy ↦ hs.isIndepSet hx hy hxy
  · let t : Finset (Fin 2 → Bool) := {fun _ ↦ false, fun _ ↦ true}
    have ht : (orthogonalityGraph 2).IsIndepSet (t : Set (Fin 2 → Bool)) := by
      have hdec : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ¬ (orthogonalityGraph 2).Adj x y := by decide
      exact fun x hx y hy hxy ↦ hdec x hx y hy hxy
    simpa [show #t = 2 by decide] using ht.card_le_indepNum

/-- Positive adjacency witness in `orthogonalityGraph 4`: the all-`false` vector is adjacent to
the indicator of `{0, 1}`. -/
theorem orthogonalityGraph_four_adj_witness :
    (orthogonalityGraph 4).Adj (fun _ ↦ false) (fun i ↦ decide (i.val < 2)) := by decide

/-- Negative adjacency witness in `orthogonalityGraph 4`: the all-`false` and all-`true` vectors
are distinct and non-adjacent. -/
theorem orthogonalityGraph_four_not_adj_witness :
    (fun _ : Fin 4 ↦ false) ≠ (fun _ ↦ true) ∧
      ¬ (orthogonalityGraph 4).Adj (fun _ ↦ false) (fun _ ↦ true) := by decide

/-- `orthogonalityGraph 4` is nontrivial (has at least one edge). -/
theorem orthogonalityGraph_four_ne_bot : orthogonalityGraph 4 ≠ ⊥ := fun h ↦
  (h ▸ orthogonalityGraph_four_adj_witness : (⊥ : SimpleGraph (Fin 4 → Bool)).Adj _ _)

/-- `orthogonalityGraph 4` is not complete (has distinct non-adjacent vertices). -/
theorem orthogonalityGraph_four_ne_top : orthogonalityGraph 4 ≠ ⊤ := fun h ↦
  orthogonalityGraph_four_not_adj_witness.2
    (by rw [h]; exact orthogonalityGraph_four_not_adj_witness.1)

/-! #### Frankl–Rödl Consequences for `Ω(n)` and `Ω(n) □ K_n` -/

private def boolFunEquivFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun u := Finset.univ.filter fun i ↦ u i = true
  invFun A i := decide (i ∈ A)
  left_inv u := by funext i; simp
  right_inv A := by ext i; simp

private lemma card_symmDiff_boolFunEquivFinset {n : ℕ} (u v : Fin n → Bool) :
    #(boolFunEquivFinset n u ∆ boolFunEquivFinset n v) = hammingDist u v := by
  have heq : boolFunEquivFinset n u ∆ boolFunEquivFinset n v =
      Finset.univ.filter fun i : Fin n ↦ u i ≠ v i := by
    ext i
    simp only [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
      boolFunEquivFinset, Equiv.coe_fn_mk]
    cases u i <;> cases v i <;> decide
  rw [heq]; rfl

/-- **Frankl–Rödl independence-number bound for `Ω(n)`**: there exists `0 < ε < 2` such that for
every positive multiple `n` of `4`, `α(Ω(n)) ≤ (2 - ε) ^ n`. -/
theorem exists_pos_indepNum_orthogonalityGraph_le :
    ∃ ε : ℝ, 0 < ε ∧ ε < 2 ∧ ∀ n : ℕ, 0 < n → 4 ∣ n →
      ((orthogonalityGraph n).indepNum : ℝ) ≤ (2 - ε) ^ n := by
  obtain ⟨ε, hε_pos, hε_lt, hfr⟩ := Finset.exists_pos_card_le_pow_of_forall_card_symmDiff_ne
  refine ⟨ε, hε_pos, hε_lt, fun n hn ⟨m, hm_eq⟩ ↦ ?_⟩
  subst hm_eq
  obtain ⟨I, hI⟩ := (orthogonalityGraph (4 * m)).exists_isNIndepSet_indepNum
  let S : Finset (Finset (Fin (4 * m))) := I.image (boolFunEquivFinset (4 * m))
  rw [← show #S = (orthogonalityGraph (4 * m)).indepNum by
    rw [Finset.card_image_of_injective _ (boolFunEquivFinset (4 * m)).injective, hI.card_eq]]
  refine hfr m (by omega) S fun _ hA _ hB ↦ ?_
  rcases Finset.mem_image.mp hA with ⟨u, hu, rfl⟩
  rcases Finset.mem_image.mp hB with ⟨v, hv, rfl⟩
  rw [card_symmDiff_boolFunEquivFinset]
  by_cases huv : u = v
  · subst huv; simp; omega
  · exact fun hd ↦ hI.isIndepSet hu hv huv ⟨huv, by omega⟩

private lemma card_le_mul_indepNum_of_colorable {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hcol : G.Colorable k) : Fintype.card V ≤ k * G.indepNum := by
  obtain ⟨c⟩ := hcol
  calc Fintype.card V
      = ∑ a : Fin k, #(Finset.univ.filter fun v : V ↦ c v = a) := by
        simpa using Finset.card_eq_sum_card_fiberwise (f := fun v ↦ c v)
          (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin k)))
          (fun _ _ ↦ Finset.mem_univ _)
    _ ≤ ∑ _a : Fin k, G.indepNum := Finset.sum_le_sum fun a _ ↦
        IsIndepSet.card_le_indepNum fun u hu v hv _ hadj ↦ c.valid hadj
          ((Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2.trans
            (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2.symm)
    _ = k * G.indepNum := by simp

/-- **Exponential chromatic-number lower bound for `Ω(n)`**: there exists `c > 1` such that for
every positive multiple `n` of `4`, `c ^ n ≤ χ(Ω(n))`. -/
theorem exists_one_lt_pow_le_chromaticNumber_orthogonalityGraph :
    ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, 0 < n → 4 ∣ n →
      c ^ n ≤ ((orthogonalityGraph n).chromaticNumber.toNat : ℝ) := by
  obtain ⟨ε, hε_pos, hε_lt, hind⟩ := exists_pos_indepNum_orthogonalityGraph_le
  refine ⟨2 / (2 - ε), (one_lt_div (by linarith)).mpr (by linarith), fun n hn h4 ↦ ?_⟩
  let G := orthogonalityGraph n
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.colorable_of_fintype.chromaticNumber_le
  have hcol : G.Colorable G.chromaticNumber.toNat := by
    rw [← chromaticNumber_le_iff_colorable, ENat.natCast_toNat hne_top]
  have hcard : (2 : ℝ) ^ n ≤ (G.chromaticNumber.toNat : ℝ) * (G.indepNum : ℝ) := by
    exact_mod_cast (by
      simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
        card_le_mul_indepNum_of_colorable hcol : 2 ^ n ≤ G.chromaticNumber.toNat * G.indepNum)
  rw [div_pow, div_le_iff₀ (by positivity)]
  simpa [mul_comm] using
    hcard.trans (mul_le_mul_of_nonneg_left (hind n hn h4) (Nat.cast_nonneg _))

private lemma exists_four_mul_lt_pow {c : ℝ} (hc : 1 < c) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → 0 < m ∧ ((4 * m : ℕ) : ℝ) < c ^ (4 * m) := by
  have hc4 : 1 < c ^ 4 := one_lt_pow₀ hc (by norm_num)
  let δ : ℝ := c ^ 4 - 1
  have hδ : 0 < δ := by linarith
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (8 / δ ^ 2 + 2)
  refine ⟨max M₀ 2, fun m hm ↦ ?_⟩
  have hm_ge2 : 2 ≤ m := le_trans (le_max_right _ _) hm
  have hq : ((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2 ≤ c ^ (4 * m) := by
    rw [pow_mul, show c ^ 4 = 1 + δ by ring]
    exact Finset.quadratic_le_one_add_pow hδ.le m
  have hm_gt : 8 / δ ^ 2 + 2 < (m : ℝ) :=
    lt_of_lt_of_le hM₀ (by exact_mod_cast le_trans (le_max_left _ _) hm)
  have h8 : 8 < ((m : ℝ) - 1) * δ ^ 2 := (div_lt_iff₀ (by positivity)).mp (by linarith)
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨by omega, lt_of_lt_of_le ?_ hq⟩; push_cast; nlinarith

/-- For all sufficiently large `m`, the chromatic number of `Ω(4 * m)` exceeds `4 * m`. -/
theorem exists_lt_chromaticNumber_orthogonalityGraph_four_mul :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → 4 * m < (orthogonalityGraph (4 * m)).chromaticNumber.toNat := by
  obtain ⟨c, hc, hchi⟩ := exists_one_lt_pow_le_chromaticNumber_orthogonalityGraph
  obtain ⟨M₀, hM₀⟩ := exists_four_mul_lt_pow hc
  refine ⟨M₀, fun m hm ↦ ?_⟩
  rcases hM₀ m hm with ⟨hm_pos, hlt⟩
  exact_mod_cast lt_of_lt_of_le hlt (hchi (4 * m) (by omega) ⟨m, rfl⟩)

/-- For any finite simple graph `G` and any simple graph `H` on a finite type `W`, the
independence number of the Cartesian product `G □ H` is at most `Fintype.card W * G.indepNum`. -/
theorem indepNum_boxProd_le {V W : Type*} [Finite V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H).indepNum ≤ Fintype.card W * G.indepNum := by
  classical
  obtain ⟨I, hI⟩ := (G □ H).exists_isNIndepSet_indepNum
  have hfiber (w : W) : #(I.filter fun p : V × W ↦ p.2 = w) ≤ G.indepNum := by
    rw [(Finset.card_image_of_injOn (f := Prod.fst) fun p hp q hq hpq ↦
      Prod.ext hpq ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)).symm]
    refine IsIndepSet.card_le_indepNum fun u hu v hv huv hadj ↦ ?_
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨⟨u', w₁⟩, hp, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨⟨v', w₂⟩, hq, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpI, rfl⟩
    rcases Finset.mem_filter.mp hq with ⟨hqI, rfl⟩
    exact hI.isIndepSet hpI hqI (fun h ↦ huv (congr_arg Prod.fst h)) (boxProd_adj_left.mpr hadj)
  calc (G □ H).indepNum
      = #I := hI.card_eq.symm
    _ = ∑ w : W, #(I.filter fun p : V × W ↦ p.2 = w) := by
        simpa using Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := I)
          (t := (Finset.univ : Finset W)) (fun _ _ ↦ Finset.mem_univ _)
    _ ≤ ∑ _w : W, G.indepNum := Finset.sum_le_sum fun w _ ↦ hfiber w
    _ = Fintype.card W * G.indepNum := by simp

/-- For any finite simple graph `G` and `k : ℕ`, `(G □ K_k).indepNum ≤ k * G.indepNum`. -/
theorem indepNum_boxProd_top_le {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (G □ (⊤ : SimpleGraph (Fin k))).indepNum ≤ k * G.indepNum := by
  simpa [Fintype.card_fin] using indepNum_boxProd_le G (⊤ : SimpleGraph (Fin k))

/-- Exponential independence-number bound for the Cartesian product `Ω(n) □ K_n` on positive
multiples `n` of `4`. -/
theorem exists_pos_indepNum_orthogonalityGraph_boxProd_top_le :
    ∃ ε : ℝ, 0 < ε ∧ ε < 2 ∧ ∀ n : ℕ, 0 < n → 4 ∣ n →
      ((orthogonalityGraph n □ (⊤ : SimpleGraph (Fin n))).indepNum : ℝ) ≤
        (n : ℝ) * (2 - ε) ^ n := by
  obtain ⟨ε, hε_pos, hε_lt, hind⟩ := exists_pos_indepNum_orthogonalityGraph_le
  refine ⟨ε, hε_pos, hε_lt, fun n hn h4 ↦ ?_⟩
  exact (by exact_mod_cast indepNum_boxProd_top_le (orthogonalityGraph n) n :
      ((orthogonalityGraph n □ (⊤ : SimpleGraph (Fin n))).indepNum : ℝ) ≤
        (n : ℝ) * ((orthogonalityGraph n).indepNum : ℝ)).trans
    (mul_le_mul_of_nonneg_left (hind n hn h4) (Nat.cast_nonneg n))

/-- For all sufficiently large `m`, `α(Ω(4 * m) □ K_{4 * m}) < 2 ^ (4 * m)`. -/
theorem exists_indepNum_orthogonalityGraph_boxProd_top_lt_two_pow :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      (orthogonalityGraph (4 * m) □ (⊤ : SimpleGraph (Fin (4 * m)))).indepNum < 2 ^ (4 * m) := by
  obtain ⟨ε, hε_pos, hε_lt, hind⟩ := exists_pos_indepNum_orthogonalityGraph_boxProd_top_le
  obtain ⟨M₀, hM₀⟩ := exists_four_mul_lt_pow ((one_lt_div (by linarith)).mpr (by linarith) :
    (1 : ℝ) < 2 / (2 - ε))
  refine ⟨M₀, fun m hm ↦ ?_⟩
  rcases hM₀ m hm with ⟨hm_pos, h4m_lt⟩
  have hprod_lt : ((4 * m : ℕ) : ℝ) * (2 - ε) ^ (4 * m) < (2 : ℝ) ^ (4 * m) := by
    have hmul := mul_lt_mul_of_pos_right h4m_lt (by positivity : (0 : ℝ) < (2 - ε) ^ (4 * m))
    rwa [show (2 / (2 - ε)) ^ (4 * m) * (2 - ε) ^ (4 * m) = (2 : ℝ) ^ (4 * m) by
      rw [← mul_pow]; field_simp] at hmul
  exact_mod_cast (by
    push_cast; exact lt_of_le_of_lt (hind (4 * m) (by omega) ⟨m, rfl⟩) hprod_lt :
    ((orthogonalityGraph (4 * m) □ (⊤ : SimpleGraph (Fin (4 * m)))).indepNum : ℝ) <
      ((2 ^ (4 * m) : ℕ) : ℝ))

end SimpleGraph
