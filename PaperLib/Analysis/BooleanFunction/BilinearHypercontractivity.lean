module

public import PaperLib.Analysis.BooleanFunction.BilinearSchemeFourier
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Level-1 Bilinear Scheme Hypercontractivity over $\mathbb{F}_2$

This module proves the Khot–Minzer–Safra level-1 hypercontractive inequality on matrix spaces
$M_{n \times \ell}(\mathbb{F}_2)$ for basis-invariant $(1, \eta)$-pseudorandom Boolean functions,
via a balanced-quadruple decomposition of the fourth moment $\mathbb{E}[(P_{=1} f)^4]$ and
two-step Cauchy–Schwarz interpolation. It also constructs concrete non-vacuity and separation
witnesses.

## Main declarations

- `BooleanFunction.bilinear_level_one_l4_pow_four_le`,
  `BooleanFunction.bilinear_level_one_l2_sq_pow_four_le`:
  the fourth-moment bound $\mathbb{E}[(P_{=1} f)^4] \le 9 y^2 + 2 \eta^2 y$ (with
  $y = \mathbb{E}[(P_{=1} f)^2]$) and the Cauchy–Schwarz inequality
  $\mathbb{E}[(P_{=1} f)^2]^4 \le \mathbb{E}[f]^3\,\mathbb{E}[(P_{=1} f)^4]$.
- `BooleanFunction.bilinear_level_one_l2_sq_le_sqrt`,
  `BooleanFunction.bilinear_level_one_l2_sq_le`:
  the Khot–Minzer–Safra level-1 hypercontractive bounds
  $\mathbb{E}[(P_{=1} f)^2] \le 5 \eta^{1/2} \mathbb{E}[f]$ and
  $\mathbb{E}[(P_{=1} f)^2] \le 2^{10} \eta^{1/4} \mathbb{E}[f]$.
- `BooleanFunction.exists_isLevelOnePseudorandom_witness`,
  `BooleanFunction.exists_not_isBasisInvariant`,
  `BooleanFunction.exists_not_isLevelOnePseudorandom`:
  explicit $3 \times 2$ non-vacuity witness and $2 \times 2$ separation witnesses showing
  independence of the Boolean, basis-invariance, and pseudorandomness hypotheses.

## References

* Yuval Filmus, Anqi Li, Dor Minzer, *An FKN Theorem for the Binary Grassmann Scheme*,
  arXiv:2608.11320 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace BooleanFunction

open scoped BigOperators

private lemma zmod2_eq_zero_or_one' : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma add_self_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) :
    x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by
    rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  simpa [add_smul] using h

private lemma eq_of_add_eq_zero_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    {x y : G} (h : x + y = 0) : x = y := by
  simpa [add_assoc, add_self_zmod2] using congrArg (· + y) h

private lemma card_fin_fun_zmod2 (k : ℕ) : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma sum_ne_zero_subtype {G : Type*} [AddCommMonoid G] [Fintype G] [DecidableEq G]
    (g : G → ℝ) (hg : g 0 = 0) :
    ∑ x : {x : G // x ≠ 0}, g x.val = ∑ x : G, g x := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ 0), hg, zero_add]
  refine Finset.sum_bij (fun x _ ↦ x.val)
    (fun x _ ↦ Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_le_of_card_le {α : Type*} (s : Finset α) (g : α → ℝ) {B : ℝ} {K : ℕ}
    (hg : ∀ x ∈ s, g x ≤ B) (hc : s.card ≤ K) (hB : 0 ≤ B) :
    ∑ x ∈ s, g x ≤ (K : ℝ) * B := by
  calc ∑ x ∈ s, g x ≤ ∑ _x ∈ s, B := Finset.sum_le_sum hg
    _ = (s.card : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ (K : ℝ) * B := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hB

/-! ### 1. Balanced 4-Tuple Decomposition Helpers -/

section BalancedQuadHelpers

private def IsBalancedQuad {ℓ : ℕ} (v : Fin 4 → {v : Fin ℓ → ZMod 2 // v ≠ 0}) : Prop :=
  ∀ i : Fin 4, ∃ c : Fin 4 → ZMod 2, c i = 0 ∧ (v i).val = ∑ j : Fin 4, c j • (v j).val

private lemma rankOne_sum_four_balanced {n ℓ : ℕ}
    {u : Fin 4 → {u : Fin n → ZMod 2 // u ≠ 0}} {v : Fin 4 → {v : Fin ℓ → ZMod 2 // v ≠ 0}}
    (hsum : ∑ k : Fin 4, rankOneMatrix (u k).val (v k).val = 0) : IsBalancedQuad v := fun i ↦ by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp (u i).property
  have hri : (u i).val r = 1 := (zmod2_eq_zero_or_one' ((u i).val r)).resolve_left hr
  refine ⟨fun j ↦ if j = i then 0 else (u j).val r, by simp, ?_⟩
  ext col
  have hrow : ∑ k : Fin 4, (u k).val r * (v k).val col = 0 := by
    simpa [Matrix.sum_apply, rankOneMatrix_apply] using congrFun (congrFun hsum r) col
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (u k).val r * (v k).val col)
    (Finset.mem_univ i), hri, one_mul] at hrow
  rw [eq_of_add_eq_zero_zmod2 hrow]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]

private lemma isBalancedQuad_comp_perm {ℓ : ℕ} {v : Fin 4 → {v : Fin ℓ → ZMod 2 // v ≠ 0}}
    (hbal : IsBalancedQuad v) (π : Equiv.Perm (Fin 4)) : IsBalancedQuad (v ∘ π) := fun i ↦ by
  obtain ⟨c, hci, hsum⟩ := hbal (π i)
  refine ⟨c ∘ π, by simp [hci], ?_⟩
  simpa [Function.comp_def] using
    hsum.trans (Fintype.sum_equiv π (fun j ↦ c (π j) • (v (π j)).val)
      (fun j ↦ c j • (v j).val) (fun _ ↦ rfl)).symm

private lemma eq_all_of_three_eq_of_isBalancedQuad {ℓ : ℕ}
    {v : Fin 4 → {v : Fin ℓ → ZMod 2 // v ≠ 0}}
    (hbal : IsBalancedQuad v) {i j₀ : Fin 4} (hne : j₀ ≠ i)
    (hall : ∀ j : Fin 4, j ≠ i → v j = v j₀) : ∀ j : Fin 4, v j = v j₀ := fun j ↦ by
  by_cases hj : j = i
  · subst hj; obtain ⟨c, hcj, hsum⟩ := hbal j
    have hsum' : (v j).val = (∑ k : Fin 4, c k) • (v j₀).val := by
      rw [hsum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k = j
      · subst hk; simp [hcj]
      · rw [hall k hk]
    rcases zmod2_eq_zero_or_one' (∑ k : Fin 4, c k) with h0 | h1
    · rw [h0, zero_smul] at hsum'; exact ((v j).property hsum').elim
    · rw [h1, one_smul] at hsum'; exact Subtype.ext hsum'
  · exact hall j hj

private lemma two_zmod2_lin_indep {ℓ : ℕ} {w₁ w₂ : Fin ℓ → ZMod 2}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hne : w₁ ≠ w₂) {c₁ c₂ : ZMod 2}
    (h : c₁ • w₁ + c₂ • w₂ = 0) : c₁ = 0 ∧ c₂ = 0 := by
  rcases zmod2_eq_zero_or_one' c₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one' c₂ with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact (hw₂ (by simpa using h)).elim
  · exact (hw₁ (by simpa using h)).elim
  · exact (hne (eq_of_add_eq_zero_zmod2 (by simpa using h))).elim

private lemma rankOne_two_eq_zero_iff {n ℓ : ℕ} {u₁ u₂ : Fin n → ZMod 2}
    {w₁ w₂ : Fin ℓ → ZMod 2} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hne : w₁ ≠ w₂) :
    rankOneMatrix u₁ w₁ + rankOneMatrix u₂ w₂ = 0 ↔ u₁ = 0 ∧ u₂ = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  have hrow : ∀ r : Fin n, u₁ r = 0 ∧ u₂ r = 0 := fun r ↦ two_zmod2_lin_indep hw₁ hw₂ hne
    (funext fun c ↦ by simpa [rankOneMatrix_apply] using congrFun (congrFun h r) c)
  exact ⟨funext fun r ↦ (hrow r).1, funext fun r ↦ (hrow r).2⟩

private lemma rankOne_three_eq_zero_iff {n ℓ : ℕ} {u₀ u₁ u₂ : Fin n → ZMod 2}
    {w₀ w₁ w₂ : Fin ℓ → ZMod 2}
    (hind : ∀ c₀ c₁ c₂ : ZMod 2, c₀ • w₀ + c₁ • w₁ + c₂ • w₂ = 0 →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) :
    rankOneMatrix u₀ w₀ + rankOneMatrix u₁ w₁ + rankOneMatrix u₂ w₂ = 0 ↔
      u₀ = 0 ∧ u₁ = 0 ∧ u₂ = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; simp⟩
  have hrow : ∀ r : Fin n, u₀ r = 0 ∧ u₁ r = 0 ∧ u₂ r = 0 := fun r ↦ hind (u₀ r) (u₁ r) (u₂ r)
    (funext fun c ↦ by simpa [rankOneMatrix_apply] using congrFun (congrFun h r) c)
  exact ⟨funext fun r ↦ (hrow r).1, funext fun r ↦ (hrow r).2.1, funext fun r ↦ (hrow r).2.2⟩

private lemma sum_prod_perm_eq {n ℓ : ℕ} (a : (Fin n → ZMod 2) → ℝ)
    (π : Equiv.Perm (Fin 4)) (v : Fin 4 → {v : Fin ℓ → ZMod 2 // v ≠ 0}) :
    (∑ u : Fin 4 → {u : Fin n → ZMod 2 // u ≠ 0},
      if ∑ k : Fin 4, rankOneMatrix (u k).val (v (π k)).val = 0 then
        ∏ k : Fin 4, a (u k).val else 0) =
    (∑ u : Fin 4 → {u : Fin n → ZMod 2 // u ≠ 0},
      if ∑ k : Fin 4, rankOneMatrix (u k).val (v k).val = 0 then
        ∏ k : Fin 4, a (u k).val else 0) := by
  let eqv : (Fin 4 → {u : Fin n → ZMod 2 // u ≠ 0}) ≃
      (Fin 4 → {u : Fin n → ZMod 2 // u ≠ 0}) :=
    { toFun := fun u k ↦ u (π k), invFun := fun u k ↦ u (π.symm k)
      left_inv := fun u ↦ funext fun k ↦ by simp
      right_inv := fun u ↦ funext fun k ↦ by simp }
  refine (Fintype.sum_equiv eqv
    (fun u ↦ if ∑ k : Fin 4, rankOneMatrix (u k).val (v k).val = 0 then
      ∏ k : Fin 4, a (u k).val else 0)
    (fun u ↦ if ∑ k : Fin 4, rankOneMatrix (u k).val (v (π k)).val = 0 then
      ∏ k : Fin 4, a (u k).val else 0)
    fun u ↦ ?_).symm
  have hs : ∑ k : Fin 4, rankOneMatrix (u (π k)).val (v (π k)).val =
      ∑ k : Fin 4, rankOneMatrix (u k).val (v k).val := Fintype.sum_equiv π _ _ fun _ ↦ rfl
  have hp : ∏ k : Fin 4, a (u (π k)).val = ∏ k : Fin 4, a (u k).val :=
    Fintype.prod_equiv π _ _ fun _ ↦ rfl
  dsimp only [eqv, Equiv.coe_fn_mk]
  by_cases h : ∑ k : Fin 4, rankOneMatrix (u k).val (v k).val = 0
  · simp [hs, h, hp]
  · simp [hs, h]

private lemma inner_sum_two_two_le {n ℓ : ℕ} (a : (Fin n → ZMod 2) → ℝ)
    {v : Fin 4 → {v : Fin ℓ → ZMod 2 // v ≠ 0}}
    (hv01 : v 0 = v 1) (hv23 : v 2 = v 3) (hne : v 0 ≠ v 2) :
    (∑ u : Fin 4 → {u : Fin n → ZMod 2 // u ≠ 0},
      if ∑ k : Fin 4, rankOneMatrix (u k).val (v k).val = 0 then
        ∏ k : Fin 4, a (u k).val else 0) ≤
      (∑ u : {u : Fin n → ZMod 2 // u ≠ 0}, (a u.val) ^ 2) ^ 2 := by
  let U₀ := {u : Fin n → ZMod 2 // u ≠ 0}
  have hcond : ∀ u : Fin 4 → U₀,
      (∑ k : Fin 4, rankOneMatrix (u k).val (v k).val = 0) ↔
        u 0 = u 1 ∧ u 2 = u 3 := fun u ↦ by
    have hs : ∑ k : Fin 4, rankOneMatrix (u k).val (v k).val =
        rankOneMatrix ((u 0).val + (u 1).val) (v 0).val +
          rankOneMatrix ((u 2).val + (u 3).val) (v 2).val := by
      simp only [Fin.sum_univ_four, hv01, hv23, rankOneMatrix_add_left]; abel
    rw [hs, rankOne_two_eq_zero_iff (v 0).property (v 2).property (fun h ↦ hne (Subtype.ext h))]
    refine ⟨fun ⟨h01, h23⟩ ↦ ⟨Subtype.ext (eq_of_add_eq_zero_zmod2 h01),
      Subtype.ext (eq_of_add_eq_zero_zmod2 h23)⟩, fun ⟨h01, h23⟩ ↦ ?_⟩
    simp [h01, h23, add_self_zmod2]
  let eqv : (Fin 4 → U₀) ≃ (U₀ × U₀) × (U₀ × U₀) :=
    { toFun := fun u ↦ ((u 0, u 2), (u 1, u 3))
      invFun := fun p k ↦ match k with | 0 => p.1.1 | 1 => p.2.1 | 2 => p.1.2 | 3 => p.2.2
      left_inv := fun u ↦ funext fun k ↦ by fin_cases k <;> rfl
      right_inv := fun _ ↦ rfl }
  simp_rw [hcond]
  rw [Fintype.sum_equiv eqv _ (fun p ↦
    if p.1.1 = p.2.1 ∧ p.1.2 = p.2.2 then
      a p.1.1.val * a p.2.1.val * a p.1.2.val * a p.2.2.val else 0)
    (fun u ↦ by simp only [eqv, Equiv.coe_fn_mk, Fin.prod_univ_four]),
    Fintype.sum_prod_type]
  have hsplit : ∀ p₁ : U₀ × U₀,
      (∑ p₂ : U₀ × U₀, if p₁.1 = p₂.1 ∧ p₁.2 = p₂.2 then
        a p₁.1.val * a p₂.1.val * a p₁.2.val * a p₂.2.val else 0) =
      (a p₁.1.val) ^ 2 * (a p₁.2.val) ^ 2 := fun p₁ ↦ by
    rw [Finset.sum_eq_single p₁
      (fun p₂ _ hp₂ ↦ by simp [show ¬(p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) from
        fun ⟨h1, h2⟩ ↦ hp₂ (Prod.ext h1.symm h2.symm)])
      (fun h ↦ (h (Finset.mem_univ p₁)).elim)]; simp; ring
  simp_rw [hsplit, Fintype.sum_prod_type, ← Finset.sum_mul_sum, sq]; exact le_rfl

private lemma case_three_v_relation {ℓ : ℕ}
    {v : Fin 4 → {v : Fin ℓ → ZMod 2 // v ≠ 0}}
    (hbal : IsBalancedQuad v) (hv01 : v 0 = v 1)
    (hv03 : v 0 ≠ v 3) (hv23 : v 2 ≠ v 3) : (v 3).val = (v 0).val + (v 2).val := by
  obtain ⟨c, hc3, hsum⟩ := hbal 3
  have hsum' : (v 3).val = (c 0 + c 1) • (v 0).val + c 2 • (v 2).val := by
    rw [hsum, Fin.sum_univ_four, hc3, zero_smul, add_zero, hv01, add_smul]
  rcases zmod2_eq_zero_or_one' (c 0 + c 1) with hc01 | hc01 <;>
    rcases zmod2_eq_zero_or_one' (c 2) with hc2 | hc2
  · rw [hc01, hc2, zero_smul, zero_smul, add_zero] at hsum'
    exact ((v 3).property hsum').elim
  · rw [hc01, hc2, zero_smul, one_smul, zero_add] at hsum'
    exact (hv23 (Subtype.ext hsum'.symm)).elim
  · rw [hc01, hc2, one_smul, zero_smul, add_zero] at hsum'
    exact (hv03 (Subtype.ext hsum'.symm)).elim
  · rw [hc01, hc2, one_smul, one_smul] at hsum'; exact hsum'

private lemma inner_sum_three_base_le {n ℓ : ℕ} (a : (Fin n → ZMod 2) → ℝ)
    {v : Fin 4 → {v : Fin ℓ → ZMod 2 // v ≠ 0}}
    (hbal : IsBalancedQuad v) (hv01 : v 0 = v 1)
    (hv02 : v 0 ≠ v 2) (hv03 : v 0 ≠ v 3) (hv23 : v 2 ≠ v 3) :
    (∑ u : Fin 4 → {u : Fin n → ZMod 2 // u ≠ 0},
      if ∑ k : Fin 4, rankOneMatrix (u k).val (v k).val = 0 then
        ∏ k : Fin 4, a (u k).val else 0) ≤
      (∑ u : {u : Fin n → ZMod 2 // u ≠ 0}, (a u.val) ^ 2) ^ 2 := by
  classical
  let U₀ := {u : Fin n → ZMod 2 // u ≠ 0}
  have hv3 : (v 3).val = (v 0).val + (v 2).val := case_three_v_relation hbal hv01 hv03 hv23
  have hcond : ∀ u : Fin 4 → U₀,
      (∑ k : Fin 4, rankOneMatrix (u k).val (v k).val = 0) ↔
        (u 3).val = (u 2).val ∧ (u 1).val = (u 0).val + (u 2).val := fun u ↦ by
    have hs : ∑ k : Fin 4, rankOneMatrix (u k).val (v k).val =
        rankOneMatrix ((u 0).val + (u 1).val + (u 3).val) (v 0).val +
          rankOneMatrix ((u 2).val + (u 3).val) (v 2).val := by
      simp only [Fin.sum_univ_four, hv01, hv3, rankOneMatrix_add_left,
        rankOneMatrix_add_right]
      abel
    rw [hs, rankOne_two_eq_zero_iff (v 0).property (v 2).property (fun h ↦ hv02 (Subtype.ext h))]
    refine ⟨fun ⟨hA, hB⟩ ↦ ?_, fun ⟨h32, h1⟩ ↦ ⟨?_, by rw [h32, add_self_zmod2]⟩⟩
    · have h32 : (u 3).val = (u 2).val := (eq_of_add_eq_zero_zmod2 hB).symm
      rw [h32] at hA
      have h1 := eq_of_add_eq_zero_zmod2 hA
      have h1' : (u 0).val + ((u 0).val + (u 1).val) = (u 0).val + (u 2).val :=
        congrArg ((u 0).val + ·) h1
      rw [← add_assoc, add_self_zmod2, zero_add] at h1'
      exact ⟨h32, h1'⟩
    · rw [h32, h1]
      calc (u 0).val + ((u 0).val + (u 2).val) + (u 2).val
          = ((u 0).val + (u 0).val) + ((u 2).val + (u 2).val) := by abel
        _ = 0 := by simp [add_self_zmod2]
  let a₀ : (Fin n → ZMod 2) → ℝ := fun u ↦ if u = 0 then 0 else a u
  have ha₀_sq : ∑ u : Fin n → ZMod 2, (a₀ u) ^ 2 = ∑ u : U₀, (a u.val) ^ 2 := by
    rw [← sum_ne_zero_subtype (fun u ↦ (a₀ u) ^ 2) (by simp [a₀])]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [a₀, u.property]
  let eqv : (Fin 4 → U₀) ≃ (U₀ × U₀) × (U₀ × U₀) :=
    { toFun := fun u ↦ ((u 0, u 2), (u 1, u 3))
      invFun := fun p k ↦ match k with | 0 => p.1.1 | 1 => p.2.1 | 2 => p.1.2 | 3 => p.2.2
      left_inv := fun u ↦ funext fun k ↦ by fin_cases k <;> rfl
      right_inv := fun _ ↦ rfl }
  have hsum_eq : (∑ u : Fin 4 → U₀,
      if ∑ k : Fin 4, rankOneMatrix (u k).val (v k).val = 0 then
        ∏ k : Fin 4, a (u k).val else 0) =
      ∑ u₂ : U₀, (a u₂.val) ^ 2 * ∑ u₀ : Fin n → ZMod 2, a₀ u₀ * a₀ (u₀ + u₂.val) := by
    simp_rw [hcond]
    rw [Fintype.sum_equiv eqv _ (fun p ↦
      if p.2.2.val = p.1.2.val ∧ p.2.1.val = p.1.1.val + p.1.2.val then
        a p.1.1.val * a p.2.1.val * a p.1.2.val * a p.2.2.val else 0)
      (fun u ↦ by simp only [eqv, Equiv.coe_fn_mk, Fin.prod_univ_four]),
      Fintype.sum_prod_type]
    have hinner : ∀ p₁ : U₀ × U₀,
        (∑ p₂ : U₀ × U₀,
          if p₂.2.val = p₁.2.val ∧ p₂.1.val = p₁.1.val + p₁.2.val then
            a p₁.1.val * a p₂.1.val * a p₁.2.val * a p₂.2.val else 0) =
        (a p₁.2.val) ^ 2 * (a₀ p₁.1.val * a₀ (p₁.1.val + p₁.2.val)) := fun p₁ ↦ by
      by_cases hsum0 : p₁.1.val + p₁.2.val = 0
      · rw [Finset.sum_eq_zero fun p₂ _ ↦ by
          simp [show ¬(p₂.2.val = p₁.2.val ∧ p₂.1.val = p₁.1.val + p₁.2.val) from
            fun ⟨_, h⟩ ↦ p₂.1.property (h.trans hsum0)]]
        simp [a₀, hsum0]
      · let q : U₀ × U₀ := (⟨p₁.1.val + p₁.2.val, hsum0⟩, p₁.2)
        rw [Finset.sum_eq_single q
          (fun p₂ _ hp₂ ↦ by
            simp [show ¬(p₂.2.val = p₁.2.val ∧ p₂.1.val = p₁.1.val + p₁.2.val) from
              fun ⟨h2, h1⟩ ↦ hp₂ (Prod.ext (Subtype.ext h1) (Subtype.ext h2))])
          (fun h ↦ (h (Finset.mem_univ q)).elim)]
        simp [q, a₀, p₁.1.property, hsum0]; ring
    simp_rw [hinner, Fintype.sum_prod_type]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    rw [← sum_ne_zero_subtype (fun u₀ ↦ a₀ u₀ * a₀ (u₀ + u₂.val)) (by simp [a₀])]
  rw [hsum_eq]; conv_rhs => rw [sq]; rhs; rw [← ha₀_sq]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun u₂ _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a₀ (fun u₀ ↦ a₀ (u₀ + u₂.val))
  have hshift :
      ∑ u₀ : Fin n → ZMod 2, (a₀ (u₀ + u₂.val)) ^ 2 = ∑ u₀ : Fin n → ZMod 2, (a₀ u₀) ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight u₂.val) _ _ fun _ ↦ rfl
  rw [hshift, ← sq] at hcs
  have hnn : 0 ≤ ∑ u₀ : Fin n → ZMod 2, (a₀ u₀) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

private lemma case_four_linear_indep_and_sum {ℓ : ℕ}
    {v : Fin 4 → {v : Fin ℓ → ZMod 2 // v ≠ 0}}
    (hinj : Function.Injective v) (hbal : IsBalancedQuad v) :
    (∀ c₀ c₁ c₂ : ZMod 2, c₀ • (v 0).val + c₁ • (v 1).val + c₂ • (v 2).val = 0 →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) ∧
    (v 3).val = (v 0).val + (v 1).val + (v 2).val := by
  have hne : ∀ i j : Fin 4, i ≠ j → (v i).val ≠ (v j).val :=
    fun i j hij h ↦ hij (hinj (Subtype.ext h))
  have hind : ∀ c₀ c₁ c₂ : ZMod 2, c₀ • (v 0).val + c₁ • (v 1).val + c₂ • (v 2).val = 0 →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := fun c₀ c₁ c₂ h ↦ by
    rcases zmod2_eq_zero_or_one' c₀ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one' c₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one' c₂ with rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · exact ((v 2).property (by simpa using h)).elim
    · exact ((v 1).property (by simpa using h)).elim
    · exact (hne 1 2 (by decide) (eq_of_add_eq_zero_zmod2 (by simpa using h))).elim
    · exact ((v 0).property (by simpa using h)).elim
    · exact (hne 0 2 (by decide) (eq_of_add_eq_zero_zmod2 (by simpa using h))).elim
    · exact (hne 0 1 (by decide) (eq_of_add_eq_zero_zmod2 (by simpa using h))).elim
    · have hv2 : (v 2).val = (v 0).val + (v 1).val :=
        (eq_of_add_eq_zero_zmod2 (by simpa [one_smul] using h)).symm
      obtain ⟨d, hd3, hsum3⟩ := hbal 3
      have hsum3' : (v 3).val = (d 0 + d 2) • (v 0).val + (d 1 + d 2) • (v 1).val := by
        rw [hsum3, Fin.sum_univ_four, hd3, zero_smul, add_zero, hv2, smul_add, add_smul, add_smul]
        abel
      rcases zmod2_eq_zero_or_one' (d 0 + d 2) with ha | ha <;>
        rcases zmod2_eq_zero_or_one' (d 1 + d 2) with hb | hb
      · exact ((v 3).property (by simpa [ha, hb] using hsum3')).elim
      · exact (hne 3 1 (by decide) (by simpa [ha, hb] using hsum3')).elim
      · exact (hne 3 0 (by decide) (by simpa [ha, hb] using hsum3')).elim
      · exact (hne 3 2 (by decide) (by simpa [ha, hb, ← hv2] using hsum3')).elim
  refine ⟨hind, ?_⟩
  obtain ⟨d, hd3, hsum3⟩ := hbal 3
  rw [Fin.sum_univ_four, hd3, zero_smul, add_zero] at hsum3
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hd0 : d 0 = 1 := (zmod2_eq_zero_or_one' (d 0)).resolve_left fun hz ↦ by
    obtain ⟨e, he0, hsum0⟩ := hbal 0
    rw [Fin.sum_univ_four, he0, zero_smul, hsum3, hz, zero_smul, zero_add] at hsum0
    have hc : (1 : ZMod 2) • (v 0).val + (e 1 + e 3 * d 1) • (v 1).val +
        (e 2 + e 3 * d 2) • (v 2).val = 0 := by
      ext t; have ht := congrFun hsum0 t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht ⊢
      rw [ht]; ring_nf; simp [htwo]
    exact one_ne_zero (hind 1 _ _ hc).1
  have hd1 : d 1 = 1 := (zmod2_eq_zero_or_one' (d 1)).resolve_left fun hz ↦ by
    obtain ⟨e, he1, hsum1⟩ := hbal 1
    rw [Fin.sum_univ_four, he1, zero_smul, hsum3, hz, zero_smul, add_zero] at hsum1
    have hc : (e 0 + e 3 * d 0) • (v 0).val + (1 : ZMod 2) • (v 1).val +
        (e 2 + e 3 * d 2) • (v 2).val = 0 := by
      ext t; have ht := congrFun hsum1 t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht ⊢
      rw [ht]; ring_nf; simp [htwo]
    exact one_ne_zero (hind _ 1 _ hc).2.1
  have hd2 : d 2 = 1 := (zmod2_eq_zero_or_one' (d 2)).resolve_left fun hz ↦ by
    obtain ⟨e, he2, hsum2⟩ := hbal 2
    rw [Fin.sum_univ_four, he2, zero_smul, hsum3, hz, zero_smul, add_zero] at hsum2
    have hc : (e 0 + e 3 * d 0) • (v 0).val + (e 1 + e 3 * d 1) • (v 1).val +
        (1 : ZMod 2) • (v 2).val = 0 := by
      ext t; have ht := congrFun hsum2 t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht ⊢
      rw [ht]; ring_nf; simp [htwo]
    exact one_ne_zero (hind _ _ 1 hc).2.2
  simpa [hd0, hd1, hd2] using hsum3

private def pairPerm (p : {p : Fin 4 × Fin 4 // p.1 < p.2}) : Equiv.Perm (Fin 4) :=
  if p.val = (0, 1) then 1
  else if p.val = (0, 2) then Equiv.swap 1 2
  else if p.val = (0, 3) then Equiv.swap 1 3
  else if p.val = (1, 2) then Equiv.swap 0 1 * Equiv.swap 1 2
  else if p.val = (1, 3) then Equiv.swap 0 1 * Equiv.swap 1 3
  else Equiv.swap 0 2 * Equiv.swap 1 3

private lemma pairPerm_zero_aux :
    ∀ a b : Fin 4, (h : a < b) → pairPerm ⟨(a, b), h⟩ 0 = a := by
  decide

private lemma pairPerm_zero (p : {p : Fin 4 × Fin 4 // p.1 < p.2}) : pairPerm p 0 = p.val.1 :=
  pairPerm_zero_aux p.val.1 p.val.2 p.property

private lemma pairPerm_one_aux :
    ∀ a b : Fin 4, (h : a < b) → pairPerm ⟨(a, b), h⟩ 1 = b := by
  decide

private lemma pairPerm_one (p : {p : Fin 4 × Fin 4 // p.1 < p.2}) : pairPerm p 1 = p.val.2 :=
  pairPerm_one_aux p.val.1 p.val.2 p.property

private lemma fin4_two_pairs_disj :
    ∀ a b c d : Fin 4, a < b → c < d → (a, b) ≠ (c, d) →
      (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨ (a = 2 ∧ b = 3 ∧ c = 0 ∧ d = 1) ∨
      (a = 0 ∧ b = 2 ∧ c = 1 ∧ d = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 0 ∧ d = 2) ∨
      (a = 0 ∧ b = 3 ∧ c = 1 ∧ d = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0 ∧ d = 3) ∨
      (a = c ∨ a = d ∨ b = c ∨ b = d) := by
  intro a b c d hab hcd hne
  have : a ≠ c ∨ b ≠ d := not_and_or.mp fun h ↦ hne (Prod.ext h.1 h.2)
  omega

private lemma fin4_exists_complement_of_share :
    ∀ a b c d : Fin 4, a < b → c < d → (a, b) ≠ (c, d) →
      (a = c ∨ a = d ∨ b = c ∨ b = d) →
      ∃ i j₀ k l : Fin 4, i ≠ j₀ ∧
        j₀ ∈ ({a, b, c, d} : Finset (Fin 4)) ∧
        k ∈ ({a, b, c, d} : Finset (Fin 4)) ∧
        l ∈ ({a, b, c, d} : Finset (Fin 4)) ∧
        (∀ j : Fin 4, j ≠ i → j = j₀ ∨ j = k ∨ j = l) := by
  decide

private lemma balanced_two_pairs_dichotomy {ℓ : ℕ}
    {v : Fin 4 → {v : Fin ℓ → ZMod 2 // v ≠ 0}} (hbal : IsBalancedQuad v)
    {p q : {p : Fin 4 × Fin 4 // p.1 < p.2}} (hpq : p ≠ q)
    (hvp : v p.val.1 = v p.val.2) (hvq : v q.val.1 = v q.val.2) :
    (v 0 = v 1 ∧ v 0 = v 2 ∧ v 0 = v 3) ∨
      (v 0 = v 1 ∧ v 2 = v 3 ∧ v 0 ≠ v 2) ∨
      (v 0 = v 2 ∧ v 1 = v 3 ∧ v 0 ≠ v 1) ∨
      (v 0 = v 3 ∧ v 2 = v 1 ∧ v 0 ≠ v 2) := by
  rcases p with ⟨⟨a, b⟩, hab⟩; rcases q with ⟨⟨c, d⟩, hcd⟩
  have hne : (a, b) ≠ (c, d) := fun h ↦ hpq (Subtype.ext h)
  have hthree : ∀ i j₀ k l : Fin 4, i ≠ j₀ →
      (∀ j : Fin 4, j ≠ i → j = j₀ ∨ j = k ∨ j = l) →
      v j₀ = v k → v j₀ = v l → v 0 = v 1 ∧ v 0 = v 2 ∧ v 0 = v 3 :=
    fun i j₀ k l hij hcov h1 h2 ↦ by
      have hall : ∀ j : Fin 4, j ≠ i → v j = v j₀ := fun j hji ↦ by
        rcases hcov j hji with rfl | rfl | rfl
        · rfl
        · exact h1.symm
        · exact h2.symm
      have heq := eq_all_of_three_eq_of_isBalancedQuad hbal hij.symm hall
      exact ⟨(heq 0).trans (heq 1).symm, (heq 0).trans (heq 2).symm, (heq 0).trans (heq 3).symm⟩
  have hdisj := fin4_two_pairs_disj a b c d hab hcd hne
  rcases hdisj with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | hshare
  · by_cases h02 : v 0 = v 2
    · exact Or.inl ⟨hvp, h02, h02.trans hvq⟩
    · exact Or.inr (Or.inl ⟨hvp, hvq, h02⟩)
  · by_cases h02 : v 0 = v 2
    · exact Or.inl ⟨hvq, h02, h02.trans hvp⟩
    · exact Or.inr (Or.inl ⟨hvq, hvp, h02⟩)
  · by_cases h01 : v 0 = v 1
    · exact Or.inl ⟨h01, hvp, h01.trans hvq⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hvp, hvq, h01⟩))
  · by_cases h01 : v 0 = v 1
    · exact Or.inl ⟨h01, hvq, h01.trans hvp⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hvq, hvp, h01⟩))
  · by_cases h02 : v 0 = v 2
    · exact Or.inl ⟨h02.trans hvq.symm, h02, hvp⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hvp, hvq.symm, h02⟩))
  · by_cases h02 : v 0 = v 2
    · exact Or.inl ⟨h02.trans hvp.symm, h02, hvq⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hvq, hvp.symm, h02⟩))
  · obtain ⟨i, j₀, k, l, hij, hj₀, hk, hl, hcov⟩ :=
      fin4_exists_complement_of_share a b c d hab hcd hne hshare
    have hmem : ∀ x ∈ ({a, b, c, d} : Finset (Fin 4)), v x = v a := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rfl
      · exact hvp.symm
      · rcases hshare with rfl | rfl | rfl | rfl
        · rfl
        · exact hvq
        · exact hvp.symm
        · exact hvq.trans hvp.symm
      · rcases hshare with rfl | rfl | rfl | rfl
        · exact hvq.symm
        · rfl
        · exact hvq.symm.trans hvp.symm
        · exact hvp.symm
    have hJ : v j₀ = v a := hmem j₀ hj₀
    have hK : v k = v a := hmem k hk
    have hL : v l = v a := hmem l hl
    exact Or.inl (hthree i j₀ k l hij hcov (hJ.trans hK.symm) (hJ.trans hL.symm))

end BalancedQuadHelpers

/-! ### 2. Fourth-Moment Bound and Khot–Minzer–Safra Level-1 Hypercontractivity -/

section BilinearHypercontractivity

/-- Fourth-moment bound for the level-1 projection of a basis-invariant $(1, \eta)$-pseudorandom
Boolean function: $\mathbb{E}[(P_{=1} f)^4] \le 9 y^2 + 2 \eta^2 y$ where
$y = \mathbb{E}[(P_{=1} f)^2]$. -/
theorem bilinear_level_one_l4_pow_four_le {n ℓ : ℕ} {η : ℝ} (hη : 0 ≤ η)
    {f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ}
    (hf_bool : IsBooleanValued f) (hf_inv : IsBasisInvariant f)
    (hf_pr : IsLevelOnePseudorandom η f) :
    bilinExpect (fun M ↦ (bilinearLevelOneProj f M) ^ 4) ≤
      9 * (bilinExpect (fun M ↦ (bilinearLevelOneProj f M) ^ 2)) ^ 2 +
        2 * η ^ 2 * bilinExpect (fun M ↦ (bilinearLevelOneProj f M) ^ 2) := by
  classical
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    have hzero : ∀ M, bilinearLevelOneProj f M = 0 := fun M ↦ by
      rw [bilinearLevelOneProj_def]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      have hr : α.rank = 0 := Nat.eq_zero_of_le_zero (by simpa using α.rank_le_width)
      simp [hr]
    simp [bilinExpect_def, hzero]
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
  let j₀ : Fin ℓ := ⟨0, hℓ⟩
  let v₀ : Fin ℓ → ZMod 2 := Pi.single j₀ 1
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ by have := congrFun h0 j₀; simp [v₀] at this
  let a : (Fin n → ZMod 2) → ℝ :=
    fun u ↦ walshFourier f (matrixDotEquiv n ℓ (rankOneMatrix u v₀))
  let U₀ := {u : Fin n → ZMod 2 // u ≠ 0}
  let V₀ := {v : Fin ℓ → ZMod 2 // v ≠ 0}
  let y := bilinExpect (fun M ↦ (bilinearLevelOneProj f M) ^ 2)
  have hV₀_card : (Fintype.card V₀ : ℝ) = (2 : ℝ) ^ ℓ - 1 := by
    have h1 : Fintype.card V₀ = 2 ^ ℓ - 1 := by
      have hc : (Finset.univ.filter (fun v : Fin ℓ → ZMod 2 ↦ v ≠ 0)).card =
          Fintype.card (Fin ℓ → ZMod 2) - 1 := by
        rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
      rw [← card_fin_fun_zmod2 ℓ, ← hc, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (by simp))
    rw [h1, Nat.cast_sub (Nat.one_le_pow ℓ 2 (by norm_num))]; push_cast; rfl
  let S : ℝ := ∑ u : U₀, (a u.val) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hy : y = (Fintype.card V₀ : ℝ) * S := by
    change bilinExpect (fun M ↦ (bilinearLevelOneProj f M) ^ 2) = _
    rw [bilinExpect_bilinearLevelOneProj_sq, sum_rankOne_eq_subtype, Fintype.sum_prod_type]
    have hconst : ∀ u : U₀, ∑ v : V₀,
        (walshFourier f (matrixDotEquiv n ℓ (rankOneMatrix u.val v.val))) ^ 2 =
        (Fintype.card V₀ : ℝ) * (a u.val) ^ 2 := fun u ↦ by
      have h_eq : ∀ v : V₀,
          (walshFourier f (matrixDotEquiv n ℓ (rankOneMatrix u.val v.val))) ^ 2 = (a u.val) ^ 2 :=
        fun v ↦ by rw [walshFourier_rankOne_eq_of_isBasisInvariant hf_inv u.val v.property hv₀]
      rw [Finset.sum_congr rfl fun v _ ↦ h_eq v, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun u _ ↦ hconst u, ← Finset.mul_sum]
  have hP1 : ∀ M, bilinearLevelOneProj f M = ∑ p : U₀ × V₀,
      a p.1.val * zmod2Sign (matrixDotEquiv n ℓ (rankOneMatrix p.1.val p.2.val) M) := fun M ↦ by
    rw [bilinearLevelOneProj_def, sum_rankOne_eq_subtype]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [walshFourier_rankOne_eq_of_isBasisInvariant hf_inv p.1.val p.2.property hv₀]
  let innerSum : (Fin 4 → V₀) → ℝ := fun v ↦
    ∑ u : Fin 4 → U₀, if ∑ k : Fin 4, rankOneMatrix (u k).val (v k).val = 0 then
      ∏ k : Fin 4, a (u k).val else 0
  have hpi :
      (Fintype.piFinset fun _ : Fin 4 ↦ (Finset.univ : Finset (U₀ × V₀))) = Finset.univ := by
    ext p; simp
  let pairFnEquiv : (Fin 4 → U₀ × V₀) ≃ (Fin 4 → U₀) × (Fin 4 → V₀) :=
    { toFun := fun p ↦ (fun k ↦ (p k).1, fun k ↦ (p k).2), invFun := fun q k ↦ (q.1 k, q.2 k)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hexpand : bilinExpect (fun M ↦ (bilinearLevelOneProj f M) ^ 4) =
      ∑ v : Fin 4 → V₀, innerSum v := by
    have hpow : ∀ M, (bilinearLevelOneProj f M) ^ 4 = ∑ p : Fin 4 → U₀ × V₀,
        (∏ k : Fin 4, a (p k).1.val) * zmod2Sign
          (matrixDotEquiv n ℓ (∑ k : Fin 4, rankOneMatrix (p k).1.val (p k).2.val) M) :=
      fun M ↦ by
      rw [hP1 M, Finset.sum_pow', hpi]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      simp only [Fin.prod_univ_four, Fin.sum_univ_four, map_add, LinearMap.add_apply,
        zmod2Sign_add]
    simp_rw [bilinExpect_def, hpow]; rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ p : Fin 4 → U₀ × V₀,
        (Fintype.card (Matrix (Fin n) (Fin ℓ) (ZMod 2)) : ℝ)⁻¹ * ∑ M,
          (∏ k : Fin 4, a (p k).1.val) * zmod2Sign
            (matrixDotEquiv n ℓ (∑ k : Fin 4, rankOneMatrix (p k).1.val (p k).2.val) M) =
        if ∑ k : Fin 4, rankOneMatrix (p k).1.val (p k).2.val = 0 then
          ∏ k : Fin 4, a (p k).1.val else 0 := fun p ↦ by
      rw [← Finset.mul_sum, mul_comm (∏ k : Fin 4, a (p k).1.val), mul_left_comm]
      by_cases h0 : ∑ k : Fin 4, rankOneMatrix (p k).1.val (p k).2.val = 0
      · rw [h0, map_zero]
        simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
      · have hne :
            matrixDotEquiv n ℓ (∑ k : Fin 4, rankOneMatrix (p k).1.val (p k).2.val) ≠ 0 :=
          (matrixDotEquiv n ℓ).map_ne_zero_iff.mpr h0
        rw [sum_zmod2Sign_eq_zero_of_ne hne, zero_mul]
        exact (ite_eq_right_iff.mpr fun h ↦ (h0 h).elim).symm
    simp_rw [hterm]
    rw [Fintype.sum_equiv pairFnEquiv
      (fun p ↦ if ∑ k : Fin 4, rankOneMatrix (p k).1.val (p k).2.val = 0 then
        ∏ k : Fin 4, a (p k).1.val else 0)
      (fun q ↦ if ∑ k : Fin 4, rankOneMatrix (q.1 k).val (q.2 k).val = 0 then
        ∏ k : Fin 4, a (q.1 k).val else 0)
      (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
  let balSet : Finset (Fin 4 → V₀) := Finset.univ.filter IsBalancedQuad
  have hfilter_bal : ∑ v : Fin 4 → V₀, innerSum v =
      ∑ v ∈ balSet, innerSum v := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_).symm
    have hnb : ¬ IsBalancedQuad v := by simpa [balSet] using hv
    exact Finset.sum_eq_zero fun u _ ↦ by
      by_cases hsum : ∑ k : Fin 4, rankOneMatrix (u k).val (v k).val = 0
      · exact (hnb (rankOne_sum_four_balanced hsum)).elim
      · simp [hsum]
  let P := {p : Fin 4 × Fin 4 // p.1 < p.2}
  let Q₁ := balSet.filter (fun v ↦ v 0 = v 1 ∧ v 0 = v 2 ∧ v 0 = v 3)
  let Q₂p (π : Equiv.Perm (Fin 4)) := balSet.filter
    (fun v ↦ v (π 0) = v (π 1) ∧ v (π 2) = v (π 3) ∧ v (π 0) ≠ v (π 2))
  let π₁ : Equiv.Perm (Fin 4) := 1
  let π₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let π₃ : Equiv.Perm (Fin 4) := Equiv.swap 1 3
  let Q₂ := Q₂p π₁ ∪ Q₂p π₂ ∪ Q₂p π₃
  let Q₃p (p : P) := balSet.filter
    (fun v ↦ v p.val.1 = v p.val.2 ∧ ∀ q : P, v q.val.1 = v q.val.2 → q = p)
  let Q₃ := Finset.univ.biUnion Q₃p
  let Q₄ := balSet.filter (fun v ↦ ∀ p : P, v p.val.1 ≠ v p.val.2)
  have h12 : Disjoint Q₁ Q₂ := Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
    have h := (Finset.mem_filter.mp hv1).2
    dsimp only [Q₂, Q₂p] at hv2
    simp only [Finset.mem_union, Finset.mem_filter] at hv2
    dsimp only [π₁, π₂, π₃] at hv2
    simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3),
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 1)
        (by decide : (2 : Fin 4) ≠ 3)] at hv2
    rcases hv2 with (⟨_, h0, _, hne⟩ | ⟨_, h0, _, hne⟩) | ⟨_, h0, _, hne⟩
    · exact hne h.2.1
    · exact hne h.1
    · exact hne h.2.1
  have hQ₃_disj1 : Disjoint Q₃ Q₁ := (Finset.disjoint_biUnion_left _ _ _).mpr fun p _ ↦
    Finset.disjoint_filter.mpr fun v _ h3 h1 ↦ by
      have hp01 : v 0 = v 1 := h1.1; have hp23 : v 2 = v 3 := h1.2.1.symm.trans h1.2.2
      have h01 := h3.2 ⟨(0, 1), by decide⟩ hp01
      have h23 := h3.2 ⟨(2, 3), by decide⟩ hp23
      exact absurd (congrArg (fun q : P ↦ q.val.1) (h01.trans h23.symm)) (by decide)
  have hQ₃_disj2 : Disjoint Q₃ Q₂ := (Finset.disjoint_biUnion_left _ _ _).mpr fun p _ ↦
    Finset.disjoint_left.mpr fun v hv3 hv2 ↦ by
      have h3 := (Finset.mem_filter.mp hv3).2
      dsimp only [Q₂, Q₂p] at hv2
      simp only [Finset.mem_union, Finset.mem_filter] at hv2
      dsimp only [π₁, π₂, π₃] at hv2
      simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2),
        Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2),
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 1)
          (by decide : (2 : Fin 4) ≠ 3)] at hv2
      rcases hv2 with (⟨_, h01, h23, _⟩ | ⟨_, h02, h13, _⟩) | ⟨_, h03, h21, _⟩
      · exact absurd (congrArg (fun q : P ↦ q.val.1)
          ((h3.2 ⟨(0, 1), by decide⟩ h01).trans (h3.2 ⟨(2, 3), by decide⟩ h23).symm)) (by decide)
      · exact absurd (congrArg (fun q : P ↦ q.val.2)
          ((h3.2 ⟨(0, 2), by decide⟩ h02).trans (h3.2 ⟨(1, 3), by decide⟩ h13).symm)) (by decide)
      · exact absurd (congrArg (fun q : P ↦ q.val.1)
          ((h3.2 ⟨(0, 3), by decide⟩ h03).trans
            (h3.2 ⟨(1, 2), by decide⟩ h21.symm).symm)) (by decide)
  have hQ₄_disj1 : Disjoint Q₁ Q₄ := Finset.disjoint_filter.mpr fun v _ h1 h4 ↦
    h4 ⟨(0, 1), by decide⟩ h1.1
  have hQ₄_disj2 : Disjoint Q₂ Q₄ := Finset.disjoint_left.mpr fun v hv2 hv4 ↦ by
    have h4 := (Finset.mem_filter.mp hv4).2
    dsimp only [Q₂, Q₂p] at hv2
    simp only [Finset.mem_union, Finset.mem_filter] at hv2
    dsimp only [π₁, π₂, π₃] at hv2
    simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1)
        (by decide : (0 : Fin 4) ≠ 3)] at hv2
    rcases hv2 with (⟨_, h01, _⟩ | ⟨_, h02, _⟩) | ⟨_, h03, _⟩
    · exact h4 ⟨(0, 1), by decide⟩ h01
    · exact h4 ⟨(0, 2), by decide⟩ h02
    · exact h4 ⟨(0, 3), by decide⟩ h03
  have hQ₄_disj3 : Disjoint Q₃ Q₄ := (Finset.disjoint_biUnion_left _ _ _).mpr fun p _ ↦
    Finset.disjoint_filter.mpr fun v _ h3 h4 ↦ h4 p h3.1
  have hunion : Q₁ ∪ Q₂ ∪ Q₃ ∪ Q₄ = balSet := by
    ext v
    dsimp only [Q₁, Q₂, Q₂p, Q₃, Q₃p, Q₄]
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · rcases hv with ((hv | ((hv | hv) | hv)) | ⟨_, hv⟩) | hv <;> exact hv.1
    · have hbal : IsBalancedQuad v := (Finset.mem_filter.mp hv).2
      by_cases hall : ∀ p : P, v p.val.1 ≠ v p.val.2
      · exact Or.inr ⟨hv, hall⟩
      · push Not at hall; obtain ⟨p, hvp⟩ := hall
        by_cases huniq : ∀ q : P, v q.val.1 = v q.val.2 → q = p
        · exact Or.inl (Or.inr ⟨p, hv, hvp, huniq⟩)
        · push Not at huniq; obtain ⟨q, hvq, hne⟩ := huniq
          have hdich := balanced_two_pairs_dichotomy hbal (Ne.symm hne) hvp hvq
          rcases hdich with h1 | h2a | h2b | h2c
          · exact Or.inl (Or.inl (Or.inl ⟨hv, h1⟩))
          · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl ⟨hv, by simpa [π₁] using h2a⟩))))
          · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨hv, by
              simpa [π₂, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1)
                (by decide : (0 : Fin 4) ≠ 2), Equiv.swap_apply_of_ne_of_ne
                (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2)] using h2b⟩))))
          · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨hv, by
              simpa [π₃, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1)
                (by decide : (0 : Fin 4) ≠ 3), Equiv.swap_apply_of_ne_of_ne
                (by decide : (2 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3)] using h2c⟩)))
  have hpart : ∑ v ∈ balSet, innerSum v =
      ∑ v ∈ Q₁, innerSum v + ∑ v ∈ Q₂, innerSum v +
        ∑ v ∈ Q₃, innerSum v + ∑ v ∈ Q₄, innerSum v := by
    rw [← hunion,
      Finset.sum_union (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hQ₄_disj1, hQ₄_disj2⟩, hQ₄_disj3⟩),
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hQ₃_disj1.symm, hQ₃_disj2.symm⟩),
      Finset.sum_union h12]
  have hQ₁ : ∑ v ∈ Q₁, innerSum v ≤ η ^ 2 * y := by
    have hterm : ∀ v ∈ Q₁, innerSum v ≤ η ^ 2 * S := fun v hv ↦ by
      have h := (Finset.mem_filter.mp hv).2
      have hiff : ∀ u : Fin 4 → U₀,
          (∑ k : Fin 4, rankOneMatrix (u k).val (v k).val = 0) ↔
            (u 0).val + (u 1).val + (u 2).val + (u 3).val = 0 := fun u ↦ by
        have hs : ∑ k : Fin 4, rankOneMatrix (u k).val (v k).val =
            rankOneMatrix ((u 0).val + (u 1).val + (u 2).val + (u 3).val) (v 0).val := by
          simp only [Fin.sum_univ_four, ← h.1, ← h.2.1, ← h.2.2, rankOneMatrix_add_left]
        rw [hs, rankOneMatrix_eq_zero_iff]
        exact ⟨fun h0 ↦ h0.resolve_right (v 0).property, Or.inl⟩
      simpa [innerSum, hiff, a, v₀] using bilinear_rankOne_col_fourth_moment_le hf_bool hf_pr j₀
    have hc : Q₁.card ≤ Fintype.card V₀ :=
      Finset.card_le_card_of_injOn (fun v ↦ v 0) (fun _ _ ↦ Finset.mem_univ _)
        fun v₁ hv₁ v₂ hv₂ h0 ↦ funext fun k ↦ by
          have h1 := (Finset.mem_filter.mp hv₁).2; have h2 := (Finset.mem_filter.mp hv₂).2
          fin_cases k <;> [exact h0; exact h1.1.symm.trans (h0.trans h2.1);
            exact h1.2.1.symm.trans (h0.trans h2.2.1); exact h1.2.2.symm.trans (h0.trans h2.2.2)]
    calc ∑ v ∈ Q₁, innerSum v ≤ (Fintype.card V₀ : ℝ) * (η ^ 2 * S) :=
          sum_le_of_card_le Q₁ innerSum hterm hc (mul_nonneg (sq_nonneg _) hS_nn)
      _ = η ^ 2 * y := by rw [hy]; ring
  have hQ₂ : ∑ v ∈ Q₂, innerSum v ≤ 3 * y ^ 2 := by
    have hab : Disjoint (Q₂p π₁) (Q₂p π₂) := Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by
      dsimp only [π₁, π₂] at h1 h2
      simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1)
          (by decide : (0 : Fin 4) ≠ 2)] at h1 h2
      exact h1.2.2 h2.1
    have hac : Disjoint (Q₂p π₁) (Q₂p π₃) := Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by
      dsimp only [π₁, π₃] at h1 h2
      simp only [Equiv.Perm.one_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1)
          (by decide : (0 : Fin 4) ≠ 3)] at h1 h2
      exact h1.2.2 (h1.1.trans h2.2.1.symm)
    have hbc : Disjoint (Q₂p π₂) (Q₂p π₃) := Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by
      dsimp only [π₂, π₃] at h1 h2
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2),
        Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2),
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 1)
          (by decide : (2 : Fin 4) ≠ 3)] at h1 h2
      exact h1.2.2 (h2.1.trans h1.2.1.symm)
    have hbr : ∀ π : Equiv.Perm (Fin 4), ∑ v ∈ Q₂p π, innerSum v ≤ y ^ 2 := fun π ↦ by
      have hterm : ∀ v ∈ Q₂p π, innerSum v ≤ S ^ 2 := fun v hv ↦ by
        have h := (Finset.mem_filter.mp hv).2
        change (∑ u : Fin 4 → U₀, if ∑ k : Fin 4, rankOneMatrix (u k).val (v k).val = 0 then
          ∏ k : Fin 4, a (u k).val else 0) ≤ S ^ 2
        rw [← sum_prod_perm_eq a π v]
        exact inner_sum_two_two_le a h.1 h.2.1 h.2.2
      have hc : (Q₂p π).card ≤ Fintype.card (V₀ × V₀) :=
        Finset.card_le_card_of_injOn (fun v ↦ (v (π 0), v (π 2))) (fun _ _ ↦ Finset.mem_univ _)
          fun v₁ hv₁ v₂ hv₂ heq ↦ by
            have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).2
            have e0 : v₁ (π 0) = v₂ (π 0) := congrArg Prod.fst heq
            have e2 : v₁ (π 2) = v₂ (π 2) := congrArg Prod.snd heq
            have e1 : v₁ (π 1) = v₂ (π 1) := h1.1.symm.trans (e0.trans h2.1)
            have e3 : v₁ (π 3) = v₂ (π 3) := h1.2.1.symm.trans (e2.trans h2.2.1)
            funext k; rw [← π.apply_symm_apply k]
            rcases eq_or_ne (π.symm k) 0 with hk0 | hk0
            · rw [hk0, e0]
            · rcases eq_or_ne (π.symm k) 1 with hk1 | hk1
              · rw [hk1, e1]
              · rcases eq_or_ne (π.symm k) 2 with hk2 | hk2
                · rw [hk2, e2]
                · have hk3 : π.symm k = 3 := by omega
                  rw [hk3, e3]
      calc ∑ v ∈ Q₂p π, innerSum v ≤ (Fintype.card (V₀ × V₀) : ℝ) * S ^ 2 :=
            sum_le_of_card_le (Q₂p π) innerSum hterm hc (sq_nonneg _)
        _ = y ^ 2 := by rw [Fintype.card_prod, Nat.cast_mul, hy]; ring
    rw [show Q₂ = Q₂p π₁ ∪ Q₂p π₂ ∪ Q₂p π₃ from rfl,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hac, hbc⟩), Finset.sum_union hab]
    linarith [hbr π₁, hbr π₂, hbr π₃]
  have hQ₃ : ∑ v ∈ Q₃, innerSum v ≤ 6 * y ^ 2 := by
    have hsplit3 : ∑ v ∈ Q₃, innerSum v = ∑ p : P, ∑ v ∈ Q₃p p, innerSum v := by
      refine Finset.sum_biUnion fun p₁ _ p₂ _ hp12 ↦ Finset.disjoint_filter.mpr fun v _ h1 h2 ↦
        hp12 ((h1.2 p₂ h2.1).symm)
    have hpair_le : ∀ p : P, ∑ v ∈ Q₃p p, innerSum v ≤ y ^ 2 := fun p ↦ by
      let π := pairPerm p
      have hdata : ∀ v ∈ Q₃p p, IsBalancedQuad (v ∘ π) ∧ (v ∘ π) 0 = (v ∘ π) 1 ∧
          (v ∘ π) 0 ≠ (v ∘ π) 2 ∧ (v ∘ π) 0 ≠ (v ∘ π) 3 ∧ (v ∘ π) 2 ≠ (v ∘ π) 3 :=
        fun v hv ↦ by
          have hv' := Finset.mem_filter.mp hv
          have hdis : ∀ x y : Fin 4, x ≠ 1 → y ≠ 1 → x ≠ y → (v ∘ π) x ≠ (v ∘ π) y :=
            fun x y hx1 hy1 hxy heq ↦ by
              have hπne : π x ≠ π y := fun h ↦ hxy (π.injective h)
              rcases lt_or_gt_of_ne hπne with hlt | hgt
              · exact hy1 (π.injective (by
                  rw [pairPerm_one p]
                  exact congrArg (fun q : P ↦ q.val.2) (hv'.2.2 ⟨(π x, π y), hlt⟩ heq)))
              · exact hx1 (π.injective (by
                  rw [pairPerm_one p]
                  exact congrArg (fun q : P ↦ q.val.2) (hv'.2.2 ⟨(π y, π x), hgt⟩ heq.symm)))
          exact ⟨isBalancedQuad_comp_perm (Finset.mem_filter.mp hv'.1).2 π,
            by dsimp only [Function.comp_def, π]; rw [pairPerm_zero, pairPerm_one]; exact hv'.2.1,
            hdis 0 2 (by decide) (by decide) (by decide),
            hdis 0 3 (by decide) (by decide) (by decide),
            hdis 2 3 (by decide) (by decide) (by decide)⟩
      have hterm : ∀ v ∈ Q₃p p, innerSum v ≤ S ^ 2 := fun v hv ↦ by
        have ⟨hbal, h01, h02, h03, h23⟩ := hdata v hv
        change (∑ u : Fin 4 → U₀, if ∑ k : Fin 4, rankOneMatrix (u k).val (v k).val = 0 then
          ∏ k : Fin 4, a (u k).val else 0) ≤ S ^ 2
        rw [← sum_prod_perm_eq a π v]
        exact inner_sum_three_base_le a hbal h01 h02 h03 h23
      have hc : (Q₃p p).card ≤ Fintype.card (V₀ × V₀) :=
        Finset.card_le_card_of_injOn (fun v ↦ (v (π 0), v (π 2))) (fun _ _ ↦ Finset.mem_univ _)
          fun v₁ hv₁ v₂ hv₂ heq ↦ by
            have ⟨hbal₁, h01₁, _, h03₁, h23₁⟩ := hdata v₁ hv₁
            have ⟨hbal₂, h01₂, _, h03₂, h23₂⟩ := hdata v₂ hv₂
            have e0 : v₁ (π 0) = v₂ (π 0) := congrArg Prod.fst heq
            have e2 : v₁ (π 2) = v₂ (π 2) := congrArg Prod.snd heq
            have e1 : v₁ (π 1) = v₂ (π 1) := by
              have e0' : v₁ (pairPerm p 0) = v₂ (pairPerm p 0) := e0
              dsimp only [π]
              rw [pairPerm_one, ← (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2.1,
                ← pairPerm_zero, e0', pairPerm_zero,
                (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).2.1, ← pairPerm_one]
            have e3 : v₁ (π 3) = v₂ (π 3) := Subtype.ext (by
              have r1 := case_three_v_relation hbal₁ h01₁ h03₁ h23₁
              have r2 := case_three_v_relation hbal₂ h01₂ h03₂ h23₂
              dsimp [Function.comp_def] at r1 r2
              rw [r1, r2, congrArg Subtype.val e0, congrArg Subtype.val e2])
            funext k; rw [← π.apply_symm_apply k]
            rcases eq_or_ne (π.symm k) 0 with hk0 | hk0
            · rw [hk0, e0]
            · rcases eq_or_ne (π.symm k) 1 with hk1 | hk1
              · rw [hk1, e1]
              · rcases eq_or_ne (π.symm k) 2 with hk2 | hk2
                · rw [hk2, e2]
                · have hk3 : π.symm k = 3 := by omega
                  rw [hk3, e3]
      calc ∑ v ∈ Q₃p p, innerSum v ≤ (Fintype.card (V₀ × V₀) : ℝ) * S ^ 2 :=
            sum_le_of_card_le (Q₃p p) innerSum hterm hc (sq_nonneg _)
        _ = y ^ 2 := by rw [Fintype.card_prod, Nat.cast_mul, hy]; ring
    have hcardP : Fintype.card P = 6 := by decide
    rw [hsplit3]
    calc ∑ p : P, ∑ v ∈ Q₃p p, innerSum v ≤ ∑ _p : P, y ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ hpair_le p
      _ = 6 * y ^ 2 := by rw [Finset.sum_const, Finset.card_univ, hcardP]; norm_num
  have hQ₄ : ∑ v ∈ Q₄, innerSum v ≤ η ^ 2 * y := by
    let eqv4 : (Fin 4 → U₀) ≃ U₀ × (Fin 3 → U₀) :=
      { toFun := fun u ↦ (u 3, fun i ↦ u i.castSucc)
        invFun := fun p k ↦ match k with | 0 => p.2 0 | 1 => p.2 1 | 2 => p.2 2 | 3 => p.1
        left_inv := fun u ↦ funext fun k ↦ by fin_cases k <;> rfl
        right_inv := fun p ↦ Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl) }
    have hVdata : ∀ v ∈ Q₄, (∀ c₀ c₁ c₂ : ZMod 2,
          c₀ • (v 0).val + c₁ • (v 1).val + c₂ • (v 2).val = 0 →
          c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) ∧
        (v 3).val = (v 0).val + (v 1).val + (v 2).val := fun v hv ↦ by
      have hv' := Finset.mem_filter.mp hv
      have hinj : Function.Injective v := fun i j hij ↦ by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact (hv'.2 ⟨(i, j), hlt⟩ hij).elim
        · rfl
        · exact (hv'.2 ⟨(j, i), hgt⟩ hij.symm).elim
      exact case_four_linear_indep_and_sum hinj (Finset.mem_filter.mp hv'.1).2
    have hterm : ∀ v ∈ Q₄, innerSum v = ∑ u : U₀, (a u.val) ^ 4 := fun v hv ↦ by
      have ⟨hind, hv3⟩ := hVdata v hv
      have hcond : ∀ u : Fin 4 → U₀,
          (∑ k : Fin 4, rankOneMatrix (u k).val (v k).val = 0) ↔
            u 0 = u 3 ∧ u 1 = u 3 ∧ u 2 = u 3 := fun u ↦ by
        have hs : ∑ k : Fin 4, rankOneMatrix (u k).val (v k).val =
            rankOneMatrix ((u 0).val + (u 3).val) (v 0).val +
              rankOneMatrix ((u 1).val + (u 3).val) (v 1).val +
              rankOneMatrix ((u 2).val + (u 3).val) (v 2).val := by
          simp only [Fin.sum_univ_four, hv3, rankOneMatrix_add_left,
            rankOneMatrix_add_right]
          abel
        rw [hs, rankOne_three_eq_zero_iff hind]
        exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨Subtype.ext (eq_of_add_eq_zero_zmod2 h0),
          Subtype.ext (eq_of_add_eq_zero_zmod2 h1), Subtype.ext (eq_of_add_eq_zero_zmod2 h2)⟩,
          fun ⟨h0, h1, h2⟩ ↦ by simp [h0, h1, h2, add_self_zmod2]⟩
      simp_rw [innerSum, hcond]
      rw [Fintype.sum_equiv eqv4 _ (fun p ↦
        if p.2 = fun _ ↦ p.1 then
          a (p.2 0).val * a (p.2 1).val * a (p.2 2).val * a p.1.val else 0)
        (fun u ↦ by
          dsimp only [eqv4, Equiv.coe_fn_mk]
          have hiff : (u 0 = u 3 ∧ u 1 = u 3 ∧ u 2 = u 3) ↔
              (fun i : Fin 3 ↦ u i.castSucc) = (fun _ ↦ u 3) :=
            ⟨fun ⟨h0, h1, h2⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption,
              fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩⟩
          rw [Fin.prod_univ_four]
          by_cases h1 : u 0 = u 3 ∧ u 1 = u 3 ∧ u 2 = u 3
          · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h1).elim,
              ite_eq_left_iff.mpr fun hn ↦ (hn (hiff.mp h1)).elim]; rfl
          · rw [ite_eq_right_iff.mpr fun hp ↦ (h1 hp).elim,
              ite_eq_right_iff.mpr fun hp ↦ (h1 (hiff.mpr hp)).elim]),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u₃ _ ↦ ?_
      rw [Finset.sum_eq_single (fun _ ↦ u₃)
        (fun q _ hq ↦ by rw [ite_eq_right_iff.mpr fun h ↦ (hq h).elim])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; ring
    have hc : Q₄.card ≤ Fintype.card (V₀ × (V₀ × V₀)) :=
      Finset.card_le_card_of_injOn (fun v ↦ (v 0, (v 1, v 2))) (fun _ _ ↦ Finset.mem_univ _)
        fun v₁ hv₁ v₂ hv₂ heq ↦ by
          have e0 : v₁ 0 = v₂ 0 := congrArg Prod.fst heq
          have e1 : v₁ 1 = v₂ 1 := congrArg (fun p ↦ p.2.1) heq
          have e2 : v₁ 2 = v₂ 2 := congrArg (fun p ↦ p.2.2) heq
          have e3 : v₁ 3 = v₂ 3 := Subtype.ext (by
            rw [(hVdata v₁ hv₁).2, (hVdata v₂ hv₂).2, congrArg Subtype.val e0,
              congrArg Subtype.val e1, congrArg Subtype.val e2])
          refine funext fun k ↦ ?_
          fin_cases k
          · exact e0
          · exact e1
          · exact e2
          · exact e3
    have hpow4_le : ∑ u : U₀, (Fintype.card V₀ : ℝ) ^ 2 * (a u.val) ^ 4 ≤
        ∑ u : U₀, η ^ 2 * (a u.val) ^ 2 := Finset.sum_le_sum fun u _ ↦ by
      have hbd := mul_abs_walshFourier_rankOne_le_of_isLevelOnePseudorandom
        hη hf_bool hf_inv hf_pr u.property hv₀
      rw [← hV₀_card] at hbd
      have hsq : (Fintype.card V₀ : ℝ) ^ 2 * (a u.val) ^ 2 ≤ η ^ 2 := by
        have h1 : |((Fintype.card V₀ : ℝ) * a u.val)| ≤ η := by
          rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, mul_pow] at h2; exact h2
      calc (Fintype.card V₀ : ℝ) ^ 2 * (a u.val) ^ 4
          = ((Fintype.card V₀ : ℝ) ^ 2 * (a u.val) ^ 2) * (a u.val) ^ 2 := by ring
        _ ≤ η ^ 2 * (a u.val) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    calc ∑ v ∈ Q₄, innerSum v ≤
          (Fintype.card (V₀ × (V₀ × V₀)) : ℝ) * ∑ u : U₀, (a u.val) ^ 4 :=
          sum_le_of_card_le Q₄ innerSum (fun v hv ↦ (hterm v hv).le) hc
            (Finset.sum_nonneg fun _ _ ↦ by positivity)
      _ = (Fintype.card V₀ : ℝ) * ∑ u : U₀, (Fintype.card V₀ : ℝ) ^ 2 * (a u.val) ^ 4 := by
          rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
            Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (Fintype.card V₀ : ℝ) * ∑ u : U₀, η ^ 2 * (a u.val) ^ 2 :=
          mul_le_mul_of_nonneg_left hpow4_le (Nat.cast_nonneg _)
      _ = η ^ 2 * y := by rw [← Finset.mul_sum, hy]; ring
  rw [hexpand, hfilter_bal, hpart]; linarith

/-- Two-step Cauchy–Schwarz inequality relating level-1 $L^2$ energy and fourth moment for
Boolean-valued functions:
$\mathbb{E}[(P_{=1} f)^2]^4 \le \mathbb{E}[f]^3\,\mathbb{E}[(P_{=1} f)^4]$. -/
theorem bilinear_level_one_l2_sq_pow_four_le {n ℓ : ℕ}
    {f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ} (hf_bool : IsBooleanValued f) :
    (bilinExpect (fun M ↦ (bilinearLevelOneProj f M) ^ 2)) ^ 4 ≤
      (bilinExpect f) ^ 3 * bilinExpect (fun M ↦ (bilinearLevelOneProj f M) ^ 4) := by
  let P := bilinearLevelOneProj f
  let μ := bilinExpect f
  let y := bilinExpect (fun M ↦ (P M) ^ 2)
  let N := (Fintype.card (Matrix (Fin n) (Fin ℓ) (ZMod 2)) : ℝ)
  have hμ : 0 ≤ μ := bilinExpect_nonneg hf_bool.nonneg
  have hy_eq : y = bilinExpect (fun M ↦ f M * (f M * P M)) := by
    change bilinExpect (fun M ↦ (P M) ^ 2) = _
    rw [← bilinExpect_mul_bilinearLevelOneProj f]
    simp only [bilinExpect_def]; congr 1
    exact Finset.sum_congr rfl fun M _ ↦ by rw [← mul_assoc, ← sq, hf_bool.sq_eq_self M]
  have hcs1 : y ^ 2 ≤ μ * bilinExpect (fun M ↦ f M * (P M) ^ 2) := by
    have hsum := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun M ↦ f M * P M)
    have hs1 : ∑ M, (f M) ^ 2 = ∑ M, f M := Finset.sum_congr rfl fun M _ ↦ hf_bool.sq_eq_self M
    have hs2 : ∑ M, (f M * P M) ^ 2 = ∑ M, f M * (P M) ^ 2 :=
      Finset.sum_congr rfl fun M _ ↦ by rw [mul_pow, hf_bool.sq_eq_self M]
    rw [hs1, hs2] at hsum
    have hdiv := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (sq_nonneg N))
    rw [← inv_pow] at hdiv
    calc y ^ 2
        = (N⁻¹) ^ 2 * (∑ M, f M * (f M * P M)) ^ 2 := by
          rw [hy_eq, bilinExpect_def, mul_pow]
      _ ≤ (N⁻¹) ^ 2 * ((∑ M, f M) * ∑ M, f M * (P M) ^ 2) := hdiv
      _ = μ * bilinExpect (fun M ↦ f M * (P M) ^ 2) := by simp only [μ, bilinExpect_def]; ring
  have hcs2 : (bilinExpect (fun M ↦ f M * (P M) ^ 2)) ^ 2 ≤
      μ * bilinExpect (fun M ↦ (P M) ^ 4) := by
    have hsum := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun M ↦ (P M) ^ 2)
    have hs1 : ∑ M, (f M) ^ 2 = ∑ M, f M := Finset.sum_congr rfl fun M _ ↦ hf_bool.sq_eq_self M
    have hs2 : ∑ M, ((P M) ^ 2) ^ 2 = ∑ M, (P M) ^ 4 :=
      Finset.sum_congr rfl fun M _ ↦ by ring
    rw [hs1, hs2] at hsum
    have hdiv := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (sq_nonneg N))
    rw [← inv_pow] at hdiv
    calc (bilinExpect (fun M ↦ f M * (P M) ^ 2)) ^ 2
        = (N⁻¹) ^ 2 * (∑ M, f M * (P M) ^ 2) ^ 2 := by rw [bilinExpect_def, mul_pow]
      _ ≤ (N⁻¹) ^ 2 * ((∑ M, f M) * ∑ M, (P M) ^ 4) := hdiv
      _ = μ * bilinExpect (fun M ↦ (P M) ^ 4) := by simp only [μ, bilinExpect_def]; ring
  calc y ^ 4 = (y ^ 2) ^ 2 := by ring
    _ ≤ (μ * bilinExpect (fun M ↦ f M * (P M) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    _ = μ ^ 2 * (bilinExpect (fun M ↦ f M * (P M) ^ 2)) ^ 2 := by ring
    _ ≤ μ ^ 2 * (μ * bilinExpect (fun M ↦ (P M) ^ 4)) :=
      mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    _ = μ ^ 3 * bilinExpect (fun M ↦ (P M) ^ 4) := by ring

/-- Sharp Khot–Minzer–Safra level-1 bilinear hypercontractive inequality: for every
basis-invariant $(1, \eta)$-pseudorandom Boolean function ($0 \le \eta$),
$\mathbb{E}[(P_{=1} f)^2] \le 5 \eta^{1/2} \mathbb{E}[f]$. -/
theorem bilinear_level_one_l2_sq_le_sqrt {n ℓ : ℕ} {η : ℝ} (hη : 0 ≤ η)
    {f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ}
    (hf_bool : IsBooleanValued f) (hf_inv : IsBasisInvariant f)
    (hf_pr : IsLevelOnePseudorandom η f) :
    bilinExpect (fun M ↦ (bilinearLevelOneProj f M) ^ 2) ≤
      5 * η ^ ((1 : ℝ) / 2) * bilinExpect f := by
  let μ := bilinExpect f
  let y := bilinExpect (fun M ↦ (bilinearLevelOneProj f M) ^ 2)
  have hμ : 0 ≤ μ := bilinExpect_nonneg hf_bool.nonneg
  have hy_nn : 0 ≤ y := bilinExpect_nonneg fun _ ↦ sq_nonneg _
  have hy_le_μ : y ≤ μ := bilinExpect_bilinearLevelOneProj_sq_le_expect hf_bool
  by_cases hη1 : 1 ≤ η
  · have hr : 1 ≤ η ^ ((1 : ℝ) / 2) := Real.one_le_rpow hη1 (by norm_num)
    calc y ≤ 1 * 1 * μ := by linarith
      _ ≤ 5 * η ^ ((1 : ℝ) / 2) * μ := mul_le_mul_of_nonneg_right (by linarith) hμ
  · push Not at hη1
    by_cases hℓ0 : ℓ = 0
    · subst hℓ0
      have hzero : ∀ M, bilinearLevelOneProj f M = 0 := fun M ↦ by
        rw [bilinearLevelOneProj_def]
        exact Finset.sum_eq_zero fun α _ ↦ by
          have hr : α.rank = 0 := Nat.eq_zero_of_le_zero (by simpa using α.rank_le_width)
          simp [hr]
      have hy0 : y = 0 := by simp [y, bilinExpect_def, hzero]
      change y ≤ _; rw [hy0]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hη _)) hμ
    have hℓ : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
    rcases hy_nn.eq_or_lt with hy0 | hy_pos
    · change y ≤ _; rw [← hy0]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hη _)) hμ
    have hμ_le_η : μ ≤ η := bilinExpect_le_of_isLevelOnePseudorandom hℓ hf_bool hf_pr
    have h4 := bilinear_level_one_l4_pow_four_le hη hf_bool hf_inv hf_pr
    have hcs := bilinear_level_one_l2_sq_pow_four_le hf_bool
    have hy4 : y ^ 4 ≤ 9 * μ ^ 3 * y ^ 2 + 2 * η ^ 2 * μ ^ 3 * y := by
      calc y ^ 4 ≤ μ ^ 3 * bilinExpect (fun M ↦ (bilinearLevelOneProj f M) ^ 4) := hcs
        _ ≤ μ ^ 3 * (9 * y ^ 2 + 2 * η ^ 2 * y) :=
          mul_le_mul_of_nonneg_left h4 (pow_nonneg hμ 3)
        _ = 9 * μ ^ 3 * y ^ 2 + 2 * η ^ 2 * μ ^ 3 * y := by ring
    let s := Real.sqrt η
    have hs_eq : s = η ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow η
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg η
    have hs_sq : s ^ 2 = η := Real.sq_sqrt hη
    have hs_le1 : s ≤ 1 := Real.sqrt_le_one.mpr hη1.le
    rw [← hs_eq]
    by_cases hdom : 2 * η ^ 2 * μ ^ 3 * y ≤ 9 * μ ^ 3 * y ^ 2
    · have hy4' : y ^ 4 ≤ 18 * μ ^ 3 * y ^ 2 := by linarith
      have hy2_le : y ^ 2 ≤ 18 * μ ^ 3 := by nlinarith [sq_pos_of_pos hy_pos]
      have h18 : 18 * μ ^ 3 ≤ (5 * s * μ) ^ 2 := by
        have h1 : μ ^ 3 ≤ η * μ ^ 2 := by
          calc μ ^ 3 = μ * μ ^ 2 := by ring
            _ ≤ η * μ ^ 2 := mul_le_mul_of_nonneg_right hμ_le_η (sq_nonneg _)
        rw [show (5 * s * μ) ^ 2 = 25 * s ^ 2 * μ ^ 2 by ring, hs_sq]
        have h0 : 0 ≤ η * μ ^ 2 := mul_nonneg hη (sq_nonneg _)
        linarith
      nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (mul_nonneg hs_nn hμ)]
    · push Not at hdom
      have hy4' : y ^ 4 ≤ 4 * η ^ 2 * μ ^ 3 * y := by linarith
      have hy3_le : y ^ 3 ≤ 4 * η ^ 2 * μ ^ 3 := by nlinarith
      have h4_le : 4 * η ^ 2 * μ ^ 3 ≤ (5 * s * μ) ^ 3 := by
        have hs4 : s ^ 4 ≤ s ^ 3 := by
          calc s ^ 4 = s * s ^ 3 := by ring
            _ ≤ 1 * s ^ 3 := mul_le_mul_of_nonneg_right hs_le1 (pow_nonneg hs_nn 3)
            _ = s ^ 3 := one_mul _
        have hη_sq : η ^ 2 = s ^ 4 := by rw [← hs_sq]; ring
        rw [hη_sq, show (5 * s * μ) ^ 3 = 125 * s ^ 3 * μ ^ 3 by ring]
        have hsm : 0 ≤ s ^ 3 * μ ^ 3 := mul_nonneg (pow_nonneg hs_nn 3) (pow_nonneg hμ 3)
        nlinarith
      have hcube : y ^ 3 ≤ (5 * s * μ) ^ 3 := hy3_le.trans h4_le
      nlinarith [sq_nonneg (y - 5 * s * μ), mul_nonneg (by norm_num : (0 : ℝ) ≤ 5)
        (mul_nonneg hs_nn hμ), mul_nonneg hy_nn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5)
        (mul_nonneg hs_nn hμ))]

/-- Khot–Minzer–Safra level-1 bilinear hypercontractive inequality: for every basis-invariant
$(1, \eta)$-pseudorandom Boolean function ($0 \le \eta$),
$\mathbb{E}[(P_{=1} f)^2] \le 2^{10} \eta^{1/4} \mathbb{E}[f]$. -/
theorem bilinear_level_one_l2_sq_le {n ℓ : ℕ} {η : ℝ} (hη : 0 ≤ η)
    {f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ}
    (hf_bool : IsBooleanValued f) (hf_inv : IsBasisInvariant f)
    (hf_pr : IsLevelOnePseudorandom η f) :
    bilinExpect (fun M ↦ (bilinearLevelOneProj f M) ^ 2) ≤
      (2 : ℝ) ^ 10 * η ^ ((1 : ℝ) / 4) * bilinExpect f := by
  have hμ : 0 ≤ bilinExpect f := bilinExpect_nonneg hf_bool.nonneg
  have hsqrt := bilinear_level_one_l2_sq_le_sqrt hη hf_bool hf_inv hf_pr
  by_cases hη1 : 1 ≤ η
  · have hr : 1 ≤ η ^ ((1 : ℝ) / 4) := Real.one_le_rpow hη1 (by norm_num)
    have hle := bilinExpect_bilinearLevelOneProj_sq_le_expect hf_bool
    calc bilinExpect (fun M ↦ (bilinearLevelOneProj f M) ^ 2)
        ≤ 1 * 1 * bilinExpect f := by linarith
      _ ≤ (2 : ℝ) ^ 10 * η ^ ((1 : ℝ) / 4) * bilinExpect f :=
        mul_le_mul_of_nonneg_right (by linarith) hμ
  · push Not at hη1
    rcases hη.eq_or_lt with rfl | hη_pos
    · simpa using hsqrt
    · have hr : η ^ ((1 : ℝ) / 2) ≤ η ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_ge hη_pos hη1.le (by norm_num)
      have hcoeff : 5 * η ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ 10 * η ^ ((1 : ℝ) / 4) :=
        mul_le_mul (by norm_num) hr (Real.rpow_nonneg hη _) (by positivity)
      exact hsqrt.trans (mul_le_mul_of_nonneg_right hcoeff hμ)

end BilinearHypercontractivity

/-! ### 3. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma rank_mul_gl_eq {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) (ZMod 2))
    (B : Matrix.GeneralLinearGroup (Fin ℓ) (ZMod 2)) : (M * B.val).rank = M.rank := by
  refine le_antisymm (Matrix.rank_mul_le_left M B.val) ?_
  have hM : M = (M * B.val) * (B⁻¹).val := by
    rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  conv_lhs => rw [hM]
  exact Matrix.rank_mul_le_left (M * B.val) (B⁻¹).val

private def colFilter {n ℓ : ℕ} (j₀ : Fin ℓ) (x : Fin n → ZMod 2) :
    Finset (Matrix (Fin n) (Fin ℓ) (ZMod 2)) :=
  Finset.univ.filter fun M ↦ ∀ i, M i j₀ = x i

private lemma card_colFilter {n ℓ : ℕ} (j₀ : Fin ℓ) (x : Fin n → ZMod 2) :
    (colFilter j₀ x).card = Fintype.card (Fin n → {j : Fin ℓ // j ≠ j₀} → ZMod 2) := by
  classical
  rw [colFilter, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun M i j ↦ (M.val : Matrix (Fin n) (Fin ℓ) (ZMod 2)) i j.val
      invFun := fun y ↦ ⟨Matrix.of fun i j ↦ if h : j = j₀ then x i else y i ⟨j, h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by simp⟩⟩
      left_inv := fun M ↦ Subtype.ext (Matrix.ext fun i j ↦ by
        have hM : ∀ k, M.val k j₀ = x k := (Finset.mem_filter.mp M.property).2
        by_cases h : j = j₀
        · subst h; simp [hM i]
        · simp [h])
      right_inv := fun y ↦ by ext i j; simp [j.property] }

private def hyperFilter {n ℓ : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Finset (Matrix (Fin n) (Fin ℓ) (ZMod 2)) :=
  @Finset.filter (Matrix (Fin n) (Fin ℓ) (ZMod 2))
    (fun M ↦ ∀ j, (fun i ↦ M i j) ∈ W) (Classical.decPred _) Finset.univ

private lemma mem_hyperFilter {n ℓ : ℕ} {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {M : Matrix (Fin n) (Fin ℓ) (ZMod 2)} :
    M ∈ hyperFilter (ℓ := ℓ) W ↔ ∀ j, (fun i ↦ M i j) ∈ W := by
  rw [hyperFilter, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact and_iff_right (Finset.mem_univ M)

private lemma card_hyperFilter {n ℓ : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hW : Module.finrank (ZMod 2) W + 1 = n) :
    (hyperFilter (ℓ := ℓ) W).card = 2 ^ ((n - 1) * ℓ) := by
  classical
  let eqv : ↥(hyperFilter (ℓ := ℓ) W) ≃ (Fin ℓ → W) :=
    { toFun := fun M j ↦ ⟨fun i ↦ M.val i j, mem_hyperFilter.mp M.property j⟩
      invFun := fun p ↦ ⟨Matrix.of fun i j ↦ (p j).val i,
        mem_hyperFilter.mpr fun j ↦ (p j).property⟩
      left_inv := fun _ ↦ Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
      right_inv := fun _ ↦ rfl }
  have hdim : Module.finrank (ZMod 2) W = n - 1 := by omega
  rw [← Fintype.card_coe, Fintype.card_congr eqv, Fintype.card_fun, card_eq_two_pow_finrank,
    Fintype.card_fin, ← pow_mul, hdim]

/-- Concrete non-vacuity witness on $M_{3 \times 2}(\mathbb{F}_2)$: the indicator of full-rank
$3 \times 2$ matrices over $\mathbb{F}_2$ is Boolean-valued, basis-invariant,
$(1, 3/4)$-pseudorandom, non-constant with strictly positive expectation, and satisfies the
hypercontractive inequality. -/
theorem exists_isLevelOnePseudorandom_witness :
    ∃ f : Matrix (Fin 3) (Fin 2) (ZMod 2) → ℝ,
      IsBooleanValued f ∧ IsBasisInvariant f ∧ IsLevelOnePseudorandom (3 / 4) f ∧
        0 < bilinExpect f ∧ (∃ M, f M = 0) ∧
        bilinExpect (fun M ↦ (bilinearLevelOneProj f M) ^ 2) ≤
          5 * ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) * bilinExpect f := by
  classical
  let f : Matrix (Fin 3) (Fin 2) (ZMod 2) → ℝ := fun M ↦ if M.rank = 2 then 1 else 0
  have hf_bool : IsBooleanValued f := fun M ↦ by by_cases h : M.rank = 2 <;> simp [f, h]
  have hf_inv : IsBasisInvariant f := isBasisInvariant_iff.mpr fun M B ↦ by
    simp [f, rank_mul_gl_eq]
  have hpr1 : ∀ (j₀ : Fin 2) (x : Fin 3 → ZMod 2),
      ((Finset.univ.filter fun M : Matrix (Fin 3) (Fin 2) (ZMod 2) ↦
        (∀ i, M i j₀ = x i) ∧ f M = 1).card : ℝ) /
      ((Finset.univ.filter fun M : Matrix (Fin 3) (Fin 2) (ZMod 2) ↦
        ∀ i, M i j₀ = x i).card : ℝ) ≤ 3 / 4 := fun j₀ x ↦ by
    let denom := Finset.univ.filter fun M : Matrix (Fin 3) (Fin 2) (ZMod 2) ↦ ∀ i, M i j₀ = x i
    let numer := Finset.univ.filter fun M : Matrix (Fin 3) (Fin 2) (ZMod 2) ↦
      (∀ i, M i j₀ = x i) ∧ f M = 1
    have hdenom_card : denom.card = 8 := by
      change (colFilter j₀ x).card = 8
      rw [card_colFilter, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have hc : Fintype.card {j : Fin 2 // j ≠ j₀} = 1 := by fin_cases j₀ <;> decide
      rw [hc]; norm_num
    by_cases hx : x = 0
    · have hnum0 : numer.card = 0 := Finset.card_eq_zero.mpr
        (Finset.eq_empty_iff_forall_notMem.mpr fun M hM ↦ by
          have ⟨hc, hf1⟩ := (Finset.mem_filter.mp hM).2
          have hle1 : M.rank ≤ 1 := by
            have heq : M = rankOneMatrix (fun i ↦ M i (1 - j₀)) (Pi.single (1 - j₀) 1) := by
              ext i j
              by_cases hj : j = j₀
              · subst hj
                have hij : j ≠ 1 - j := by fin_cases j <;> decide
                rw [rankOneMatrix_apply, Pi.single_eq_of_ne hij, mul_zero, hc i, hx, Pi.zero_apply]
              · have hj1 : j = 1 - j₀ := by omega
                rw [hj1, rankOneMatrix_apply, Pi.single_eq_same, mul_one]
            rw [heq, rankOneMatrix_def]; exact Matrix.rank_vecMulVec_le _ _
          have hr2 : M.rank = 2 := by by_contra hr; simp [f, hr] at hf1
          omega)
      change (numer.card : ℝ) / (denom.card : ℝ) ≤ 3 / 4
      rw [hnum0, hdenom_card]; norm_num
    · let M₁ : Matrix (Fin 3) (Fin 2) (ZMod 2) := rankOneMatrix x (fun _ ↦ 1)
      let M₂ : Matrix (Fin 3) (Fin 2) (ZMod 2) := rankOneMatrix x (Pi.single j₀ 1)
      have hM₁_mem : M₁ ∈ denom := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by simp [M₁]⟩
      have hM₂_mem : M₂ ∈ denom := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by simp [M₂]⟩
      have hM_ne : M₁ ≠ M₂ := fun h ↦ by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
        have hcol := congrFun (congrFun h i₀) (1 - j₀)
        have hne_j : 1 - j₀ ≠ j₀ := by fin_cases j₀ <;> decide
        dsimp only [M₁, M₂] at hcol
        rw [rankOneMatrix_apply, rankOneMatrix_apply, Pi.single_eq_of_ne hne_j,
          mul_one, mul_zero] at hcol
        exact hi₀ hcol
      have hM₁_not : M₁ ∉ numer := fun h ↦ by
        have hf1 := (Finset.mem_filter.mp h).2.2
        have hle1 : M₁.rank ≤ 1 := by
          dsimp only [M₁]; rw [rankOneMatrix_def]; exact Matrix.rank_vecMulVec_le _ _
        have hr2 : M₁.rank = 2 := by by_contra hr; simp [f, hr] at hf1
        omega
      have hM₂_not : M₂ ∉ numer := fun h ↦ by
        have hf1 := (Finset.mem_filter.mp h).2.2
        have hle1 : M₂.rank ≤ 1 := by
          dsimp only [M₂]; rw [rankOneMatrix_def]; exact Matrix.rank_vecMulVec_le _ _
        have hr2 : M₂.rank = 2 := by by_contra hr; simp [f, hr] at hf1
        omega
      have hsub : numer ⊆ (denom.erase M₁).erase M₂ := fun M hM ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hM₂_not (h ▸ hM),
          Finset.mem_erase.mpr ⟨fun h ↦ hM₁_not (h ▸ hM),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2.1⟩⟩⟩
      have hle : numer.card ≤ 6 := by
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hM_ne.symm, hM₂_mem⟩),
          Finset.card_erase_of_mem hM₁_mem, hdenom_card] at hc
        exact hc
      change (numer.card : ℝ) / (denom.card : ℝ) ≤ 3 / 4
      rw [hdenom_card]
      have : (numer.card : ℝ) ≤ 6 := by exact_mod_cast hle
      linarith
  have hpr2 : ∀ W : Submodule (ZMod 2) (Fin 3 → ZMod 2), Module.finrank (ZMod 2) W + 1 = 3 →
      ((@Finset.filter (Matrix (Fin 3) (Fin 2) (ZMod 2))
        (fun M ↦ (∀ j, (fun i ↦ M i j) ∈ W) ∧ f M = 1)
        (Classical.decPred _) Finset.univ).card : ℝ) /
      ((@Finset.filter (Matrix (Fin 3) (Fin 2) (ZMod 2))
        (fun M ↦ ∀ j, (fun i ↦ M i j) ∈ W)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤ 3 / 4 := fun W hW ↦ by
    let denom := hyperFilter (ℓ := 2) W
    let numer := @Finset.filter (Matrix (Fin 3) (Fin 2) (ZMod 2))
      (fun M ↦ (∀ j, (fun i ↦ M i j) ∈ W) ∧ f M = 1) (Classical.decPred _) Finset.univ
    have hdenom_card : denom.card = 16 := by rw [card_hyperFilter W hW]; norm_num
    have hW_ne : W ≠ ⊥ := fun hbot ↦ by
      have : Module.finrank (ZMod 2) W = 0 := by rw [hbot]; simp
      omega
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    let g : ZMod 2 × ZMod 2 → Matrix (Fin 3) (Fin 2) (ZMod 2) :=
      fun c ↦ rankOneMatrix w (fun j : Fin 2 ↦ if j = 0 then c.1 else c.2)
    have hg_inj : Function.Injective g := fun c₁ c₂ h ↦ by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw0
      have hw1 : w i₀ = 1 := (zmod2_eq_zero_or_one' (w i₀)).resolve_left hi₀
      have e0 := congrFun (congrFun h i₀) 0; have e1 := congrFun (congrFun h i₀) 1
      simp only [g, rankOneMatrix_apply, hw1, one_mul, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide] at e0 e1
      exact Prod.ext e0 e1
    let bad := Finset.univ.image g
    have hbad_sub : bad ⊆ denom := fun M hM ↦ by
      rcases Finset.mem_image.mp hM with ⟨c, _, rfl⟩
      refine mem_hyperFilter.mpr fun j ↦ ?_
      have hcol : (fun i ↦ g c i j) = (if j = 0 then c.1 else c.2) • w := by
        ext i; simp [g, mul_comm]
      rw [hcol]; exact W.smul_mem _ hwW
    have hbad_disj : Disjoint numer bad := Finset.disjoint_left.mpr fun M hMn hMb ↦ by
      rcases Finset.mem_image.mp hMb with ⟨c, _, rfl⟩
      have hf1 : f (g c) = 1 := by
        rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hMn
        exact hMn.2.2
      have hle1 : (g c).rank ≤ 1 := by
        dsimp only [g]; rw [rankOneMatrix_def]; exact Matrix.rank_vecMulVec_le _ _
      have hr2 : (g c).rank = 2 := by by_contra hr; simp [f, hr] at hf1
      omega
    have hnum_sub : numer ⊆ denom \ bad := Finset.subset_sdiff.mpr
      ⟨fun M hM ↦ mem_hyperFilter.mpr (by
        rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hM
        exact hM.2.1), hbad_disj⟩
    have hbad_card : bad.card = 4 := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_prod, ZMod.card]
    have hle : numer.card ≤ 12 := by
      have hc := (Finset.card_le_card hnum_sub).trans_eq (Finset.card_sdiff_of_subset hbad_sub)
      rw [hdenom_card, hbad_card] at hc; exact hc
    change (numer.card : ℝ) / (denom.card : ℝ) ≤ 3 / 4
    rw [hdenom_card]
    have : (numer.card : ℝ) ≤ 12 := by exact_mod_cast hle
    linarith
  have hf_pr : IsLevelOnePseudorandom (3 / 4) f := by
    refine isLevelOnePseudorandom_iff.mpr ⟨fun j₀ x ↦ ?_, hpr2⟩
    simpa only [Finset.filter_congr_decidable] using hpr1 j₀ x
  let M₀ : Matrix (Fin 3) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  have hM₀ : f M₀ = 1 := by
    have hsub_det : (M₀.submatrix Fin.castSucc id).det ≠ 0 := by
      rw [Matrix.det_fin_two]; simp [M₀]
    have hr2 : M₀.rank = 2 := by
      refine le_antisymm (by simpa using M₀.rank_le_width) ?_
      have h1 := Matrix.rank_of_det_ne_zero hsub_det
      simp only [Fintype.card_fin] at h1
      exact h1.symm.le.trans (M₀.rank_submatrix_le Fin.castSucc id)
    simp [f, hr2]
  have hpos_E : 0 < bilinExpect f := by
    rw [bilinExpect_def]
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) ?_
    refine Finset.sum_pos' (fun M _ ↦ hf_bool.nonneg M)
      ⟨M₀, Finset.mem_univ _, by rw [hM₀]; norm_num⟩
  exact ⟨f, hf_bool, hf_inv, hf_pr, hpos_E, ⟨0, by simp [f]⟩,
    bilinear_level_one_l2_sq_le_sqrt (by norm_num) hf_bool hf_inv hf_pr⟩

/-- Separation witness showing that Boolean-valued functions need not be basis-invariant. -/
theorem exists_not_isBasisInvariant :
    ∃ f : Matrix (Fin 2) (Fin 2) (ZMod 2) → ℝ,
      IsBooleanValued f ∧ ¬ IsBasisInvariant f := by
  let f : Matrix (Fin 2) (Fin 2) (ZMod 2) → ℝ := fun M ↦ if M 0 0 = 1 then 1 else 0
  refine ⟨f, fun M ↦ by by_cases h : M 0 0 = 1 <;> simp [f, h], fun hinv ↦ ?_⟩
  let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let Bmat : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  have hdet : Bmat.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [Bmat]
  let B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Bmat hdet
  have heq := (isBasisInvariant_iff.mp hinv) M B
  have h1 : f M = 1 := by simp [f, M]
  have h00 : (M * B.val) 0 0 = 0 := by
    simp [Matrix.mul_apply, M, B, Bmat, Matrix.GeneralLinearGroup.mkOfDetNeZero, Fin.sum_univ_two]
  have h0 : f (M * B.val) = 0 := by simp [f, h00]
  linarith

/-- Separation witness showing that basis-invariant Boolean-valued functions need not be
$(1, 1/2)$-pseudorandom. -/
theorem exists_not_isLevelOnePseudorandom :
    ∃ f : Matrix (Fin 2) (Fin 2) (ZMod 2) → ℝ,
      IsBooleanValued f ∧ IsBasisInvariant f ∧ ¬ IsLevelOnePseudorandom (1 / 2) f := by
  let f : Matrix (Fin 2) (Fin 2) (ZMod 2) → ℝ := fun _ ↦ 1
  refine ⟨f, fun _ ↦ Or.inr rfl, isBasisInvariant_iff.mpr fun _ _ ↦ rfl, fun hpr ↦ ?_⟩
  have h := (isLevelOnePseudorandom_iff.mp hpr).1 0 0
  have hnum : (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦
      (∀ i, M i 0 = (0 : Fin 2 → ZMod 2) i) ∧ f M = 1) =
      (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦
      ∀ i, M i 0 = (0 : Fin 2 → ZMod 2) i) := by
    ext M; simp [f]
  have hcard : (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦
      ∀ i, M i 0 = (0 : Fin 2 → ZMod 2) i).card = 4 := by
    change (colFilter (0 : Fin 2) 0).card = 4
    rw [card_colFilter, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hc : Fintype.card {j : Fin 2 // j ≠ 0} = 1 := by decide
    rw [hc]; norm_num
  rw [hnum, hcard] at h; norm_num at h

end Witnesses

end BooleanFunction
