module

public import PaperLib.Combinatorics.OrthogonalArray.Strength
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Rao's Orthogonal-Polynomial Lower Bounds at Strengths Two and Three

Universal run-size lower bounds due to C. R. Rao (1947) for orthogonal arrays `A : R → C → α` at
strengths `2` and `3`, proved via linear independence of centered contrast and Walsh–Rademacher
`{+1, -1}` character systems on `R`:
1. **Strength-`2` bound**: `Fintype.card C * (Fintype.card α - 1) + 1 ≤ Fintype.card R`
   (`IsStrengthOA.rao_bound_two`, `ExistsOA.rao_bound_two`), guarded quotient bounds for
   `2 ≤ Fintype.card α`, binary Plackett–Burman bounds, higher-strength inheritance (`2 ≤ t`), and
   affine-plane / `OA(4, 3, 2, 2)` equality and guard-sharpness witnesses.
2. **Binary Walsh system and strength-`3` bound**: for `e : α ≃ Fin 2` and `c₀ : C`, the
   `2 * Fintype.card C` `{+1, -1}`-vectors `OrthogonalArray.raoBinaryVec K e c₀ A` (`1`, `χ c`, and
   `χ c₀ * χ c` for `c ≠ c₀`) have diagonal inner product `Fintype.card R`, off-diagonal inner
   product `0`, and linear independence over characteristic-zero domains, yielding
   `2 * Fintype.card C ≤ Fintype.card R` (`IsStrengthOA.rao_bound_three_binary`,
   `ExistsOA.rao_bound_three_binary`), attained by `OrthogonalArray.evenParityOAFinEight`.

## Main declarations

- `IsStrengthOA.rao_bound_two`, `IsStrengthOA.rao_bound_two_of_le`,
  `IsStrengthOA.card_cols_le_div_of_two`,
  `IsStrengthOA.card_cols_add_one_le_of_two_binary`, `ExistsOA.rao_bound_two`,
  `ExistsOA.degree_le_div_two`, `ExistsOA.degree_add_one_le_of_binary_two`.
- `OrthogonalArray.binaryChar`, `IsStrengthOA.sum_prod_binaryChar_eq_zero`,
  `OrthogonalArray.raoBinaryVec`, `OrthogonalArray.sum_raoBinaryVec_mul_self`,
  `IsStrengthOA.sum_raoBinaryVec_mul_eq_zero`,
  `IsStrengthOA.linearIndependent_raoBinaryVec`, `OrthogonalArray.natCard_raoBinaryIndex`.
- `IsStrengthOA.rao_bound_three_binary`,
  `IsStrengthOA.card_cols_le_div_two_of_three_binary`, `ExistsOA.rao_bound_three_binary`,
  `OrthogonalArray.evenParityOAFinEight`, `OrthogonalArray.isStrengthOA_evenParityOAFinEight`.

## References

* Fahim Rahim, Nicholas J. Cavenagh, *Row-column factorial designs with strength at least 2*,
  arXiv:2207.02397 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace OrthogonalArray

/-! ### Rao's strength-`2` lower bound -/

section StrengthTwoHelpers
variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α]

private def raoSym (eα : α ≃ Fin (Fintype.card α)) (s : Fin (Fintype.card α - 1)) : α :=
  eα.symm ⟨s.val + 1, by omega⟩

private lemma raoSym_injective (eα : α ≃ Fin (Fintype.card α)) :
    Function.Injective (raoSym eα) := fun _ _ h ↦
  Fin.ext (Nat.add_right_cancel (Fin.mk.inj (eα.symm.injective h)))

private lemma raoSym_ne_zero_sym (eα : α ≃ Fin (Fintype.card α)) (hα : 0 < Fintype.card α)
    (s : Fin (Fintype.card α - 1)) : eα.symm ⟨0, hα⟩ ≠ raoSym eα s := fun h ↦ by
  have h' := Fin.mk.inj (eα.symm.injective h); omega

variable [DecidableEq α]
private noncomputable def raoInd (A : R → C → α) (c : C) (u : α) (i : R) : ℝ :=
  if A i c = u then 1 else 0

private lemma mul_sum_raoInd {A : R → C → α} (hA1 : IsStrengthOA 1 A) (c : C) (u : α) :
    (Fintype.card α : ℝ) * ∑ i : R, raoInd A c u i = Fintype.card R := by
  have hsum : (∑ i : R, raoInd A c u i) =
      ((Finset.univ.filter (fun i : R ↦ A i c = u)).card : ℝ) := by simp [raoInd]
  rw [hsum]; exact_mod_cast (mul_comm _ _).trans (hA1.card_filter_col_mul_eq c u)

private lemma sq_mul_sum_raoInd_mul {A : R → C → α} (hA : IsStrengthOA 2 A) {c₁ c₂ : C}
    (hne : c₁ ≠ c₂) (u₁ u₂ : α) :
    (Fintype.card α : ℝ) ^ 2 * ∑ i : R, raoInd A c₁ u₁ i * raoInd A c₂ u₂ i = Fintype.card R := by
  have hmul : ∀ i : R, raoInd A c₁ u₁ i * raoInd A c₂ u₂ i =
      if A i c₁ = u₁ ∧ A i c₂ = u₂ then 1 else 0 := fun _ ↦ by
    simp only [raoInd]; split_ifs <;> simp_all
  have hsum : (∑ i : R, raoInd A c₁ u₁ i * raoInd A c₂ u₂ i) =
      ((Finset.univ.filter (fun i : R ↦ A i c₁ = u₁ ∧ A i c₂ = u₂)).card : ℝ) := by simp [hmul]
  rw [hsum]; exact_mod_cast (mul_comm _ _).trans (hA.card_filter_pair_mul_eq hne u₁ u₂)

private noncomputable def raoContrastVec (eα : α ≃ Fin (Fintype.card α)) (A : R → C → α) :
    Unit ⊕ (C × Fin (Fintype.card α - 1)) → R → ℝ
  | Sum.inl (), _ => 1
  | Sum.inr (c, s), i => (Fintype.card α : ℝ) * raoInd A c (raoSym eα s) i - 1

private lemma sum_raoContrastVec_inr {A : R → C → α} (hA1 : IsStrengthOA 1 A)
    (eα : α ≃ Fin (Fintype.card α)) (c : C) (s : Fin (Fintype.card α - 1)) :
    ∑ i : R, raoContrastVec eα A (Sum.inr (c, s)) i = 0 := by
  simp only [raoContrastVec, Finset.sum_sub_distrib, ← Finset.mul_sum,
    mul_sum_raoInd hA1 c (raoSym eα s), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sub_self]

private lemma sum_raoContrastVec_inr_mul_of_ne {A : R → C → α} (hA : IsStrengthOA 2 A)
    (eα : α ≃ Fin (Fintype.card α)) {c₁ c₂ : C} (hne : c₁ ≠ c₂)
    (s₁ s₂ : Fin (Fintype.card α - 1)) :
    ∑ i : R, raoContrastVec eα A (Sum.inr (c₁, s₁)) i *
      raoContrastVec eα A (Sum.inr (c₂, s₂)) i = 0 := by
  have hA1 : IsStrengthOA 1 A := hA.mono (by decide)
  have hexpand : ∀ i : R,
      raoContrastVec eα A (Sum.inr (c₁, s₁)) i * raoContrastVec eα A (Sum.inr (c₂, s₂)) i =
        (Fintype.card α : ℝ) ^ 2 * (raoInd A c₁ (raoSym eα s₁) i * raoInd A c₂ (raoSym eα s₂) i) -
          (Fintype.card α : ℝ) * raoInd A c₁ (raoSym eα s₁) i -
          (Fintype.card α : ℝ) * raoInd A c₂ (raoSym eα s₂) i + 1 := fun _ ↦ by
    simp only [raoContrastVec]; ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sq_mul_sum_raoInd_mul hA hne, mul_sum_raoInd hA1, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]; ring

private lemma linearIndependent_raoContrastVec {A : R → C → α} (hA : IsStrengthOA 2 A)
    (eα : α ≃ Fin (Fintype.card α)) : LinearIndependent ℝ (raoContrastVec eα A) := by
  classical
  have hA1 : IsStrengthOA 1 A := hA.mono (by decide)
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  let W : C → R → ℝ := fun c i ↦
    ∑ s : Fin (Fintype.card α - 1), g (Sum.inr (c, s)) * raoContrastVec eα A (Sum.inr (c, s)) i
  have hdecomp : ∀ i : R, g (Sum.inl ()) + ∑ c : C, W c i = 0 := fun i ↦ by
    have hi : (∑ b, g b • raoContrastVec eα A b) i = 0 := by rw [hg]; rfl
    rw [Finset.sum_apply, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type] at hi
    simpa [W, raoContrastVec, smul_eq_mul] using hi
  have hsumW : ∀ c : C, ∑ i : R, W c i = 0 := fun c ↦ by
    simp only [W]; rw [Finset.sum_comm]; simp [← Finset.mul_sum, sum_raoContrastVec_inr hA1 eα c]
  have hg_inl : g (Sum.inl ()) = 0 := by
    have htot : ∑ i : R, (g (Sum.inl ()) + ∑ c : C, W c i) = 0 := by simp [hdecomp]
    rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i c ↦ W c i)] at htot
    simp only [hsumW, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at htot
    exact (mul_eq_zero.mp htot).resolve_left (Nat.cast_ne_zero.mpr hA.card_rows_pos.ne')
  have hsumC : ∀ i : R, ∑ c : C, W c i = 0 := fun i ↦ by
    have hi := hdecomp i; rwa [hg_inl, zero_add] at hi
  have horthW : ∀ {c₁ c₂ : C}, c₁ ≠ c₂ → ∑ i : R, W c₁ i * W c₂ i = 0 := fun {c₁ c₂} hne ↦ by
    have hexp : ∀ i : R, W c₁ i * W c₂ i =
        ∑ s₁ : Fin (Fintype.card α - 1), ∑ s₂ : Fin (Fintype.card α - 1),
          (g (Sum.inr (c₁, s₁)) * g (Sum.inr (c₂, s₂))) *
            (raoContrastVec eα A (Sum.inr (c₁, s₁)) i *
              raoContrastVec eα A (Sum.inr (c₂, s₂)) i) := fun _ ↦ by
      dsimp only [W]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s₂ _ ↦ ?_
    rw [← Finset.mul_sum, sum_raoContrastVec_inr_mul_of_ne hA eα hne s₁ s₂, mul_zero]
  have hW_zero : ∀ (c₀ : C) (i : R), W c₀ i = 0 := fun c₀ i ↦ by
    have hsq : ∑ j : R, W c₀ j * W c₀ j = 0 := by
      calc ∑ j : R, W c₀ j * W c₀ j
          = ∑ c : C, ∑ j : R, W c₀ j * W c j :=
              (Finset.sum_eq_single c₀ (fun _ _ hne ↦ horthW hne.symm)
                (fun hc₀ ↦ (hc₀ (Finset.mem_univ c₀)).elim)).symm
        _ = ∑ j : R, W c₀ j * ∑ c : C, W c j := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
        _ = 0 := by simp [hsumC]
    exact mul_self_eq_zero.mp
      (((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (W c₀ j)).mp hsq) i
        (Finset.mem_univ i))
  have hsurj : ∀ (c₀ : C) (u : α), ∃ i : R, A i c₀ = u := fun c₀ u ↦ by
    obtain ⟨i, hi⟩ := hA1.surjective_subtuple
      ⟨fun _ ↦ c₀, fun x y _ ↦ Subsingleton.elim x y⟩ (fun _ ↦ u)
    exact ⟨i, congrFun hi 0⟩
  rintro (⟨⟩ | ⟨c₀, t⟩)
  · exact hg_inl
  · obtain ⟨i₀, hi₀⟩ := hsurj c₀ (eα.symm ⟨0, hA.card_sym_pos⟩)
    have hsum_g : ∑ s : Fin (Fintype.card α - 1), g (Sum.inr (c₀, s)) = 0 := by
      have eval0 := hW_zero c₀ i₀
      have hind0 : ∀ s : Fin (Fintype.card α - 1), raoInd A c₀ (raoSym eα s) i₀ = 0 := fun s ↦ by
        simp [raoInd, hi₀, raoSym_ne_zero_sym eα hA.card_sym_pos s]
      simpa [W, raoContrastVec, hind0] using eval0
    obtain ⟨it, hit⟩ := hsurj c₀ (raoSym eα t)
    have evalt := hW_zero c₀ it
    have hindt : ∀ s : Fin (Fintype.card α - 1), raoContrastVec eα A (Sum.inr (c₀, s)) it =
        (if s = t then (Fintype.card α : ℝ) else 0) - 1 := fun s ↦ by
      simp only [raoContrastVec, raoInd, hit, (raoSym_injective eα).eq_iff, eq_comm (a := t)]
      split_ifs <;> ring
    simp only [W, hindt, mul_sub, mul_one, Finset.sum_sub_distrib, hsum_g, sub_zero,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at evalt
    exact (mul_eq_zero.mp evalt).resolve_right (Nat.cast_ne_zero.mpr hA.card_sym_pos.ne')
end StrengthTwoHelpers

namespace IsStrengthOA
section StrengthTwo
variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α]
/-- **Rao's strength-`2` lower bound** (Plackett–Burman / Bose–Bush): every strength-`2` OA
`A : R → C → α` satisfies `Fintype.card C * (Fintype.card α - 1) + 1 ≤ Fintype.card R`. -/
theorem rao_bound_two {A : R → C → α} (hA : IsStrengthOA 2 A) :
    Fintype.card C * (Fintype.card α - 1) + 1 ≤ Fintype.card R := by
  classical
  have hcard := (linearIndependent_raoContrastVec hA (Fintype.equivFin α)).fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_unique,
    Fintype.card_prod, Fintype.card_fin] at hcard; omega

/-- Higher-strength inheritance of Rao's strength-`2` bound for any strength `t` with `2 ≤ t`. -/
theorem rao_bound_two_of_le {t : ℕ} {A : R → C → α} (hA : IsStrengthOA t A) (ht : 2 ≤ t) :
    Fintype.card C * (Fintype.card α - 1) + 1 ≤ Fintype.card R := (hA.mono ht).rao_bound_two

/-- Guarded quotient form of Rao's strength-`2` bound when `2 ≤ Fintype.card α`. -/
theorem card_cols_le_div_of_two {A : R → C → α} (hA : IsStrengthOA 2 A)
    (hq : 2 ≤ Fintype.card α) :
    Fintype.card C ≤ (Fintype.card R - 1) / (Fintype.card α - 1) := by
  have hrao := hA.rao_bound_two; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

/-- Binary Plackett–Burman specialization (`Fintype.card α = 2`): `|C| + 1 ≤ |R|`. -/
theorem card_cols_add_one_le_of_two_binary {A : R → C → α} (hA : IsStrengthOA 2 A)
    (hα : Fintype.card α = 2) : Fintype.card C + 1 ≤ Fintype.card R := by
  have hrao := hA.rao_bound_two; rw [hα] at hrao; simpa using hrao

/-- Subtracted binary Plackett–Burman specialization (`Fintype.card α = 2`): `|C| ≤ |R| - 1`. -/
theorem card_cols_le_sub_one_of_two_binary {A : R → C → α} (hA : IsStrengthOA 2 A)
    (hα : Fintype.card α = 2) : Fintype.card C ≤ Fintype.card R - 1 := by
  have h := hA.card_cols_add_one_le_of_two_binary hα; omega
end StrengthTwo
end IsStrengthOA

namespace ExistsOA
/-- Parameter form of Rao's strength-`2` bound: `ExistsOA N k q 2` implies `k * (q - 1) + 1 ≤ N`. -/
theorem rao_bound_two {N k q : ℕ} (h : ExistsOA N k q 2) : k * (q - 1) + 1 ≤ N := by
  obtain ⟨_, hA⟩ := h; simpa using hA.rao_bound_two

/-- Higher-strength inheritance of Rao's strength-`2` bound for `ExistsOA N k q t` (`2 ≤ t`). -/
theorem rao_bound_two_of_le {N k q t : ℕ} (ht : 2 ≤ t) (h : ExistsOA N k q t) :
    k * (q - 1) + 1 ≤ N := (h.mono_strength ht).rao_bound_two

/-- Guarded quotient form of Rao's strength-`2` bound for `ExistsOA N k q 2` when `2 ≤ q`. -/
theorem degree_le_div_two {N k q : ℕ} (h : ExistsOA N k q 2) (hq : 2 ≤ q) :
    k ≤ (N - 1) / (q - 1) := by
  obtain ⟨_, hA⟩ := h; simpa using hA.card_cols_le_div_of_two (by simpa using hq)

/-- Binary Plackett–Burman bound for `ExistsOA N k 2 2`: `k + 1 ≤ N`. -/
theorem degree_add_one_le_of_binary_two {N k : ℕ} (h : ExistsOA N k 2 2) : k + 1 ≤ N := by
  obtain ⟨_, hA⟩ := h; simpa using hA.card_cols_add_one_le_of_two_binary (by simp)

/-- Subtracted binary Plackett–Burman bound for `ExistsOA N k 2 2`: `k ≤ N - 1`. -/
theorem degree_le_sub_one_of_binary_two {N k : ℕ} (h : ExistsOA N k 2 2) : k ≤ N - 1 := by
  have h' := h.degree_add_one_le_of_binary_two; omega
end ExistsOA

/-! ### Binary Walsh character system and Rao's binary strength-`3` lower bound -/

section BinaryCharRing
variable (K : Type*) [Ring K] {R C α : Type*}
/-- The `{+1, -1}` column character `χ_c(i)` of `A : R → C → α` (`e : α ≃ Fin 2`) in `K`. -/
def binaryChar (e : α ≃ Fin 2) (A : R → C → α) (c : C) (i : R) : K :=
  if e (A i c) = 0 then 1 else -1

lemma binaryChar_def (e : α ≃ Fin 2) (A : R → C → α) (c : C) (i : R) :
    binaryChar K e A c i = if e (A i c) = 0 then 1 else -1 := rfl
section Eval
variable {K}
lemma binaryChar_eq_one_of_eq_zero {e : α ≃ Fin 2} {A : R → C → α} {c : C} {i : R}
    (h : e (A i c) = 0) : binaryChar K e A c i = 1 := by simp [binaryChar_def, h]

lemma binaryChar_eq_neg_one_of_eq_one {e : α ≃ Fin 2} {A : R → C → α} {c : C} {i : R}
    (h : e (A i c) = 1) : binaryChar K e A c i = -1 := by simp [binaryChar_def, h]

@[simp, grind =] lemma binaryChar_mul_self (e : α ≃ Fin 2) (A : R → C → α) (c : C) (i : R) :
    binaryChar K e A c i * binaryChar K e A c i = 1 := by rw [binaryChar_def]; split_ifs <;> simp

@[simp, grind =] lemma binaryChar_sq (e : α ≃ Fin 2) (A : R → C → α) (c : C) (i : R) :
    binaryChar K e A c i ^ 2 = 1 := by rw [sq, binaryChar_mul_self]

/-- At two runs agreeing in column `c`, the `{+1, -1}` characters multiply to `1`. -/
theorem binaryChar_mul_of_eq {e : α ≃ Fin 2} {A : R → C → α} {c : C} {i i' : R}
    (h : A i c = A i' c) : binaryChar K e A c i * binaryChar K e A c i' = 1 := by
  rw [binaryChar_def, binaryChar_def, h]; split_ifs <;> simp

/-- At two runs disagreeing in column `c`, the `{+1, -1}` characters multiply to `-1`. -/
theorem binaryChar_mul_of_ne {e : α ≃ Fin 2} {A : R → C → α} {c : C} {i i' : R}
    (h : A i c ≠ A i' c) : binaryChar K e A c i * binaryChar K e A c i' = -1 := by
  have he : e (A i c) ≠ e (A i' c) := fun heq ↦ h (e.injective heq)
  rw [binaryChar_def, binaryChar_def]
  generalize e (A i c) = b₁, e (A i' c) = b₂ at he ⊢; fin_cases b₁ <;> fin_cases b₂ <;> simp_all
end Eval

/-- Rao's `2 * |C|`-element `{+1, -1}` vector system `1`, `χ_c`, `χ_{c₀} * χ_c` (`c ≠ c₀`) on `R`
for `A : R → C → α` (`e : α ≃ Fin 2`) and base column `c₀ : C`. -/
def raoBinaryVec (e : α ≃ Fin 2) (c₀ : C) (A : R → C → α) :
    Unit ⊕ C ⊕ {c : C // c ≠ c₀} → R → K
  | Sum.inl (), _ => 1
  | Sum.inr (Sum.inl c), i => binaryChar K e A c i
  | Sum.inr (Sum.inr c), i => binaryChar K e A c₀ i * binaryChar K e A c.val i

lemma raoBinaryVec_def (e : α ≃ Fin 2) (c₀ : C) (A : R → C → α)
    (b : Unit ⊕ C ⊕ {c : C // c ≠ c₀}) (i : R) :
    raoBinaryVec K e c₀ A b i = match b with
      | Sum.inl () => 1 | Sum.inr (Sum.inl c) => binaryChar K e A c i
      | Sum.inr (Sum.inr c) => binaryChar K e A c₀ i * binaryChar K e A c.val i := by
  rcases b with ⟨⟩ | c | c <;> rfl

@[simp, grind =] lemma raoBinaryVec_inl (e : α ≃ Fin 2) (c₀ : C) (A : R → C → α)
    (u : Unit) (i : R) : raoBinaryVec K e c₀ A (Sum.inl u) i = 1 := rfl

@[simp, grind =] lemma raoBinaryVec_inr_inl (e : α ≃ Fin 2) (c₀ : C) (A : R → C → α)
    (c : C) (i : R) : raoBinaryVec K e c₀ A (Sum.inr (Sum.inl c)) i = binaryChar K e A c i := rfl

@[simp, grind =] lemma raoBinaryVec_inr_inr (e : α ≃ Fin 2) (c₀ : C) (A : R → C → α)
    (c : {c : C // c ≠ c₀}) (i : R) :
    raoBinaryVec K e c₀ A (Sum.inr (Sum.inr c)) i =
      binaryChar K e A c₀ i * binaryChar K e A c.val i := rfl
end BinaryCharRing

section RaoBinaryVecCommRing
variable (K : Type*) [CommRing K] {R C α : Type*}
@[simp, grind =] lemma raoBinaryVec_mul_self (e : α ≃ Fin 2) (c₀ : C) (A : R → C → α)
    (b : Unit ⊕ C ⊕ {c : C // c ≠ c₀}) (i : R) :
    raoBinaryVec K e c₀ A b i * raoBinaryVec K e c₀ A b i = 1 := by
  rcases b with ⟨⟩ | c | c
  · simp
  · simp
  · dsimp only [raoBinaryVec_inr_inr]
    rw [mul_mul_mul_comm, binaryChar_mul_self, binaryChar_mul_self, one_mul]

@[simp, grind =] lemma raoBinaryVec_sq (e : α ≃ Fin 2) (c₀ : C) (A : R → C → α)
    (b : Unit ⊕ C ⊕ {c : C // c ≠ c₀}) (i : R) :
    raoBinaryVec K e c₀ A b i ^ 2 = 1 := by rw [sq, raoBinaryVec_mul_self]

/-- Diagonal inner product: every vector in `raoBinaryVec K e c₀ A` has squared norm `|R|` in `K`.
-/
theorem sum_raoBinaryVec_mul_self [Fintype R] (e : α ≃ Fin 2) (c₀ : C) (A : R → C → α)
    (b : Unit ⊕ C ⊕ {c : C // c ≠ c₀}) :
    ∑ i : R, raoBinaryVec K e c₀ A b i * raoBinaryVec K e c₀ A b i = Fintype.card R := by simp
end RaoBinaryVecCommRing

/-- For finite `C` and `c₀ : C`, `Nat.card (Unit ⊕ C ⊕ {c : C // c ≠ c₀}) = 2 * Fintype.card C`. -/
theorem natCard_raoBinaryIndex {C : Type*} [Fintype C] (c₀ : C) :
    Nat.card (Unit ⊕ C ⊕ {c : C // c ≠ c₀}) = 2 * Fintype.card C := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unique, Fintype.card_sum,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq c₀]
  have hpos : 1 ≤ Fintype.card C := Fintype.card_pos_iff.mpr ⟨c₀⟩; omega

namespace IsStrengthOA
section BinaryCharOrthogonality
variable (K : Type*) [CommRing K] {R C α : Type*} [Fintype R] [Fintype C] [Fintype α]
/-- Walsh–Fourier orthogonality: in a binary orthogonal array `A` of positive strength `t ≠ 0`,
the product of `binaryChar` across any `t` distinct columns sums to `0` over `R`. -/
theorem sum_prod_binaryChar_eq_zero {t : ℕ} {A : R → C → α} (hA : IsStrengthOA t A)
    (ht : t ≠ 0) (e : α ≃ Fin 2) (emb : Fin t ↪ C) :
    ∑ i : R, ∏ j : Fin t, OrthogonalArray.binaryChar K e A (emb j) i = 0 := by
  let B : R → C → Fin 2 := fun i c ↦ e (A i c)
  have hB : IsStrengthOA t B := (isStrengthOA_comp_sym_equiv_iff e).mpr hA
  let φ : R → Fin t → Fin 2 := fun i j ↦ B i (emb j)
  rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ w : Fin t → Fin 2,
      (∑ i ∈ Finset.univ.filter (fun i : R ↦ φ i = w),
        ∏ j : Fin t, OrthogonalArray.binaryChar K e A (emb j) i) =
        (hB.index : K) * ∏ j : Fin t, (if w j = 0 then (1 : K) else -1) := fun w ↦ by
    have hval : ∀ i ∈ Finset.univ.filter (fun i : R ↦ φ i = w),
        (∏ j : Fin t, OrthogonalArray.binaryChar K e A (emb j) i) =
          ∏ j : Fin t, (if w j = 0 then (1 : K) else -1) := fun i hi ↦ by
      have hiw : ∀ j : Fin t, e (A i (emb j)) = w j := congrFun (Finset.mem_filter.mp hi).2
      exact Finset.prod_congr rfl fun j _ ↦ by rw [OrthogonalArray.binaryChar_def, hiw j]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]; congr 1
    have hcard : (Finset.univ.filter (fun i : R ↦ φ i = w)).card =
        OrthogonalArray.subtupleFiberCount B emb w := by
      rw [OrthogonalArray.subtupleFiberCount_eq_card_filter]; congr 1; ext i; simp [φ, funext_iff]
    rw [hcard, hB.subtupleFiberCount_eq_index]
  simp_rw [hfib, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin t) (b : Fin 2) ↦ if b = 0 then (1 : K) else -1)]
  have hzero : ∀ j : Fin t, (∑ b : Fin 2, if b = 0 then (1 : K) else -1) = 0 := fun _ ↦ by
    simp [Fin.sum_univ_two]
  rw [Finset.prod_congr rfl fun j _ ↦ hzero j, Finset.prod_const, Finset.card_fin, zero_pow ht,
    mul_zero]

/-- Single-column character balance at strength `1`: `∑ i : R, χ_c(i) = 0`. -/
theorem sum_binaryChar_eq_zero {A : R → C → α} (hA : IsStrengthOA 1 A)
    (e : α ≃ Fin 2) (c : C) : ∑ i : R, OrthogonalArray.binaryChar K e A c i = 0 := by
  have h0 := hA.sum_prod_binaryChar_eq_zero K (by decide) e
    ⟨fun _ ↦ c, fun x y _ ↦ Subsingleton.elim x y⟩
  simp_rw [Fin.prod_univ_one] at h0; exact h0

/-- Two-column character orthogonality at strength `2` for `c₁ ≠ c₂`. -/
theorem sum_binaryChar_mul_eq_zero {A : R → C → α} (hA : IsStrengthOA 2 A)
    (e : α ≃ Fin 2) {c₁ c₂ : C} (hne : c₁ ≠ c₂) :
    ∑ i : R, OrthogonalArray.binaryChar K e A c₁ i * OrthogonalArray.binaryChar K e A c₂ i = 0 := by
  have h0 := hA.sum_prod_binaryChar_eq_zero K (by decide) e
    ⟨![c₁, c₂], fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all⟩
  simp_rw [Fin.prod_univ_two] at h0; exact h0

/-- Three-column character orthogonality at strength `3` for pairwise distinct `c₁, c₂, c₃`. -/
theorem sum_binaryChar_mul_three_eq_zero {A : R → C → α} (hA : IsStrengthOA 3 A)
    (e : α ≃ Fin 2) {c₁ c₂ c₃ : C} (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃) :
    ∑ i : R, OrthogonalArray.binaryChar K e A c₁ i * OrthogonalArray.binaryChar K e A c₂ i *
      OrthogonalArray.binaryChar K e A c₃ i = 0 := by
  have h0 := hA.sum_prod_binaryChar_eq_zero K (by decide) e
    ⟨![c₁, c₂, c₃], fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all⟩
  simp_rw [Fin.prod_univ_three] at h0; exact h0

/-- Off-diagonal orthogonality of Rao's `2 * |C|` binary character system: in a strength-`3`
binary orthogonal array `A`, distinct indices `b₁ ≠ b₂` have inner product `0` in `K`. -/
theorem sum_raoBinaryVec_mul_eq_zero {A : R → C → α} (hA : IsStrengthOA 3 A)
    (e : α ≃ Fin 2) (c₀ : C) {b₁ b₂ : Unit ⊕ C ⊕ {c : C // c ≠ c₀}} (hne : b₁ ≠ b₂) :
    ∑ i : R, OrthogonalArray.raoBinaryVec K e c₀ A b₁ i *
      OrthogonalArray.raoBinaryVec K e c₀ A b₂ i = 0 := by
  classical
  have hA1 : IsStrengthOA 1 A := hA.mono (by decide)
  have hA2 : IsStrengthOA 2 A := hA.mono (by decide)
  have mixed : ∀ (c' : C) (c : {c : C // c ≠ c₀}),
      ∑ i : R, OrthogonalArray.binaryChar K e A c' i *
        (OrthogonalArray.binaryChar K e A c₀ i * OrthogonalArray.binaryChar K e A c.val i) = 0 := by
    intro c' ⟨c, hc⟩
    by_cases hc₀ : c' = c₀
    · subst hc₀
      have hsq : ∀ i : R, OrthogonalArray.binaryChar K e A c' i *
          (OrthogonalArray.binaryChar K e A c' i * OrthogonalArray.binaryChar K e A c i) =
          OrthogonalArray.binaryChar K e A c i := fun _ ↦ by rw [← mul_assoc]; simp
      simp_rw [hsq]; exact hA1.sum_binaryChar_eq_zero K e c
    · by_cases hcc : c' = c
      · subst hcc
        have hsq : ∀ i : R, OrthogonalArray.binaryChar K e A c' i *
            (OrthogonalArray.binaryChar K e A c₀ i * OrthogonalArray.binaryChar K e A c' i) =
            OrthogonalArray.binaryChar K e A c₀ i := fun _ ↦ by
          rw [mul_left_comm, OrthogonalArray.binaryChar_mul_self, mul_one]
        simp_rw [hsq]; exact hA1.sum_binaryChar_eq_zero K e c₀
      · simpa [mul_assoc] using hA.sum_binaryChar_mul_three_eq_zero K e hc₀ hcc hc.symm
  rcases b₁ with ⟨⟩ | c₁ | c₁ <;> rcases b₂ with ⟨⟩ | c₂ | c₂
  · exact (hne rfl).elim
  · simpa using hA1.sum_binaryChar_eq_zero K e c₂
  · simpa using hA2.sum_binaryChar_mul_eq_zero K e c₂.property.symm
  · simpa using hA1.sum_binaryChar_eq_zero K e c₁
  · exact hA2.sum_binaryChar_mul_eq_zero K e (fun h ↦ hne (by rw [h]))
  · exact mixed c₁ c₂
  · simpa using hA2.sum_binaryChar_mul_eq_zero K e c₁.property.symm
  · simp_rw [mul_comm (OrthogonalArray.raoBinaryVec K e c₀ A (Sum.inr (Sum.inr c₁)) _)]
    exact mixed c₂ c₁
  · have hc : c₁.val ≠ c₂.val := fun h ↦ hne (by rw [Subtype.ext h])
    have hcancel : ∀ i : R,
        (OrthogonalArray.binaryChar K e A c₀ i * OrthogonalArray.binaryChar K e A c₁.val i) *
          (OrthogonalArray.binaryChar K e A c₀ i * OrthogonalArray.binaryChar K e A c₂.val i) =
        OrthogonalArray.binaryChar K e A c₁.val i * OrthogonalArray.binaryChar K e A c₂.val i :=
      fun _ ↦ by rw [mul_mul_mul_comm, OrthogonalArray.binaryChar_mul_self, one_mul]
    simp_rw [OrthogonalArray.raoBinaryVec_inr_inr, hcancel]
    exact hA2.sum_binaryChar_mul_eq_zero K e hc

/-- Pairwise orthogonality of Rao's `2 * |C|` `{+1, -1}` character system over `K`. -/
theorem pairwise_orthogonal_raoBinaryVec {A : R → C → α} (hA : IsStrengthOA 3 A)
    (e : α ≃ Fin 2) (c₀ : C) :
    Pairwise fun b₁ b₂ ↦
      ∑ i : R, OrthogonalArray.raoBinaryVec K e c₀ A b₁ i *
        OrthogonalArray.raoBinaryVec K e c₀ A b₂ i = 0 :=
  fun _ _ hne ↦ hA.sum_raoBinaryVec_mul_eq_zero K e c₀ hne
end BinaryCharOrthogonality

/-- Over any characteristic-zero integral domain `K` (such as `ℤ`, `ℚ`, or `ℝ`), Rao's `2 * |C|`
binary character vectors `OrthogonalArray.raoBinaryVec K e c₀ A` of a strength-`3` binary
orthogonal array are `K`-linearly independent in `R → K`. -/
theorem linearIndependent_raoBinaryVec (K : Type*) [CommRing K] [IsDomain K] [CharZero K]
    {R C α : Type*} [Fintype R] [Fintype C] [Fintype α] {A : R → C → α}
    (hA : IsStrengthOA 3 A) (e : α ≃ Fin 2) (c₀ : C) :
    LinearIndependent K (OrthogonalArray.raoBinaryVec K e c₀ A) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg b₀ ↦ ?_
  have hpair : ∑ i : R, (∑ b, g b • OrthogonalArray.raoBinaryVec K e c₀ A b) i *
      OrthogonalArray.raoBinaryVec K e c₀ A b₀ i = 0 := by rw [hg]; simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at hpair
  rw [Finset.sum_comm] at hpair; simp_rw [mul_assoc, ← Finset.mul_sum] at hpair
  rw [Finset.sum_eq_single b₀
    (fun b _ hne ↦ by rw [hA.sum_raoBinaryVec_mul_eq_zero K e c₀ hne, mul_zero])
    (fun hb₀ ↦ (hb₀ (Finset.mem_univ b₀)).elim),
    OrthogonalArray.sum_raoBinaryVec_mul_self] at hpair
  exact (mul_eq_zero.mp hpair).resolve_right (Nat.cast_ne_zero.mpr hA.card_rows_pos.ne')

section StrengthThreeBinary
variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α]
/-- **Rao's binary strength-`3` lower bound**: every binary orthogonal array `A : R → C → α`
(`Fintype.card α = 2`) of strength `3` satisfies `2 * Fintype.card C ≤ Fintype.card R`. -/
theorem rao_bound_three_binary {A : R → C → α} (hA : IsStrengthOA 3 A)
    (hα : Fintype.card α = 2) : 2 * Fintype.card C ≤ Fintype.card R := by
  classical
  let e : α ≃ Fin 2 := Fintype.equivFinOfCardEq hα
  obtain ⟨c₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card C by have := hA.le_card_cols; omega)
  have hcard := (hA.linearIndependent_raoBinaryVec ℝ e c₀).fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    OrthogonalArray.natCard_raoBinaryIndex c₀] at hcard

/-- Quotient form of Rao's binary strength-`3` bound (`|α| = 2`): `|C| ≤ |R| / 2`. -/
theorem card_cols_le_div_two_of_three_binary {A : R → C → α} (hA : IsStrengthOA 3 A)
    (hα : Fintype.card α = 2) : Fintype.card C ≤ Fintype.card R / 2 := by
  have h := hA.rao_bound_three_binary hα; omega

/-- Higher-strength inheritance of Rao's binary strength-`3` bound for `3 ≤ t`. -/
theorem rao_bound_three_binary_of_le {t : ℕ} {A : R → C → α} (hA : IsStrengthOA t A)
    (ht : 3 ≤ t) (hα : Fintype.card α = 2) : 2 * Fintype.card C ≤ Fintype.card R :=
  (hA.mono ht).rao_bound_three_binary hα

/-- For `2 ≤ Fintype.card α`, any strength-`3` OA satisfies `2 * Fintype.card C ≤ Fintype.card R`.
-/
theorem two_mul_card_cols_le_of_three {A : R → C → α} (hA : IsStrengthOA 3 A)
    (hq : 2 ≤ Fintype.card α) : 2 * Fintype.card C ≤ Fintype.card R := by
  rcases eq_or_lt_of_le hq with hα2 | hα3
  · exact hA.rao_bound_three_binary hα2.symm
  · have h2 := hA.rao_bound_two_of_le (by decide : 2 ≤ 3)
    have hmul : 2 * Fintype.card C ≤ Fintype.card C * (Fintype.card α - 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    omega
end StrengthThreeBinary
end IsStrengthOA

namespace ExistsOA
/-- Parameter form of Rao's binary strength-`3` bound: `ExistsOA N k 2 3` implies `2 * k ≤ N`. -/
theorem rao_bound_three_binary {N k : ℕ} (h : ExistsOA N k 2 3) : 2 * k ≤ N := by
  obtain ⟨_, hA⟩ := h; simpa using hA.rao_bound_three_binary (by simp)

/-- Quotient form of Rao's binary strength-`3` bound: `ExistsOA N k 2 3` implies `k ≤ N / 2`. -/
theorem degree_le_div_two_of_binary_three {N k : ℕ} (h : ExistsOA N k 2 3) : k ≤ N / 2 := by
  have h' := h.rao_bound_three_binary; omega

/-- Higher-strength inheritance of Rao's binary strength-`3` bound for `ExistsOA N k 2 t` (`3 ≤ t`).
-/
theorem rao_bound_three_binary_of_le {N k t : ℕ} (ht : 3 ≤ t) (h : ExistsOA N k 2 t) :
    2 * k ≤ N := (h.mono_strength ht).rao_bound_three_binary
end ExistsOA

/-! ### Equality witnesses and hypothesis-sharpness counterexamples -/

/-- `evenParityOAFinFour` (`OA(4, 3, 2, 2)`) attains equality `3 * (2 - 1) + 1 = 4`. -/
theorem rao_bound_two_eq_evenParityOAFinFour :
    IsStrengthOA 2 evenParityOAFinFour ∧
      Fintype.card (Fin 3) * (Fintype.card (Fin 2) - 1) + 1 = Fintype.card (Fin 4) :=
  ⟨isStrengthOA_evenParityOAFinFour, by decide⟩

/-- `evenParityOAFinFour` (`OA(4, 3, 2, 2)`) violates `2 * |C| ≤ |R|`. -/
theorem not_two_mul_card_cols_le_evenParityOAFinFour :
    IsStrengthOA 2 evenParityOAFinFour ∧
      ¬ 2 * Fintype.card (Fin 3) ≤ Fintype.card (Fin 4) :=
  ⟨isStrengthOA_evenParityOAFinFour, by decide⟩

/-- The `8 × 4` binary even-parity orthogonal array `(b₀, b₁, b₂, b₀ + b₁ + b₂)` on `Fin 8`. -/
def evenParityOAFinEight (i : Fin 8) : Fin 4 → Fin 2
  | 0 => ⟨i.val / 4, by omega⟩ | 1 => ⟨(i.val / 2) % 2, by omega⟩ | 2 => ⟨i.val % 2, by omega⟩
  | 3 => ⟨i.val / 4, by omega⟩ + ⟨(i.val / 2) % 2, by omega⟩ + ⟨i.val % 2, by omega⟩

lemma evenParityOAFinEight_def (i : Fin 8) (c : Fin 4) :
    evenParityOAFinEight i c = match c with
      | 0 => ⟨i.val / 4, by omega⟩ | 1 => ⟨(i.val / 2) % 2, by omega⟩ | 2 => ⟨i.val % 2, by omega⟩
      | 3 => ⟨i.val / 4, by omega⟩ + ⟨(i.val / 2) % 2, by omega⟩ + ⟨i.val % 2, by omega⟩ := rfl

/-- `evenParityOAFinEight` is an `OA(8, 4, 2, 3)`, attaining `2 * 4 = 8` at strength `3`. -/
theorem isStrengthOA_evenParityOAFinEight : IsStrengthOA 3 evenParityOAFinEight := by
  let rowMap : Fin 8 → {x : Fin 4 → Fin 2 // ∑ c : Fin 4, x c = 0} :=
    fun i ↦ ⟨evenParityOAFinEight i, by fin_cases i <;> decide⟩
  have hrow_inj : Function.Injective rowMap := by intro i j h; revert i j; decide
  let σ : Fin 8 ≃ {x : Fin 4 → Fin 2 // ∑ c : Fin 4, x c = 0} := Equiv.ofBijective rowMap
    ((Fintype.bijective_iff_injective_and_card rowMap).mpr ⟨hrow_inj, by decide⟩)
  refine ⟨by decide, by decide, by decide, fun e w ↦ ?_⟩
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (Finset.univ.map e).card < (Finset.univ : Finset (Fin 4)).card by simp)
  have hne : ∀ j : Fin 3, e j ≠ c₀ := fun j hj ↦
    hc₀ (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, hj⟩)
  let f : Option (Fin 3) → Fin 4 := fun o ↦ o.elim c₀ e
  have hf_inj : Function.Injective f := by
    rintro (_ | j₁) (_ | j₂) h
    exacts [rfl, (hne j₂ h.symm).elim, (hne j₁ h).elim, congrArg some (e.injective h)]
  let τ : Option (Fin 3) ≃ Fin 4 := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
  have hτ_some : ∀ j : Fin 3, τ (some j) = e j := fun _ ↦ rfl
  let x₀ : Fin 4 → Fin 2 := fun c ↦ match τ.symm c with | none => -∑ j, w j | some j => w j
  have hx₀_e : ∀ j : Fin 3, x₀ (e j) = w j := fun j ↦ by simp [x₀, ← hτ_some, τ.symm_apply_apply]
  have hx₀_sum : ∑ c : Fin 4, x₀ c = 0 := by
    rw [← Equiv.sum_comp τ, Fintype.sum_option]
    have hx₀_c₀ : x₀ (τ none) = -∑ j : Fin 3, w j := by simp [x₀]
    rw [hx₀_c₀]; simp [hτ_some, hx₀_e]
  have htr := subtupleFiberCount_comp_row_equiv
    (fun (x : {x : Fin 4 → Fin 2 // ∑ c : Fin 4, x c = 0}) c ↦ x.val c) σ e w
  change subtupleFiberCount evenParityOAFinEight e w * Fintype.card (Fin 2) ^ 3 =
    Fintype.card (Fin 8)
  have hEq : (fun i c ↦ (σ i).val c) = evenParityOAFinEight := rfl
  rw [← hEq, htr, subtupleFiberCount_def]
  have hne_fib : Nonempty {x : {x : Fin 4 → Fin 2 // ∑ c : Fin 4, x c = 0} //
      ∀ j : Fin 3, x.val (e j) = w j} := ⟨⟨⟨x₀, hx₀_sum⟩, hx₀_e⟩⟩
  have hsub_fib : Subsingleton {x : {x : Fin 4 → Fin 2 // ∑ c : Fin 4, x c = 0} //
      ∀ j : Fin 3, x.val (e j) = w j} := ⟨by
    rintro ⟨y₁, hw₁⟩ ⟨y₂, hw₂⟩
    refine Subtype.ext (Subtype.ext (funext fun c ↦ ?_))
    obtain ⟨o, rfl⟩ := τ.surjective c
    cases o with
    | some j => rw [hτ_some, hw₁ j, hw₂ j]
    | none =>
      have hy₁ := y₁.property; have hy₂ := y₂.property
      rw [← Equiv.sum_comp τ, Fintype.sum_option] at hy₁ hy₂
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [hτ_some, hw₁ j]] at hy₁
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [hτ_some, hw₂ j]] at hy₂
      exact (eq_neg_of_add_eq_zero_left hy₁).trans (eq_neg_of_add_eq_zero_left hy₂).symm⟩
  rw [Nat.card_unique]; decide

section SharpnessWitnesses
/-- Every finite field `K` (`q = |K|`) yields `ExistsOA (q ^ 2) (q + 1) q 2` saturating
`(q + 1) * (q - 1) + 1 = q ^ 2` in Rao's strength-`2` bound. -/
theorem rao_bound_two_eq_of_field (K : Type*) [Field K] [Fintype K] :
    ExistsOA (Fintype.card K ^ 2) (Fintype.card K + 1) (Fintype.card K) 2 ∧
      (Fintype.card K + 1) * (Fintype.card K - 1) + 1 = Fintype.card K ^ 2 := by
  refine ⟨existsOA_sq_succ_of_field K, ?_⟩
  have htwo : 2 ≤ Fintype.card K := Fintype.one_lt_card
  zify [htwo.trans' (by decide : 1 ≤ 2)]; ring

/-- Existence of `OA(8, 4, 2, 3)` saturating `2 * 4 = 8` in Rao's binary strength-`3` bound. -/
theorem existsOA_eight_four_two_three : ExistsOA 8 4 2 3 ∧ 2 * 4 = 8 :=
  ⟨⟨evenParityOAFinEight, isStrengthOA_evenParityOAFinEight⟩, rfl⟩

/-- Sharpness of `2 ≤ q` in `ExistsOA.degree_le_div_two` (`ExistsOA 1 2 1 2`, `¬ 2 ≤ 0 / 0`). -/
theorem existsOA_one_two_one_two_not_le_div : ExistsOA 1 2 1 2 ∧ ¬ (2 : ℕ) ≤ (1 - 1) / (1 - 1) :=
  ⟨existsOA_levels_one (by decide) (by decide), by decide⟩

/-- Sharpness of strength `2` in `ExistsOA.rao_bound_two` (`ExistsOA 2 3 2 1`, `¬ 4 ≤ 2`). -/
theorem existsOA_two_three_two_one_not_rao_bound_two :
    ExistsOA 2 3 2 1 ∧ ¬ 3 * (2 - 1) + 1 ≤ 2 := by
  refine ⟨⟨fun i _ ↦ i, ⟨by decide, by decide, by decide, fun e w ↦ ?_⟩⟩, by decide⟩
  rw [subtupleFiberCount_eq_card_filter]
  have hfin : (Finset.univ.filter (fun i : Fin 2 ↦ ∀ j : Fin 1, i = w j)) = {w 0} := by
    ext i; simp [Fin.forall_fin_one]
  rw [hfin, Finset.card_singleton]; decide

/-- Sharpness of `2 ≤ |α|` in `IsStrengthOA.two_mul_card_cols_le_of_three` (`q = 1`). -/
theorem existsOA_one_three_one_three_not_two_mul_le : ExistsOA 1 3 1 3 ∧ ¬ 2 * 3 ≤ 1 :=
  ⟨existsOA_levels_one (by decide) (by decide), by decide⟩
end SharpnessWitnesses

end OrthogonalArray
