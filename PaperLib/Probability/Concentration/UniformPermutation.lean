/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic

import Mathlib.GroupTheory.Perm.Fin
import PaperLib.Probability.Concentration.UniformSubset

/-!
# Swap-Lipschitz Azuma–Hoeffding Concentration on Uniform Permutations

This module proves finite-sample sub-Gaussian moment-generating bounds and exponential
Azuma–Hoeffding tail inequalities for swap-Lipschitz real observables on finite symmetric groups
`Equiv.Perm α` under `Equiv.Perm.uniformMeasure α`, unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Permutation swap-Lipschitz observables (`ProbabilityTheory.IsPermSwapLipschitz`)**:
   a function `h : Equiv.Perm α → ℝ` is `c`-swap-Lipschitz if `|h (π * Equiv.swap i j) - h π| ≤ c`
   for all `π : Equiv.Perm α` and `i j : α`, with algebraic closure lemmas, left-swap equivalence
   (`isPermSwapLipschitz_iff_swap_mul`), and bijection transport (`IsPermSwapLipschitz.permCongr`,
   `isPermSwapLipschitz_permCongr_iff`).
2. **Coordinate-peeling sub-Gaussian MGF bound (`IsPermSwapLipschitz.perm_mgf_le`)**:
   via `Equiv.Perm.decomposeFin` and transposition coupling between fibers `{π | π 0 = p}`,
   `(∑ π : Equiv.Perm α, exp (t * (h π - μ))) / (|α|! : ℝ) ≤ exp (t ^ 2 * |α| * c ^ 2 / 8)`.
3. **One-sided and two-sided Azuma–Hoeffding inequalities on `Equiv.Perm.uniformMeasure α`**:
   `ProbabilityTheory.perm_azuma_hoeffding_upper`, `ProbabilityTheory.perm_azuma_hoeffding`,
   and the finite-set ratio forms `perm_finset_azuma_hoeffding_upper` and
   `perm_finset_azuma_hoeffding`.
4. **Nontrivial witnesses**: fixed-point count on `Equiv.Perm (Fin 3)` giving a positive
   `2`-swap-Lipschitz witness with explicit mean/tail evaluation and a `1`-swap-Lipschitz
   refutation.

## Main definitions

* `ProbabilityTheory.IsPermSwapLipschitz`: the `c`-swap-Lipschitz predicate for real observables
  on `Equiv.Perm α`.

## Main results

* `ProbabilityTheory.isPermSwapLipschitz_iff_swap_mul`,
  `ProbabilityTheory.IsPermSwapLipschitz.permCongr`,
  `ProbabilityTheory.isPermSwapLipschitz_permCongr_iff`: left-swap equivalence and relabelling
  invariance.
* `ProbabilityTheory.IsPermSwapLipschitz.perm_mgf_le`: sub-Gaussian moment-generating function
  bound on `Equiv.Perm α`.
* `ProbabilityTheory.perm_finset_azuma_hoeffding_upper`,
  `ProbabilityTheory.perm_finset_azuma_hoeffding`,
  `ProbabilityTheory.perm_azuma_hoeffding_upper`,
  `ProbabilityTheory.perm_azuma_hoeffding`: one-sided and two-sided Azuma–Hoeffding tail
  inequalities on uniform permutations.
* `ProbabilityTheory.exists_isPermSwapLipschitz_nontrivial`,
  `ProbabilityTheory.exists_not_isPermSwapLipschitz_nontrivial`: positive and negative separation
  witnesses on `Equiv.Perm (Fin 3)`.

## References

* C. McDiarmid, *On the method of bounded differences*, in *Surveys in Combinatorics, 1989*,
  London Mathematical Society Lecture Note Series, vol. 141, Cambridge University Press, 1989,
  pp. 148–188, `doi:10.1017/cbo9781107359949.008`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`.
* D. P. Dubhashi and A. Panconesi, *Concentration of Measure for the Analysis of Randomized
  Algorithms*, Cambridge University Press, 2009, `doi:10.1017/cbo9780511581274`.
* Andrzej Dudek, Jarosław Grytczuk, Andrzej Ruciński, *Largest bipartite sub-matchings of a
  random ordered matching or a problem with socks*, arXiv:2402.02223 (2024) (source licensed
  under CC BY 4.0).

## Tags

probability, concentration inequality, Azuma-Hoeffding, McDiarmid, random permutation,
symmetric group
-/

public section

open Finset MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Permutation Swap-Lipschitz Predicate and Algebraic Closure -/

section PermSwapLipschitz

variable {α : Type*} [DecidableEq α]

/-- A real-valued function `h` on `Equiv.Perm α` is **`c`-swap-Lipschitz** if swapping any two
inputs `i` and `j` changes `h π` by at most `c`. -/
@[expose]
def IsPermSwapLipschitz (c : ℝ) (h : Equiv.Perm α → ℝ) : Prop :=
  ∀ (π : Equiv.Perm α) (i j : α), |h (π * Equiv.swap i j) - h π| ≤ c

/-- Definitional unfolding of `ProbabilityTheory.IsPermSwapLipschitz`. -/
lemma isPermSwapLipschitz_def (c : ℝ) (h : Equiv.Perm α → ℝ) :
    IsPermSwapLipschitz c h =
      (∀ (π : Equiv.Perm α) (i j : α), |h (π * Equiv.swap i j) - h π| ≤ c) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsPermSwapLipschitz`. -/
@[simp, grind =]
lemma isPermSwapLipschitz_iff {c : ℝ} {h : Equiv.Perm α → ℝ} :
    IsPermSwapLipschitz c h ↔
      ∀ (π : Equiv.Perm α) (i j : α), |h (π * Equiv.swap i j) - h π| ≤ c :=
  Iff.rfl

/-- Left multiplication and right multiplication by transpositions induce the same swap-Lipschitz
condition on `Equiv.Perm α`. -/
lemma isPermSwapLipschitz_iff_swap_mul {c : ℝ} {h : Equiv.Perm α → ℝ} :
    IsPermSwapLipschitz c h ↔
      ∀ (π : Equiv.Perm α) (u v : α), |h (Equiv.swap u v * π) - h π| ≤ c := by
  refine ⟨fun hL π u v ↦ ?_, fun hL π i j ↦ ?_⟩
  · rw [Equiv.swap_mul_eq_mul_swap]
    exact hL π (π⁻¹ u) (π⁻¹ v)
  · rw [Equiv.mul_swap_eq_swap_mul]
    exact hL π (π i) (π j)

/-- Monotonicity of `IsPermSwapLipschitz` in the Lipschitz constant. -/
lemma IsPermSwapLipschitz.mono {c c' : ℝ} {h : Equiv.Perm α → ℝ}
    (hh : IsPermSwapLipschitz c h) (hcc' : c ≤ c') : IsPermSwapLipschitz c' h :=
  fun π i j ↦ (hh π i j).trans hcc'

/-- Negation preserves `IsPermSwapLipschitz` with the same constant. -/
lemma IsPermSwapLipschitz.neg {c : ℝ} {h : Equiv.Perm α → ℝ}
    (hh : IsPermSwapLipschitz c h) : IsPermSwapLipschitz c (fun π ↦ -h π) := fun π i j ↦ by
  rw [show -h (π * Equiv.swap i j) - -h π = -(h (π * Equiv.swap i j) - h π) by ring, abs_neg]
  exact hh π i j

/-- Scalar multiplication scales the swap-Lipschitz constant by `|a|`. -/
lemma IsPermSwapLipschitz.const_mul {c : ℝ} {h : Equiv.Perm α → ℝ}
    (hh : IsPermSwapLipschitz c h) (a : ℝ) :
    IsPermSwapLipschitz (|a| * c) (fun π ↦ a * h π) := fun π i j ↦ by
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hh π i j) (abs_nonneg a)

/-- Pointwise addition adds swap-Lipschitz constants. -/
lemma IsPermSwapLipschitz.add {c₁ c₂ : ℝ} {h₁ h₂ : Equiv.Perm α → ℝ}
    (hh₁ : IsPermSwapLipschitz c₁ h₁) (hh₂ : IsPermSwapLipschitz c₂ h₂) :
    IsPermSwapLipschitz (c₁ + c₂) (fun π ↦ h₁ π + h₂ π) := fun π i j ↦ by
  rw [show h₁ (π * Equiv.swap i j) + h₂ (π * Equiv.swap i j) - (h₁ π + h₂ π) =
    (h₁ (π * Equiv.swap i j) - h₁ π) + (h₂ (π * Equiv.swap i j) - h₂ π) by ring]
  exact (abs_add_le _ _).trans (add_le_add (hh₁ π i j) (hh₂ π i j))

/-- On any nonempty type `α`, every swap-Lipschitz constant on `Equiv.Perm α` is nonnegative. -/
lemma IsPermSwapLipschitz.nonneg [Nonempty α] {c : ℝ} {h : Equiv.Perm α → ℝ}
    (hh : IsPermSwapLipschitz c h) : 0 ≤ c := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact (abs_nonneg _).trans (hh 1 a a)

/-- Conjugating by an equivalence `e : α ≃ β` preserves `IsPermSwapLipschitz`. -/
lemma IsPermSwapLipschitz.permCongr {β : Type*} [DecidableEq β] (e : α ≃ β) {c : ℝ}
    {h : Equiv.Perm α → ℝ} (hh : IsPermSwapLipschitz c h) :
    IsPermSwapLipschitz c (fun τ : Equiv.Perm β ↦ h (e.symm.permCongr τ)) := by
  intro τ i j
  have hswap : e.symm.permCongr (Equiv.swap i j) = Equiv.swap (e.symm i) (e.symm j) := by
    ext x
    simp [Equiv.permCongr_apply, Equiv.swap_apply_def, ← e.eq_symm_apply, apply_ite e.symm]
  dsimp only
  rw [Equiv.permCongr_mul, hswap]
  exact hh (e.symm.permCongr τ) (e.symm i) (e.symm j)

/-- Conjugation by an equivalence `e : α ≃ β` preserves and reflects `IsPermSwapLipschitz`. -/
lemma isPermSwapLipschitz_permCongr_iff {β : Type*} [DecidableEq β] (e : α ≃ β) {c : ℝ}
    {h : Equiv.Perm α → ℝ} :
    IsPermSwapLipschitz c (fun τ : Equiv.Perm β ↦ h (e.symm.permCongr τ)) ↔
      IsPermSwapLipschitz c h := by
  refine ⟨fun h' ↦ ?_, fun hh ↦ hh.permCongr e⟩
  have hback := h'.permCongr e.symm
  convert hback using 1
  ext π
  simp [← Equiv.permCongr_symm]

end PermSwapLipschitz

/-! ### 2. Sub-Gaussian MGF Bound via Coordinate Peeling -/

section PermPeeling

private lemma decomposeFin_fst_eq {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    (Equiv.Perm.decomposeFin π).1 = π 0 :=
  calc
    (Equiv.Perm.decomposeFin π).1
      = Equiv.Perm.decomposeFin.symm (Equiv.Perm.decomposeFin π) 0 :=
        (Equiv.Perm.decomposeFin_symm_apply_zero _ _).symm
    _ = π 0 := by rw [Equiv.Perm.decomposeFin.symm_apply_apply]

private lemma decomposeFin_symm_mul_swap_succ {m : ℕ} (p : Fin (m + 1))
    (e : Equiv.Perm (Fin m)) (i j : Fin m) :
    Equiv.Perm.decomposeFin.symm (p, e * Equiv.swap i j) =
      Equiv.Perm.decomposeFin.symm (p, e) * Equiv.swap i.succ j.succ := by
  ext x
  refine Fin.cases ?_ (fun y ↦ ?_) x
  · have h0 : Equiv.swap i.succ j.succ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm
    simp [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.mul_apply, h0]
  · have hswap : Equiv.swap i.succ j.succ y.succ = (Equiv.swap i j y).succ := by
      by_cases hyi : y = i
      · subst hyi
        simp
      · by_cases hyj : y = j
        · subst hyj
          simp
        · simp [Equiv.swap_apply_of_ne_of_ne hyi hyj,
            Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hyi)
              ((Fin.succ_injective _).ne hyj)]
    simp [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.Perm.mul_apply, hswap]

private noncomputable def fiberSwap {m : ℕ} (p q : Fin (m + 1)) (e : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin m) :=
  (Equiv.Perm.decomposeFin (Equiv.swap p q * Equiv.Perm.decomposeFin.symm (p, e))).2

private lemma decomposeFin_symm_fiberSwap {m : ℕ} (p q : Fin (m + 1)) (e : Equiv.Perm (Fin m)) :
    Equiv.Perm.decomposeFin.symm (q, fiberSwap p q e) =
      Equiv.swap p q * Equiv.Perm.decomposeFin.symm (p, e) := by
  set π : Equiv.Perm (Fin (m + 1)) := Equiv.swap p q * Equiv.Perm.decomposeFin.symm (p, e)
  have h1 : (Equiv.Perm.decomposeFin π).1 = q := by
    rw [decomposeFin_fst_eq]
    simp [π]
  have hpair : (q, fiberSwap p q e) = Equiv.Perm.decomposeFin π := by
    ext <;> simp [h1, fiberSwap, π]
  rw [hpair, Equiv.Perm.decomposeFin.symm_apply_apply]

private lemma fiberSwap_involutive {m : ℕ} (p q : Fin (m + 1)) (e : Equiv.Perm (Fin m)) :
    fiberSwap q p (fiberSwap p q e) = e := by
  have h := congrArg Equiv.Perm.decomposeFin
    (by
      rw [decomposeFin_symm_fiberSwap q p (fiberSwap p q e), decomposeFin_symm_fiberSwap p q e,
        ← mul_assoc, Equiv.swap_comm p q, Equiv.swap_mul_self, one_mul] :
      Equiv.Perm.decomposeFin.symm (p, fiberSwap q p (fiberSwap p q e)) =
        Equiv.Perm.decomposeFin.symm (p, e))
  simpa using congrArg Prod.snd h

private lemma abs_sub_perm_condMean_le {m : ℕ} {c : ℝ} {h : Equiv.Perm (Fin (m + 1)) → ℝ}
    (hh : IsPermSwapLipschitz c h) (p q : Fin (m + 1)) :
    |(∑ e : Equiv.Perm (Fin m), h (Equiv.Perm.decomposeFin.symm (p, e))) /
        ((m.factorial : ℕ) : ℝ) -
      (∑ e : Equiv.Perm (Fin m), h (Equiv.Perm.decomposeFin.symm (q, e))) /
        ((m.factorial : ℕ) : ℝ)| ≤ c := by
  have hcard_pos : (0 : ℝ) < ((m.factorial : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hreidx :
      ∑ e : Equiv.Perm (Fin m), h (Equiv.Perm.decomposeFin.symm (q, e)) =
        ∑ e : Equiv.Perm (Fin m), h (Equiv.swap p q * Equiv.Perm.decomposeFin.symm (p, e)) := by
    symm
    refine sum_bij (fun e _ ↦ fiberSwap p q e) (fun _ _ ↦ mem_univ _)
      (fun e₁ _ e₂ _ heq ↦ by
        simpa [fiberSwap_involutive] using congrArg (fiberSwap q p) heq)
      (fun e' _ ↦ ⟨fiberSwap q p e', mem_univ _, fiberSwap_involutive q p e'⟩)
      (fun e _ ↦ by rw [decomposeFin_symm_fiberSwap])
  have hleft := isPermSwapLipschitz_iff_swap_mul.mp hh
  rw [hreidx, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hcard_pos, div_le_iff₀ hcard_pos]
  calc
    |∑ e : Equiv.Perm (Fin m),
        (h (Equiv.Perm.decomposeFin.symm (p, e)) -
          h (Equiv.swap p q * Equiv.Perm.decomposeFin.symm (p, e)))|
      ≤ ∑ e : Equiv.Perm (Fin m),
          |h (Equiv.Perm.decomposeFin.symm (p, e)) -
            h (Equiv.swap p q * Equiv.Perm.decomposeFin.symm (p, e))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e : Equiv.Perm (Fin m), c := sum_le_sum fun e _ ↦ by
        rw [abs_sub_comm]
        exact hleft (Equiv.Perm.decomposeFin.symm (p, e)) p q
    _ = c * ((m.factorial : ℕ) : ℝ) := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_comm]

private lemma perm_fin_mgf_le :
    ∀ (N : ℕ) {c : ℝ} {h : Equiv.Perm (Fin N) → ℝ}, 0 ≤ c → IsPermSwapLipschitz c h → ∀ t : ℝ,
      (∑ π : Equiv.Perm (Fin N),
          Real.exp (t * (h π - (∑ σ : Equiv.Perm (Fin N), h σ) / ((N.factorial : ℕ) : ℝ)))) /
        ((N.factorial : ℕ) : ℝ) ≤ Real.exp (t ^ 2 * (N : ℝ) * c ^ 2 / 8)
  | 0, _, _, _, _, _ => by
    simp [Nat.factorial_zero]
  | m + 1, c, h, hc, hh, t => by
    set μ : ℝ := (∑ σ : Equiv.Perm (Fin (m + 1)), h σ) / (((m + 1).factorial : ℕ) : ℝ)
    set μc : Fin (m + 1) → ℝ := fun p ↦
      (∑ e : Equiv.Perm (Fin m), h (Equiv.Perm.decomposeFin.symm (p, e))) /
        ((m.factorial : ℕ) : ℝ)
    have hfac_eq : (((m + 1).factorial : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * ((m.factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    -- Step 1: Decompose sums over `Perm (Fin (m + 1))` along `p = π 0` and `e : Perm (Fin m)`.
    have hsum_decomp : ∀ g : Equiv.Perm (Fin (m + 1)) → ℝ,
        ∑ π : Equiv.Perm (Fin (m + 1)), g π =
          ∑ p : Fin (m + 1), ∑ e : Equiv.Perm (Fin m),
            g (Equiv.Perm.decomposeFin.symm (p, e)) := fun g ↦ by
      rw [← Fintype.sum_prod_type', Equiv.sum_comp Equiv.Perm.decomposeFin.symm]
    have hμ_avg : (∑ p : Fin (m + 1), μc p) / ((m + 1 : ℕ) : ℝ) = μ := by
      dsimp [μc, μ]
      rw [← sum_div, div_div, mul_comm ((m.factorial : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ), ← hfac_eq,
        ← hsum_decomp]
    have hsplit : (∑ π : Equiv.Perm (Fin (m + 1)), Real.exp (t * (h π - μ))) /
          (((m + 1).factorial : ℕ) : ℝ) =
        (∑ p : Fin (m + 1), Real.exp (t * (μc p - μ)) *
          ((∑ e : Equiv.Perm (Fin m),
              Real.exp (t * (h (Equiv.Perm.decomposeFin.symm (p, e)) - μc p))) /
            ((m.factorial : ℕ) : ℝ))) / ((m + 1 : ℕ) : ℝ) := by
      rw [hsum_decomp, hfac_eq, ← div_div, div_right_comm, sum_div]
      refine congrArg (· / ((m + 1 : ℕ) : ℝ)) (sum_congr rfl fun p _ ↦ ?_)
      rw [← mul_div_assoc, mul_sum]
      refine congrArg (· / ((m.factorial : ℕ) : ℝ)) (sum_congr rfl fun e _ ↦ ?_)
      rw [← Real.exp_add]
      congr 1
      ring
    -- Step 2: Bound each fiber MGF uniformly by induction on `m`.
    have hinner : ∀ p : Fin (m + 1),
        (∑ e : Equiv.Perm (Fin m),
            Real.exp (t * (h (Equiv.Perm.decomposeFin.symm (p, e)) - μc p))) /
          ((m.factorial : ℕ) : ℝ) ≤ Real.exp (t ^ 2 * (m : ℝ) * c ^ 2 / 8) := by
      intro p
      have hsub : IsPermSwapLipschitz c (fun e : Equiv.Perm (Fin m) ↦
          h (Equiv.Perm.decomposeFin.symm (p, e))) := fun e i j ↦ by
        dsimp only
        rw [decomposeFin_symm_mul_swap_succ]
        exact hh (Equiv.Perm.decomposeFin.symm (p, e)) i.succ j.succ
      exact perm_fin_mgf_le m hc hsub t
    -- Step 3: Bound the outer conditional-mean MGF via the finite-space Hoeffding lemma.
    have houter : (∑ p : Fin (m + 1), Real.exp (t * (μc p - μ))) / ((m + 1 : ℕ) : ℝ) ≤
        Real.exp (t ^ 2 * c ^ 2 / 8) := by
      rw [← hμ_avg]
      have hcard_univ : (#(univ : Finset (Fin (m + 1))) : ℝ) = ((m + 1 : ℕ) : ℝ) := by simp
      simpa [hcard_univ] using
        finset_exp_mul_sub_mean_le (univ_nonempty : (univ : Finset (Fin (m + 1))).Nonempty)
          hc (fun p _ q _ ↦ abs_sub_perm_condMean_le hh p q) t
    -- Step 4: Combine inner and outer MGF bounds.
    calc
      (∑ π : Equiv.Perm (Fin (m + 1)), Real.exp (t * (h π - μ))) /
          (((m + 1).factorial : ℕ) : ℝ)
        ≤ ((∑ p : Fin (m + 1), Real.exp (t * (μc p - μ))) / ((m + 1 : ℕ) : ℝ)) *
            Real.exp (t ^ 2 * (m : ℝ) * c ^ 2 / 8) := by
          rw [hsplit, div_mul_eq_mul_div, sum_mul]
          exact div_le_div_of_nonneg_right
            (sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hinner p) (Real.exp_pos _).le)
            (Nat.cast_nonneg _)
      _ ≤ Real.exp (t ^ 2 * c ^ 2 / 8) * Real.exp (t ^ 2 * (m : ℝ) * c ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right houter (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * ((m + 1 : ℕ) : ℝ) * c ^ 2 / 8) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

/-- **Sub-Gaussian MGF bound on `Equiv.Perm α`**: for any finite type `α` of cardinality `N`,
`0 ≤ c`, and `c`-swap-Lipschitz `h : Equiv.Perm α → ℝ`, the centered exponential average is at
most `Real.exp (t ^ 2 * (N : ℝ) * c ^ 2 / 8)`. -/
theorem IsPermSwapLipschitz.perm_mgf_le {α : Type*} [Fintype α] [DecidableEq α] {c : ℝ}
    {h : Equiv.Perm α → ℝ} (hc : 0 ≤ c) (hh : IsPermSwapLipschitz c h) (t : ℝ) :
    (∑ π : Equiv.Perm α, Real.exp (t * (h π -
        (∑ σ : Equiv.Perm α, h σ) / (((Fintype.card α).factorial : ℕ) : ℝ)))) /
      (((Fintype.card α).factorial : ℕ) : ℝ) ≤
      Real.exp (t ^ 2 * (Fintype.card α : ℝ) * c ^ 2 / 8) := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let h' : Equiv.Perm (Fin (Fintype.card α)) → ℝ := fun τ ↦ h (e.symm.permCongr τ)
  have hh' : IsPermSwapLipschitz c h' := hh.permCongr e
  have hsum_eq : ∀ g : Equiv.Perm α → ℝ,
      ∑ π : Equiv.Perm α, g π =
        ∑ τ : Equiv.Perm (Fin (Fintype.card α)), g (e.symm.permCongr τ) :=
    fun g ↦ (Equiv.sum_comp e.symm.permCongr g).symm
  rw [hsum_eq h]
  simp_rw [hsum_eq]
  exact perm_fin_mgf_le (Fintype.card α) hc hh' t

end PermPeeling

/-! ### 3. Azuma–Hoeffding Concentration Inequalities on `Equiv.Perm α` -/

section PermAzumaHoeffding

private lemma perm_upper_tail_of_mgf {α : Type*} [Fintype α] [DecidableEq α]
    {h : Equiv.Perm α → ℝ} {v η : ℝ} (hv : 0 < v) (hη : 0 ≤ η)
    (hmgf : ∀ lam : ℝ,
      (∑ π : Equiv.Perm α, Real.exp (lam * (h π -
          (∑ σ : Equiv.Perm α, h σ) / (((Fintype.card α).factorial : ℕ) : ℝ)))) /
        (((Fintype.card α).factorial : ℕ) : ℝ) ≤ Real.exp (lam ^ 2 * v / 8)) :
    (#((univ : Finset (Equiv.Perm α)).filter (fun π ↦
        η ≤ h π - (∑ σ : Equiv.Perm α, h σ) / (((Fintype.card α).factorial : ℕ) : ℝ))) : ℝ) /
      (((Fintype.card α).factorial : ℕ) : ℝ) ≤ Real.exp (-2 * η ^ 2 / v) := by
  set μ : ℝ := (∑ σ : Equiv.Perm α, h σ) / (((Fintype.card α).factorial : ℕ) : ℝ)
  set lam : ℝ := 4 * η / v
  have hcard_pos : (0 : ℝ) < (((Fintype.card α).factorial : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hmarkov : (#((univ : Finset (Equiv.Perm α)).filter (fun π ↦ η ≤ h π - μ)) : ℝ) *
        Real.exp (lam * η) ≤ ∑ π : Equiv.Perm α, Real.exp (lam * (h π - μ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun π hπ ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (mem_filter.mp hπ).2 (div_nonneg (by linarith) hv.le))).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ (Real.exp_pos _).le)
  have hstep : (#((univ : Finset (Equiv.Perm α)).filter (fun π ↦ η ≤ h π - μ)) : ℝ) /
        (((Fintype.card α).factorial : ℕ) : ℝ) ≤
      Real.exp (lam ^ 2 * v / 8) / Real.exp (lam * η) := by
    rw [div_le_div_iff₀ hcard_pos (Real.exp_pos _)]
    linarith [(div_le_iff₀ hcard_pos).mp (hmgf lam)]
  refine hstep.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  dsimp [lam]
  field_simp [hv.ne']
  ring

private lemma perm_two_sided_tail_of_upper {α : Type*} [Fintype α] [DecidableEq α]
    {h : Equiv.Perm α → ℝ} {η B : ℝ}
    (hup : (#((univ : Finset (Equiv.Perm α)).filter (fun π ↦
        η ≤ h π - (∑ σ : Equiv.Perm α, h σ) / (((Fintype.card α).factorial : ℕ) : ℝ))) : ℝ) /
      (((Fintype.card α).factorial : ℕ) : ℝ) ≤ B)
    (hlo : (#((univ : Finset (Equiv.Perm α)).filter (fun π ↦
        η ≤ -h π - (∑ σ : Equiv.Perm α, -h σ) / (((Fintype.card α).factorial : ℕ) : ℝ))) : ℝ) /
      (((Fintype.card α).factorial : ℕ) : ℝ) ≤ B) :
    (#((univ : Finset (Equiv.Perm α)).filter (fun π ↦
        η ≤ |h π - (∑ σ : Equiv.Perm α, h σ) / (((Fintype.card α).factorial : ℕ) : ℝ)|)) : ℝ) /
      (((Fintype.card α).factorial : ℕ) : ℝ) ≤ 2 * B := by
  set μ : ℝ := (∑ σ : Equiv.Perm α, h σ) / (((Fintype.card α).factorial : ℕ) : ℝ)
  have hsub : (univ : Finset (Equiv.Perm α)).filter (fun π ↦ η ≤ |h π - μ|) ⊆
      (univ : Finset (Equiv.Perm α)).filter (fun π ↦ η ≤ h π - μ) ∪
        (univ : Finset (Equiv.Perm α)).filter (fun π ↦
          η ≤ -h π - (∑ σ : Equiv.Perm α, -h σ) / (((Fintype.card α).factorial : ℕ) : ℝ)) := by
    intro π hπ
    rcases mem_filter.mp hπ with ⟨hπu, habs⟩
    rw [mem_union, mem_filter, mem_filter, sum_neg_distrib, neg_div]
    rcases le_total 0 (h π - μ) with hpos | hneg
    · exact Or.inl ⟨hπu, by rwa [abs_of_nonneg hpos] at habs⟩
    · exact Or.inr ⟨hπu, by rw [abs_of_nonpos hneg] at habs; linarith⟩
  have hcard : (#((univ : Finset (Equiv.Perm α)).filter (fun π ↦ η ≤ |h π - μ|)) : ℝ) ≤
      (#((univ : Finset (Equiv.Perm α)).filter (fun π ↦ η ≤ h π - μ)) : ℝ) +
        (#((univ : Finset (Equiv.Perm α)).filter (fun π ↦
          η ≤ -h π - (∑ σ : Equiv.Perm α, -h σ) /
            (((Fintype.card α).factorial : ℕ) : ℝ))) : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hdiv := div_le_div_of_nonneg_right hcard (Nat.cast_nonneg ((Fintype.card α).factorial))
  rw [add_div] at hdiv
  linarith

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **One-sided Azuma–Hoeffding inequality on `Equiv.Perm α`** (finite counting form): for
`0 < Fintype.card α`, `0 < c`, `0 ≤ η`, and a `c`-swap-Lipschitz observable `h`, the fraction of
permutations with `h π - μ ≥ η` is at most `exp (-2 * η ^ 2 / (c ^ 2 * Fintype.card α))`. -/
theorem perm_finset_azuma_hoeffding_upper {c η : ℝ} {h : Equiv.Perm α → ℝ}
    (hcard : 0 < Fintype.card α) (hc : 0 < c) (hh : IsPermSwapLipschitz c h) (hη : 0 ≤ η) :
    (#((univ : Finset (Equiv.Perm α)).filter (fun π ↦
        η ≤ h π - (∑ σ : Equiv.Perm α, h σ) / (((Fintype.card α).factorial : ℕ) : ℝ))) : ℝ) /
      (((Fintype.card α).factorial : ℕ) : ℝ) ≤
      Real.exp (-2 * η ^ 2 / (c ^ 2 * (Fintype.card α : ℝ))) := by
  have hv : 0 < c ^ 2 * (Fintype.card α : ℝ) :=
    mul_pos (sq_pos_of_pos hc) (Nat.cast_pos.mpr hcard)
  refine perm_upper_tail_of_mgf hv hη fun lam ↦ ?_
  calc
    (∑ π : Equiv.Perm α, Real.exp (lam * (h π -
        (∑ σ : Equiv.Perm α, h σ) / (((Fintype.card α).factorial : ℕ) : ℝ)))) /
      (((Fintype.card α).factorial : ℕ) : ℝ)
      ≤ Real.exp (lam ^ 2 * (Fintype.card α : ℝ) * c ^ 2 / 8) := hh.perm_mgf_le hc.le lam
    _ = Real.exp (lam ^ 2 * (c ^ 2 * (Fintype.card α : ℝ)) / 8) := by
        congr 1; ring

/-- **Two-sided Azuma–Hoeffding inequality on `Equiv.Perm α`** (finite counting form). -/
theorem perm_finset_azuma_hoeffding {c η : ℝ} {h : Equiv.Perm α → ℝ}
    (hcard : 0 < Fintype.card α) (hc : 0 < c) (hh : IsPermSwapLipschitz c h) (hη : 0 ≤ η) :
    (#((univ : Finset (Equiv.Perm α)).filter (fun π ↦
        η ≤ |h π - (∑ σ : Equiv.Perm α, h σ) / (((Fintype.card α).factorial : ℕ) : ℝ)|)) : ℝ) /
      (((Fintype.card α).factorial : ℕ) : ℝ) ≤
      2 * Real.exp (-2 * η ^ 2 / (c ^ 2 * (Fintype.card α : ℝ))) :=
  perm_two_sided_tail_of_upper
    (perm_finset_azuma_hoeffding_upper hcard hc hh hη)
    (perm_finset_azuma_hoeffding_upper hcard hc hh.neg hη)

private lemma integral_uniformMeasure_eq_sum_div [MeasurableSpace (Equiv.Perm α)]
    [MeasurableSingletonClass (Equiv.Perm α)] (h : Equiv.Perm α → ℝ) :
    ∫ σ, h σ ∂Equiv.Perm.uniformMeasure α =
      (∑ σ : Equiv.Perm α, h σ) / (((Fintype.card α).factorial : ℕ) : ℝ) := by
  rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, inv_mul_eq_div]

/-- **One-sided Azuma–Hoeffding inequality on `Equiv.Perm.uniformMeasure α`**: for
`0 < Fintype.card α`, `0 < c`, `0 ≤ η`, and a `c`-swap-Lipschitz observable `h`,
`(Equiv.Perm.uniformMeasure α).real {π | η ≤ h π - E[h]} ≤ exp (-2 * η ^ 2 / (c ^ 2 * |α|))`. -/
theorem perm_azuma_hoeffding_upper {c η : ℝ} {h : Equiv.Perm α → ℝ}
    (hcard : 0 < Fintype.card α) [MeasurableSpace (Equiv.Perm α)]
    [MeasurableSingletonClass (Equiv.Perm α)] (hc : 0 < c) (hh : IsPermSwapLipschitz c h)
    (hη : 0 ≤ η) :
    (Equiv.Perm.uniformMeasure α).real
        {π : Equiv.Perm α | η ≤ h π - ∫ σ, h σ ∂Equiv.Perm.uniformMeasure α} ≤
      Real.exp (-2 * η ^ 2 / (c ^ 2 * (Fintype.card α : ℝ))) := by
  rw [integral_uniformMeasure_eq_sum_div, Equiv.Perm.uniformMeasure_real_setOf]
  exact perm_finset_azuma_hoeffding_upper hcard hc hh hη

/-- **Two-sided Azuma–Hoeffding inequality on `Equiv.Perm.uniformMeasure α`** (McDiarmid /
Frieze–Pittel permutation concentration): for `0 < Fintype.card α`, `0 < c`, `0 ≤ η`, and a
`c`-swap-Lipschitz observable `h`,
`(Equiv.Perm.uniformMeasure α).real {π | η ≤ |h π - E[h]|} ≤ 2 * exp (-2 * η ^ 2 / (c ^ 2 * |α|))`.
-/
theorem perm_azuma_hoeffding {c η : ℝ} {h : Equiv.Perm α → ℝ}
    (hcard : 0 < Fintype.card α) [MeasurableSpace (Equiv.Perm α)]
    [MeasurableSingletonClass (Equiv.Perm α)] (hc : 0 < c) (hh : IsPermSwapLipschitz c h)
    (hη : 0 ≤ η) :
    (Equiv.Perm.uniformMeasure α).real
        {π : Equiv.Perm α | η ≤ |h π - ∫ σ, h σ ∂Equiv.Perm.uniformMeasure α|} ≤
      2 * Real.exp (-2 * η ^ 2 / (c ^ 2 * (Fintype.card α : ℝ))) := by
  rw [integral_uniformMeasure_eq_sum_div, Equiv.Perm.uniformMeasure_real_setOf]
  exact perm_finset_azuma_hoeffding hcard hc hh hη

end PermAzumaHoeffding

/-! ### 4. Nontrivial Witnesses on `Equiv.Perm (Fin 3)` -/

section Witnesses

/-- Positive non-vacuity witness on `Equiv.Perm (Fin 3)`: the fixed-point count
`h π = #{x | π x = x}` is `2`-swap-Lipschitz, has mean `1`, and obeys `perm_azuma_hoeffding` at
`η = 2`. -/
theorem exists_isPermSwapLipschitz_nontrivial :
    ∃ h : Equiv.Perm (Fin 3) → ℝ,
      IsPermSwapLipschitz 2 h ∧
        (∑ σ : Equiv.Perm (Fin 3), h σ) / ((Fintype.card (Fin 3)).factorial : ℝ) = 1 ∧
        (#((univ : Finset (Equiv.Perm (Fin 3))).filter (fun π ↦ |h π - 1| ≥ 2)) : ℝ) /
            ((Fintype.card (Fin 3)).factorial : ℝ) = 1 / 6 ∧
          (1 / 6 : ℝ) ≤ 2 * Real.exp (-2 * 2 ^ 2 / (2 ^ 2 * (Fintype.card (Fin 3) : ℝ))) := by
  let h : Equiv.Perm (Fin 3) → ℝ := fun π ↦ (#(univ.filter (fun x : Fin 3 ↦ π x = x)) : ℝ)
  have hlip : IsPermSwapLipschitz 2 h := by
    intro π i j
    have hcard_le : ∀ σ τ : Equiv.Perm (Fin 3),
        (∀ x, x ≠ i → x ≠ j → σ x = τ x) →
        #(univ.filter (fun x : Fin 3 ↦ σ x = x)) ≤
          #(univ.filter (fun x : Fin 3 ↦ τ x = x)) + 2 := by
      intro σ τ hagree
      have hsub : univ.filter (fun x : Fin 3 ↦ σ x = x) ⊆
          univ.filter (fun x : Fin 3 ↦ τ x = x) ∪ ({i, j} : Finset (Fin 3)) := by
        intro x hx
        rw [mem_filter] at hx
        rw [mem_union, mem_filter, mem_insert, mem_singleton]
        by_cases hxi : x = i
        · exact Or.inr (Or.inl hxi)
        · by_cases hxj : x = j
          · exact Or.inr (Or.inr hxj)
          · exact Or.inl ⟨mem_univ x, by rw [← hagree x hxi hxj, hx.2]⟩
      have hpair : #({i, j} : Finset (Fin 3)) ≤ 2 :=
        (Finset.card_insert_le i {j}).trans (by simp)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left hpair _))
    have h1r : h (π * Equiv.swap i j) ≤ h π + 2 := by
      dsimp only [h]
      exact_mod_cast hcard_le (π * Equiv.swap i j) π fun x hxi hxj ↦ by
        simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]
    have h2r : h π ≤ h (π * Equiv.swap i j) + 2 := by
      dsimp only [h]
      exact_mod_cast hcard_le π (π * Equiv.swap i j) fun x hxi hxj ↦ by
        simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hsum : (∑ σ : Equiv.Perm (Fin 3),
      #(univ.filter (fun x : Fin 3 ↦ σ x = x))) = 6 := by decide
  have hsumR : (∑ σ : Equiv.Perm (Fin 3), h σ) = 6 := by
    dsimp only [h]
    exact_mod_cast hsum
  have hmean : (∑ σ : Equiv.Perm (Fin 3), h σ) /
      (((Fintype.card (Fin 3)).factorial : ℕ) : ℝ) = 1 := by
    rw [hsumR, Fintype.card_fin]
    norm_num
  have hcnt : #((univ : Finset (Equiv.Perm (Fin 3))).filter (fun π ↦
      Int.natAbs ((#(univ.filter (fun x : Fin 3 ↦ π x = x)) : ℤ) - 1) ≥ 2)) = 1 := by decide
  have hflt : (univ : Finset (Equiv.Perm (Fin 3))).filter (fun π ↦ 2 ≤ |h π - 1|) =
      (univ : Finset (Equiv.Perm (Fin 3))).filter (fun π ↦
        Int.natAbs ((#(univ.filter (fun x : Fin 3 ↦ π x = x)) : ℤ) - 1) ≥ 2) := by
    ext π
    simp only [mem_filter, mem_univ, true_and, ge_iff_le, h]
    constructor <;> intro hle
    · have hz : ((2 : ℤ) : ℝ) ≤ |(((↑(#{x | π x = x}) : ℤ) - 1 : ℤ) : ℝ)| := by
        push_cast; exact hle
      rw [← Int.cast_abs] at hz
      have hzi : (2 : ℤ) ≤ |(↑(#{x | π x = x}) : ℤ) - 1| := by exact_mod_cast hz
      rw [Int.abs_eq_natAbs] at hzi
      exact Int.ofNat_le.mp hzi
    · have hzi : (2 : ℤ) ≤ |(↑(#{x | π x = x}) : ℤ) - 1| := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast hle
      have hz : ((2 : ℤ) : ℝ) ≤ (|(↑(#{x | π x = x}) : ℤ) - 1| : ℝ) := by exact_mod_cast hzi
      push_cast at hz
      exact hz
  refine ⟨h, hlip, hmean, ?_, ?_⟩
  · simpa only [ge_iff_le] using by
      rw [hflt, hcnt, Fintype.card_fin]
      norm_num
  · have hbound := perm_finset_azuma_hoeffding (α := Fin 3) (c := 2) (η := 2)
      (h := h) (by decide) (by norm_num) hlip (by norm_num)
    rw [hmean, hflt, hcnt, Fintype.card_fin] at hbound
    norm_num at hbound
    have hexp : (-2 * 2 ^ 2 / (2 ^ 2 * (Fintype.card (Fin 3) : ℝ))) = -(2 / 3) := by
      rw [Fintype.card_fin]
      norm_num
    rwa [hexp]

/-- Negative separation witness on `Equiv.Perm (Fin 3)`: the fixed-point count is not
`1`-swap-Lipschitz. -/
theorem exists_not_isPermSwapLipschitz_nontrivial :
    ∃ h : Equiv.Perm (Fin 3) → ℝ, ¬ IsPermSwapLipschitz 1 h := by
  let h : Equiv.Perm (Fin 3) → ℝ := fun π ↦ (#(univ.filter (fun x : Fin 3 ↦ π x = x)) : ℝ)
  refine ⟨h, fun hh ↦ ?_⟩
  have hle := hh 1 (0 : Fin 3) 1
  have hswap : #(univ.filter (fun x : Fin 3 ↦ (Equiv.swap (0 : Fin 3) 1) x = x)) = 1 := by
    decide
  have hid : #(univ.filter (fun x : Fin 3 ↦ (1 : Equiv.Perm (Fin 3)) x = x)) = 3 := by
    decide
  simp only [one_mul, h, hswap, hid] at hle
  norm_num at hle

end Witnesses

end ProbabilityTheory
