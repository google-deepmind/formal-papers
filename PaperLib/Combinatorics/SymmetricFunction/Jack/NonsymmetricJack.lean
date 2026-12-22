/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.JackTriangularity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonsymmetric Jack Polynomials via Knop–Sahi Recursion

This module defines the nonsymmetric Jack polynomials $E_\eta(x_0, \dots, x_{N-1}; \theta)$ for
$\eta : \mathrm{Fin}\, N \to \mathbb{N}$ over $\mathbb{R}$ via the Knop–Sahi recursion, and
proves their fundamental properties for $\theta > 0$: simultaneous eigenfunction equation for
the Cherednik operators $\xi_i$, homogeneity of degree $\sum_i \eta_i$, monomial support
triangularity in the composition order, leading coefficient $1$ at $x^\eta$, positivity of all
monomial coefficients, uniqueness, and an explicit witness for $N = 2$, $\eta = (1, 0)$.

## Main declarations

- `TauCeti.nonsymmJack`: nonsymmetric Jack polynomial $E_\eta$ via Knop–Sahi recursion.
- `TauCeti.nonsymmJack_zero`: normalization $E_0 = 1$.
- `TauCeti.cherednikOp_nonsymmJack`: eigenfunction theorem $\xi_i E_\eta = \bar{\eta}_i E_\eta$.
- `TauCeti.isHomogeneous_nonsymmJack`: homogeneity of degree $\sum_i \eta_i$.
- `TauCeti.mem_support_nonsymmJack_compLe`, `TauCeti.coeff_nonsymmJack_eq_zero_of_not_compLe`:
  monomial support triangularity.
- `TauCeti.coeff_nonsymmJack_self`: leading coefficient $[x^\eta] E_\eta = 1$.
- `TauCeti.coeff_nonsymmJack_nonneg`: nonnegativity of monomial coefficients for $\theta > 0$.
- `TauCeti.eq_nonsymmJack_of_cherednikOp_eq`: characterization / uniqueness.
- `TauCeti.nonsymmJack_two_one_zero`: explicit witness
  $E_{(1,0)}(x_0, x_1; \theta) = x_0 + \frac{\theta}{1 + \theta} x_1$.
-/

public section

namespace TauCeti

open Finset MvPolynomial

/-! ### Knop–Sahi Recursion and Nonsymmetric Jack Polynomials -/

section NonsymmetricJack

private def jackMeasure {N : ℕ} (η : Fin N → ℕ) : ℕ × ℕ :=
  (∑ k : Fin N, η k, ∑ k : Fin N, (N - 1 - k.val) * η k)

private lemma last_add_one_eq_zero {N : ℕ} [NeZero N] :
    (⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ : Fin N) + 1 = 0 := by
  ext
  rcases eq_or_ne N 1 with rfl | hN
  · simp
  · have h1 : 1 < N := Nat.lt_of_le_of_ne (NeZero.pos N) hN.symm
    simp only [Fin.val_add, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt h1]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.mod_self]

private lemma zero_sub_one_eq_last {N : ℕ} [NeZero N] :
    (0 : Fin N) - 1 = ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ := by
  symm
  rw [eq_sub_iff_add_eq]
  exact last_add_one_eq_zero

private lemma jackMeasure_wf {N : ℕ} :
    WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) (@jackMeasure N)) :=
  InvImage.wf jackMeasure (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

private lemma jackMeasure_lt_of_knopSahi {N : ℕ} [NeZero N] (η : Fin N → ℕ)
    (hpos : 0 < η ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩) :
    Prod.Lex (· < ·) (· < ·)
      (jackMeasure (fun k : Fin N ↦
        if k = 0 then η ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ - 1 else η (k - 1)))
      (jackMeasure η) := by
  apply Prod.Lex.left
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  let e : Equiv.Perm (Fin N) :=
    { toFun := fun k ↦ k - 1
      invFun := fun k ↦ k + 1
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp }
  have hsum : ∑ k : Fin N, (if k = 0 then η last - 1 else η (k - 1)) =
      (∑ k : Fin N, η k) - 1 := by
    have hsplit : ∀ k : Fin N, (if k = 0 then η last - 1 else η (k - 1)) +
        (if k = 0 then 1 else 0) = η (e k) := fun k ↦ by
      by_cases hk : k = 0
      · subst hk
        have he0 : e 0 = last := zero_sub_one_eq_last
        rw [he0]
        simp only [↓reduceIte]
        exact Nat.sub_add_cancel hpos
      · simp [e, hk]
    have hadd := Finset.sum_congr rfl fun k (_ : k ∈ univ) ↦ hsplit k
    rw [Finset.sum_add_distrib] at hadd
    have h1 : ∑ k : Fin N, (if k = 0 then 1 else 0) = 1 := by simp
    have he : ∑ k : Fin N, η (e k) = ∑ k : Fin N, η k := Equiv.sum_comp e η
    rw [h1, he] at hadd
    omega
  rw [hsum]
  exact Nat.sub_lt (lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (mem_univ last))) zero_lt_one

private lemma jackMeasure_lt_of_adjSwap {N : ℕ} (η : Fin N → ℕ) (i : Fin N)
    (hi : i.val + 1 < N) (hlt : η ⟨i.val + 1, hi⟩ < η i) :
    Prod.Lex (· < ·) (· < ·)
      (jackMeasure (η ∘ Equiv.swap i ⟨i.val + 1, hi⟩))
      (jackMeasure η) := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  have hii' : i ≠ i' := Fin.ne_of_val_ne (by change i.val ≠ i.val + 1; omega)
  have hsum : ∑ k : Fin N, (η ∘ Equiv.swap i i') k = ∑ k : Fin N, η k :=
    Equiv.sum_comp (Equiv.swap i i') η
  dsimp only [jackMeasure]
  rw [hsum]
  apply Prod.Lex.right
  have hsplit : ∀ f : Fin N → ℕ, ∑ k : Fin N, (N - 1 - k.val) * f k =
      (N - 1 - i.val) * f i + (N - 1 - i'.val) * f i' +
        ∑ k ∈ (univ.erase i).erase i', (N - 1 - k.val) * f k := fun f ↦ by
    rw [← Finset.add_sum_erase _ _ (mem_univ i),
      ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hii'.symm, mem_univ i'⟩)]
    ring
  rw [hsplit (η ∘ Equiv.swap i i'), hsplit η]
  have hrest : ∑ k ∈ (univ.erase i).erase i', (N - 1 - k.val) * (η ∘ Equiv.swap i i') k =
      ∑ k ∈ (univ.erase i).erase i', (N - 1 - k.val) * η k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
    have hki' : k ≠ i' := (mem_erase.mp hk).1
    simp [Equiv.swap_apply_of_ne_of_ne hki hki']
  rw [hrest]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hi_le : i'.val ≤ N - 1 := by change i.val + 1 ≤ N - 1; omega
  have hw : N - 1 - i'.val + 1 = N - 1 - i.val := by
      change N - 1 - (i.val + 1) + 1 = N - 1 - i.val; omega
  nlinarith

private lemma exists_descent_of_not_monotone {N : ℕ} {η : Fin N → ℕ} (hnm : ¬ Monotone η) :
    ∃ i : Fin N, ∃ hi : i.val + 1 < N, η ⟨i.val + 1, hi⟩ < η i := by
  by_contra hno
  push Not at hno
  apply hnm
  intro a b hab
  have haux : ∀ d (ha : a.val + d < N), η a ≤ η ⟨a.val + d, ha⟩ := by
    intro d
    induction d with
    | zero => intro ha; exact le_rfl
    | succ d ih =>
      intro ha
      have h1 := ih (by omega)
      have h2 := hno ⟨a.val + d, by omega⟩ (by simpa [Nat.add_assoc] using ha)
      exact h1.trans (by simpa [Nat.add_assoc] using h2)
  have hab' : a.val ≤ b.val := hab
  have hb_eq : b = ⟨a.val + (b.val - a.val), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hb_eq]
  exact haux (b.val - a.val) (by omega)

/-- The nonsymmetric Jack polynomial $E_\eta(x_0, \dots, x_{N-1}; \theta)$ indexed by a
composition $\eta : \mathrm{Fin}\, N \to \mathbb{N}$ over $\mathbb{R}$, defined via Knop–Sahi
recursion. -/
noncomputable def nonsymmJack (N : ℕ) (θ : ℝ) (η : Fin N → ℕ) :
    MvPolynomial (Fin N) ℝ :=
  if hzero : ∀ k : Fin N, η k = 0 then 1
  else if hmono : Monotone η then
    let _ : NeZero N := ⟨fun hN ↦ hzero fun k ↦ (hN ▸ k).elim0⟩
    let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
    have hlast_pos : 0 < η last := by
      obtain ⟨k, hk⟩ : ∃ k : Fin N, η k ≠ 0 := by
        by_contra h; push Not at h; exact hzero h
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hk)
        (hmono (Fin.le_def.mpr (by change k.val ≤ N - 1; omega)))
    knopSahiPhi N (nonsymmJack N θ fun k : Fin N ↦
      if k = 0 then η last - 1 else η (k - 1))
  else
    let S : Finset (Fin N) :=
      univ.filter (fun i : Fin N ↦ ∃ hi : i.val + 1 < N, η ⟨i.val + 1, hi⟩ < η i)
    have hS : S.Nonempty := by
      obtain ⟨i, hi, hlt⟩ := exists_descent_of_not_monotone hmono
      exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi, hlt⟩⟩
    let i : Fin N := S.min' hS
    have hi_mem := mem_filter.mp (S.min'_mem hS)
    have hi : i.val + 1 < N := hi_mem.2.choose
    let μ := η ∘ Equiv.swap i ⟨i.val + 1, hi⟩
    let δ : ℝ := cherednikEigenvalue θ μ ⟨i.val + 1, hi⟩ - cherednikEigenvalue θ μ i
    adjSwap i hi (nonsymmJack N θ μ) + C (θ / δ) * nonsymmJack N θ μ
termination_by jackMeasure η
decreasing_by
  · exact jackMeasure_lt_of_knopSahi η hlast_pos
  · exact jackMeasure_lt_of_adjSwap η i hi hi_mem.2.choose_spec

@[simp, grind =]
theorem nonsymmJack_zero (N : ℕ) (θ : ℝ) :
    nonsymmJack N θ 0 = 1 := by
  rw [nonsymmJack]
  simp

private lemma cherednikOp_knopSahi_eigen {N : ℕ} [NeZero N] (θ : ℝ)
    (μ : Fin N → ℕ) (P : MvPolynomial (Fin N) ℝ)
    (hP : ∀ k : Fin N, cherednikOp N θ k P = cherednikEigenvalue θ μ k • P) :
    ∀ k : Fin N, cherednikOp N θ k (knopSahiPhi N P) =
      cherednikEigenvalue θ (knopSahiComp μ) k • knopSahiPhi N P := by
  intro k
  by_cases hk : k.val + 1 < N
  · rw [cherednikOp_comp_knopSahiPhi_castSucc θ k hk P, hP ⟨k.val + 1, hk⟩, LinearMap.map_smul,
      cherednikEigenvalue_knopSahi_lt]
  · have hklast : k = ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ := by
      ext; dsimp; have := k.isLt; omega
    subst hklast
    rw [cherednikOp_last_comp_knopSahiPhi θ P, hP 0, cherednikEigenvalue_knopSahi_last, add_smul,
      one_smul, LinearMap.map_add, LinearMap.map_smul]

private lemma cherednikOp_adjSwap_eigen {N : ℕ} (θ : ℝ) (μ : Fin N → ℕ)
    (i : Fin N) (hi : i.val + 1 < N) (hlt : μ i < μ ⟨i.val + 1, hi⟩)
    (P : MvPolynomial (Fin N) ℝ)
    (hP : ∀ k : Fin N, cherednikOp N θ k P = cherednikEigenvalue θ μ k • P)
    (hθ : 0 < θ) :
    let i' : Fin N := ⟨i.val + 1, hi⟩
    let δ : ℝ := cherednikEigenvalue θ μ i' - cherednikEigenvalue θ μ i
    ∀ k : Fin N, cherednikOp N θ k (adjSwap i hi P + C (θ / δ) * P) =
      cherednikEigenvalue θ (μ ∘ Equiv.swap i i') k • (adjSwap i hi P + C (θ / δ) * P) := by
  intro i' δ k
  have hgap : 1 + θ ≤ δ := cherednikEigenvalue_succ_sub_ge hθ.le μ i hi hlt
  have hδ_ne : δ ≠ 0 := by linarith
  have hne : μ i ≠ μ i' := hlt.ne
  rw [cherednikEigenvalue_adjSwap θ μ i hi hne k, map_add, ← smul_eq_C_mul, LinearMap.map_smul]
  by_cases hki : k = i
  · subst hki
    have hsi : Equiv.swap k i' k = i' := Equiv.swap_apply_left k i'
    rw [hsi]
    have hhecke := cherednikOp_comp_adjSwap θ k hi P
    have h1 : cherednikOp N θ k (adjSwap k hi P) =
        θ • P + adjSwap k hi (cherednikOp N θ i' P) := eq_add_of_sub_eq hhecke
    rw [h1, hP i', hP k, map_smul, smul_add, smul_smul, smul_smul]
    have hcoef : θ + (θ / δ) * cherednikEigenvalue θ μ k =
        cherednikEigenvalue θ μ i' * (θ / δ) := by
      have hmul : (θ + (θ / δ) * cherednikEigenvalue θ μ k) * δ =
          (cherednikEigenvalue θ μ i' * (θ / δ)) * δ := by
        rw [add_mul, mul_right_comm (θ / δ), div_mul_cancel₀ θ hδ_ne,
          mul_assoc (cherednikEigenvalue θ μ i'), div_mul_cancel₀ θ hδ_ne]
        dsimp only [δ]
        ring
      exact mul_right_cancel₀ hδ_ne hmul
    rw [add_comm (θ • P), add_assoc, ← add_smul, hcoef, ← smul_smul]
  · by_cases hki' : k = i'
    · subst hki'
      have hsi' : Equiv.swap i i' i' = i := Equiv.swap_apply_right i i'
      rw [hsi']
      have hhecke := cherednikOp_succ_comp_adjSwap θ i hi P
      have h1 : cherednikOp N θ i' (adjSwap i hi P) =
          adjSwap i hi (cherednikOp N θ i P) + (-θ) • P := by
        rw [eq_add_of_sub_eq hhecke, add_comm, neg_smul]
      rw [h1, hP i, hP i', map_smul, smul_add, smul_smul, smul_smul]
      have hcoef : -θ + (θ / δ) * cherednikEigenvalue θ μ i' =
          cherednikEigenvalue θ μ i * (θ / δ) := by
        have hmul : (-θ + (θ / δ) * cherednikEigenvalue θ μ i') * δ =
            (cherednikEigenvalue θ μ i * (θ / δ)) * δ := by
          rw [add_mul, mul_right_comm (θ / δ), div_mul_cancel₀ θ hδ_ne,
            mul_assoc (cherednikEigenvalue θ μ i), div_mul_cancel₀ θ hδ_ne]
          dsimp only [δ]
          ring
        exact mul_right_cancel₀ hδ_ne hmul
      rw [add_assoc, ← add_smul, hcoef, ← smul_smul]
    · have hsk : Equiv.swap i i' k = k := Equiv.swap_apply_of_ne_of_ne hki hki'
      rw [hsk]
      have hne2 : k.val ≠ i.val + 1 := fun h ↦ hki' (Fin.ext h)
      rw [cherednikOp_comp_adjSwap_of_ne θ k i hi hki hne2 P, hP k, map_smul,
        smul_add, smul_smul, smul_smul, mul_comm (θ / δ)]

private lemma knopSahiComp_back {N : ℕ} [NeZero N] (η : Fin N → ℕ)
    (hlast : 0 < η ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩) :
    knopSahiComp (fun j : Fin N ↦
      if j = 0 then η ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ - 1 else η (j - 1)) = η := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  ext j
  by_cases hj : j = last
  · subst hj
    dsimp only [last]
    rw [knopSahiComp_last]
    simp only [↓reduceIte]
    exact Nat.sub_add_cancel hlast
  · have hj1 : j + 1 ≠ 0 := fun h ↦ hj (by
      have h' := congrArg (fun x : Fin N ↦ x - 1) h
      rw [add_sub_cancel_right, zero_sub_one_eq_last] at h'
      exact h')
    rw [knopSahiComp_of_ne_last _ hj]
    simp [hj1]

private lemma nonsymmJack_mono_step {N : ℕ} (θ : ℝ) {η : Fin N → ℕ}
    (hzero : ¬ ∀ k : Fin N, η k = 0) (hmono : Monotone η) :
    ∃ (_ : NeZero N),
      let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
      0 < η last ∧
      nonsymmJack N θ η = knopSahiPhi N (nonsymmJack N θ fun k : Fin N ↦
        if k = 0 then η last - 1 else η (k - 1)) := by
  let _ : NeZero N := ⟨fun hN ↦ hzero fun k ↦ (hN ▸ k).elim0⟩
  have hlast_pos : 0 < η ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ := by
    obtain ⟨j, hj⟩ : ∃ j : Fin N, η j ≠ 0 := by
      by_contra h; push Not at h; exact hzero h
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero hj)
      (hmono (Fin.le_def.mpr (by change j.val ≤ N - 1; omega)))
  refine ⟨inferInstance, hlast_pos, ?_⟩
  rw [nonsymmJack]
  split_ifs
  rfl

private lemma nonsymmJack_descent_step {N : ℕ} (θ : ℝ) {η : Fin N → ℕ}
    (hzero : ¬ ∀ k : Fin N, η k = 0) (hmono : ¬ Monotone η) :
    ∃ (j₀ : Fin N) (hj₀ : j₀.val + 1 < N),
      η ⟨j₀.val + 1, hj₀⟩ < η j₀ ∧
      let μ := η ∘ Equiv.swap j₀ ⟨j₀.val + 1, hj₀⟩
      let δ : ℝ := cherednikEigenvalue θ μ ⟨j₀.val + 1, hj₀⟩ - cherednikEigenvalue θ μ j₀
      nonsymmJack N θ η =
        adjSwap j₀ hj₀ (nonsymmJack N θ μ) + C (θ / δ) * nonsymmJack N θ μ := by
  let S : Finset (Fin N) :=
    univ.filter (fun j : Fin N ↦ ∃ hj : j.val + 1 < N, η ⟨j.val + 1, hj⟩ < η j)
  have hS : S.Nonempty := by
    obtain ⟨j, hj, hlt⟩ := exists_descent_of_not_monotone hmono
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj, hlt⟩⟩
  let j₀ : Fin N := S.min' hS
  have hj_mem := mem_filter.mp (S.min'_mem hS)
  refine ⟨j₀, hj_mem.2.choose, hj_mem.2.choose_spec, ?_⟩
  rw [nonsymmJack]
  split_ifs
  rfl

/-- Eigenfunction theorem: for $\theta > 0$, $E_\eta$ is a simultaneous eigenfunction of every
Cherednik operator $\xi_i$ with eigenvalue $\bar{\eta}_i$. -/
theorem cherednikOp_nonsymmJack {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (η : Fin N → ℕ)
    (i : Fin N) :
    cherednikOp N θ i (nonsymmJack N θ η) =
      cherednikEigenvalue θ η i • nonsymmJack N θ η := by
  suffices h : ∀ (η : Fin N → ℕ) (k : Fin N),
      cherednikOp N θ k (nonsymmJack N θ η) =
        cherednikEigenvalue θ η k • nonsymmJack N θ η from h η i
  intro η₀
  induction η₀ using WellFounded.induction jackMeasure_wf with
  | h η₀ ih =>
    intro k
    by_cases hzero : ∀ j : Fin N, η₀ j = 0
    · have hη_zero : η₀ = 0 := funext hzero
      subst hη_zero
      rw [nonsymmJack_zero, cherednikEigenvalue_zero, cherednikOp_apply]
      have hdiv1 : ∀ j : Fin N, divDiff k j (1 : MvPolynomial (Fin N) ℝ) = 0 := fun j ↦ by
        rw [← C_1, divDiff_C]
      have hpd1 : pderiv k (1 : MvPolynomial (Fin N) ℝ) = 0 := by rw [← C_1, pderiv_C]
      simp only [hpd1, hdiv1, mul_zero, zero_sub, sum_const_zero, add_zero, smul_eq_C_mul,
        map_neg, mul_one]
    · by_cases hmono : Monotone η₀
      · obtain ⟨_, hlast_pos, hrec⟩ := nonsymmJack_mono_step θ hzero hmono
        let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
        let μ : Fin N → ℕ := fun j ↦ if j = 0 then η₀ last - 1 else η₀ (j - 1)
        have ihμ : ∀ m, cherednikOp N θ m (nonsymmJack N θ μ) =
            cherednikEigenvalue θ μ m • nonsymmJack N θ μ :=
          ih μ (jackMeasure_lt_of_knopSahi η₀ hlast_pos)
        rw [hrec]
        have heig := cherednikOp_knopSahi_eigen θ μ (nonsymmJack N θ μ) ihμ k
        rwa [knopSahiComp_back η₀ hlast_pos] at heig
      · obtain ⟨j₀, hj₀, hdesc, hrec⟩ := nonsymmJack_descent_step θ hzero hmono
        let μ := η₀ ∘ Equiv.swap j₀ ⟨j₀.val + 1, hj₀⟩
        have hlt_μ : μ j₀ < μ ⟨j₀.val + 1, hj₀⟩ := by
          simpa [μ, Equiv.swap_apply_left, Equiv.swap_apply_right] using hdesc
        have ihμ : ∀ m, cherednikOp N θ m (nonsymmJack N θ μ) =
            cherednikEigenvalue θ μ m • nonsymmJack N θ μ :=
          ih μ (jackMeasure_lt_of_adjSwap η₀ j₀ hj₀ hdesc)
        have hswap_eq : μ ∘ Equiv.swap j₀ ⟨j₀.val + 1, hj₀⟩ = η₀ := by
          ext m; simp [μ]
        rw [hrec]
        have heig := cherednikOp_adjSwap_eigen θ μ j₀ hj₀ hlt_μ (nonsymmJack N θ μ) ihμ hθ k
        rwa [hswap_eq] at heig

/-- Homogeneity of $E_\eta$: $\deg(E_\eta) = \sum_i \eta_i$. -/
theorem isHomogeneous_nonsymmJack (N : ℕ) (θ : ℝ) (η : Fin N → ℕ) :
    (nonsymmJack N θ η).IsHomogeneous (∑ k : Fin N, η k) := by
  induction η using WellFounded.induction jackMeasure_wf with
  | h η ih =>
    by_cases hzero : ∀ k : Fin N, η k = 0
    · have hη_zero : η = 0 := funext hzero
      subst hη_zero
      rw [nonsymmJack_zero]
      simp only [Pi.zero_apply, sum_const_zero]
      exact isHomogeneous_one _ _
    · by_cases hmono : Monotone η
      · obtain ⟨_, hlast_pos, hrec⟩ := nonsymmJack_mono_step θ hzero hmono
        let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
        let μ : Fin N → ℕ := fun j ↦ if j = 0 then η last - 1 else η (j - 1)
        have hih := ih μ (jackMeasure_lt_of_knopSahi η hlast_pos)
        have hdeg : (∑ k : Fin N, μ k) + 1 = ∑ k : Fin N, η k := by
          let e : Equiv.Perm (Fin N) :=
            { toFun := fun k ↦ k - 1
              invFun := fun k ↦ k + 1
              left_inv := fun _ ↦ by simp
              right_inv := fun _ ↦ by simp }
          have hsplit : ∀ k : Fin N, μ k + (if k = 0 then 1 else 0) = η (e k) := fun k ↦ by
            by_cases hk : k = 0
            · subst hk
              have he0 : e 0 = last := zero_sub_one_eq_last
              rw [he0]
              simp only [μ, ↓reduceIte]
              exact Nat.sub_add_cancel hlast_pos
            · simp [μ, e, hk]
          have hadd := Finset.sum_congr rfl fun k (_ : k ∈ univ) ↦ hsplit k
          rw [Finset.sum_add_distrib] at hadd
          have h1 : ∑ k : Fin N, (if k = 0 then 1 else 0) = 1 := by simp
          have he : ∑ k : Fin N, η (e k) = ∑ k : Fin N, η k := Equiv.sum_comp e η
          rw [h1, he] at hadd
          exact hadd
        rw [hrec, ← hdeg]
        exact isHomogeneous_knopSahiPhi hih
      · obtain ⟨j₀, hj₀, hdesc, hrec⟩ := nonsymmJack_descent_step θ hzero hmono
        let μ := η ∘ Equiv.swap j₀ ⟨j₀.val + 1, hj₀⟩
        have hih := ih μ (jackMeasure_lt_of_adjSwap η j₀ hj₀ hdesc)
        have hdeg : ∑ k : Fin N, μ k = ∑ k : Fin N, η k :=
          Equiv.sum_comp (Equiv.swap j₀ ⟨j₀.val + 1, hj₀⟩) η
        rw [hdeg] at hih
        rw [hrec]
        have h1 : (adjSwap j₀ hj₀ (nonsymmJack N θ μ)).IsHomogeneous (∑ k : Fin N, η k) := by
          rw [adjSwap_apply, isHomogeneous_swapVar]; exact hih
        have h2 : (C (θ / (cherednikEigenvalue θ μ ⟨j₀.val + 1, hj₀⟩ -
              cherednikEigenvalue θ μ j₀)) *
            nonsymmJack N θ μ).IsHomogeneous (∑ k : Fin N, η k) := by
          rw [← zero_add (∑ k : Fin N, η k)]
          exact (isHomogeneous_C _ _).mul hih
        exact h1.add h2

/-- Monomial support triangularity: for $\theta > 0$, every monomial $x^m$ appearing in $E_\eta$
satisfies $m \le \eta$ in the composition order. -/
theorem mem_support_nonsymmJack_compLe {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (η : Fin N → ℕ)
    {m : Fin N →₀ ℕ} (hm : m ∈ (nonsymmJack N θ η).support) :
    compLe (⇑m) η := by
  classical
  by_contra hnot
  let S : Finset (Fin N →₀ ℕ) := (nonsymmJack N θ η).support.filter (fun ν ↦ ¬ compLe (⇑ν) η)
  have hS : S.Nonempty := ⟨m, mem_filter.mpr ⟨hm, hnot⟩⟩
  obtain ⟨μ₀, hμ₀_mem, hμ₀_max⟩ := exists_maximal_compLe S hS
  have hμ₀_supp : μ₀ ∈ (nonsymmJack N θ η).support := (mem_filter.mp hμ₀_mem).1
  have hμ₀_not : ¬ compLe (⇑μ₀) η := (mem_filter.mp hμ₀_mem).2
  have hcoeff_ne : (nonsymmJack N θ η).coeff μ₀ ≠ 0 := mem_support_iff.mp hμ₀_supp
  have hspec : ∀ i : Fin N, cherednikEigenvalue θ (⇑μ₀) i = cherednikEigenvalue θ η i := by
    intro i
    have h1 := congrArg (fun p : MvPolynomial (Fin N) ℝ ↦ p.coeff μ₀)
      (cherednikOp_nonsymmJack hθ η i)
    rw [smul_eq_C_mul, coeff_C_mul] at h1
    have h2 : (cherednikOp N θ i (nonsymmJack N θ η)).coeff μ₀ =
        ∑ ν ∈ (nonsymmJack N θ η).support,
          (nonsymmJack N θ η).coeff ν * (cherednikOp N θ i (monomial ν 1)).coeff μ₀ := by
      conv_lhs => rw [(nonsymmJack N θ η).as_sum, map_sum, coeff_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      have hsm : monomial ν ((nonsymmJack N θ η).coeff ν) =
          (nonsymmJack N θ η).coeff ν • monomial ν (1 : ℝ) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hsm, LinearMap.map_smul, smul_eq_C_mul, coeff_C_mul]
    have hsum_single : ∑ ν ∈ (nonsymmJack N θ η).support,
          (nonsymmJack N θ η).coeff ν * (cherednikOp N θ i (monomial ν 1)).coeff μ₀ =
        (nonsymmJack N θ η).coeff μ₀ * cherednikEigenvalue θ (⇑μ₀) i := by
      rw [← Finset.add_sum_erase _ _ hμ₀_supp, (cherednikOp_monomial_triangular θ i μ₀).2]
      have hrest : ∑ ν ∈ (nonsymmJack N θ η).support.erase μ₀,
          (nonsymmJack N θ η).coeff ν * (cherednikOp N θ i (monomial ν 1)).coeff μ₀ = 0 := by
        refine Finset.sum_eq_zero fun ν hν ↦ ?_
        have hν_supp := (mem_erase.mp hν).2
        have hν_ne := (mem_erase.mp hν).1
        suffices h0 : (cherednikOp N θ i (monomial ν 1)).coeff μ₀ = 0 by rw [h0, mul_zero]
        by_contra hnz
        have hle := (cherednikOp_monomial_triangular θ i ν).1 μ₀ (mem_support_iff.mpr hnz)
        by_cases hν_comp : compLe (⇑ν) η
        · exact hμ₀_not (compLe_trans hle hν_comp)
        · exact hν_ne (hμ₀_max ν (mem_filter.mpr ⟨hν_supp, hν_comp⟩) hle)
      rw [hrest, add_zero]
    rw [h2, hsum_single] at h1
    exact mul_left_cancel₀ hcoeff_ne (h1.trans (mul_comm _ _))
  have hμ₀_eq : (⇑μ₀ : Fin N → ℕ) = η := cherednikEigenvalue_injective hθ (funext hspec)
  exact hμ₀_not (hμ₀_eq ▸ compLe_refl η)

/-- Zero coefficient outside the composition dominance–lexicographic interval. -/
theorem coeff_nonsymmJack_eq_zero_of_not_compLe {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (η : Fin N → ℕ)
    {m : Fin N →₀ ℕ} (hm : ¬ compLe (⇑m) η) :
    (nonsymmJack N θ η).coeff m = 0 := by
  by_contra h
  exact hm (mem_support_nonsymmJack_compLe hθ η (mem_support_iff.mpr h))

/-- Leading-monomial normalization: for $\theta > 0$, the coefficient of $x^\eta$ in $E_\eta$
is $1$. -/
theorem coeff_nonsymmJack_self {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (η : Fin N → ℕ) :
    (nonsymmJack N θ η).coeff (Finsupp.equivFunOnFinite.symm η) = 1 := by
  induction η using WellFounded.induction jackMeasure_wf with
  | h η ih =>
    by_cases hzero : ∀ k : Fin N, η k = 0
    · have hη_zero : η = 0 := funext hzero
      subst hη_zero
      rw [nonsymmJack_zero]
      have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin N → ℕ) = 0 := by ext k; simp
      rw [h0, coeff_one]
      simp only [↓reduceIte]
    · by_cases hmono : Monotone η
      · obtain ⟨_, hlast_pos, hrec⟩ := nonsymmJack_mono_step θ hzero hmono
        let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
        let μ : Fin N → ℕ := fun j ↦ if j = 0 then η last - 1 else η (j - 1)
        have hih := ih μ (jackMeasure_lt_of_knopSahi η hlast_pos)
        have hdom : (Finsupp.equivFunOnFinite.symm μ).mapDomain (fun k : Fin N ↦ k - 1) +
            Finsupp.single last 1 = Finsupp.equivFunOnFinite.symm η := by
          let e : Equiv.Perm (Fin N) :=
            { toFun := fun x ↦ x - 1
              invFun := fun x ↦ x + 1
              left_inv := fun _ ↦ by simp
              right_inv := fun _ ↦ by simp }
          ext k
          rw [add_apply]
          change (Finsupp.equivFunOnFinite.symm μ).mapDomain e k + Finsupp.single last 1 k =
            Finsupp.equivFunOnFinite.symm η k
          rw [Finsupp.mapDomain_equiv_apply]
          simp only [e, Equiv.coe_fn_symm_mk, Finsupp.single_apply]
          by_cases hk : k = last
          · subst hk
            have hk1 : last + 1 = (0 : Fin N) := last_add_one_eq_zero
            simp only [Finsupp.equivFunOnFinite_symm_apply_apply, μ, hk1, ↓reduceIte]
            exact Nat.sub_add_cancel hlast_pos
          · have hk1 : k + 1 ≠ 0 := fun h ↦ hk (by
              have h' := congrArg (fun x : Fin N ↦ x - 1) h
              rw [add_sub_cancel_right, zero_sub_one_eq_last] at h'
              exact h')
            simp [μ, hk, hk1]
        rw [hrec, ← hdom, coeff_knopSahiPhi_monomial]
        exact hih
      · obtain ⟨j₀, hj₀, hdesc, hrec⟩ := nonsymmJack_descent_step θ hzero hmono
        let μ := η ∘ Equiv.swap j₀ ⟨j₀.val + 1, hj₀⟩
        have hih := ih μ (jackMeasure_lt_of_adjSwap η j₀ hj₀ hdesc)
        have hmap : (Finsupp.equivFunOnFinite.symm η).mapDomain (Equiv.swap j₀ ⟨j₀.val + 1, hj₀⟩) =
            Finsupp.equivFunOnFinite.symm μ := by
          ext k; simp [μ, Finsupp.mapDomain_equiv_apply]
        have hnot_comp : ¬ compLe (⇑(Finsupp.equivFunOnFinite.symm η)) μ := by
          intro hle
          have hlt : compLt μ η :=
              compLt_swap (Fin.lt_def.mpr (by change j₀.val < j₀.val + 1; omega))
            hdesc
          have heq := compLe_antisymm (by simpa using hle) hlt.1
          exact hlt.2 heq.symm
        have hμ_zero : (nonsymmJack N θ μ).coeff (Finsupp.equivFunOnFinite.symm η) = 0 :=
          coeff_nonsymmJack_eq_zero_of_not_compLe hθ μ hnot_comp
        rw [hrec, AddMonoidAlgebra.coeff_add, add_apply, adjSwap_apply, coeff_swapVar,
          hmap, hih, coeff_C_mul, hμ_zero, mul_zero, add_zero]

/-- Positivity of monomial coefficients: for $\theta > 0$, every coefficient of $E_\eta$ is
nonnegative. -/
theorem coeff_nonsymmJack_nonneg {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (η : Fin N → ℕ)
    (m : Fin N →₀ ℕ) :
    0 ≤ (nonsymmJack N θ η).coeff m := by
  induction η using WellFounded.induction jackMeasure_wf generalizing m with
  | h η ih =>
    by_cases hzero : ∀ k : Fin N, η k = 0
    · have hη_zero : η = 0 := funext hzero
      subst hη_zero
      rw [nonsymmJack_zero, coeff_one]
      split_ifs <;> norm_num
    · by_cases hmono : Monotone η
      · obtain ⟨_, hlast_pos, hrec⟩ := nonsymmJack_mono_step θ hzero hmono
        let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
        let μ : Fin N → ℕ := fun j ↦ if j = 0 then η last - 1 else η (j - 1)
        have hih := ih μ (jackMeasure_lt_of_knopSahi η hlast_pos)
        rw [hrec, knopSahiPhi_apply]
        by_cases hml : 1 ≤ m last
        · have hsplit : m = (m - Finsupp.single last 1) + Finsupp.single last 1 := by
            ext k
            by_cases hk : k = last
            · subst hk; simp; omega
            · simp [hk]
          let m' := (m - Finsupp.single last 1).mapDomain (fun k : Fin N ↦ k + 1)
          have hdom : m'.mapDomain (fun k : Fin N ↦ k - 1) + Finsupp.single last 1 = m := by
            rw [← Finsupp.mapDomain_comp]
            have hid : (fun k : Fin N ↦ k - 1) ∘ (fun k : Fin N ↦ k + 1) = id := by ext k; simp
            rw [hid, Finsupp.mapDomain_id]
            exact hsplit.symm
          conv_rhs => rw [← hdom, ← knopSahiPhi_apply, coeff_knopSahiPhi_monomial]
          exact hih m'
        · have hm0 : m last = 0 := by omega
          dsimp only [last] at hm0
          rw [mul_comm, coeff_mul_X']
          simp [hm0]
      · obtain ⟨j₀, hj₀, hdesc, hrec⟩ := nonsymmJack_descent_step θ hzero hmono
        let μ := η ∘ Equiv.swap j₀ ⟨j₀.val + 1, hj₀⟩
        have hih := ih μ (jackMeasure_lt_of_adjSwap η j₀ hj₀ hdesc)
        have hlt_μ : μ j₀ < μ ⟨j₀.val + 1, hj₀⟩ := by
          simpa [μ, Equiv.swap_apply_left, Equiv.swap_apply_right] using hdesc
        have hgap : 1 + θ ≤ cherednikEigenvalue θ μ ⟨j₀.val + 1, hj₀⟩ -
            cherednikEigenvalue θ μ j₀ :=
          cherednikEigenvalue_succ_sub_ge hθ.le μ j₀ hj₀ hlt_μ
        have hcoef_pos : 0 ≤ θ / (cherednikEigenvalue θ μ ⟨j₀.val + 1, hj₀⟩ -
            cherednikEigenvalue θ μ j₀) :=
          div_nonneg hθ.le (by linarith)
        rw [hrec, AddMonoidAlgebra.coeff_add, add_apply, adjSwap_apply, coeff_swapVar,
          coeff_C_mul]
        exact add_nonneg (hih _) (mul_nonneg hcoef_pos (hih m))

/-- Uniqueness of nonsymmetric Jack polynomials: for $\theta > 0$, any simultaneous eigenfunction
of all $\xi_k$ with eigenvalue $\bar{\eta}$ and coefficient $1$ at $x^\eta$ equals $E_\eta$. -/
theorem eq_nonsymmJack_of_cherednikOp_eq {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (η : Fin N → ℕ)
    {f : MvPolynomial (Fin N) ℝ}
    (heig : ∀ k : Fin N, cherednikOp N θ k f = cherednikEigenvalue θ η k • f)
    (hlead : f.coeff (Finsupp.equivFunOnFinite.symm η) = 1) :
    f = nonsymmJack N θ η := by
  by_contra hne
  let g := f - nonsymmJack N θ η
  have hg_ne : g ≠ 0 := sub_ne_zero.mpr hne
  have hg_supp : g.support.Nonempty :=
    Finset.ne_empty_iff_nonempty.mp (support_eq_empty.not.mpr hg_ne)
  obtain ⟨m₀, hm₀_mem, hm₀_max⟩ := exists_maximal_compLe g.support hg_supp
  have hm₀_ne : g.coeff m₀ ≠ 0 := mem_support_iff.mp hm₀_mem
  have hg_eig : ∀ k : Fin N, cherednikOp N θ k g = cherednikEigenvalue θ η k • g := fun k ↦ by
    simp only [g, map_sub, heig k, cherednikOp_nonsymmJack hθ η k, smul_sub]
  have hspec : ∀ k : Fin N, cherednikEigenvalue θ (⇑m₀) k = cherednikEigenvalue θ η k := by
    intro k
    have h1 := congrArg (fun p : MvPolynomial (Fin N) ℝ ↦ p.coeff m₀) (hg_eig k)
    rw [smul_eq_C_mul, coeff_C_mul] at h1
    have h2 : (cherednikOp N θ k g).coeff m₀ =
        ∑ ν ∈ g.support, g.coeff ν * (cherednikOp N θ k (monomial ν 1)).coeff m₀ := by
      conv_lhs => rw [g.as_sum, map_sum, coeff_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      have hsm : monomial ν (g.coeff ν) = g.coeff ν • monomial ν (1 : ℝ) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hsm, LinearMap.map_smul, smul_eq_C_mul, coeff_C_mul]
    have hsum_single : ∑ ν ∈ g.support,
          g.coeff ν * (cherednikOp N θ k (monomial ν 1)).coeff m₀ =
        g.coeff m₀ * cherednikEigenvalue θ (⇑m₀) k := by
      rw [← Finset.add_sum_erase _ _ hm₀_mem, (cherednikOp_monomial_triangular θ k m₀).2]
      have hrest : ∑ ν ∈ g.support.erase m₀,
          g.coeff ν * (cherednikOp N θ k (monomial ν 1)).coeff m₀ = 0 := by
        refine Finset.sum_eq_zero fun ν hν ↦ ?_
        have hν_supp := (mem_erase.mp hν).2
        have hν_ne := (mem_erase.mp hν).1
        suffices h0 : (cherednikOp N θ k (monomial ν 1)).coeff m₀ = 0 by rw [h0, mul_zero]
        by_contra hnz
        have hle := (cherednikOp_monomial_triangular θ k ν).1 m₀ (mem_support_iff.mpr hnz)
        exact hν_ne (hm₀_max ν hν_supp hle)
      rw [hrest, add_zero]
    rw [h2, hsum_single] at h1
    exact mul_left_cancel₀ hm₀_ne (h1.trans (mul_comm _ _))
  have hm₀_eq : m₀ = Finsupp.equivFunOnFinite.symm η := by
    ext k
    have := congrFun (cherednikEigenvalue_injective hθ (funext hspec)) k
    simpa using this
  have hg_lead : g.coeff (Finsupp.equivFunOnFinite.symm η) = 0 := by
    simp [g, hlead, coeff_nonsymmJack_self hθ η]
  exact hm₀_ne (hm₀_eq ▸ hg_lead)

/-! ### Explicit Nontrivial Witness ($N = 2$, $\eta = (1, 0)$) -/

/-- Explicit witness for $N = 2$, $\eta = (1, 0)$: for $\theta > 0$,
$E_{(1,0)}(x_0, x_1; \theta) = x_0 + \frac{\theta}{1 + \theta} x_1$. -/
theorem nonsymmJack_two_one_zero {θ : ℝ} (hθ : 0 < θ) :
    nonsymmJack 2 θ ![1, 0] = X 0 + C (θ / (1 + θ)) * X 1 := by
  symm
  refine eq_nonsymmJack_of_cherednikOp_eq hθ ![1, 0] ?_ ?_
  · intro k
    have h1θ : 1 + θ ≠ 0 := by linarith
    have hk_eq : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    have hd01 : divDiff (0 : Fin 2) 1 (X 0 : MvPolynomial (Fin 2) ℝ) = 1 :=
      divDiff_X_left (by decide)
    have hd10 : divDiff (1 : Fin 2) 0 (X 0 : MvPolynomial (Fin 2) ℝ) = -1 :=
      divDiff_X_right (by decide)
    have hd01' : divDiff (0 : Fin 2) 1 (X 1 : MvPolynomial (Fin 2) ℝ) = -1 :=
      divDiff_X_right (by decide)
    have hd10' : divDiff (1 : Fin 2) 0 (X 1 : MvPolynomial (Fin 2) ℝ) = 1 :=
      divDiff_X_left (by decide)
    rcases hk_eq with rfl | rfl
    · have hIio0 : Iio (0 : Fin 2) = ∅ := by ext j; simp
      have hIoi0 : Ioi (0 : Fin 2) = {1} := by ext j; fin_cases j <;> simp
      have heig0 : cherednikEigenvalue θ ![1, 0] 0 = 1 := by
        have hc1 : #{j : Fin 2 | j < 0 ∧ (![1, 0] : Fin 2 → ℕ) 0 ≤ ![1, 0] j} = 0 := by simp
        have hc2 : #{j : Fin 2 | 0 < j ∧ (![1, 0] : Fin 2 → ℕ) 0 < ![1, 0] j} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _; fin_cases j <;> simp
        rw [cherednikEigenvalue_apply, hc1, hc2]; simp
      rw [heig0, one_smul, cherednikOp_apply, hIio0, hIoi0, sum_empty, sum_singleton]
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, C_0, zero_mul, sub_zero, zero_add,
        map_add, pderiv_C_mul, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, add_zero, hd01]
      rw [divDiff_mul_of_swapVar_eq (swapVar_C 0 1 (θ / (1 + θ))), hd01']
      have hC : C (θ / (1 + θ)) * (C θ * -X (1 : Fin 2)) + C θ * (X (1 : Fin 2) * 1) =
          C (θ / (1 + θ)) * X (1 : Fin 2) := by
        have hc' : (C θ - C (θ / (1 + θ)) * C θ : MvPolynomial (Fin 2) ℝ) = C (θ / (1 + θ)) := by
          rw [← map_mul, ← map_sub]
          congr 1
          have hmul : (θ - θ / (1 + θ) * θ) * (1 + θ) = (θ / (1 + θ)) * (1 + θ) := by
            rw [sub_mul, mul_right_comm, div_mul_cancel₀ θ h1θ]
            ring
          exact mul_right_cancel₀ h1θ hmul
        calc C (θ / (1 + θ)) * (C θ * -X (1 : Fin 2)) + C θ * (X (1 : Fin 2) * 1)
            = (C θ - C (θ / (1 + θ)) * C θ) * X (1 : Fin 2) := by ring
          _ = C (θ / (1 + θ)) * X (1 : Fin 2) := by rw [hc']
      calc (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) +
            C θ * (X (1 : Fin 2) * (1 + C (θ / (1 + θ)) * -1))
          = X (0 : Fin 2) +
              (C (θ / (1 + θ)) * (C θ * -X (1 : Fin 2)) + C θ * (X (1 : Fin 2) * 1)) := by ring
        _ = X (0 : Fin 2) + C (θ / (1 + θ)) * X (1 : Fin 2) := by rw [hC]
    · have hIio1 : Iio (1 : Fin 2) = {0} := by ext j; fin_cases j <;> simp
      have hIoi1 : Ioi (1 : Fin 2) = ∅ := by ext j; fin_cases j <;> simp
      have heig1 : cherednikEigenvalue θ ![1, 0] 1 = -θ := by
        have hc1 : #{j : Fin 2 | j < 1 ∧ (![1, 0] : Fin 2 → ℕ) 1 ≤ ![1, 0] j} = 1 := by
          have hs : univ.filter (fun j : Fin 2 ↦ j < 1 ∧ (![1, 0] : Fin 2 → ℕ) 1 ≤ ![1, 0] j) =
              {0} := by ext j; fin_cases j <;> simp
          rw [hs, card_singleton]
        have hc2 : #{j : Fin 2 | 1 < j ∧ (![1, 0] : Fin 2 → ℕ) 1 < ![1, 0] j} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _; fin_cases j <;> simp
        rw [cherednikEigenvalue_apply, hc1, hc2]; simp
      rw [heig1, smul_eq_C_mul, cherednikOp_apply, hIio1, hIoi1, sum_empty, sum_singleton,
        add_zero]
      simp only [Fin.val_one, Nat.cast_one, mul_one, map_add, pderiv_C_mul,
        pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_one, zero_add, hd10]
      rw [divDiff_mul_of_swapVar_eq (swapVar_C 1 0 (θ / (1 + θ))), hd10']
      have hC1 : C (-θ) * (X (0 : Fin 2) + C (θ / (1 + θ)) * X (1 : Fin 2)) =
          -(C θ * X (0 : Fin 2)) + C (-(θ * (θ / (1 + θ)))) * X (1 : Fin 2) := by
        simp only [map_neg, map_mul]
        ring
      have hc' : (C (θ / (1 + θ)) - C θ : MvPolynomial (Fin 2) ℝ) =
          C (-(θ * (θ / (1 + θ)))) := by
        rw [← map_sub]
        congr 1
        have hmul : (θ / (1 + θ) - θ) * (1 + θ) = (-(θ * (θ / (1 + θ)))) * (1 + θ) := by
          rw [sub_mul, neg_mul, mul_assoc, div_mul_cancel₀ θ h1θ]
          ring
        exact mul_right_cancel₀ h1θ hmul
      have hC2 : C θ * (X (1 : Fin 2) * (-1 + C (θ / (1 + θ)) * 1)) -
            C θ * (X (0 : Fin 2) + C (θ / (1 + θ)) * X (1 : Fin 2)) +
            C (θ / (1 + θ)) * X (1 : Fin 2) =
          -(C θ * X (0 : Fin 2)) + C (-(θ * (θ / (1 + θ)))) * X (1 : Fin 2) := by
        calc C θ * (X (1 : Fin 2) * (-1 + C (θ / (1 + θ)) * 1)) -
              C θ * (X (0 : Fin 2) + C (θ / (1 + θ)) * X (1 : Fin 2)) +
              C (θ / (1 + θ)) * X (1 : Fin 2)
            = -(C θ * X (0 : Fin 2)) + (C (θ / (1 + θ)) - C θ) * X (1 : Fin 2) := by ring
          _ = -(C θ * X (0 : Fin 2)) + C (-(θ * (θ / (1 + θ)))) * X (1 : Fin 2) := by rw [hc']
      rw [hC1, ← hC2]
      ring
  · have hm0 : Finsupp.equivFunOnFinite.symm ![1, 0] = Finsupp.single (0 : Fin 2) 1 := by
      ext k; fin_cases k <;> simp
    have hmne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
      intro h
      have := Finsupp.ext_iff.mp h 0
      simp at this
    rw [hm0, AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_X, coeff_C_mul,
      MvPolynomial.coeff_X]
    simp [hmne]

end NonsymmetricJack

end TauCeti
