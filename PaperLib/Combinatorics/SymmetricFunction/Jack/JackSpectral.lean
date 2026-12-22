/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.CherednikIntertwiners

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Vector of Cherednik Operators

This module defines the Cherednik eigenvalue vector $\bar{\eta}$ associated to a composition
$\eta : \mathrm{Fin}\, N \to \mathbb{N}$ and proves its injectivity for $\theta > 0$, adjacent
swap covariance, spectral gap across ascending pairs, and Knop–Sahi cyclic shift covariance.

## Main declarations

- `TauCeti.cherednikEigenvalue`: spectral vector $\bar{\eta}_i$ of $\xi_i$.
- `TauCeti.cherednikEigenvalue_injective`: injectivity of $\eta \mapsto \bar{\eta}$ for
  $\theta > 0$.
- `TauCeti.cherednikEigenvalue_adjSwap`: adjacent swap covariance when $\eta_i \neq \eta_{i+1}$.
- `TauCeti.cherednikEigenvalue_succ_sub_ge`: spectral gap $\bar{\eta}_{i+1} - \bar{\eta}_i \ge
  1 + \theta$ when $\eta_i < \eta_{i+1}$ and $\theta \ge 0$.
- `TauCeti.knopSahiComp`, `TauCeti.cherednikEigenvalue_knopSahi_lt`,
  `TauCeti.cherednikEigenvalue_knopSahi_last`: Knop–Sahi composition shift and spectral shift.
-/

public section

namespace TauCeti

open Finset

/-! ### Cherednik Spectral Vector -/

section SpectralVector

/-- The Cherednik eigenvalue $\bar{\eta}_i$ for $\eta : \mathrm{Fin}\, N \to \mathbb{N}$
and $\theta$:
$$\bar{\eta}_i = \eta_i - \theta \bigl(\#\{j < i : \eta_i \le \eta_j\}
  + \#\{j > i : \eta_i < \eta_j\}\bigr).$$ -/
@[expose] def cherednikEigenvalue {K : Type*} [CommRing K] {N : ℕ} (θ : K)
    (η : Fin N → ℕ) (i : Fin N) : K :=
  (η i : K) - θ * ((#{j : Fin N | j < i ∧ η i ≤ η j} +
    #{j : Fin N | i < j ∧ η i < η j} : ℕ) : K)

theorem cherednikEigenvalue_def {K : Type*} [CommRing K] {N : ℕ} (θ : K)
    (η : Fin N → ℕ) (i : Fin N) :
    cherednikEigenvalue θ η i =
      (η i : K) - θ * ((#{j : Fin N | j < i ∧ η i ≤ η j} +
        #{j : Fin N | i < j ∧ η i < η j} : ℕ) : K) :=
  rfl

@[simp, grind =]
theorem cherednikEigenvalue_apply {K : Type*} [CommRing K] {N : ℕ} (θ : K)
    (η : Fin N → ℕ) (i : Fin N) :
    cherednikEigenvalue θ η i =
      (η i : K) - θ * ((#{j : Fin N | j < i ∧ η i ≤ η j} +
        #{j : Fin N | i < j ∧ η i < η j} : ℕ) : K) :=
  rfl

@[grind =]
theorem cherednikEigenvalue_zero {K : Type*} [CommRing K] {N : ℕ} (θ : K) (i : Fin N) :
    cherednikEigenvalue θ (0 : Fin N → ℕ) i = -(θ * (i.val : K)) := by
  have h1 : #{j : Fin N | j < i ∧ (0 : ℕ) ≤ 0} = i.val := by
    have hsub : (univ.filter (fun j : Fin N ↦ j < i ∧ (0 : ℕ) ≤ 0)).image Fin.val =
        Finset.range i.val := by
      ext a
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_range, Fin.lt_def]
      exact ⟨fun ⟨b, hb, hab⟩ ↦ hab ▸ hb.1,
        fun ha ↦ ⟨⟨a, lt_trans ha i.isLt⟩, ⟨ha, le_rfl⟩, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hsub, Finset.card_range]
  have h2 : #{j : Fin N | i < j ∧ (0 : ℕ) < 0} = 0 := by simp
  simp only [cherednikEigenvalue_apply, Pi.zero_apply]
  rw [h1, h2]
  simp

private def cherednikRank {N : ℕ} (η : Fin N → ℕ) (i : Fin N) : ℕ :=
  #{j : Fin N | η i < η j ∨ (η i = η j ∧ j < i)}

private lemma cherednikRank_eq {N : ℕ} (η : Fin N → ℕ) (i : Fin N) :
    #{j : Fin N | j < i ∧ η i ≤ η j} + #{j : Fin N | i < j ∧ η i < η j} =
      cherednikRank η i := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [mem_union, mem_filter, mem_univ, true_and]
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp only [hlt, not_lt_of_gt hlt, false_and, or_false, true_and, and_true]
      omega
    · simp
    · simp only [hgt, not_lt_of_gt hgt, false_and, false_or, true_and, and_false, or_false]
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [mem_filter, mem_univ, true_and] at hj1 hj2
    exact lt_asymm hj1.1 hj2.1

private lemma cherednikRank_sortDesc {N : ℕ} (η : Fin N → ℕ) (k : Fin N) :
    cherednikRank η (Tuple.sortDesc η k) = k.val := by
  let σ := Tuple.sortDesc η
  have hdesc := Tuple.eq_sortDesc_iff.mp (rfl : σ = Tuple.sortDesc η)
  have hanti : Antitone (η ∘ σ) := hdesc.1
  have hstab := hdesc.2
  have hcard : cherednikRank η (σ k) = #{t : Fin N | t < k} := by
    refine Finset.card_bij (fun j _ ↦ σ.symm j) (fun j hj ↦ ?_)
      (fun a _ b _ hab ↦ σ.symm.injective hab) (fun t ht ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_contra hkt
      rw [not_lt] at hkt
      have heq : σ (σ.symm j) = j := σ.apply_symm_apply j
      have hle : η j ≤ η (σ k) := by simpa [heq] using hanti hkt
      rcases hj with hlt | ⟨heqv, hjk⟩
      · exact not_lt_of_ge hle hlt
      · have hleσ : σ k ≤ σ (σ.symm j) := hstab hkt (by simp [heq, heqv])
        rw [heq] at hleσ
        exact not_lt_of_ge hleσ hjk
    · simp only [mem_filter, mem_univ, true_and] at ht ⊢
      refine ⟨σ t, ?_, σ.symm_apply_apply t⟩
      have hle : η (σ k) ≤ η (σ t) := hanti ht.le
      rcases hle.lt_or_eq with hlt | heqv
      · exact Or.inl hlt
      · exact Or.inr ⟨heqv, lt_of_le_of_ne (hstab ht.le heqv.symm) (σ.injective.ne ht.ne)⟩
  rw [hcard]
  have hsub : (univ.filter (fun t : Fin N ↦ t < k)).image Fin.val = Finset.range k.val := by
    ext a
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_range, Fin.lt_def]
    exact ⟨fun ⟨b, hb, hab⟩ ↦ hab ▸ hb, fun ha ↦ ⟨⟨a, lt_trans ha k.isLt⟩, ha, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hsub, Finset.card_range]

private lemma cherednikEigenvalue_sortDesc {K : Type*} [CommRing K] {N : ℕ} (θ : K)
    (η : Fin N → ℕ) (k : Fin N) :
    cherednikEigenvalue θ η (Tuple.sortDesc η k) =
      (η (Tuple.sortDesc η k) : K) - θ * (k.val : K) := by
  rw [cherednikEigenvalue_apply, cherednikRank_eq, cherednikRank_sortDesc]

/-- Injectivity of the Cherednik spectral vector $\eta \mapsto \bar{\eta}$ for $\theta > 0$. -/
theorem cherednikEigenvalue_injective {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {N : ℕ} {θ : K} (hθ : 0 < θ) :
    Function.Injective (cherednikEigenvalue (N := N) θ) := by
  intro η μ h_eq
  let u : Fin N → K := fun k ↦ cherednikEigenvalue θ η (Tuple.sortDesc η k)
  let v : Fin N → K := fun k ↦ cherednikEigenvalue θ μ (Tuple.sortDesc μ k)
  have hu_strict : StrictAnti u := fun a b hab ↦ by
    simp only [u, cherednikEigenvalue_sortDesc]
    have hle : (η (Tuple.sortDesc η b) : K) ≤ (η (Tuple.sortDesc η a) : K) :=
      Nat.cast_le.mpr ((Tuple.antitone_sortDesc η) hab.le)
    have hlt : θ * (a.val : K) < θ * (b.val : K) :=
      mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (Fin.lt_def.mp hab)) hθ
    linarith
  have hv_strict : StrictAnti v := fun a b hab ↦ by
    simp only [v, cherednikEigenvalue_sortDesc]
    have hle : (μ (Tuple.sortDesc μ b) : K) ≤ (μ (Tuple.sortDesc μ a) : K) :=
      Nat.cast_le.mpr ((Tuple.antitone_sortDesc μ) hab.le)
    have hlt : θ * (a.val : K) < θ * (b.val : K) :=
      mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (Fin.lt_def.mp hab)) hθ
    linarith
  have huv_eq : u = v := by
    have hv' : (cherednikEigenvalue θ η ∘ Tuple.sortDesc μ) = v := by
      ext k; simp only [Function.comp_apply, v, h_eq]
    have h1 : Antitone (cherednikEigenvalue θ η ∘ Tuple.sortDesc η) := hu_strict.antitone
    have h2 : Antitone (cherednikEigenvalue θ η ∘ Tuple.sortDesc μ) :=
      hv' ▸ hv_strict.antitone
    exact (Tuple.unique_antitone h1 h2).trans hv'
  have hημ_sort : ∀ k : Fin N, η (Tuple.sortDesc η k) = μ (Tuple.sortDesc μ k) := fun k ↦ by
    have hk := congrFun huv_eq k
    dsimp only [u, v] at hk
    rw [cherednikEigenvalue_sortDesc, cherednikEigenvalue_sortDesc] at hk
    have hcast : (η (Tuple.sortDesc η k) : K) = (μ (Tuple.sortDesc μ k) : K) := by linarith
    exact Nat.cast_injective hcast
  have hspec_inj : Function.Injective (cherednikEigenvalue θ η) := by
    have hcomp : Function.Injective (cherednikEigenvalue θ η ∘ Tuple.sortDesc η) :=
      hu_strict.injective
    intro a b hab
    have := hcomp (show (cherednikEigenvalue θ η ∘ Tuple.sortDesc η) ((Tuple.sortDesc η).symm a) =
        (cherednikEigenvalue θ η ∘ Tuple.sortDesc η) ((Tuple.sortDesc η).symm b) by
      simpa using hab)
    exact (Tuple.sortDesc η).symm.injective this
  have hperm : ∀ k : Fin N, Tuple.sortDesc η k = Tuple.sortDesc μ k := fun k ↦ by
    apply hspec_inj
    have hk := congrFun huv_eq k
    dsimp only [u, v] at hk
    rwa [← h_eq] at hk
  ext i
  have h1 := hημ_sort ((Tuple.sortDesc η).symm i)
  rw [← hperm ((Tuple.sortDesc η).symm i), Equiv.apply_symm_apply] at h1
  exact h1

/-- Swapping two adjacent indices $i, i+1$ with $\eta_i \neq \eta_{i+1}$ permutes the
Cherednik eigenvalues identically. -/
theorem cherednikEigenvalue_adjSwap {K : Type*} [CommRing K] {N : ℕ} (θ : K)
    (η : Fin N → ℕ) (i : Fin N) (hi : i.val + 1 < N) (hne : η i ≠ η ⟨i.val + 1, hi⟩)
    (k : Fin N) :
    cherednikEigenvalue θ (η ∘ Equiv.swap i ⟨i.val + 1, hi⟩) k =
      cherednikEigenvalue θ η (Equiv.swap i ⟨i.val + 1, hi⟩ k) := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  let s := Equiv.swap i i'
  rw [cherednikEigenvalue_apply, cherednikEigenvalue_apply, cherednikRank_eq, cherednikRank_eq]
  congr 3
  refine Finset.card_bij (fun j _ ↦ s j) (fun j hj ↦ ?_)
    (fun a _ b _ hab ↦ s.injective hab) (fun t ht ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hj ⊢
    rcases hj with hlt | ⟨heq, hjk⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      by_cases hki : k = i
      · rw [hki] at heq hjk ⊢
        have hsi : s i = i' := Equiv.swap_apply_left i i'
        have hji' : j ≠ i' := by
          intro h; rw [h, Equiv.swap_apply_right, hsi] at heq; exact hne heq.symm
        have hji : j ≠ i := Fin.ne_of_val_ne (Fin.lt_def.mp hjk).ne
        rw [hsi, Equiv.swap_apply_of_ne_of_ne hji hji']
        exact Fin.lt_def.mpr (by
          change j.val < i.val + 1
          exact lt_trans (Fin.lt_def.mp hjk) (Nat.lt_succ_self _))
      · by_cases hki' : k = i'
        · rw [hki'] at heq hjk ⊢
          have hsi' : s i' = i := Equiv.swap_apply_right i i'
          have hji : j ≠ i := by
            intro h; rw [h, Equiv.swap_apply_left, hsi'] at heq; exact hne heq
          have hji' : j ≠ i' := Fin.ne_of_val_ne (Fin.lt_def.mp hjk).ne
          rw [hsi', Equiv.swap_apply_of_ne_of_ne hji hji']
          exact Fin.lt_def.mpr (by
            have hlt' : j.val < i.val + 1 := Fin.lt_def.mp hjk
            have hne' : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
            omega)
        · have hsk : s k = k := Equiv.swap_apply_of_ne_of_ne hki hki'
          rw [hsk]
          by_cases hji : j = i
          · rw [hji, Equiv.swap_apply_left]
            exact Fin.lt_def.mpr (by
              have : i.val < k.val := Fin.lt_def.mp (hji ▸ hjk)
              have : k.val ≠ i.val + 1 := fun h ↦ hki' (Fin.ext h)
              change i.val + 1 < k.val; omega)
          · by_cases hji' : j = i'
            · rw [hji', Equiv.swap_apply_right]
              exact lt_trans (Fin.lt_def.mpr (by change i.val < i.val + 1; omega)) (hji' ▸ hjk)
            · rwa [Equiv.swap_apply_of_ne_of_ne hji hji']
  · simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at ht ⊢
    refine ⟨s t, ?_, Equiv.swap_apply_self i i' t⟩
    rw [Equiv.swap_apply_self]
    rcases ht with hlt | ⟨heq, htk⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      by_cases hki : k = i
      · rw [hki] at heq htk ⊢
        have hsi : s i = i' := Equiv.swap_apply_left i i'
        rw [hsi] at heq htk
        have hti : t ≠ i := by
          intro h; rw [h] at heq; exact hne heq.symm
        have hti' : t ≠ i' := Fin.ne_of_val_ne (Fin.lt_def.mp htk).ne
        rw [Equiv.swap_apply_of_ne_of_ne hti hti']
        exact Fin.lt_def.mpr (by
          have hlt' : t.val < i.val + 1 := Fin.lt_def.mp htk
          have hne' : t.val ≠ i.val := fun h ↦ hti (Fin.ext h)
          omega)
      · by_cases hki' : k = i'
        · rw [hki'] at heq htk ⊢
          have hsi' : s i' = i := Equiv.swap_apply_right i i'
          rw [hsi'] at heq htk
          have hti' : t ≠ i' := by
            intro h; rw [h] at heq; exact hne heq
          have hti : t ≠ i := Fin.ne_of_val_ne (Fin.lt_def.mp htk).ne
          rw [Equiv.swap_apply_of_ne_of_ne hti hti']
          exact lt_trans htk (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
        · have hsk : s k = k := Equiv.swap_apply_of_ne_of_ne hki hki'
          rw [hsk] at heq htk
          by_cases hti : t = i
          · rw [hti, Equiv.swap_apply_left]
            exact Fin.lt_def.mpr (by
              have : i.val < k.val := Fin.lt_def.mp (hti ▸ htk)
              have : k.val ≠ i.val + 1 := fun h ↦ hki' (Fin.ext h)
              change i.val + 1 < k.val; omega)
          · by_cases hti' : t = i'
            · rw [hti', Equiv.swap_apply_right]
              exact Fin.lt_def.mpr (by
                have hlt' : i.val + 1 < k.val := Fin.lt_def.mp (hti' ▸ htk)
                omega)
            · rwa [Equiv.swap_apply_of_ne_of_ne hti hti']

/-- Spectral gap across an ascending adjacent pair: if $\eta_i < \eta_{i+1}$ and $\theta \ge 0$,
then $\bar{\eta}_{i+1} - \bar{\eta}_i \ge 1 + \theta$. -/
theorem cherednikEigenvalue_succ_sub_ge {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {N : ℕ} {θ : K} (hθ : 0 ≤ θ) (η : Fin N → ℕ)
    (i : Fin N) (hi : i.val + 1 < N) (hlt : η i < η ⟨i.val + 1, hi⟩) :
    1 + θ ≤ cherednikEigenvalue θ η ⟨i.val + 1, hi⟩ - cherednikEigenvalue θ η i := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  have hlt' : η i < η i' := hlt
  have hsub : #{j : Fin N | η i' < η j ∨ (η i' = η j ∧ j < i')} + 1 ≤
      #{j : Fin N | η i < η j ∨ (η i = η j ∧ j < i)} := by
    let S' := univ.filter (fun j : Fin N ↦ η i' < η j ∨ (η i' = η j ∧ j < i'))
    let S := univ.filter (fun j : Fin N ↦ η i < η j ∨ (η i = η j ∧ j < i))
    have hnot : i' ∉ S' := by simp [S']
    have hin : i' ∈ S := by simp only [S, mem_filter, mem_univ, true_and]; exact Or.inl hlt'
    have hsub' : insert i' S' ⊆ S := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hjS'
      · exact hin
      · simp only [S', S, mem_filter, mem_univ, true_and] at hjS' ⊢
        exact Or.inl (lt_of_lt_of_le hlt' (by rcases hjS' with h | ⟨h, _⟩ <;> omega))
    have hcard := Finset.card_le_card hsub'
    rwa [Finset.card_insert_of_notMem hnot] at hcard
  have h1 : (η i : K) + 1 ≤ (η i' : K) := by exact_mod_cast hlt'
  have hrank : ((cherednikRank η i' : ℕ) : K) + 1 ≤ ((cherednikRank η i : ℕ) : K) := by
    exact_mod_cast hsub
  rw [cherednikEigenvalue_apply, cherednikEigenvalue_apply, cherednikRank_eq, cherednikRank_eq]
  nlinarith

/-- Knop–Sahi cyclic shift on compositions: shifts coordinates cyclically and increments the
last entry. -/
@[expose] def knopSahiComp {N : ℕ} [NeZero N] (η : Fin N → ℕ) (k : Fin N) : ℕ :=
  if k = ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ then η 0 + 1 else η (k + 1)

@[simp, grind =]
theorem knopSahiComp_last {N : ℕ} [NeZero N] (η : Fin N → ℕ) :
    knopSahiComp η ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ = η 0 + 1 := by
  simp [knopSahiComp]

theorem knopSahiComp_of_ne_last {N : ℕ} [NeZero N] (η : Fin N → ℕ) {k : Fin N}
    (hk : k ≠ ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩) :
    knopSahiComp η k = η (k + 1) := by
  simp [knopSahiComp, hk]

/-- Spectral shift under `knopSahiComp` for $i + 1 < N$. -/
theorem cherednikEigenvalue_knopSahi_lt {K : Type*} [CommRing K] {N : ℕ} [NeZero N]
    (θ : K) (η : Fin N → ℕ) (i : Fin N) (hi : i.val + 1 < N) :
    cherednikEigenvalue θ (knopSahiComp η) i =
      cherednikEigenvalue θ η ⟨i.val + 1, hi⟩ := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  let i' : Fin N := ⟨i.val + 1, hi⟩
  have hilast : i ≠ last := Fin.ne_of_val_ne (by change i.val ≠ N - 1; omega)
  have hi_eq : knopSahiComp η i = η i' := by
    simp only [knopSahiComp, last, hilast, ↓reduceIte]
    congr 1
    ext
    have h1 : 1 < N := by omega
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hi]
  have hrank : cherednikRank (knopSahiComp η) i = cherednikRank η i' := by
    refine Finset.card_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_)
      (fun a _ b _ hab ↦ add_right_cancel hab) (fun t ht ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and] at hj ⊢
      rw [hi_eq] at hj
      by_cases hjlast : j = last
      · subst hjlast
        have hlast1 : last + 1 = (0 : Fin N) := by
          ext
          have h1 : 1 < N := by omega
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1]
          simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, last]
          rw [show N - 1 + 1 = N by omega, Nat.mod_self]
        rw [hlast1]
        have hjv : knopSahiComp η last = η 0 + 1 := by simp [knopSahiComp, last]
        rw [hjv] at hj
        have h0i' : (0 : Fin N) < i' := Fin.lt_def.mpr (by simp [i'])
        have hnot_li : ¬ last < i := not_lt_of_ge (Fin.le_def.mpr (by change i.val ≤ N - 1; omega))
        have hle : η i' ≤ η 0 := by
          rcases hj with h | ⟨h, hli⟩
          · omega
          · exact absurd hli hnot_li
        rcases hle.lt_or_eq with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, h0i'⟩
      · have hjlt : j.val + 1 < N := by
          have := j.isLt
          have : j.val ≠ N - 1 := fun h ↦ hjlast (Fin.ext h)
          omega
        have hjv : knopSahiComp η j = η (j + 1) := by simp [knopSahiComp, last, hjlast]
        rw [hjv] at hj
        rcases hj with h | ⟨h, hji⟩
        · exact Or.inl h
        · refine Or.inr ⟨h, Fin.lt_def.mpr ?_⟩
          have h1 : 1 < N := by omega
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hjlt]
          exact Nat.succ_lt_succ (Fin.lt_def.mp hji)
    · simp only [mem_filter, mem_univ, true_and] at ht ⊢
      refine ⟨t - 1, ?_, sub_add_cancel t 1⟩
      rw [hi_eq]
      by_cases ht0 : t = 0
      · subst ht0
        have h01 : (0 : Fin N) - 1 = last := by
          ext
          have h1 : 1 < N := by omega
          simp [last, zero_sub, Fin.val_neg', Nat.mod_eq_of_lt h1,
            Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos N) zero_lt_one)]
        rw [h01]
        have hjv : knopSahiComp η last = η 0 + 1 := by simp [knopSahiComp, last]
        have hil : i < last := Fin.lt_def.mpr (by change i.val < N - 1; omega)
        rw [hjv]
        have hle : η i' ≤ η 0 := by rcases ht with h | ⟨h, _⟩ <;> omega
        omega
      · have htpos : 0 < t.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ht0)
        have ht1_ne : t - 1 ≠ last := by
          intro h
          have hv := congrArg Fin.val h
          have h1 : 1 < N := by omega
          rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (by
            rw [Fin.val_one', Nat.mod_eq_of_lt h1]; omega)),
            Fin.val_one', Nat.mod_eq_of_lt h1] at hv
          simp only [last] at hv
          omega
        have hjv : knopSahiComp η (t - 1) = η t := by
          simp [knopSahiComp, last, ht1_ne, sub_add_cancel]
        rw [hjv]
        rcases ht with h | ⟨h, hti'⟩
        · exact Or.inl h
        · refine Or.inr ⟨h, Fin.lt_def.mpr ?_⟩
          have h1 : 1 < N := by omega
          rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (by
            rw [Fin.val_one', Nat.mod_eq_of_lt h1]; omega)),
            Fin.val_one', Nat.mod_eq_of_lt h1]
          have : t.val < i.val + 1 := Fin.lt_def.mp hti'
          omega
  rw [cherednikEigenvalue_apply, cherednikEigenvalue_apply, cherednikRank_eq, cherednikRank_eq,
    hi_eq, hrank]

/-- Spectral shift under `knopSahiComp` at the last index $N - 1$. -/
theorem cherednikEigenvalue_knopSahi_last {K : Type*} [CommRing K] {N : ℕ} [NeZero N]
    (θ : K) (η : Fin N → ℕ) :
    cherednikEigenvalue θ (knopSahiComp η) ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ =
      cherednikEigenvalue θ η 0 + 1 := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  have hlast_val : knopSahiComp η last = η 0 + 1 := by simp [knopSahiComp, last]
  have hrank : cherednikRank (knopSahiComp η) last = cherednikRank η 0 := by
    refine Finset.card_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_)
      (fun a _ b _ hab ↦ add_right_cancel hab) (fun t ht ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_cases hjlast : j = last
      · subst hjlast; rw [hlast_val] at hj; omega
      · have hjv : knopSahiComp η j = η (j + 1) := by simp [knopSahiComp, last, hjlast]
        rw [hlast_val, hjv] at hj
        exact Or.inl (by rcases hj with h | ⟨h, _⟩ <;> omega)
    · simp only [mem_filter, mem_univ, true_and] at ht ⊢
      have hlt : η 0 < η t := by
        rcases ht with h | ⟨_, ht0⟩
        · exact h
        · exact absurd ht0 (Fin.not_lt_zero _)
      have ht0 : t ≠ 0 := fun h ↦ by subst h; exact lt_irrefl _ hlt
      have htpos : 0 < t.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ht0)
      have h1 : 1 < N := lt_of_le_of_lt htpos t.isLt
      have ht1_ne : t - 1 ≠ last := by
        intro h
        have hv := congrArg Fin.val h
        rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (by
          rw [Fin.val_one', Nat.mod_eq_of_lt h1]; omega)),
          Fin.val_one', Nat.mod_eq_of_lt h1] at hv
        simp only [last] at hv
        omega
      refine ⟨t - 1, ?_, sub_add_cancel t 1⟩
      have hjv : knopSahiComp η (t - 1) = η t := by
        simp [knopSahiComp, last, ht1_ne, sub_add_cancel]
      rw [hlast_val, hjv]
      have hle : η 0 + 1 ≤ η t := hlt
      rcases hle.lt_or_eq with hgt | heq
      · exact Or.inl hgt
      · exact Or.inr ⟨heq, lt_of_le_of_ne (Fin.le_def.mpr (by change (t - 1).val ≤ N - 1; omega))
          ht1_ne⟩
  rw [cherednikEigenvalue_apply, cherednikEigenvalue_apply, cherednikRank_eq, cherednikRank_eq,
    hlast_val, hrank]
  push_cast
  ring

end SpectralVector

end TauCeti
