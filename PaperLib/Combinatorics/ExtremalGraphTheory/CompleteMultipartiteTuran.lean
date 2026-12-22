/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import PaperLib.Combinatorics.ExtremalGraphTheory.TuranGood
public import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovMultipartite
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Turán-Goodness for Complete Multipartite Graphs and Cliques

This module establishes balancing inequalities for complete multipartite copy counts on top of
Zykov symmetrization (`PaperLib.Combinatorics.ExtremalGraphTheory.ZykovMultipartite`) and
proves exact generalized Turán counts and Turán-goodness for near-balanced complete multipartite
graphs and cliques (Zykov's theorem).

## Main declarations

* `SimpleGraph.copyCount_completeMultipartiteGraph_le_turanGraph`: every `K_{k+1}`-free finite
  graph on `N` vertices has at most as many copies of a near-balanced complete `k`-partite graph
  `K_{s_0, ..., s_{k-1}}` (`1 ≤ s i`, `s i ≤ s j + 1`) as `turanGraph N k`.
* `SimpleGraph.generalizedExtremalNumber_completeMultipartiteGraph_top`,
  `SimpleGraph.isTuranGood_completeMultipartiteGraph`: exact Turán number and `(k + 1)`-Turán-
  goodness for near-balanced complete `k`-partite graphs.
* `SimpleGraph.generalizedExtremalNumber_top_top_eq_copyCount_turanGraph`,
  `SimpleGraph.isTuranGood_top`: Zykov's theorem (`ex(N, K_r, K_{k+1}) = N(K_r, T_k(N))` and
  `(k + 1)`-Turán-goodness of `K_r` for `1 ≤ r ≤ k`).

## References

* Dániel Gerbner, *On Turán-good graphs*, arXiv:2012.12646 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset

namespace SimpleGraph

section BalancingAndTuranGood

private abbrev PartGraph {k : ℕ} (s : Fin k → ℕ) :
    SimpleGraph (Σ i : Fin k, Fin (s i)) :=
  completeMultipartiteGraph (fun i : Fin k ↦ Fin (s i))

private lemma fin_heq_of_val_eq {m n : ℕ} (h : m = n) (x : Fin m) (y : Fin n)
    (hv : x.val = y.val) : x ≍ y := by
  subst h; exact heq_of_eq (Fin.ext hv)

private lemma labelledCopyCount_partGraph_eq_sum_perm {k : ℕ} (n s : Fin k → ℕ)
    (hs : ∀ i : Fin k, 1 ≤ s i) :
    (PartGraph n).labelledCopyCount (PartGraph s) =
      ∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, (n (σ i)).descFactorial (s i) := by
  classical
  rw [← card_injective_hom_eq_labelledCopyCount]
  let rep (i : Fin k) : Fin (s i) := ⟨0, hs i⟩
  let Target := Σ σ : Equiv.Perm (Fin k), ∀ i : Fin k, Fin (s i) ↪ Fin (n (σ i))
  have hTarget_card : Nat.card Target =
      ∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, (n (σ i)).descFactorial (s i) := by
    rw [Nat.card_sigma]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [← hTarget_card]
  refine Nat.card_congr
    { toFun := fun ⟨φ, hinj⟩ ↦
        have hpart_inj : Function.Injective (fun i : Fin k ↦ (φ ⟨i, rep i⟩).1) := fun i j hEq ↦ by
          by_contra hne
          exact (φ.map_rel' hne : (PartGraph n).Adj (φ ⟨i, rep i⟩) (φ ⟨j, rep j⟩)) hEq
        let σ : Equiv.Perm (Fin k) := Equiv.ofBijective (fun i ↦ (φ ⟨i, rep i⟩).1)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hpart_inj, rfl⟩)
        have hσ_eq : ∀ (i : Fin k) (x : Fin (s i)), (φ ⟨i, x⟩).1 = σ i := fun i x ↦ by
          have hdiff : ∀ j ≠ i, (φ ⟨j, rep j⟩).1 ≠ (φ ⟨i, x⟩).1 := fun j hji' hEq' ↦
            (φ.map_rel' hji' : (PartGraph n).Adj (φ ⟨j, rep j⟩) (φ ⟨i, x⟩)) hEq'
          have hbij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hpart_inj, rfl⟩
          obtain ⟨j₀, hj₀⟩ := hbij.2 (φ ⟨i, x⟩).1
          by_cases hj₀i : j₀ = i
          · rw [← hj₀, hj₀i]; rfl
          · exact absurd hj₀ (hdiff j₀ hj₀i)
        ⟨σ, fun i ↦
          { toFun := fun x ↦ finCongr (congrArg n (hσ_eq i x)) (φ ⟨i, x⟩).2
            inj' := fun x y hEq ↦ by
              have hval : (φ ⟨i, x⟩).2.val = (φ ⟨i, y⟩).2.val := congrArg Fin.val hEq
              have hsnd : (φ ⟨i, x⟩).2 ≍ (φ ⟨i, y⟩).2 :=
                fin_heq_of_val_eq (congrArg n ((hσ_eq i x).trans (hσ_eq i y).symm)) _ _ hval
              have hEq2 := hinj (Sigma.ext ((hσ_eq i x).trans (hσ_eq i y).symm) hsnd)
              exact eq_of_heq (Sigma.ext_iff.mp hEq2).2 }⟩
      invFun := fun ⟨σ, g⟩ ↦
        ⟨{ toFun := fun z ↦ ⟨σ z.1, g z.1 z.2⟩
           map_rel' := fun {a b} hab hEq ↦ hab (σ.injective hEq) },
         fun ⟨a1, a2⟩ ⟨b1, b2⟩ hEq ↦ by
           have hSigma := Sigma.ext_iff.mp hEq
           have h1 : a1 = b1 := σ.injective hSigma.1
           subst h1
           exact Sigma.ext rfl (heq_of_eq ((g a1).injective (eq_of_heq hSigma.2)))⟩
      left_inv := fun ⟨φ, hinj⟩ ↦ by
        apply Subtype.ext; apply RelHom.ext; rintro ⟨i, x⟩
        dsimp only
        have hpart_inj : Function.Injective (fun j : Fin k ↦ (φ ⟨j, rep j⟩).1) :=
          fun a b hEq ↦ by
            by_contra hne
            exact (φ.map_rel' hne : (PartGraph n).Adj (φ ⟨a, rep a⟩) (φ ⟨b, rep b⟩)) hEq
        have hbij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hpart_inj, rfl⟩
        have h1 : (φ ⟨i, x⟩).1 = (Equiv.ofBijective (fun j ↦ (φ ⟨j, rep j⟩).1) hbij) i := by
          have hdiff : ∀ j ≠ i, (φ ⟨j, rep j⟩).1 ≠ (φ ⟨i, x⟩).1 := fun j hji' hEq' ↦
            (φ.map_rel' hji' : (PartGraph n).Adj (φ ⟨j, rep j⟩) (φ ⟨i, x⟩)) hEq'
          obtain ⟨j₀, hj₀⟩ := hbij.2 (φ ⟨i, x⟩).1
          by_cases hj₀i : j₀ = i
          · rw [← hj₀, hj₀i]; rfl
          · exact absurd hj₀ (hdiff j₀ hj₀i)
        exact Sigma.ext h1.symm (fin_heq_of_val_eq (congrArg n h1.symm) _ _ rfl)
      right_inv := fun ⟨σ, g⟩ ↦ by
        refine Sigma.ext (Equiv.ext fun _ ↦ rfl) ?_
        refine Function.hfunext rfl fun i j hij ↦ ?_
        subst hij
        refine heq_of_eq (Function.Embedding.ext fun x ↦ ?_)
        exact Fin.ext rfl }

private lemma descFactorial_swap_two_le {a b p q : ℕ} (hab : b ≤ a)
    (hpq : p ≤ q + 1) (hqp : q ≤ p + 1) :
    (a + 2).descFactorial p * b.descFactorial q +
      (a + 2).descFactorial q * b.descFactorial p ≤
    (a + 1).descFactorial p * (b + 1).descFactorial q +
      (a + 1).descFactorial q * (b + 1).descFactorial p := by
  suffices h : ∀ {a b r : ℕ}, b ≤ a →
      (a + 2).descFactorial (r + 1) * b.descFactorial r +
        (a + 2).descFactorial r * b.descFactorial (r + 1) ≤
      (a + 1).descFactorial (r + 1) * (b + 1).descFactorial r +
        (a + 1).descFactorial r * (b + 1).descFactorial (r + 1) by
    rcases Nat.lt_trichotomy p q with hlt | rfl | hgt
    · have hq : q = p + 1 := by omega
      subst hq
      rw [add_comm ((a + 2).descFactorial p * b.descFactorial (p + 1)),
        add_comm ((a + 1).descFactorial p * (b + 1).descFactorial (p + 1))]
      exact h hab
    · suffices hdiag : (a + 2).descFactorial p * b.descFactorial p ≤
          (a + 1).descFactorial p * (b + 1).descFactorial p by omega
      cases p with
      | zero => simp
      | succ r =>
        by_cases hbr : b < r + 1
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hbr, mul_zero]; exact Nat.zero_le _
        · push Not at hbr
          rw [Nat.succ_descFactorial_succ (a + 1), Nat.succ_descFactorial_succ b,
            Nat.descFactorial_succ (a + 1), Nat.descFactorial_succ b]
          have hlin : (a + 2) * (b - r) ≤ (a + 1 - r) * (b + 1) := by
            zify [show r ≤ a + 1 by omega, show r ≤ b by omega]; nlinarith
          calc _
              = (a + 1).descFactorial r * b.descFactorial r * ((a + 2) * (b - r)) := by ring
            _ ≤ (a + 1).descFactorial r * b.descFactorial r * ((a + 1 - r) * (b + 1)) :=
                Nat.mul_le_mul_left _ hlin
            _ = _ := by ring
    · have hp : p = q + 1 := by omega
      subst hp; exact h hab
  intro a b r hab
  cases r with
  | zero =>
    simp only [zero_add, Nat.descFactorial_zero, Nat.descFactorial_one, mul_one, one_mul]
    omega
  | succ m =>
    by_cases hbm : b < m + 1
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hbm,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : b < m + 2),
        mul_zero, mul_zero, add_zero]
      exact Nat.zero_le _
    · push Not at hbm
      have h1 : (a + 2).descFactorial (m + 2) =
          (a + 2) * (a + 1).descFactorial m * (a + 1 - m) := by
        rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]; ring
      have h2 : (a + 2).descFactorial (m + 1) = (a + 2) * (a + 1).descFactorial m :=
        Nat.succ_descFactorial_succ _ _
      have h3 : (a + 1).descFactorial (m + 2) =
          (a + 1).descFactorial m * (a + 1 - m) * (a - m) := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, show a + 1 - (m + 1) = a - m by omega]
        ring
      have h4 : (a + 1).descFactorial (m + 1) = (a + 1).descFactorial m * (a + 1 - m) := by
        rw [Nat.descFactorial_succ]; ring
      have g1 : (b + 1).descFactorial (m + 2) = (b + 1) * b.descFactorial m * (b - m) := by
        rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]; ring
      have g2 : (b + 1).descFactorial (m + 1) = (b + 1) * b.descFactorial m :=
        Nat.succ_descFactorial_succ _ _
      have g3 : b.descFactorial (m + 2) = b.descFactorial m * (b - m) * (b - 1 - m) := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, show b - (m + 1) = b - 1 - m by omega]
        ring
      have g4 : b.descFactorial (m + 1) = b.descFactorial m * (b - m) := by
        rw [Nat.descFactorial_succ]; ring
      rw [h1, h2, h3, h4, g1, g2, g3, g4]
      have hlin : (a + 2) * (b - m) * ((a + 1 - m) + (b - 1 - m)) ≤
          (a + 1 - m) * (b + 1) * ((a - m) + (b - m)) := by
        have hsum_eq : (a + 1 - m) + (b - 1 - m) = (a - m) + (b - m) := by omega
        have hfac : (a + 2) * (b - m) ≤ (a + 1 - m) * (b + 1) := by
          zify [show m ≤ a + 1 by omega, show m ≤ b by omega]
          nlinarith [show (m : ℤ) + 1 ≤ b by exact_mod_cast hbm,
            show (b : ℤ) ≤ a by exact_mod_cast hab]
        rw [hsum_eq]
        exact Nat.mul_le_mul_right _ hfac
      calc (a + 2) * (a + 1).descFactorial m * (a + 1 - m) * (b.descFactorial m * (b - m)) +
            (a + 2) * (a + 1).descFactorial m * (b.descFactorial m * (b - m) * (b - 1 - m))
          = (a + 1).descFactorial m * b.descFactorial m *
              ((a + 2) * (b - m) * ((a + 1 - m) + (b - 1 - m))) := by ring
        _ ≤ (a + 1).descFactorial m * b.descFactorial m *
              ((a + 1 - m) * (b + 1) * ((a - m) + (b - m))) :=
            Nat.mul_le_mul_left _ hlin
        _ = (a + 1).descFactorial m * (a + 1 - m) * (a - m) * ((b + 1) * b.descFactorial m) +
            (a + 1).descFactorial m * (a + 1 - m) * ((b + 1) * b.descFactorial m * (b - m)) := by
          ring

private lemma swap_coord_sum_eq {k : ℕ} (f : Fin k → ℕ) {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀)
    (f' : Fin k → ℕ) (hother : ∀ x, x ≠ i₀ → x ≠ j₀ → f' x = f x) :
    ∑ i : Fin k, f' i + f i₀ + f j₀ = ∑ i : Fin k, f i + f' i₀ + f' j₀ := by
  have hi₀ : i₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ i₀
  have hj₀ : j₀ ∈ (Finset.univ : Finset (Fin k)).erase i₀ :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩
  rw [← Finset.add_sum_erase Finset.univ f' hi₀,
    ← Finset.add_sum_erase (Finset.univ.erase i₀) f' hj₀,
    ← Finset.add_sum_erase Finset.univ f hi₀,
    ← Finset.add_sum_erase (Finset.univ.erase i₀) f hj₀]
  have hrest : ∑ x ∈ (Finset.univ.erase i₀).erase j₀, f' x =
      ∑ x ∈ (Finset.univ.erase i₀).erase j₀, f x :=
    Finset.sum_congr rfl fun x hx ↦ hother x
      (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
  rw [hrest]; ring

private lemma swap_step_sum_sq_lt {k : ℕ} (m : Fin k → ℕ) {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀)
    (hgt : m j₀ + 1 < m i₀) (E : ℕ) (hE : ∑ i : Fin k, (m i) ^ 2 ≤ E + 1) :
    let m' : Fin k → ℕ := Function.update (Function.update m i₀ (m i₀ - 1)) j₀ (m j₀ + 1)
    ∑ i : Fin k, (m' i) ^ 2 ≤ E := by
  intro m'
  have hother : ∀ x, x ≠ i₀ → x ≠ j₀ → m' x = m x := fun x hxi hxj ↦ by
    simp [m', Function.update_of_ne hxj, Function.update_of_ne hxi]
  have hm'i : m' i₀ = m i₀ - 1 := by simp [m', Function.update_of_ne hij, Function.update_self]
  have hm'j : m' j₀ = m j₀ + 1 := by simp [m', Function.update_self]
  have h1 := swap_coord_sum_eq (fun x ↦ (m x) ^ 2) hij (fun x ↦ (m' x) ^ 2)
    (fun x hxi hxj ↦ by rw [hother x hxi hxj])
  have hsq_lt : (m' i₀) ^ 2 + (m' j₀) ^ 2 < (m i₀) ^ 2 + (m j₀) ^ 2 := by
    zify [show 1 ≤ m i₀ by omega] at hm'i
    have hm'j_z : (m' j₀ : ℤ) = (m j₀ : ℤ) + 1 := by exact_mod_cast hm'j
    zify
    rw [hm'i, hm'j_z]
    nlinarith [show (m j₀ : ℤ) + 2 ≤ (m i₀ : ℤ) by exact_mod_cast hgt]
  omega

private lemma exists_perm_balancedPartSizes {k : ℕ} (N : ℕ) (m : Fin k → ℕ)
    (hnear : ∀ i j : Fin k, m i ≤ m j + 1) (hsum : ∑ i : Fin k, m i = N) :
    ∃ ρ : Fin k ≃ Fin k, ∀ i : Fin k, balancedPartSizes N k (ρ i) = m i := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  · have hq : ∀ i : Fin k, m i = N / k ∨ m i = N / k + 1 := fun i ↦ by
      by_cases hlt : m i < N / k
      · exfalso
        have hall : ∀ j : Fin k, m j ≤ N / k := fun j ↦ by have := hnear j i; omega
        have hslt := Finset.sum_lt_sum (fun j _ ↦ hall j) ⟨i, Finset.mem_univ i, hlt⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hslt
        have hdm := Nat.div_add_mod N k; omega
      · by_cases hgt : N / k + 1 < m i
        · exfalso
          have hall : ∀ j : Fin k, N / k + 1 ≤ m j := fun j ↦ by have := hnear i j; omega
          have hsgt := Finset.sum_lt_sum (fun j _ ↦ hall j) ⟨i, Finset.mem_univ i, hgt⟩
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsgt
          have hdm := Nat.div_add_mod N k
          have hmod := Nat.mod_lt N hk_pos
          have hmul : k * (N / k + 1) = k * (N / k) + k := Nat.mul_succ k (N / k)
          omega
        · omega
    let Shi := Finset.univ.filter fun i : Fin k ↦ m i = N / k + 1
    have hShi : Shi.card = N % k := by
      have hs : ∑ i : Fin k, m i = k * (N / k) + Shi.card := by
        have hd : ∀ i : Fin k, m i = N / k + if i ∈ Shi then 1 else 0 := fun i ↦ by
          by_cases hi : i ∈ Shi
          · have hmi : m i = N / k + 1 := (Finset.mem_filter.mp hi).2
            simp [hi, hmi]
          · rcases hq i with h0 | h1
            · simp [hi, h0]
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩) hi
        simp_rw [hd]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      have hdm := Nat.div_add_mod N k; omega
    let Thi := Finset.univ.filter fun i : Fin k ↦ i.val < N % k
    have hThi : Thi.card = N % k := by
      have hlt : N % k ≤ k := le_of_lt (Nat.mod_lt N hk_pos)
      rw [← Fintype.card_fin (N % k), ← Finset.card_univ]
      refine Finset.card_bij
        (fun (i : Fin k) hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    let eHi : Shi ≃ Thi := Fintype.equivOfCardEq (by simp [hShi, hThi])
    let eLo : (Finset.univ \ Shi : Finset (Fin k)) ≃ (Finset.univ \ Thi : Finset (Fin k)) :=
      Fintype.equivOfCardEq (by
        have h1 : (Finset.univ \ Shi).card = Finset.univ.card - Shi.card :=
          Finset.card_sdiff_of_subset (Finset.subset_univ _)
        have h2 : (Finset.univ \ Thi).card = Finset.univ.card - Thi.card :=
          Finset.card_sdiff_of_subset (Finset.subset_univ _)
        simp only [Fintype.card_coe]; omega)
    let f : Fin k → Fin k := fun i ↦
      if hi : i ∈ Shi then (eHi ⟨i, hi⟩).val
      else (eLo ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).val
    have hfinj : Function.Injective f := fun i j hEq ↦ by
      dsimp only [f] at hEq
      split_ifs at hEq with hi hj hj
      · exact Subtype.mk.inj (eHi.injective (Subtype.ext hEq))
      · exfalso
        have hmem := (eHi ⟨i, hi⟩).property
        have hj' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        have hnot := (Finset.mem_sdiff.mp (eLo ⟨j, hj'⟩).property).2
        exact hnot (hEq ▸ hmem)
      · exfalso
        have hmem := (eHi ⟨j, hj⟩).property
        have hi' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        have hnot := (Finset.mem_sdiff.mp (eLo ⟨i, hi'⟩).property).2
        exact hnot (hEq.symm ▸ hmem)
      · exact Subtype.mk.inj (eLo.injective (Subtype.ext hEq))
    refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩),
      fun i ↦ ?_⟩
    rw [Equiv.ofBijective_apply]
    dsimp only [f]
    split_ifs with hi
    · have hlt : (eHi ⟨i, hi⟩).val.val < N % k := (Finset.mem_filter.mp (eHi ⟨i, hi⟩).property).2
      have hni : m i = N / k + 1 := (Finset.mem_filter.mp hi).2
      simp [balancedPartSizes_def, hlt, hni]
    · have hi' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      have hnot : (eLo ⟨i, hi'⟩).val ∈ Finset.univ \ Thi := (eLo ⟨i, hi'⟩).property
      have hnot_lt : ¬ (eLo ⟨i, hi'⟩).val.val < N % k := fun hlt ↦
        (Finset.mem_sdiff.mp hnot).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have hni : m i = N / k := by
        rcases hq i with h0 | h1
        · exact h0
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩) hi
      simp [balancedPartSizes_def, hnot_lt, hni]

private lemma labelledCopyCount_partGraph_swap_le {k : ℕ} (n s : Fin k → ℕ)
    (hs : ∀ i : Fin k, 1 ≤ s i) (hbal : ∀ i j : Fin k, s i ≤ s j + 1)
    {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀) (hstep : n j₀ + 2 ≤ n i₀) :
    let n' : Fin k → ℕ := Function.update (Function.update n i₀ (n i₀ - 1)) j₀ (n j₀ + 1)
    (PartGraph n).labelledCopyCount (PartGraph s) ≤
      (PartGraph n').labelledCopyCount (PartGraph s) := by
  classical
  intro n'
  rw [labelledCopyCount_partGraph_eq_sum_perm n s hs,
    labelledCopyCount_partGraph_eq_sum_perm n' s hs]
  let τ : Equiv.Perm (Fin k) := Equiv.swap i₀ j₀
  have hpair_sum : ∀ (f : Equiv.Perm (Fin k) → ℕ),
      2 * ∑ σ : Equiv.Perm (Fin k), f σ =
        ∑ σ : Equiv.Perm (Fin k), (f σ + f (τ * σ)) := fun f ↦ by
    rw [Finset.sum_add_distrib, two_mul]; congr 1
    exact (Equiv.sum_comp (Equiv.mulLeft τ) f).symm
  suffices h2 :
      2 * ∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, (n (σ i)).descFactorial (s i) ≤
      2 * ∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, (n' (σ i)).descFactorial (s i) by
    omega
  rw [hpair_sum, hpair_sum]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  let a := n i₀ - 2
  let b := n j₀
  have ha_eq : n i₀ = a + 2 := by dsimp only [a]; omega
  have ha'_eq : n' i₀ = a + 1 := by
    simp only [n', Function.update_of_ne hij, Function.update_self, a]; omega
  have hb'_eq : n' j₀ = b + 1 := by simp only [n', Function.update_self, b]
  have hother : ∀ x : Fin k, x ≠ i₀ → x ≠ j₀ → n' x = n x := fun x hxi hxj ↦ by
    simp only [n', Function.update_of_ne hxj, Function.update_of_ne hxi]
  let u := σ.symm i₀
  let v := σ.symm j₀
  have huv : u ≠ v := fun h ↦ hij (σ.symm.injective h)
  have hσu : σ u = i₀ := σ.apply_symm_apply i₀
  have hσv : σ v = j₀ := σ.apply_symm_apply j₀
  have hτσu : (τ * σ) u = j₀ := by simp [τ, hσu]
  have hτσv : (τ * σ) v = i₀ := by simp [τ, hσv]
  have hτσ_other : ∀ x : Fin k, x ≠ u → x ≠ v → (τ * σ) x = σ x := fun x hxu hxv ↦ by
    have h1 : σ x ≠ i₀ := fun h ↦ hxu (σ.symm_apply_apply x ▸ congrArg σ.symm h)
    have h2 : σ x ≠ j₀ := fun h ↦ hxv (σ.symm_apply_apply x ▸ congrArg σ.symm h)
    simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  let rest := (Finset.univ.erase u).erase v
  have hprod_split : ∀ (m : Fin k → ℕ) (ρ : Equiv.Perm (Fin k)),
      ∏ i : Fin k, (m (ρ i)).descFactorial (s i) =
        (m (ρ u)).descFactorial (s u) * (m (ρ v)).descFactorial (s v) *
          ∏ i ∈ rest, (m (ρ i)).descFactorial (s i) := fun m ρ ↦ by
    have hu_mem : u ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ u
    have hv_mem : v ∈ (Finset.univ : Finset (Fin k)).erase u :=
      Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.mul_prod_erase Finset.univ _ hu_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_mem]
    dsimp only [rest]; ring
  let R := ∏ i ∈ rest, (n (σ i)).descFactorial (s i)
  have hR_τσ : ∏ i ∈ rest, (n ((τ * σ) i)).descFactorial (s i) = R :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [hτσ_other i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        (Finset.mem_erase.mp hi).1]
  have hR_n'σ : ∏ i ∈ rest, (n' (σ i)).descFactorial (s i) = R :=
    Finset.prod_congr rfl fun i hi ↦ by
      have hne_v : i ≠ v := (Finset.mem_erase.mp hi).1
      have hne_u : i ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [hother (σ i) (fun h ↦ hne_u (σ.symm_apply_apply i ▸ congrArg σ.symm h))
        (fun h ↦ hne_v (σ.symm_apply_apply i ▸ congrArg σ.symm h))]
  have hR_n'τσ : ∏ i ∈ rest, (n' ((τ * σ) i)).descFactorial (s i) = R :=
    Finset.prod_congr rfl fun i hi ↦ by
      have hne_v : i ≠ v := (Finset.mem_erase.mp hi).1
      have hne_u : i ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [hτσ_other i hne_u hne_v,
        hother (σ i) (fun h ↦ hne_u (σ.symm_apply_apply i ▸ congrArg σ.symm h))
          (fun h ↦ hne_v (σ.symm_apply_apply i ▸ congrArg σ.symm h))]
  rw [hprod_split n σ, hprod_split n (τ * σ), hprod_split n' σ, hprod_split n' (τ * σ),
    hR_τσ, hR_n'σ, hR_n'τσ, hσu, hσv, hτσu, hτσv, ha_eq, ha'_eq, hb'_eq]
  have hab_le : b ≤ a := by dsimp only [a, b]; omega
  rw [← add_mul, ← add_mul,
    mul_comm ((n j₀).descFactorial (s u)), mul_comm ((n j₀ + 1).descFactorial (s u))]
  exact Nat.mul_le_mul_right R (descFactorial_swap_two_le hab_le (hbal u v) (hbal v u))

private lemma labelledCopyCount_partGraph_le_balanced_aux {k : ℕ} (s : Fin k → ℕ)
    (hs : ∀ i : Fin k, 1 ≤ s i) (hbal : ∀ i j : Fin k, s i ≤ s j + 1) (N : ℕ) :
    ∀ (E : ℕ) (n : Fin k → ℕ),
      (∑ i : Fin k, (n i) ^ 2) ≤ E → (∑ i : Fin k, n i = N) →
      (PartGraph n).labelledCopyCount (PartGraph s) ≤
        (PartGraph (balancedPartSizes N k)).labelledCopyCount (PartGraph s) := by
  intro E
  induction E with
  | zero =>
    intro n hE hsum
    have hn_zero : ∀ i : Fin k, n i = 0 := fun i ↦ by
      have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((n j) ^ 2)) (Finset.mem_univ i)
      nlinarith
    have hN_zero : N = 0 := by rw [← hsum]; exact Finset.sum_eq_zero fun i _ ↦ hn_zero i
    have hbal_zero : balancedPartSizes N k = n := by
      ext i; simp [balancedPartSizes_def, hN_zero, hn_zero i]
    rw [hbal_zero]
  | succ E ih =>
    intro n hE hsum
    by_cases hnear : ∀ i j : Fin k, n i ≤ n j + 1
    · obtain ⟨ρ, hρ⟩ := exists_perm_balancedPartSizes N n hnear hsum
      have hiso : PartGraph n ≃g PartGraph (balancedPartSizes N k) :=
        { toFun := fun z ↦ ⟨ρ z.1, (finCongr (hρ z.1).symm) z.2⟩
          invFun := fun z ↦
            ⟨ρ.symm z.1, (finCongr (by conv_lhs => rw [← ρ.apply_symm_apply z.1, hρ])) z.2⟩
          left_inv := fun ⟨i, x⟩ ↦
            Sigma.ext (ρ.symm_apply_apply i)
              (fin_heq_of_val_eq (congrArg n (ρ.symm_apply_apply i)) _ _ rfl)
          right_inv := fun ⟨i, x⟩ ↦
            Sigma.ext (ρ.apply_symm_apply i)
              (fin_heq_of_val_eq (congrArg (balancedPartSizes N k) (ρ.apply_symm_apply i)) _ _ rfl)
          map_rel_iff' := fun {a b} ↦ by
            simp only [PartGraph, completeMultipartiteGraph, comap_adj]
            exact ⟨fun h hEq ↦ h (congrArg ρ hEq), fun h hEq ↦ h (ρ.injective hEq)⟩ }
      rw [labelledCopyCount_iso_congr hiso .refl]
    · push Not at hnear
      obtain ⟨i₀, j₀, hgt⟩ := hnear
      have hij : i₀ ≠ j₀ := fun h ↦ by subst h; omega
      let n' : Fin k → ℕ := Function.update (Function.update n i₀ (n i₀ - 1)) j₀ (n j₀ + 1)
      have hswap := labelledCopyCount_partGraph_swap_le n s hs hbal hij (by omega)
      have hother : ∀ x, x ≠ i₀ → x ≠ j₀ → n' x = n x := fun x hxi hxj ↦ by
        simp [n', Function.update_of_ne hxj, Function.update_of_ne hxi]
      have hn'i : n' i₀ = n i₀ - 1 := by simp [n', Function.update_of_ne hij, Function.update_self]
      have hn'j : n' j₀ = n j₀ + 1 := by simp [n', Function.update_self]
      have hsum' : ∑ i : Fin k, n' i = N := by
        have h1 := swap_coord_sum_eq n hij n' hother; omega
      exact hswap.trans (ih n' (swap_step_sum_sq_lt n hij hgt E hE) hsum')

/-- **Turán-maximality for balanced or near-balanced complete multipartite graphs.** If
`s : Fin k → ℕ` satisfies `1 ≤ s i` and `s i ≤ s j + 1` for all `i, j` (in particular,
`K_{b, ..., b}` and `K_{b-1, b, ..., b}` for `b ≥ 1`), then every `K_{k+1}`-free finite graph `G`
on `N` vertices has at most as many copies of `completeMultipartiteGraph s` as `turanGraph N k`. -/
theorem copyCount_completeMultipartiteGraph_le_turanGraph
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) (hcf : G.CliqueFree (k + 1))
    (s : Fin k → ℕ) (hs : ∀ i : Fin k, 1 ≤ s i) (hbal : ∀ i j : Fin k, s i ≤ s j + 1) :
    G.copyCount (completeMultipartiteGraph (fun i : Fin k ↦ Fin (s i))) ≤
      (turanGraph (Fintype.card V) k).copyCount
        (completeMultipartiteGraph (fun i : Fin k ↦ Fin (s i))) := by
  obtain ⟨n, hn_sum, hzykov⟩ := exists_copyCount_completeMultipartiteGraph_le G hcf s
  have hbal_lab := labelledCopyCount_partGraph_le_balanced_aux s hs hbal (Fintype.card V)
    (∑ i : Fin k, (n i) ^ 2) n le_rfl hn_sum
  have h1 := labelledCopyCount_eq_card_iso_mul_copyCount (PartGraph n) (PartGraph s)
  have h2 := labelledCopyCount_eq_card_iso_mul_copyCount
    (PartGraph (balancedPartSizes (Fintype.card V) k)) (PartGraph s)
  have haut_pos : 0 < Nat.card (PartGraph s ≃g PartGraph s) :=
    Nat.card_pos_iff.mpr ⟨⟨SimpleGraph.Iso.refl⟩,
      Finite.of_injective (fun e : PartGraph s ≃g PartGraph s ↦ (e : _ → _))
        RelIso.coe_fn_injective⟩
  rw [h1, h2] at hbal_lab
  have hbal_copy := Nat.le_of_mul_le_mul_left hbal_lab haut_pos
  have hiso := completeMultipartiteBalancedIsoTuranGraph (Fintype.card V) k hk
  rw [copyCount_iso_congr hiso .refl] at hbal_copy
  exact hzykov.trans hbal_copy

/-- **Exact generalized Turán number for near-balanced complete multipartite graphs.** For
`1 ≤ k` and `s : Fin k → ℕ` with `1 ≤ s i` and `s i ≤ s j + 1`,
`ex(N, K_{s_1, ..., s_k}, K_{k+1}) = N(K_{s_1, ..., s_k}, T_k(N))` for every `N : ℕ`. -/
theorem generalizedExtremalNumber_completeMultipartiteGraph_top
    {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℕ) (hs : ∀ i : Fin k, 1 ≤ s i)
    (hbal : ∀ i j : Fin k, s i ≤ s j + 1) (N : ℕ) :
    generalizedExtremalNumber N
      (completeMultipartiteGraph (fun i : Fin k ↦ Fin (s i)))
      (⊤ : SimpleGraph (Fin (k + 1))) =
    (turanGraph N k).copyCount
      (completeMultipartiteGraph (fun i : Fin k ↦ Fin (s i))) := by
  classical
  apply le_antisymm
  · rw [generalizedExtremalNumber_le_iff]
    intro G hfree
    have hcf : G.CliqueFree (k + 1) := by rwa [cliqueFree_iff_free_top_fin]
    have hle := copyCount_completeMultipartiteGraph_le_turanGraph G hk hcf s hs hbal
    rwa [Fintype.card_fin] at hle
  · refine copyCount_le_generalizedExtremalNumber (Fintype.card_fin N) ?_
    rw [← cliqueFree_iff_free_top_fin]
    exact turanGraph_cliqueFree (by omega)

/-- Every balanced or near-balanced complete `k`-partite graph (`1 ≤ k`, `1 ≤ s i`,
`s i ≤ s j + 1`) is `(k + 1)`-Turán-good. -/
theorem isTuranGood_completeMultipartiteGraph
    {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℕ) (hs : ∀ i : Fin k, 1 ≤ s i)
    (hbal : ∀ i j : Fin k, s i ≤ s j + 1) :
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (s i))).IsTuranGood
      (⊤ : SimpleGraph (Fin (k + 1))) := by
  rw [isTuranGood_iff]
  refine ⟨k, ?_, Eventually.of_forall fun N ↦
    generalizedExtremalNumber_completeMultipartiteGraph_top hk s hs hbal N⟩
  rw [chromaticNumber_top, Fintype.card_fin]

private lemma elemSymm_le_balanced {k : ℕ} (r N : ℕ) :
    ∀ (E : ℕ) (m : Fin k → ℕ),
      (∑ i : Fin k, (m i) ^ 2) ≤ E → (∑ i : Fin k, m i = N) →
      ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard r, ∏ i ∈ I, m i ≤
        ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
          ∏ i ∈ I, balancedPartSizes N k i := by
  intro E
  induction E with
  | zero =>
    intro m hE hsum
    have hm0 : ∀ i : Fin k, m i = 0 := fun i ↦ by
      have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((m j) ^ 2)) (Finset.mem_univ i)
      nlinarith
    have hN0 : N = 0 := by rw [← hsum]; exact Finset.sum_eq_zero fun i _ ↦ hm0 i
    have hbeq : balancedPartSizes N k = m := funext fun i ↦ by
      simp [balancedPartSizes_def, hN0, hm0 i]
    rw [hbeq]
  | succ E ih =>
    intro m hE hsum
    by_cases hnear : ∀ i j : Fin k, m i ≤ m j + 1
    · obtain ⟨ρ, hρ⟩ := exists_perm_balancedPartSizes N m hnear hsum
      exact le_of_eq (Finset.sum_bij (fun I _ ↦ I.map ρ.toEmbedding)
        (fun I hI ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp hI).2⟩)
        (fun I₁ _ I₂ _ hEq ↦ by
          ext x
          have hx : ρ x ∈ I₁.map ρ.toEmbedding ↔ ρ x ∈ I₂.map ρ.toEmbedding := by rw [hEq]
          simpa only [Finset.mem_map, Equiv.coe_toEmbedding, ρ.injective.eq_iff,
            exists_eq_right] using hx)
        (fun J hJ ↦ ⟨J.map ρ.symm.toEmbedding,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp hJ).2⟩,
          by ext x; simp⟩)
        (fun I _ ↦ by
          rw [Finset.prod_map]
          exact Finset.prod_congr rfl fun i _ ↦ (hρ i).symm))
    · push Not at hnear
      obtain ⟨i₀, j₀, hgt⟩ := hnear
      have hij : i₀ ≠ j₀ := fun h ↦ by subst h; omega
      let m' : Fin k → ℕ := Function.update (Function.update m i₀ (m i₀ - 1)) j₀ (m j₀ + 1)
      have hother : ∀ x, x ≠ i₀ → x ≠ j₀ → m' x = m x := fun x hxi hxj ↦ by
        simp [m', Function.update_of_ne hxj, Function.update_of_ne hxi]
      have hm'i : m' i₀ = m i₀ - 1 := by simp [m', Function.update_of_ne hij, Function.update_self]
      have hm'j : m' j₀ = m j₀ + 1 := by simp [m', Function.update_self]
      have helem_swap :
          ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard r, ∏ i ∈ I, m i ≤
            ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard r, ∏ i ∈ I, m' i := by
        let P := (Finset.univ : Finset (Fin k)).powersetCard r
        let P00 := P.filter fun I ↦ i₀ ∉ I ∧ j₀ ∉ I
        let P11 := P.filter fun I ↦ i₀ ∈ I ∧ j₀ ∈ I
        let P10 := P.filter fun I ↦ i₀ ∈ I ∧ j₀ ∉ I
        let P01 := P.filter fun I ↦ i₀ ∉ I ∧ j₀ ∈ I
        have hdecomp : ∀ (f : Fin k → ℕ), ∑ I ∈ P, ∏ i ∈ I, f i =
            ∑ I ∈ P00, ∏ i ∈ I, f i + ∑ I ∈ P11, ∏ i ∈ I, f i +
            (∑ I ∈ P10, ∏ i ∈ I, f i + ∑ I ∈ P01, ∏ i ∈ I, f i) := fun f ↦ by
          have h1 : P = (P00 ∪ P11) ∪ (P10 ∪ P01) := by
            ext I; simp only [P00, P11, P10, P01, Finset.mem_union, Finset.mem_filter]; tauto
          have hd1 : Disjoint P00 P11 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.1 h2.1
          have hd2 : Disjoint P10 P01 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
          have hd3 : Disjoint (P00 ∪ P11) (P10 ∪ P01) := by
            rw [Finset.disjoint_union_left, Finset.disjoint_union_right,
              Finset.disjoint_union_right]
            exact ⟨⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.1 h2.1,
              Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2 h2.2⟩,
              ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2,
              Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1⟩⟩
          conv_lhs => rw [h1]
          rw [Finset.sum_union hd3, Finset.sum_union hd1, Finset.sum_union hd2]
        rw [hdecomp m, hdecomp m']
        have h00_eq : ∑ I ∈ P00, ∏ i ∈ I, m i = ∑ I ∈ P00, ∏ i ∈ I, m' i :=
          Finset.sum_congr rfl fun I hI ↦ Finset.prod_congr rfl fun x hx ↦
            (hother x (fun h ↦ (Finset.mem_filter.mp hI).2.1 (h ▸ hx))
              (fun h ↦ (Finset.mem_filter.mp hI).2.2 (h ▸ hx))).symm
        have h11_le : ∑ I ∈ P11, ∏ i ∈ I, m i ≤ ∑ I ∈ P11, ∏ i ∈ I, m' i := by
          refine Finset.sum_le_sum fun I hI ↦ ?_
          have hmem := (Finset.mem_filter.mp hI).2
          have hj_er : j₀ ∈ I.erase i₀ := Finset.mem_erase.mpr ⟨hij.symm, hmem.2⟩
          rw [← Finset.mul_prod_erase I m hmem.1,
            ← Finset.mul_prod_erase (I.erase i₀) m hj_er,
            ← Finset.mul_prod_erase I m' hmem.1,
            ← Finset.mul_prod_erase (I.erase i₀) m' hj_er]
          have hrest : ∏ x ∈ (I.erase i₀).erase j₀, m x =
              ∏ x ∈ (I.erase i₀).erase j₀, m' x :=
            Finset.prod_congr rfl fun x hx ↦
              (hother x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                (Finset.mem_erase.mp hx).1).symm
          rw [hrest, hm'i, hm'j, ← mul_assoc, ← mul_assoc]
          refine Nat.mul_le_mul_right _ ?_
          zify [show 1 ≤ m i₀ by omega]
          nlinarith [show (m j₀ : ℤ) + 2 ≤ (m i₀ : ℤ) by exact_mod_cast hgt]
        let swapIJ (I : Finset (Fin k)) : Finset (Fin k) := insert j₀ (I.erase i₀)
        have hbij_gen : ∀ (f : Fin k → ℕ),
            ∑ I ∈ P01, ∏ i ∈ I, f i = ∑ I ∈ P10, ∏ i ∈ swapIJ I, f i := fun f ↦
          (Finset.sum_bij (fun I _ ↦ swapIJ I)
            (fun I hI ↦ by
              rcases Finset.mem_filter.mp hI with ⟨hIP, hiI, hjI⟩
              rcases Finset.mem_powersetCard.mp hIP with ⟨-, hIcard⟩
              refine Finset.mem_filter.mpr
                ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
                by simp [swapIJ, hij], by simp [swapIJ]⟩
              dsimp only [swapIJ]
              have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i₀, hiI⟩
              have hjnot : j₀ ∉ I.erase i₀ := fun h ↦ hjI (Finset.mem_of_mem_erase h)
              rw [Finset.card_insert_of_notMem hjnot, Finset.card_erase_of_mem hiI]; omega)
            (fun I₁ hI₁ I₂ hI₂ hEq ↦ by
              have h1 := (Finset.mem_filter.mp hI₁).2
              have h2 := (Finset.mem_filter.mp hI₂).2
              ext x
              by_cases hxi : x = i₀
              · subst hxi; simp [h1.1, h2.1]
              · by_cases hxj : x = j₀
                · subst hxj; simp [h1.2, h2.2]
                · have hx_mem : x ∈ swapIJ I₁ ↔ x ∈ swapIJ I₂ := by rw [hEq]
                  simpa [swapIJ, hxi, hxj] using hx_mem)
            (fun J hJ ↦ by
              rcases Finset.mem_filter.mp hJ with ⟨hJP, hiJ, hjJ⟩
              rcases Finset.mem_powersetCard.mp hJP with ⟨-, hJcard⟩
              refine ⟨insert i₀ (J.erase j₀), Finset.mem_filter.mpr
                ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
                  by simp, by simp [hij.symm]⟩, ?_⟩
              · have hpos : 0 < J.card := Finset.card_pos.mpr ⟨j₀, hjJ⟩
                have hinot : i₀ ∉ J.erase j₀ := fun h ↦ hiJ (Finset.mem_of_mem_erase h)
                rw [Finset.card_insert_of_notMem hinot, Finset.card_erase_of_mem hjJ]; omega
              · ext x
                simp only [swapIJ, Finset.mem_insert, Finset.mem_erase]
                by_cases hxi : x = i₀
                · subst hxi; simp [hiJ, hij]
                · by_cases hxj : x = j₀
                  · subst hxj; simp [hjJ, hij.symm]
                  · simp [hxi, hxj])
            (fun _ _ ↦ rfl)).symm
        have h10_01_eq : ∑ I ∈ P10, ∏ i ∈ I, m i + ∑ I ∈ P01, ∏ i ∈ I, m i =
            ∑ I ∈ P10, ∏ i ∈ I, m' i + ∑ I ∈ P01, ∏ i ∈ I, m' i := by
          rw [hbij_gen m, hbij_gen m', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I hI ↦ ?_
          rcases Finset.mem_filter.mp hI with ⟨-, hiI, hjI⟩
          have hj_not : j₀ ∉ I.erase i₀ := fun h ↦ hjI (Finset.mem_of_mem_erase h)
          rw [← Finset.mul_prod_erase I m hiI, ← Finset.mul_prod_erase I m' hiI,
            Finset.prod_insert hj_not, Finset.prod_insert hj_not, ← add_mul, ← add_mul]
          have hrest : ∏ i ∈ I.erase i₀, m i = ∏ i ∈ I.erase i₀, m' i :=
            Finset.prod_congr rfl fun x hx ↦
              (hother x (Finset.mem_erase.mp hx).1
                (fun h ↦ hjI (h ▸ Finset.mem_of_mem_erase hx))).symm
          rw [hrest, hm'i, hm'j]; congr 1; omega
        omega
      have hsum' : ∑ i : Fin k, m' i = N := by
        have h1 := swap_coord_sum_eq m hij m' hother; omega
      exact helem_swap.trans (ih m' (swap_step_sum_sq_lt m hij hgt E hE) hsum')

private lemma labelledCopyCount_partGraph_top_eq_sum_emb {k r : ℕ} (m : Fin k → ℕ) :
    (PartGraph m).labelledCopyCount (⊤ : SimpleGraph (Fin r)) =
      ∑ f : Fin r ↪ Fin k, ∏ i : Fin r, m (f i) := by
  classical
  rw [← card_injective_hom_eq_labelledCopyCount]
  let Target := Σ f : Fin r ↪ Fin k, ∀ i : Fin r, Fin (m (f i))
  have hTarget_card : Nat.card Target =
      ∑ f : Fin r ↪ Fin k, ∏ i : Fin r, m (f i) := by
    rw [Nat.card_sigma]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Nat.card_pi]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [← hTarget_card]
  refine Nat.card_congr
    { toFun := fun ⟨φ, _⟩ ↦
        let f : Fin r ↪ Fin k :=
          { toFun := fun i ↦ (φ i).1
            inj' := fun i j hEq ↦ by
              by_contra hne
              exact (φ.map_rel' hne : (PartGraph m).Adj (φ i) (φ j)) hEq }
        ⟨f, fun i ↦ (φ i).2⟩
      invFun := fun ⟨f, g⟩ ↦
        ⟨{ toFun := fun i ↦ ⟨f i, g i⟩
           map_rel' := fun {a b} hab hEq ↦ hab (f.injective hEq) },
         fun a b hEq ↦ f.injective (congrArg Sigma.fst hEq)⟩
      left_inv := fun ⟨φ, _⟩ ↦ by
        apply Subtype.ext; apply RelHom.ext; intro i
        exact Sigma.ext rfl (heq_of_eq rfl)
      right_inv := fun ⟨f, g⟩ ↦ by
        refine Sigma.ext (Function.Embedding.ext fun _ ↦ rfl) ?_
        refine Function.hfunext rfl fun i j hij ↦ ?_
        subst hij; exact heq_of_eq rfl }

/-- **Zykov's theorem (1949), exact form.** For `1 ≤ r ≤ k` and every `N : ℕ`,
`ex(N, K_r, K_{k+1}) = N(K_r, T_k(N))`. -/
theorem generalizedExtremalNumber_top_top_eq_copyCount_turanGraph {r k : ℕ} (hr : 1 ≤ r)
    (hrk : r ≤ k) (N : ℕ) :
    generalizedExtremalNumber N (⊤ : SimpleGraph (Fin r)) (⊤ : SimpleGraph (Fin (k + 1))) =
      (turanGraph N k).copyCount (⊤ : SimpleGraph (Fin r)) := by
  classical
  apply le_antisymm
  · rw [generalizedExtremalNumber_le_iff]
    intro G hfree
    have hcf : G.CliqueFree (k + 1) := by rwa [cliqueFree_iff_free_top_fin]
    let sPad : Fin k → ℕ := fun i ↦ if i.val < r then 1 else 0
    obtain ⟨n, hn_sum, hzykov⟩ := exists_copyCount_completeMultipartiteGraph_le G hcf sPad
    rw [Fintype.card_fin] at hn_sum
    have hisoTopPad : (⊤ : SimpleGraph (Fin r)) ≃g PartGraph sPad :=
      { toFun := fun i ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hrk⟩,
          ⟨0, by dsimp only [sPad]; simp [i.isLt]⟩⟩
        invFun := fun ⟨i, x⟩ ↦ ⟨i.val, by
          dsimp only [sPad] at x
          split_ifs at x with hi
          · exact hi
          · exact Fin.elim0 x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨i, x⟩ ↦ by
          have hi : i.val < r := by
            dsimp only [sPad] at x
            split_ifs at x with h
            · exact h
            · exact Fin.elim0 x
          refine Sigma.ext (Fin.ext rfl) (fin_heq_of_val_eq (by simp) _ _ ?_)
          have hlt := x.isLt
          dsimp only [sPad] at hlt
          simp only [hi, ↓reduceIte] at hlt
          dsimp only
          omega
        map_rel_iff' := by
          intro a b; simp [PartGraph, completeMultipartiteGraph, Fin.ext_iff] }
    have hbal_iso := completeMultipartiteBalancedIsoTuranGraph N k (by omega)
    rw [← copyCount_iso_congr hbal_iso .refl]
    have hcopy_eq_sum : ∀ (m : Fin k → ℕ),
        (PartGraph m).copyCount (⊤ : SimpleGraph (Fin r)) =
          ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard r, ∏ i ∈ I, m i := by
      intro m
      have hlab := labelledCopyCount_partGraph_top_eq_sum_emb (r := r) m
      have haut :
          Nat.card ((⊤ : SimpleGraph (Fin r)) ≃g (⊤ : SimpleGraph (Fin r))) = r.factorial := by
        let eAut :
            ((⊤ : SimpleGraph (Fin r)) ≃g (⊤ : SimpleGraph (Fin r))) ≃ Equiv.Perm (Fin r) :=
          { toFun := fun φ ↦ φ.toEquiv
            invFun := fun σ ↦
              { toEquiv := σ
                map_rel_iff' := fun {a b} ↦ by simp }
            left_inv := fun φ ↦ by ext x; rfl
            right_inv := fun σ ↦ by ext x; rfl }
        rw [Nat.card_congr eAut, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      have hord :=
        labelledCopyCount_eq_card_iso_mul_copyCount (PartGraph m) (⊤ : SimpleGraph (Fin r))
      rw [haut] at hord
      have hperm_to_emb : ∑ f : Fin r ↪ Fin k, ∏ i : Fin r, m (f i) =
          r.factorial * ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard r, ∏ i ∈ I, m i := by
        have hfiber : ∀ I ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
            (Finset.univ.filter fun f : Fin r ↪ Fin k ↦ Finset.univ.image f = I).card =
              r.factorial := by
          intro I hI
          rcases Finset.mem_powersetCard.mp hI with ⟨-, hIcard⟩
          let eI : Fin r ≃ I := Fintype.equivOfCardEq
            (by simp [hIcard] : Fintype.card (Fin r) = Fintype.card I)
          have hcard_perm : Fintype.card (Equiv.Perm (Fin r)) = r.factorial := by
            rw [Fintype.card_perm, Fintype.card_fin]
          rw [← hcard_perm, ← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun ⟨f, hf⟩ ↦
                (Equiv.ofBijective (fun i : Fin r ↦ (⟨f i, by
                  rw [← (Finset.mem_filter.mp hf).2]
                  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : I))
                  ((Fintype.bijective_iff_injective_and_card _).mpr
                    ⟨fun a b h ↦ f.injective (Subtype.mk.inj h), by simp [hIcard]⟩)).trans eI.symm
              invFun := fun τ ↦
                ⟨{ toFun := fun i ↦ (eI (τ i)).val
                   inj' := fun a b h ↦ τ.injective (eI.injective (Subtype.ext h)) }, by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  ext x
                  simp only [Finset.mem_image, Finset.mem_univ, true_and]
                  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eI (τ i)).property, fun hx ↦
                    ⟨τ.symm (eI.symm ⟨x, hx⟩), by
                      change (eI (τ (τ.symm (eI.symm ⟨x, hx⟩)))).val = x
                      simp⟩⟩⟩
              left_inv := fun ⟨f, hf⟩ ↦ by
                apply Subtype.ext; apply Function.Embedding.ext; intro i
                change (eI (eI.symm ⟨f i, _⟩)).val = f i
                rw [eI.apply_symm_apply]
              right_inv := fun τ ↦ by
                apply Equiv.ext; intro i
                change eI.symm ⟨(eI (τ i)).val, _⟩ = τ i
                rw [show (⟨(eI (τ i)).val, _⟩ : I) = eI (τ i) from rfl, eI.symm_apply_apply] }
        have hpart_sum : ∑ f : Fin r ↪ Fin k, ∏ i : Fin r, m (f i) =
            ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
              ∑ f ∈ Finset.univ.filter
                  (fun f : Fin r ↪ Fin k ↦ Finset.univ.image f = I),
                ∏ i : Fin r, m (f i) := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext f
            simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_powersetCard,
              Finset.subset_univ, true_and, Finset.mem_filter, true_iff]
            exact ⟨Finset.univ.image f,
              by rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ,
                Fintype.card_fin], rfl⟩
          · intro I₁ _ I₂ _ hne
            exact Finset.disjoint_left.mpr fun f h1 h2 ↦
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hpart_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        have hterm : ∀ f ∈ Finset.univ.filter
            (fun f : Fin r ↪ Fin k ↦ Finset.univ.image f = I),
            ∏ i : Fin r, m (f i) = ∏ i ∈ I, m i := fun f hf ↦ by
          rw [← (Finset.mem_filter.mp hf).2, Finset.prod_image (fun a _ b _ h ↦ f.injective h)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hfiber I hI,
          mul_comm (r.factorial)]
      have hfac_pos : 0 < r.factorial := Nat.factorial_pos r
      have hmul_eq : r.factorial * (PartGraph m).copyCount (⊤ : SimpleGraph (Fin r)) =
          r.factorial * ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard r, ∏ i ∈ I, m i := by
        rw [← hord, hlab, hperm_to_emb]
      exact Nat.eq_of_mul_eq_mul_left hfac_pos hmul_eq
    rw [hcopy_eq_sum (balancedPartSizes N k)]
    have hG_le : G.copyCount (⊤ : SimpleGraph (Fin r)) ≤
        ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard r, ∏ i ∈ I, n i := by
      calc G.copyCount (⊤ : SimpleGraph (Fin r))
          = G.copyCount (PartGraph sPad) := copyCount_iso_congr .refl hisoTopPad
        _ ≤ (PartGraph n).copyCount (PartGraph sPad) := hzykov
        _ = (PartGraph n).copyCount (⊤ : SimpleGraph (Fin r)) :=
            (copyCount_iso_congr .refl hisoTopPad).symm
        _ = ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard r, ∏ i ∈ I, n i :=
            hcopy_eq_sum n
    exact hG_le.trans (elemSymm_le_balanced r N (∑ i : Fin k, (n i) ^ 2) n le_rfl hn_sum)
  · refine copyCount_le_generalizedExtremalNumber (Fintype.card_fin N) ?_
    rw [← cliqueFree_iff_free_top_fin]
    exact turanGraph_cliqueFree (by omega)

/-- **Zykov's theorem (1949).** Every clique `K_r` (`1 ≤ r ≤ k`) is `(k + 1)`-Turán-good. -/
theorem isTuranGood_top {r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) :
    (⊤ : SimpleGraph (Fin r)).IsTuranGood (⊤ : SimpleGraph (Fin (k + 1))) := by
  rw [isTuranGood_iff]
  refine ⟨k, ?_, Eventually.of_forall fun N ↦
    generalizedExtremalNumber_top_top_eq_copyCount_turanGraph hr hrk N⟩
  rw [chromaticNumber_top, Fintype.card_fin]

end BalancingAndTuranGood

end SimpleGraph

