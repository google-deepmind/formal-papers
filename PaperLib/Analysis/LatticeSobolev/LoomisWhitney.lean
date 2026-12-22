/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Discrete Loomis–Whitney, Gagliardo, Sobolev, and Nirenberg Inequalities on `ℤ^N`

This module develops the discrete Loomis–Whitney inequality (both on finite boxes and on the whole
lattice `Fin (d + 2) → ℤ`), the whole-lattice discrete `ℓ¹`-Sobolev (Gagliardo) inequality with
sharp constants `1 / 2` and `1 / (2 * N)`, and the finite-support discrete Sobolev and
Gagliardo–Nirenberg inequalities across dimensions `N ≥ 1` on `Fin N → ℤ`.

Starting from the coordinate-dropping projection `Fin.removeNth`, we prove the discrete
Loomis–Whitney inequality on finite boxes `B^{d+2}` by induction on `d` and Hölder's inequality,
and deduce the whole-lattice `ℓ¹` and `ℓ^{d+1}` Loomis–Whitney inequalities on `Fin (d + 2) → ℤ`.
Combining whole-lattice Loomis–Whitney with two-sided one-dimensional discrete telescoping along
coordinate fibers yields the whole-lattice discrete `ℓ¹`-Sobolev inequality `ℓ¹(ℤ^N) → ℓ^{N/(N-1)}`
(`N ≥ 2`) with sharp geometric-mean factor `1 / 2` and arithmetic-mean factor `1 / (2 * N)`.

Specializing to quadratic and fractional powers gives:
* the one-dimensional (`N = 1`) discrete `ℓ⁶` Gagliardo–Nirenberg inequality with sharp constant
  `1`;
* the planar (`N = 2`) discrete Nirenberg inequality with constant `1 / 2`;
* the spatial (`N ≥ 3`) discrete `ℓ²`-Sobolev inequality with squared-norm constant
  `LatticeSobolev.sobolevSqConst N = 4 * (N - 1) ^ 2 / (N * (N - 2) ^ 2)` and power-sum constant
  `LatticeSobolev.discreteSobolevConst N = sobolevSqConst N ^ (N / (N - 2))`;
* the unified `L²`-critical discrete Gagliardo–Nirenberg inequality for `ℓ^{2 + 4/N}(ℤ^N)` across
  all dimensions `N ≥ 1` with explicit positive constant `LatticeSobolev.discreteGNConst`, verified
  on the
  unit lattice impulse `Pi.single 0 1`.

## Main declarations

* `LatticeSobolev.sum_prod_removeNth_rpow_le`, `LatticeSobolev.summable_prod_removeNth_rpow`,
  `LatticeSobolev.tsum_prod_removeNth_rpow_le`, `LatticeSobolev.summable_prod_removeNth`,
  `LatticeSobolev.tsum_prod_removeNth_le`: finite-box and whole-lattice discrete Loomis–Whitney
  inequalities in `ℓ¹` and `ℓ^{d+1}` forms.
* `LatticeSobolev.two_mul_abs_le_tsum_abs_sub_update`, `LatticeSobolev.abs_le_tsum_abs_sub_update`:
  sharp
  two-sided (`2 * |w x| ≤ ...`) and one-sided one-dimensional discrete telescoping bounds along
  coordinate fibers.
* `LatticeSobolev.summable_abs_sub_coord_of_memℓp_one`, `LatticeSobolev.summable_rpow_gagliardo`,
  `LatticeSobolev.memℓp_gagliardo_of_memℓp_one`, `LatticeSobolev.tsum_rpow_gagliardo_le_prod`,
  `LatticeSobolev.tsum_rpow_gagliardo_le_sum`, `LatticeSobolev.norm_lp_gagliardo_le`,
  `LatticeSobolev.tsum_rpow_le_prod_tsum_abs_sub`, `LatticeSobolev.tsum_rpow_le_sum_tsum_abs_sub`:
  whole-lattice
  and finite-support discrete `ℓ¹`-Sobolev inequalities (`2 ≤ N`) with sharp constants `1 / 2` and
  `1 / (2 * N)`.
* `LatticeSobolev.tsum_rpow_six_le_of_finiteSupport`,
  `LatticeSobolev.tsum_rpow_four_le_of_finiteSupport`:
  one-dimensional (`N = 1`, constant `1`) and planar (`N = 2`, constant `1 / 2`) discrete
  Gagliardo–Nirenberg inequalities on finitely supported functions.
* `LatticeSobolev.sobolevSqConst`, `LatticeSobolev.discreteSobolevConst`,
  `LatticeSobolev.rpow_tsum_rpow_sobolev_le_of_finiteSupport`,
  `LatticeSobolev.tsum_rpow_sobolev_le_of_finiteSupport`: spatial (`3 ≤ N`) discrete Sobolev
  inequalities
  in squared-norm and power-sum forms with explicit constants.
* `LatticeSobolev.discreteGNConst`, `LatticeSobolev.discreteGNConst_one`,
  `LatticeSobolev.discreteGNConst_two`,
  `LatticeSobolev.discreteGNConst_of_three_le`, `LatticeSobolev.discreteGNConst_three`,
  `LatticeSobolev.discreteGNConst_pos`, `LatticeSobolev.tsum_rpow_critical_le_of_finiteSupport`:
  unified
  `L²`-critical discrete Gagliardo–Nirenberg inequality across all `1 ≤ N`.
* `LatticeSobolev.tsum_rpow_single_zero`, `LatticeSobolev.tsum_sq_sub_single_zero`,
  `LatticeSobolev.one_le_two_mul_nat_mul_discreteGNConst`: exact evaluations and benchmark
  specialization
  on the unit lattice impulse `Pi.single 0 1` (`1 ≤ N`).

## References

* Zhentao He, Chao Ji, Yifan Tao, *Existence of normalized solutions to nonlinear Schrödinger
  equations on lattice graphs*, arXiv:2507.01591 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace LatticeSobolev

/-! ### 1. Finite-Box and Whole-Lattice Discrete Loomis–Whitney Inequalities -/

section LoomisWhitney

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow ha0 (Finset.prod_nonneg ht0), ih ht0]

private lemma holderConjugate_nat_add_two (k : ℕ) :
    ((k : ℝ) + 2).HolderConjugate (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [Real.holderConjugate_iff]
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
  field_simp [hk1.ne', hk2.ne']; ring

private lemma finset_sum_prod_rpow_le {α : Type*} (s : Finset α) :
    ∀ {n : ℕ} (F : Fin (n + 1) → α → ℝ), (∀ j, ∀ x ∈ s, 0 ≤ F j x) →
      ∑ x ∈ s, ∏ j : Fin (n + 1), F j x ^ (1 / (n + 1 : ℝ)) ≤
        ∏ j : Fin (n + 1), (∑ x ∈ s, F j x) ^ (1 / (n + 1 : ℝ))
  | 0, _, _ => by simp
  | n + 1, F, hF => by
    set p : ℝ := (n : ℝ) + 2
    set q : ℝ := ((n : ℝ) + 2) / ((n : ℝ) + 1)
    have hp_pos : 0 < p := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hp_eq : ((n + 1 : ℕ) : ℝ) + 1 = p := by push_cast; ring
    have hpq : p.HolderConjugate q := holderConjugate_nat_add_two n
    have h0_nn : ∀ x ∈ s, 0 ≤ F 0 x ^ (1 / p) := fun x hx ↦ Real.rpow_nonneg (hF 0 x hx) _
    have hsucc_nn : ∀ x ∈ s, 0 ≤ ∏ j : Fin (n + 1), F j.succ x ^ (1 / p) := fun x hx ↦
      Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hF j.succ x hx) _
    have hpow0 : ∀ x ∈ s, (F 0 x ^ (1 / p)) ^ p = F 0 x := fun x hx ↦ by
      rw [← Real.rpow_mul (hF 0 x hx), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hpow_succ : ∀ x ∈ s, (∏ j : Fin (n + 1), F j.succ x ^ (1 / p)) ^ q =
        ∏ j : Fin (n + 1), F j.succ x ^ (1 / ((n : ℝ) + 1)) := fun x hx ↦ by
      rw [finset_prod_rpow Finset.univ _ (fun j _ ↦ Real.rpow_nonneg (hF j.succ x hx) _) q]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_mul (hF j.succ x hx)]
      congr 1; dsimp [p, q]; field_simp [hp_pos.ne', hn1_pos.ne']
    have hih := finset_sum_prod_rpow_le s (fun j : Fin (n + 1) ↦ F j.succ)
      (fun j x hx ↦ hF j.succ x hx)
    simp_rw [hp_eq]
    calc
      ∑ x ∈ s, ∏ j : Fin (n + 2), F j x ^ (1 / p)
          = ∑ x ∈ s, F 0 x ^ (1 / p) * ∏ j : Fin (n + 1), F j.succ x ^ (1 / p) :=
            Finset.sum_congr rfl fun x _ ↦ Fin.prod_univ_succ fun j ↦ F j x ^ (1 / p)
      _ ≤ (∑ x ∈ s, (F 0 x ^ (1 / p)) ^ p) ^ (1 / p) *
            (∑ x ∈ s, (∏ j : Fin (n + 1), F j.succ x ^ (1 / p)) ^ q) ^ (1 / q) :=
          Real.inner_le_Lp_mul_Lq_of_nonneg s hpq h0_nn hsucc_nn
      _ = (∑ x ∈ s, F 0 x) ^ (1 / p) *
            (∑ x ∈ s, ∏ j : Fin (n + 1), F j.succ x ^ (1 / ((n : ℝ) + 1))) ^ (1 / q) := by
          rw [Finset.sum_congr rfl hpow0, Finset.sum_congr rfl hpow_succ]
      _ ≤ (∑ x ∈ s, F 0 x) ^ (1 / p) *
            (∏ j : Fin (n + 1), (∑ x ∈ s, F j.succ x) ^ (1 / ((n : ℝ) + 1))) ^ (1 / q) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow
              (Finset.sum_nonneg fun x hx ↦
                Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hF j.succ x hx) _)
              hih (by positivity))
            (Real.rpow_nonneg (Finset.sum_nonneg fun x hx ↦ hF 0 x hx) _)
      _ = ∏ j : Fin (n + 2), (∑ x ∈ s, F j x) ^ (1 / p) := by
          rw [finset_prod_rpow Finset.univ _
            (fun j _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun x hx ↦ hF j.succ x hx) _) (1 / q)]
          have hprod : ∏ j : Fin (n + 1),
              ((∑ x ∈ s, F j.succ x) ^ (1 / ((n : ℝ) + 1))) ^ (1 / q) =
              ∏ j : Fin (n + 1), (∑ x ∈ s, F j.succ x) ^ (1 / p) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← Real.rpow_mul (Finset.sum_nonneg fun x hx ↦ hF j.succ x hx)]
            congr 1; dsimp [p, q]; field_simp [hp_pos.ne', hn1_pos.ne']
          rw [hprod, ← Fin.prod_univ_succ fun j : Fin (n + 2) ↦ (∑ x ∈ s, F j x) ^ (1 / p)]

private def consZ {n : ℕ} (t : ℤ) (x : Fin n → ℤ) : Fin (n + 1) → ℤ := Fin.cons t x

@[simp] private lemma consZ_zero {n : ℕ} (t : ℤ) (x : Fin n → ℤ) : consZ t x 0 = t := rfl

@[simp] private lemma consZ_succ {n : ℕ} (t : ℤ) (x : Fin n → ℤ) (j : Fin n) :
    consZ t x j.succ = x j := rfl

private lemma sum_piFinset_succ {n : ℕ} (B : Finset ℤ) (φ : (Fin (n + 1) → ℤ) → ℝ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ B), φ x =
      ∑ t ∈ B, ∑ x' ∈ Fintype.piFinset (fun _ : Fin n ↦ B), φ (consZ t x') := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun x _ ↦ (x 0, Fin.tail x)) (fun p _ ↦ consZ p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    exact Finset.mem_product.mpr ⟨hx 0, Fintype.mem_piFinset.mpr fun j ↦ hx j.succ⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [Fintype.mem_piFinset] at hp2 ⊢
    exact fun i ↦ Fin.cases hp1 hp2 i
  · exact fun x _ ↦ Fin.cons_self_tail x
  · intro p _; ext <;> simp [consZ, Fin.tail]
  · intro x _; dsimp [consZ]; rw [Fin.cons_self_tail]

private lemma sum_piFinset_one (B : Finset ℤ) (φ : (Fin 1 → ℤ) → ℝ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin 1 ↦ B), φ x = ∑ t ∈ B, φ (fun _ ↦ t) :=
  Finset.sum_bij' (fun x _ ↦ x 0) (fun t _ ↦ fun _ ↦ t)
    (fun x hx ↦ (Fintype.mem_piFinset.mp hx) 0)
    (fun t ht ↦ Fintype.mem_piFinset.mpr fun _ ↦ ht)
    (fun x _ ↦ funext fun i ↦ by rw [Fin.eq_zero i])
    (fun _ _ ↦ rfl)
    (fun x _ ↦ congrArg φ (funext fun i ↦ by rw [Fin.eq_zero i]))

private lemma removeNth_zero_consZ {n : ℕ} (t : ℤ) (x' : Fin (n + 1) → ℤ) :
    (0 : Fin (n + 2)).removeNth (consZ t x') = x' := by ext; rfl

private lemma removeNth_succ_consZ {n : ℕ} (j : Fin (n + 1)) (t : ℤ) (x' : Fin (n + 1) → ℤ) :
    j.succ.removeNth (consZ t x') = consZ t (j.removeNth x') := by
  ext k
  exact Fin.cases rfl (fun _ ↦ by simp [Fin.removeNth, consZ]) k

/-- **Discrete Loomis–Whitney Inequality on Finite Boxes**: for any `d : ℕ`, finite subset
`B : Finset ℤ`, and nonnegative functions `g i : (Fin (d + 1) → ℤ) → ℝ` (`i : Fin (d + 2)`),
the box sum of `∏ i, g i (i.removeNth x) ^ (1 / (d + 1))` over `B ^ (d + 2)` is bounded by
`∏ i, (∑ y ∈ B ^ (d + 1), g i y) ^ (1 / (d + 1))`. -/
theorem sum_prod_removeNth_rpow_le {d : ℕ} (B : Finset ℤ)
    (g : Fin (d + 2) → (Fin (d + 1) → ℤ) → ℝ) (hg : ∀ i y, 0 ≤ g i y) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (d + 2) ↦ B),
      ∏ i : Fin (d + 2), (g i (i.removeNth x)) ^ (1 / (d + 1 : ℝ)) ≤
    ∏ i : Fin (d + 2),
      (∑ y ∈ Fintype.piFinset (fun _ : Fin (d + 1) ↦ B), g i y) ^ (1 / (d + 1 : ℝ)) := by
  induction d with
  | zero =>
    change ∑ x ∈ Fintype.piFinset (fun _ : Fin 2 ↦ B),
        ∏ i : Fin 2, (g i (i.removeNth x)) ^ (1 / ((0 : ℕ) + 1 : ℝ)) ≤
      ∏ i : Fin 2,
        (∑ y ∈ Fintype.piFinset (fun _ : Fin 1 ↦ B), g i y) ^ (1 / ((0 : ℕ) + 1 : ℝ))
    simp only [Nat.cast_zero, zero_add, div_one, Real.rpow_one, Fin.prod_univ_two]
    rw [sum_piFinset_succ]
    simp_rw [sum_piFinset_one]
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine le_of_eq (Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_)
    have h0 : Fin.removeNth (0 : Fin 2) (consZ s (fun _ : Fin 1 ↦ t)) = fun _ ↦ t :=
      removeNth_zero_consZ s (fun _ ↦ t)
    have h1 : Fin.removeNth (1 : Fin 2) (consZ s (fun _ : Fin 1 ↦ t)) = fun _ ↦ s := by
      ext k; rw [Fin.eq_zero k]; rfl
    rw [h0, h1]
  | succ d ih =>
    set p : ℝ := (d : ℝ) + 2
    set q : ℝ := ((d : ℝ) + 2) / ((d : ℝ) + 1)
    have hp_pos : 0 < p := by positivity
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hp_eq : ((d + 1 : ℕ) : ℝ) + 1 = p := by push_cast; ring
    have hpq : p.HolderConjugate q := holderConjugate_nat_add_two d
    let S₂ : Finset (Fin (d + 2) → ℤ) := Fintype.piFinset (fun _ : Fin (d + 2) ↦ B)
    let S₁ : Finset (Fin (d + 1) → ℤ) := Fintype.piFinset (fun _ : Fin (d + 1) ↦ B)
    let G : Fin (d + 2) → (Fin (d + 1) → ℤ) → ℝ := fun j z ↦ ∑ t ∈ B, g j.succ (consZ t z)
    have hG : ∀ j z, 0 ≤ G j z := fun j z ↦ Finset.sum_nonneg fun _ _ ↦ hg j.succ _
    have hG_sum : ∀ j : Fin (d + 2), ∑ z ∈ S₁, G j z = ∑ y ∈ S₂, g j.succ y := fun j ↦ by
      dsimp [G, S₁, S₂]; rw [Finset.sum_comm, ← sum_piFinset_succ]
    have h0_nn : ∀ x' ∈ S₂, 0 ≤ g 0 x' ^ (1 / p) := fun x' _ ↦ Real.rpow_nonneg (hg 0 x') _
    have hG_prod_nn : ∀ x' ∈ S₂, 0 ≤ ∏ j : Fin (d + 2), G j (j.removeNth x') ^ (1 / p) :=
      fun _ _ ↦ Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hG j _) _
    have hpow0 : ∀ x' ∈ S₂, (g 0 x' ^ (1 / p)) ^ p = g 0 x' := fun x' _ ↦ by
      rw [← Real.rpow_mul (hg 0 x'), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hpowG : ∀ x' ∈ S₂, (∏ j : Fin (d + 2), G j (j.removeNth x') ^ (1 / p)) ^ q =
        ∏ j : Fin (d + 2), G j (j.removeNth x') ^ (1 / ((d : ℝ) + 1)) := fun _ _ ↦ by
      rw [finset_prod_rpow Finset.univ _ (fun j _ ↦ Real.rpow_nonneg (hG j _) _) q]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_mul (hG j _)]
      congr 1; dsimp [p, q]; field_simp [hp_pos.ne', hd1_pos.ne']
    simp_rw [hp_eq]
    change ∑ x ∈ Fintype.piFinset (fun _ : Fin (d + 3) ↦ B),
        ∏ i : Fin (d + 3), (g i (i.removeNth x)) ^ (1 / p) ≤
      ∏ i : Fin (d + 3), (∑ y ∈ S₂, g i y) ^ (1 / p)
    calc
      ∑ x ∈ Fintype.piFinset (fun _ : Fin (d + 3) ↦ B),
          ∏ i : Fin (d + 3), g i (i.removeNth x) ^ (1 / p)
          = ∑ x' ∈ S₂, ∑ t ∈ B,
              ∏ i : Fin (d + 3), g i (i.removeNth (consZ t x')) ^ (1 / p) := by
            rw [sum_piFinset_succ, Finset.sum_comm]
      _ = ∑ x' ∈ S₂, g 0 x' ^ (1 / p) *
            ∑ t ∈ B, ∏ j : Fin (d + 2), g j.succ (consZ t (j.removeNth x')) ^ (1 / p) := by
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Fin.prod_univ_succ, removeNth_zero_consZ]
          exact congrArg (g 0 x' ^ (1 / p) * ·)
            (Finset.prod_congr rfl fun j _ ↦ by rw [removeNth_succ_consZ])
      _ ≤ ∑ x' ∈ S₂, g 0 x' ^ (1 / p) *
            ∏ j : Fin (d + 2), G j (j.removeNth x') ^ (1 / p) := by
          refine Finset.sum_le_sum fun x' hx' ↦ mul_le_mul_of_nonneg_left ?_ (h0_nn x' hx')
          have hstep := finset_sum_prod_rpow_le B
            (fun j : Fin (d + 2) ↦ fun t ↦ g j.succ (consZ t (j.removeNth x')))
            (fun j _ _ ↦ hg j.succ _)
          rwa [hp_eq] at hstep
      _ ≤ (∑ x' ∈ S₂, (g 0 x' ^ (1 / p)) ^ p) ^ (1 / p) *
            (∑ x' ∈ S₂, (∏ j : Fin (d + 2), G j (j.removeNth x') ^ (1 / p)) ^ q) ^ (1 / q) :=
          Real.inner_le_Lp_mul_Lq_of_nonneg S₂ hpq h0_nn hG_prod_nn
      _ = (∑ x' ∈ S₂, g 0 x') ^ (1 / p) *
            (∑ x' ∈ S₂, ∏ j : Fin (d + 2), G j (j.removeNth x') ^ (1 / ((d : ℝ) + 1))) ^
              (1 / q) := by
          rw [Finset.sum_congr rfl hpow0, Finset.sum_congr rfl hpowG]
      _ ≤ (∑ x' ∈ S₂, g 0 x') ^ (1 / p) *
            (∏ j : Fin (d + 2), (∑ z ∈ S₁, G j z) ^ (1 / ((d : ℝ) + 1))) ^ (1 / q) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow
              (Finset.sum_nonneg fun _ _ ↦
                Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hG j _) _)
              (ih G hG) (by positivity))
            (Real.rpow_nonneg (Finset.sum_nonneg fun x' _ ↦ hg 0 x') _)
      _ = ∏ i : Fin (d + 3), (∑ y ∈ S₂, g i y) ^ (1 / p) := by
          rw [finset_prod_rpow Finset.univ _
            (fun j _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun z _ ↦ hG j z) _) (1 / q)]
          have hprod : ∏ j : Fin (d + 2),
              ((∑ z ∈ S₁, G j z) ^ (1 / ((d : ℝ) + 1))) ^ (1 / q) =
              ∏ j : Fin (d + 2), (∑ y ∈ S₂, g j.succ y) ^ (1 / p) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← Real.rpow_mul (Finset.sum_nonneg fun z _ ↦ hG j z), hG_sum j]
            congr 1; dsimp [p, q]; field_simp [hp_pos.ne', hd1_pos.ne']
          rw [hprod, ← Fin.prod_univ_succ fun i : Fin (d + 3) ↦ (∑ y ∈ S₂, g i y) ^ (1 / p)]

private lemma sum_prod_removeNth_rpow_le_tsum {d : ℕ}
    {g : Fin (d + 2) → (Fin (d + 1) → ℤ) → ℝ} (hg : ∀ i y, 0 ≤ g i y)
    (hg_sum : ∀ i, Summable (g i)) (S : Finset (Fin (d + 2) → ℤ)) :
    ∑ x ∈ S, ∏ i : Fin (d + 2), (g i (i.removeNth x)) ^ (1 / (d + 1 : ℝ)) ≤
      ∏ i : Fin (d + 2), (∑' y : Fin (d + 1) → ℤ, g i y) ^ (1 / (d + 1 : ℝ)) := by
  let B : Finset ℤ := Finset.univ.biUnion fun i : Fin (d + 2) ↦ S.image fun x ↦ x i
  have hsub : S ⊆ Fintype.piFinset fun _ : Fin (d + 2) ↦ B := fun x hx ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  calc
    ∑ x ∈ S, ∏ i : Fin (d + 2), (g i (i.removeNth x)) ^ (1 / (d + 1 : ℝ))
        ≤ ∑ x ∈ Fintype.piFinset (fun _ : Fin (d + 2) ↦ B),
            ∏ i : Fin (d + 2), (g i (i.removeNth x)) ^ (1 / (d + 1 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hg i _) _
    _ ≤ ∏ i : Fin (d + 2),
          (∑ y ∈ Fintype.piFinset (fun _ : Fin (d + 1) ↦ B), g i y) ^ (1 / (d + 1 : ℝ)) :=
        sum_prod_removeNth_rpow_le B g hg
    _ ≤ ∏ i : Fin (d + 2), (∑' y : Fin (d + 1) → ℤ, g i y) ^ (1 / (d + 1 : ℝ)) :=
        Finset.prod_le_prod₀
          (fun i _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun y _ ↦ hg i y) _)
          fun i _ ↦ Real.rpow_le_rpow (Finset.sum_nonneg fun y _ ↦ hg i y)
            ((hg_sum i).sum_le_tsum _ fun y _ ↦ hg i y) (by positivity)

/-- **Whole-Lattice Discrete Loomis–Whitney Summability (`ℓ¹` Form)**: for nonnegative summable
functions `g i : (Fin (d + 1) → ℤ) → ℝ` (`i : Fin (d + 2)`), the pointwise product
`x ↦ ∏ i, g i (i.removeNth x) ^ (1 / (d + 1))` is summable on `Fin (d + 2) → ℤ`. -/
theorem summable_prod_removeNth_rpow {d : ℕ}
    {g : Fin (d + 2) → (Fin (d + 1) → ℤ) → ℝ} (hg : ∀ i y, 0 ≤ g i y)
    (hg_sum : ∀ i, Summable (g i)) :
    Summable fun x : Fin (d + 2) → ℤ ↦
      ∏ i : Fin (d + 2), (g i (i.removeNth x)) ^ (1 / (d + 1 : ℝ)) :=
  summable_of_sum_le
    (fun _ ↦ Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hg i _) _)
    (sum_prod_removeNth_rpow_le_tsum hg hg_sum)

/-- **Whole-Lattice Discrete Loomis–Whitney Inequality (`ℓ¹` Form)**: for nonnegative summable
functions `g i : (Fin (d + 1) → ℤ) → ℝ` (`i : Fin (d + 2)`), the series of
`∏ i, g i (i.removeNth x) ^ (1 / (d + 1))` over `Fin (d + 2) → ℤ` is bounded by
`∏ i, (∑' y, g i y) ^ (1 / (d + 1))`. -/
theorem tsum_prod_removeNth_rpow_le {d : ℕ}
    {g : Fin (d + 2) → (Fin (d + 1) → ℤ) → ℝ} (hg : ∀ i y, 0 ≤ g i y)
    (hg_sum : ∀ i, Summable (g i)) :
    ∑' x : Fin (d + 2) → ℤ, ∏ i : Fin (d + 2), (g i (i.removeNth x)) ^ (1 / (d + 1 : ℝ)) ≤
      ∏ i : Fin (d + 2), (∑' y : Fin (d + 1) → ℤ, g i y) ^ (1 / (d + 1 : ℝ)) :=
  Real.tsum_le_of_sum_le
    (fun _ ↦ Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hg i _) _)
    (sum_prod_removeNth_rpow_le_tsum hg hg_sum)

open scoped ENNReal lp in
/-- **Whole-Lattice Discrete Loomis–Whitney Summability (`ℓ^{d+1}` Form)**: for nonnegative
functions `f i : (Fin (d + 1) → ℤ) → ℝ` belonging to `ℓ^{d+1}` (`i : Fin (d + 2)`), the pointwise
product `x ↦ ∏ i, f i (i.removeNth x)` is summable on `Fin (d + 2) → ℤ`. -/
theorem summable_prod_removeNth {d : ℕ}
    {f : Fin (d + 2) → (Fin (d + 1) → ℤ) → ℝ} (hf : ∀ i y, 0 ≤ f i y)
    (hf_mem : ∀ i, Memℓp (f i) ((d : ℝ≥0∞) + 1)) :
    Summable fun x : Fin (d + 2) → ℤ ↦ ∏ i : Fin (d + 2), f i (i.removeNth x) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have htoReal : ((d : ℝ≥0∞) + 1).toReal = (d : ℝ) + 1 := by
    rw [ENNReal.toReal_add (ENNReal.natCast_ne_top d) ENNReal.one_ne_top]; simp
  let g : Fin (d + 2) → (Fin (d + 1) → ℤ) → ℝ := fun i y ↦ f i y ^ ((d : ℝ) + 1)
  have hg : ∀ i y, 0 ≤ g i y := fun i y ↦ Real.rpow_nonneg (hf i y) _
  have hg_sum : ∀ i, Summable (g i) := fun i ↦ by
    have h := (hf_mem i).summable (by rw [htoReal]; exact hd_pos)
    refine h.congr fun y ↦ ?_
    rw [htoReal, Real.norm_of_nonneg (hf i y)]
  refine (summable_prod_removeNth_rpow hg hg_sum).congr fun x ↦ ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp [g]
  rw [← Real.rpow_mul (hf i _), mul_one_div_cancel hd_pos.ne', Real.rpow_one]

open scoped ENNReal lp in
/-- **Whole-Lattice Discrete Loomis–Whitney Inequality (`ℓ^{d+1}` Norm Form)**: for nonnegative
functions `f i : (Fin (d + 1) → ℤ) → ℝ` with `hf_mem : ∀ i, Memℓp (f i) (d + 1)`, the series of
`∏ i, f i (i.removeNth x)` over `Fin (d + 2) → ℤ` is bounded by the product of the `ℓ^{d+1}` norms
`∏ i, ‖(⟨f i, hf_mem i⟩ : lp (fun _ ↦ ℝ) (d + 1))‖`. -/
theorem tsum_prod_removeNth_le {d : ℕ}
    {f : Fin (d + 2) → (Fin (d + 1) → ℤ) → ℝ} (hf : ∀ i y, 0 ≤ f i y)
    (hf_mem : ∀ i, Memℓp (f i) ((d : ℝ≥0∞) + 1)) :
    ∑' x : Fin (d + 2) → ℤ, ∏ i : Fin (d + 2), f i (i.removeNth x) ≤
      ∏ i : Fin (d + 2),
        ‖(⟨f i, hf_mem i⟩ : lp (fun _ : Fin (d + 1) → ℤ ↦ ℝ) ((d : ℝ≥0∞) + 1))‖ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have htoReal : ((d : ℝ≥0∞) + 1).toReal = (d : ℝ) + 1 := by
    rw [ENNReal.toReal_add (ENNReal.natCast_ne_top d) ENNReal.one_ne_top]; simp
  let g : Fin (d + 2) → (Fin (d + 1) → ℤ) → ℝ := fun i y ↦ f i y ^ ((d : ℝ) + 1)
  have hg : ∀ i y, 0 ≤ g i y := fun i y ↦ Real.rpow_nonneg (hf i y) _
  have hg_sum : ∀ i, Summable (g i) := fun i ↦ by
    have h := (hf_mem i).summable (by rw [htoReal]; exact hd_pos)
    refine h.congr fun y ↦ ?_
    rw [htoReal, Real.norm_of_nonneg (hf i y)]
  have hlhs : (∑' x : Fin (d + 2) → ℤ, ∏ i : Fin (d + 2), f i (i.removeNth x)) =
      ∑' x : Fin (d + 2) → ℤ, ∏ i : Fin (d + 2), (g i (i.removeNth x)) ^ (1 / (d + 1 : ℝ)) := by
    refine tsum_congr fun x ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [g]
    rw [← Real.rpow_mul (hf i _), mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  have hrhs : ∀ i : Fin (d + 2), (∑' y : Fin (d + 1) → ℤ, g i y) ^ (1 / (d + 1 : ℝ)) =
      ‖(⟨f i, hf_mem i⟩ : lp (fun _ : Fin (d + 1) → ℤ ↦ ℝ) ((d : ℝ≥0∞) + 1))‖ := fun i ↦ by
    let u : lp (fun _ : Fin (d + 1) → ℤ ↦ ℝ) ((d : ℝ≥0∞) + 1) := ⟨f i, hf_mem i⟩
    have hnorm := lp.norm_eq_tsum_rpow (by rw [htoReal]; exact hd_pos) u
    rw [htoReal] at hnorm
    rw [hnorm]
    congr 1
    exact tsum_congr fun y ↦ by
      change f i y ^ ((d : ℝ) + 1) = ‖f i y‖ ^ ((d : ℝ) + 1)
      rw [Real.norm_of_nonneg (hf i y)]
  rw [hlhs]
  exact (tsum_prod_removeNth_rpow_le hg hg_sum).trans_eq
    (Finset.prod_congr rfl fun i _ ↦ hrhs i)

end LoomisWhitney

/-! ### 2. 1D Discrete Telescoping Bound & Discrete Gagliardo Inequality -/

section DiscreteGagliardo

open Filter Topology
open scoped ENNReal lp

private lemma summable_of_finiteSupport {α : Type*} {f : α → ℝ} (hf : (Function.support f).Finite) :
    Summable f :=
  summable_of_ne_finset_zero (s := hf.toFinset) fun _ hx ↦ by
    by_contra hne; exact hx (hf.mem_toFinset.mpr hne)

private lemma finite_support_rpow {α : Type*} {u : α → ℝ} (hu : (Function.support u).Finite)
    {p : ℝ} (hp : p ≠ 0) :
    (Function.support fun x ↦ |u x| ^ p).Finite :=
  hu.subset fun x hx ↦ by
    rw [Function.mem_support] at hx ⊢
    exact fun hux ↦ hx (by simp [hux, Real.zero_rpow hp])

private lemma finite_support_sq {α : Type*} {u : α → ℝ} (hu : (Function.support u).Finite) :
    (Function.support fun x ↦ (u x) ^ 2).Finite :=
  hu.subset fun x hx ↦ by
    rw [Function.mem_support] at hx ⊢
    exact fun hux ↦ hx (by simp [hux])

private lemma finite_support_shift_pair {α : Type*} [AddGroup α] {u : α → ℝ}
    (hu : (Function.support u).Finite) (a : α) (F : ℝ → ℝ → ℝ) (hF0 : F 0 0 = 0) :
    (Function.support fun x ↦ F (u (x + a)) (u x)).Finite := by
  refine ((hu.preimage (add_left_injective a).injOn).union hu).subset fun x hx ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_preimage, Function.mem_support, not_or, Classical.not_not] at h
  exact hx (by dsimp; rw [h.1, h.2, hF0])

private lemma range_sum_sub (f : ℤ → ℝ) (a : ℤ) (k : ℕ) :
    ∑ m ∈ Finset.range k, (f (a + (m : ℤ) + 1) - f (a + (m : ℤ))) = f (a + (k : ℤ)) - f a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1 := by push_cast; ring
    rw [Finset.sum_range_succ, ih, hstep]; ring

private lemma two_mul_abs_le_tsum_abs_sub_int {f : ℤ → ℝ} (hf : Summable f) (x₀ : ℤ) :
    2 * |f x₀| ≤ ∑' t : ℤ, |f (t + 1) - f t| := by
  have hf_abs : Summable fun t : ℤ ↦ |f t| := hf.abs
  have hf_shift : Summable fun t : ℤ ↦ |f (t + 1)| :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hf_abs
  have hdf_sum : Summable fun t : ℤ ↦ |f (t + 1) - f t| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun t ↦ ?_) (hf_shift.add hf_abs)
    have h := norm_sub_le (f (t + 1)) (f t)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have hadd_inj : Function.Injective (fun k : ℕ ↦ x₀ + (k : ℤ)) := fun a b (h : x₀ + a = x₀ + b) ↦
    by omega
  have hsub_inj : Function.Injective (fun k : ℕ ↦ x₀ - (k : ℤ)) := fun a b (h : x₀ - a = x₀ - b) ↦
    by omega
  have htop : Tendsto (fun k : ℕ ↦ f (x₀ + (k : ℤ))) atTop (𝓝 0) :=
    hf.tendsto_cofinite_zero.comp (hadd_inj.tendsto_cofinite.mono_left atTop_le_cofinite)
  have hbot : Tendsto (fun k : ℕ ↦ f (x₀ - (k : ℤ))) atTop (𝓝 0) :=
    hf.tendsto_cofinite_zero.comp (hsub_inj.tendsto_cofinite.mono_left atTop_le_cofinite)
  have hev : ∀ k : ℕ,
      |f x₀ - f (x₀ - (k : ℤ))| + |f (x₀ + (k : ℤ)) - f x₀| ≤
        ∑' t : ℤ, |f (t + 1) - f t| := fun k ↦ by
    let T₁ : Finset ℤ := (Finset.range k).image fun m : ℕ ↦ x₀ - (k : ℤ) + (m : ℤ)
    let T₂ : Finset ℤ := (Finset.range k).image fun m : ℕ ↦ x₀ + (m : ℤ)
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht1 with ⟨m₁, hm₁, rfl⟩
      rcases Finset.mem_image.mp ht2 with ⟨m₂, hm₂, heq⟩
      rw [Finset.mem_range] at hm₁ hm₂
      omega
    have hleft : |f x₀ - f (x₀ - (k : ℤ))| ≤ ∑ t ∈ T₁, |f (t + 1) - f t| := by
      have hk : x₀ - (k : ℤ) + (k : ℤ) = x₀ := sub_add_cancel x₀ (k : ℤ)
      calc
        |f x₀ - f (x₀ - (k : ℤ))|
            = |f (x₀ - (k : ℤ) + (k : ℤ)) - f (x₀ - (k : ℤ))| := by rw [hk]
        _ = |∑ m ∈ Finset.range k,
              (f (x₀ - (k : ℤ) + (m : ℤ) + 1) - f (x₀ - (k : ℤ) + (m : ℤ)))| := by
            rw [range_sum_sub]
        _ ≤ ∑ m ∈ Finset.range k,
              |f (x₀ - (k : ℤ) + (m : ℤ) + 1) - f (x₀ - (k : ℤ) + (m : ℤ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ t ∈ T₁, |f (t + 1) - f t| := by
            rw [Finset.sum_image]
            exact fun _ _ _ _ hm ↦ Int.ofNat.inj (add_left_cancel hm)
    have hright : |f (x₀ + (k : ℤ)) - f x₀| ≤ ∑ t ∈ T₂, |f (t + 1) - f t| := by
      calc
        |f (x₀ + (k : ℤ)) - f x₀|
            = |∑ m ∈ Finset.range k, (f (x₀ + (m : ℤ) + 1) - f (x₀ + (m : ℤ)))| := by
              rw [range_sum_sub]
        _ ≤ ∑ m ∈ Finset.range k, |f (x₀ + (m : ℤ) + 1) - f (x₀ + (m : ℤ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ t ∈ T₂, |f (t + 1) - f t| := by
            rw [Finset.sum_image]
            exact fun _ _ _ _ hm ↦ Int.ofNat.inj (add_left_cancel hm)
    calc
      |f x₀ - f (x₀ - (k : ℤ))| + |f (x₀ + (k : ℤ)) - f x₀|
          ≤ (∑ t ∈ T₁, |f (t + 1) - f t|) + ∑ t ∈ T₂, |f (t + 1) - f t| :=
            add_le_add hleft hright
      _ = ∑ t ∈ T₁ ∪ T₂, |f (t + 1) - f t| := (Finset.sum_union hdisj).symm
      _ ≤ ∑' t : ℤ, |f (t + 1) - f t| := hdf_sum.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
  have htend : Tendsto
      (fun k : ℕ ↦ |f x₀ - f (x₀ - (k : ℤ))| + |f (x₀ + (k : ℤ)) - f x₀|)
      atTop (𝓝 (2 * |f x₀|)) := by
    have h1 : Tendsto (fun k : ℕ ↦ |f x₀ - f (x₀ - (k : ℤ))|) atTop (𝓝 |f x₀ - 0|) :=
      (tendsto_const_nhds.sub hbot).abs
    have h2 : Tendsto (fun k : ℕ ↦ |f (x₀ + (k : ℤ)) - f x₀|) atTop (𝓝 |0 - f x₀|) :=
      (htop.sub tendsto_const_nhds).abs
    simpa only [sub_zero, zero_sub, abs_neg, ← two_mul] using h1.add h2
  exact le_of_tendsto htend (Eventually.of_forall hev)

/-- **Sharp Two-Sided One-Dimensional Discrete Telescoping Bound**: for any function
`w : (Fin N → ℤ) → ℝ`, coordinate `i : Fin N`, and lattice point `x : Fin N → ℤ` whose fiber
`t ↦ w (Function.update x i t)` is summable on `ℤ`, `2 * |w x|` is bounded by the `ℓ¹` sum of
forward differences along the `i`-th coordinate line through `x`. -/
theorem two_mul_abs_le_tsum_abs_sub_update {N : ℕ} {w : (Fin N → ℤ) → ℝ}
    {i : Fin N} {x : Fin N → ℤ} (hw : Summable fun t : ℤ ↦ w (Function.update x i t)) :
    2 * |w x| ≤ ∑' t : ℤ, |w (Function.update x i (t + 1)) - w (Function.update x i t)| := by
  simpa using two_mul_abs_le_tsum_abs_sub_int hw (x i)

/-- **One-Dimensional Discrete Telescoping Bound**: for any finitely supported function
`w : (Fin N → ℤ) → ℝ`, coordinate `i : Fin N`, and lattice point `x : Fin N → ℤ`, `|w x|` is
bounded by the `ℓ¹` sum of forward differences along the `i`-th coordinate line through `x`. -/
theorem abs_le_tsum_abs_sub_update {N : ℕ} {w : (Fin N → ℤ) → ℝ}
    (hw : (Function.support w).Finite) (i : Fin N) (x : Fin N → ℤ) :
    |w x| ≤ ∑' t : ℤ, |w (Function.update x i (t + 1)) - w (Function.update x i t)| := by
  have hline : Summable fun t : ℤ ↦ w (Function.update x i t) :=
    summable_of_finiteSupport (hw.preimage (Function.update_injective x i).injOn)
  linarith [two_mul_abs_le_tsum_abs_sub_update hline, abs_nonneg (w x)]

private def insertNthEquiv {d : ℕ} (i : Fin (d + 2)) :
    ((Fin (d + 1) → ℤ) × ℤ) ≃ (Fin (d + 2) → ℤ) where
  toFun p := i.insertNth (α := fun _ ↦ ℤ) p.2 p.1
  invFun x := (i.removeNth x, x i)
  left_inv p := by ext <;> simp
  right_inv x := by
    ext k
    exact Fin.succAboveCases i (by simp) (fun _ ↦ by simp [Fin.removeNth]) k

private lemma insertNth_removeNth_eq_update {d : ℕ} (i : Fin (d + 2))
    (x : Fin (d + 2) → ℤ) (t : ℤ) :
    i.insertNth (α := fun _ ↦ ℤ) t (i.removeNth x) = Function.update x i t := by
  ext k
  exact Fin.succAboveCases i (by simp) (fun _ ↦ by simp [Fin.removeNth, Fin.succAbove_ne]) k

private lemma update_add_single_one {N : ℕ} (i : Fin N) (x : Fin N → ℤ) (t : ℤ) :
    Function.update x i t + Pi.single i 1 = Function.update x i (t + 1) := by
  ext k
  rcases eq_or_ne k i with rfl | hki <;> simp [*]

private lemma summable_abs_of_memℓp_one {N : ℕ} {v : (Fin N → ℤ) → ℝ} (hv : Memℓp v 1) :
    Summable fun x : Fin N → ℤ ↦ |v x| := by
  have hp1 : 0 < (1 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_one]; exact zero_lt_one
  refine (hv.summable hp1).congr fun x ↦ ?_
  rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]

/-- For `v ∈ ℓ¹(ℤ^N)` and any coordinate `i : Fin N`, the forward-difference sequence
`x ↦ |v (x + e_i) - v x|` is summable on `Fin N → ℤ`. -/
theorem summable_abs_sub_coord_of_memℓp_one {N : ℕ} {v : (Fin N → ℤ) → ℝ}
    (hv : Memℓp v 1) (i : Fin N) :
    Summable fun x : Fin N → ℤ ↦ |v (x + Pi.single i 1) - v x| := by
  let e : Fin N → ℤ := Pi.single i (1 : ℤ)
  have hv_abs : Summable fun x : Fin N → ℤ ↦ |v x| := summable_abs_of_memℓp_one hv
  have hv_shift : Summable fun x : Fin N → ℤ ↦ |v (x + e)| :=
    (Equiv.addRight e).summable_iff.mpr hv_abs
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_) (hv_shift.add hv_abs)
  exact (norm_sub_le (v (x + e)) (v x)).trans_eq (by rw [Real.norm_eq_abs, Real.norm_eq_abs])

private lemma summable_and_tsum_rpow_gagliardo_aux {N : ℕ} (hN : 2 ≤ N)
    {v : (Fin N → ℤ) → ℝ} (hv : Memℓp v 1) :
    Summable (fun x : Fin N → ℤ ↦ |v x| ^ ((N : ℝ) / ((N : ℝ) - 1))) ∧
      (∑' x : Fin N → ℤ, |v x| ^ ((N : ℝ) / ((N : ℝ) - 1))) ^ (((N : ℝ) - 1) / (N : ℝ)) ≤
        (1 / 2 : ℝ) * ∏ i : Fin N,
          (∑' x : Fin N → ℤ, |v (x + Pi.single i 1) - v x|) ^ (1 / (N : ℝ)) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, N = d + 2 := ⟨N - 2, by omega⟩
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hsub1 : ((d + 2 : ℕ) : ℝ) - 1 = (d : ℝ) + 1 := by push_cast; ring
  have hcast2 : ((d + 2 : ℕ) : ℝ) = (d : ℝ) + 2 := by push_cast; ring
  set p : ℝ := ((d : ℝ) + 2) / ((d : ℝ) + 1)
  have hp_pos : 0 < p := div_pos hd2_pos hd1_pos
  have hv_abs : Summable fun x : Fin (d + 2) → ℤ ↦ |v x| := summable_abs_of_memℓp_one hv
  let δ : Fin (d + 2) → (Fin (d + 2) → ℤ) → ℝ := fun i x ↦ |v (x + Pi.single i 1) - v x|
  have hδ_sum : ∀ i, Summable (δ i) := summable_abs_sub_coord_of_memℓp_one hv
  let g : Fin (d + 2) → (Fin (d + 1) → ℤ) → ℝ := fun i y ↦ ∑' t : ℤ, δ i (insertNthEquiv i (y, t))
  have hg_nn : ∀ i y, 0 ≤ g i y := fun _ _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _
  have hprod_sum : ∀ i, Summable fun q : (Fin (d + 1) → ℤ) × ℤ ↦ δ i (insertNthEquiv i q) :=
    fun i ↦ (insertNthEquiv i).summable_iff.mpr (hδ_sum i)
  have hg_sum : ∀ i, Summable (g i) := fun i ↦ (hprod_sum i).prod
  have hg_tsum : ∀ i, ∑' y : Fin (d + 1) → ℤ, g i y = ∑' x : Fin (d + 2) → ℤ, δ i x := fun i ↦ by
    rw [← (hprod_sum i).tsum_prod' (hprod_sum i).prod_factor, (insertNthEquiv i).tsum_eq (δ i)]
  have htele : ∀ x : Fin (d + 2) → ℤ, ∀ i : Fin (d + 2), 2 * |v x| ≤ g i (i.removeNth x) :=
    fun x i ↦ by
      have hline : Summable fun t : ℤ ↦ v (Function.update x i t) :=
        Summable.of_abs (hv_abs.comp_injective (Function.update_injective x i))
      refine (two_mul_abs_le_tsum_abs_sub_update hline).trans_eq ?_
      dsimp [g, δ, insertNthEquiv]
      exact tsum_congr fun t ↦ by rw [insertNth_removeNth_eq_update, update_add_single_one]
  have hpt_le : ∀ x : Fin (d + 2) → ℤ,
      (2 * |v x|) ^ p ≤ ∏ i : Fin (d + 2), (g i (i.removeNth x)) ^ (1 / ((d : ℝ) + 1)) :=
    fun x ↦ by
      have hconst : (2 * |v x|) ^ p =
          ∏ _i : Fin (d + 2), (2 * |v x|) ^ (1 / ((d : ℝ) + 1)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; dsimp [p]; push_cast; ring
      rw [hconst]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
        fun i _ ↦ Real.rpow_le_rpow (by positivity) (htele x i) (by positivity)
  have hlw_sum : Summable fun x : Fin (d + 2) → ℤ ↦
      ∏ i : Fin (d + 2), (g i (i.removeNth x)) ^ (1 / ((d : ℝ) + 1)) :=
    summable_prod_removeNth_rpow hg_nn hg_sum
  have h2p_sum : Summable fun x : Fin (d + 2) → ℤ ↦ (2 * |v x|) ^ p :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) hpt_le hlw_sum
  have hv_p_sum : Summable fun x : Fin (d + 2) → ℤ ↦ |v x| ^ p := by
    have hmul : ∀ x : Fin (d + 2) → ℤ, |v x| ^ p = (2 : ℝ) ^ (-p) * (2 * |v x|) ^ p := fun x ↦ by
      rw [Real.mul_rpow zero_le_two (abs_nonneg _), ← mul_assoc,
        ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    exact (h2p_sum.mul_left ((2 : ℝ) ^ (-p))).congr fun x ↦ (hmul x).symm
  rw [hsub1, hcast2]
  refine ⟨hv_p_sum, ?_⟩
  have htsum_le : (2 : ℝ) ^ p * (∑' x : Fin (d + 2) → ℤ, |v x| ^ p) ≤
      ∏ i : Fin (d + 2), (∑' x : Fin (d + 2) → ℤ, δ i x) ^ (1 / ((d : ℝ) + 1)) := by
    have hlhs : (2 : ℝ) ^ p * (∑' x : Fin (d + 2) → ℤ, |v x| ^ p) =
        ∑' x : Fin (d + 2) → ℤ, (2 * |v x|) ^ p := by
      rw [← tsum_mul_left]
      exact tsum_congr fun x ↦ (Real.mul_rpow zero_le_two (abs_nonneg _)).symm
    rw [hlhs]
    exact (h2p_sum.tsum_le_tsum hpt_le hlw_sum).trans <|
      (tsum_prod_removeNth_rpow_le hg_nn hg_sum).trans_eq <|
        Finset.prod_congr rfl fun i _ ↦ by rw [hg_tsum i]
  have hpow_le := Real.rpow_le_rpow (by positivity) htsum_le
    (by positivity : (0 : ℝ) ≤ ((d : ℝ) + 1) / ((d : ℝ) + 2))
  have hlhs_pow : ((2 : ℝ) ^ p * (∑' x : Fin (d + 2) → ℤ, |v x| ^ p)) ^
      (((d : ℝ) + 1) / ((d : ℝ) + 2)) =
      2 * (∑' x : Fin (d + 2) → ℤ, |v x| ^ p) ^ (((d : ℝ) + 1) / ((d : ℝ) + 2)) := by
    rw [Real.mul_rpow (by positivity) (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul zero_le_two]
    have hexp : p * (((d : ℝ) + 1) / ((d : ℝ) + 2)) = 1 := by
      dsimp [p]; field_simp [hd1_pos.ne', hd2_pos.ne']
    rw [hexp, Real.rpow_one]
  have hrhs_pow :
      (∏ i : Fin (d + 2), (∑' x : Fin (d + 2) → ℤ, δ i x) ^ (1 / ((d : ℝ) + 1))) ^
        (((d : ℝ) + 1) / ((d : ℝ) + 2)) =
        ∏ i : Fin (d + 2), (∑' x : Fin (d + 2) → ℤ, δ i x) ^ (1 / ((d : ℝ) + 2)) := by
    rw [finset_prod_rpow Finset.univ _
      (fun _ _ ↦ Real.rpow_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) _)]
    refine Finset.prod_congr rfl fun _ _ ↦ ?_
    rw [← Real.rpow_mul (tsum_nonneg fun _ ↦ abs_nonneg _)]
    congr 1; field_simp [hd1_pos.ne', hd2_pos.ne']
  rw [hlhs_pow, hrhs_pow] at hpow_le
  linarith

/-- For `N ≥ 2` and `v ∈ ℓ¹(ℤ^N)`, the Gagliardo power `x ↦ |v x| ^ (N / (N - 1))` is summable on
`Fin N → ℤ`. -/
theorem summable_rpow_gagliardo {N : ℕ} (hN : 2 ≤ N)
    {v : (Fin N → ℤ) → ℝ} (hv : Memℓp v 1) :
    Summable fun x : Fin N → ℤ ↦ |v x| ^ ((N : ℝ) / ((N : ℝ) - 1)) :=
  (summable_and_tsum_rpow_gagliardo_aux hN hv).1

/-- For `N ≥ 2` and `v ∈ ℓ¹(ℤ^N)`, `v` belongs to `ℓ^{N/(N-1)}(ℤ^N)`. -/
theorem memℓp_gagliardo_of_memℓp_one {N : ℕ} (hN : 2 ≤ N)
    {v : (Fin N → ℤ) → ℝ} (hv : Memℓp v 1) :
    Memℓp v (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 1))) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hp_pos : (0 : ℝ) < (N : ℝ) / ((N : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have htoReal :
      (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 1))).toReal = (N : ℝ) / ((N : ℝ) - 1) :=
    ENNReal.toReal_ofReal hp_pos.le
  exact memℓp_gen (by simpa [Real.norm_eq_abs, htoReal] using summable_rpow_gagliardo hN hv)

/-- **Whole-Lattice Discrete `ℓ¹`-Sobolev Inequality (Geometric-Mean Form)**: for `N ≥ 2` and
every `v ∈ ℓ¹(ℤ^N)`, `(∑' x, |v x| ^ (N / (N - 1))) ^ ((N - 1) / N)` is at most
`(1 / 2) * ∏ i, (∑' x, |v (x + e_i) - v x|) ^ (1 / N)`. -/
theorem tsum_rpow_gagliardo_le_prod {N : ℕ} (hN : 2 ≤ N)
    {v : (Fin N → ℤ) → ℝ} (hv : Memℓp v 1) :
    (∑' x : Fin N → ℤ, |v x| ^ ((N : ℝ) / ((N : ℝ) - 1))) ^ (((N : ℝ) - 1) / (N : ℝ)) ≤
      (1 / 2 : ℝ) * ∏ i : Fin N,
        (∑' x : Fin N → ℤ, |v (x + Pi.single i 1) - v x|) ^ (1 / (N : ℝ)) :=
  (summable_and_tsum_rpow_gagliardo_aux hN hv).2

/-- **Whole-Lattice Discrete `ℓ¹`-Sobolev Inequality (Arithmetic-Mean Form)**: for `N ≥ 2` and
every `v ∈ ℓ¹(ℤ^N)`, `(∑' x, |v x| ^ (N / (N - 1))) ^ ((N - 1) / N)` is at most
`(1 / (2 * N)) * ∑ i, ∑' x, |v (x + e_i) - v x|`. -/
theorem tsum_rpow_gagliardo_le_sum {N : ℕ} (hN : 2 ≤ N)
    {v : (Fin N → ℤ) → ℝ} (hv : Memℓp v 1) :
    (∑' x : Fin N → ℤ, |v x| ^ ((N : ℝ) / ((N : ℝ) - 1))) ^ (((N : ℝ) - 1) / (N : ℝ)) ≤
      (1 / (2 * (N : ℝ))) * ∑ i : Fin N, ∑' x : Fin N → ℤ, |v (x + Pi.single i 1) - v x| := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hN)
  let a : Fin N → ℝ := fun i ↦ ∑' x : Fin N → ℤ, |v (x + Pi.single i 1) - v x|
  have ha_nn : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ a i := fun _ _ ↦
    tsum_nonneg fun _ ↦ abs_nonneg _
  have hw_nn : ∀ _ ∈ (Finset.univ : Finset (Fin N)), (0 : ℝ) ≤ 1 / (N : ℝ) := fun _ _ ↦
    by positivity
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin N)), (1 / (N : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hN_pos.ne']
  calc
    (∑' x : Fin N → ℤ, |v x| ^ ((N : ℝ) / ((N : ℝ) - 1))) ^ (((N : ℝ) - 1) / (N : ℝ))
        ≤ (1 / 2 : ℝ) * ∏ i : Fin N, a i ^ (1 / (N : ℝ)) := tsum_rpow_gagliardo_le_prod hN hv
    _ ≤ (1 / 2 : ℝ) * ∑ i : Fin N, (1 / (N : ℝ)) * a i :=
        mul_le_mul_of_nonneg_left
          (Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ 1 / (N : ℝ)) a
            hw_nn hw_sum ha_nn)
          (by positivity)
    _ = (1 / (2 * (N : ℝ))) * ∑ i : Fin N, a i := by
        rw [← Finset.mul_sum]; ring

/-- **`lp`-Norm Form of the Whole-Lattice Discrete `ℓ¹`-Sobolev Inequality**: for `N ≥ 2` and
every `v ∈ ℓ¹(ℤ^N)`, the `ℓ^{N/(N-1)}` norm of `v` satisfies both the `(1 / 2)` geometric-mean
bound and the `(1 / (2 * N))` total-variation bound. -/
theorem norm_lp_gagliardo_le {N : ℕ} (hN : 2 ≤ N)
    {v : (Fin N → ℤ) → ℝ} (hv : Memℓp v 1) :
    ‖(⟨v, memℓp_gagliardo_of_memℓp_one hN hv⟩ :
        lp (fun _ : Fin N → ℤ ↦ ℝ) (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 1))))‖ ≤
      (1 / 2 : ℝ) * ∏ i : Fin N,
        (∑' x : Fin N → ℤ, |v (x + Pi.single i 1) - v x|) ^ (1 / (N : ℝ)) ∧
    (1 / 2 : ℝ) * ∏ i : Fin N,
        (∑' x : Fin N → ℤ, |v (x + Pi.single i 1) - v x|) ^ (1 / (N : ℝ)) ≤
      (1 / (2 * (N : ℝ))) * ∑ i : Fin N, ∑' x : Fin N → ℤ, |v (x + Pi.single i 1) - v x| := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  set p : ℝ := (N : ℝ) / ((N : ℝ) - 1)
  have hp_pos : 0 < p := div_pos hN_pos hN1_pos
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  let u : lp (fun _ : Fin N → ℤ ↦ ℝ) (ENNReal.ofReal p) :=
    ⟨v, memℓp_gagliardo_of_memℓp_one hN hv⟩
  have hnorm : ‖u‖ = (∑' x : Fin N → ℤ, |v x| ^ p) ^ (((N : ℝ) - 1) / (N : ℝ)) := by
    have hn := lp.norm_eq_tsum_rpow (by rw [htoReal]; exact hp_pos) u
    rw [htoReal] at hn
    have hinv : 1 / p = ((N : ℝ) - 1) / (N : ℝ) := by dsimp [p]; field_simp [hN_pos.ne']
    rw [hn, hinv]
    congr 1
  refine ⟨hnorm.trans_le (tsum_rpow_gagliardo_le_prod hN hv), ?_⟩
  let a : Fin N → ℝ := fun i ↦ ∑' x : Fin N → ℤ, |v (x + Pi.single i 1) - v x|
  have ha_nn : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ a i := fun _ _ ↦
    tsum_nonneg fun _ ↦ abs_nonneg _
  have hw_nn : ∀ _ ∈ (Finset.univ : Finset (Fin N)), (0 : ℝ) ≤ 1 / (N : ℝ) := fun _ _ ↦
    by positivity
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin N)), (1 / (N : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hN_pos.ne']
  calc
    (1 / 2 : ℝ) * ∏ i : Fin N, a i ^ (1 / (N : ℝ))
        ≤ (1 / 2 : ℝ) * ∑ i : Fin N, (1 / (N : ℝ)) * a i :=
          mul_le_mul_of_nonneg_left
            (Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ 1 / (N : ℝ)) a
              hw_nn hw_sum ha_nn)
            (by positivity)
    _ = (1 / (2 * (N : ℝ))) * ∑ i : Fin N, a i := by rw [← Finset.mul_sum]; ring

/-- **Discrete Gagliardo Inequality (Geometric-Mean Form, Finite Support)**: for `N ≥ 2` and any
finitely supported function `w : (Fin N → ℤ) → ℝ`, the `ℓ^{N/(N-1)}` norm of `w` is bounded by
`(1 / 2)` times the geometric mean of the directional `ℓ¹` forward-difference norms. -/
theorem tsum_rpow_le_prod_tsum_abs_sub {N : ℕ} (hN : 2 ≤ N)
    {w : (Fin N → ℤ) → ℝ} (hw : (Function.support w).Finite) :
    (∑' x : Fin N → ℤ, |w x| ^ ((N : ℝ) / ((N : ℝ) - 1))) ^ (((N : ℝ) - 1) / (N : ℝ)) ≤
      (1 / 2 : ℝ) * ∏ i : Fin N,
        (∑' x : Fin N → ℤ, |w (x + Pi.single i 1) - w x|) ^ (1 / (N : ℝ)) :=
  tsum_rpow_gagliardo_le_prod hN ((memℓp_zero hw).of_exponent_ge bot_le)

/-- **Discrete Gagliardo Inequality (Arithmetic-Mean Form, Finite Support)**: for `N ≥ 2` and any
finitely supported function `w : (Fin N → ℤ) → ℝ`, the `ℓ^{N/(N-1)}` norm of `w` is bounded by
`(1 / (2 * N))` times the total `ℓ¹` discrete gradient `∑ i, ∑' x, |w (x + e_i) - w x|`. -/
theorem tsum_rpow_le_sum_tsum_abs_sub {N : ℕ} (hN : 2 ≤ N)
    {w : (Fin N → ℤ) → ℝ} (hw : (Function.support w).Finite) :
    (∑' x : Fin N → ℤ, |w x| ^ ((N : ℝ) / ((N : ℝ) - 1))) ^ (((N : ℝ) - 1) / (N : ℝ)) ≤
      (1 / (2 * (N : ℝ))) * ∑ i : Fin N, ∑' x : Fin N → ℤ, |w (x + Pi.single i 1) - w x| :=
  tsum_rpow_gagliardo_le_sum hN ((memℓp_zero hw).of_exponent_ge bot_le)

end DiscreteGagliardo

/-! ### 3. 1D, Planar, and Spatial Discrete Sobolev & Unified `L²`-Critical GN Inequalities -/

section SobolevNirenberg

private lemma holderConjugate_two_two : (2 : ℝ).HolderConjugate 2 := by
  rw [Real.holderConjugate_iff]; norm_num

private lemma tsum_shift_eq {N : ℕ} (f : (Fin N → ℤ) → ℝ) (v : Fin N → ℤ) :
    (∑' x : Fin N → ℤ, f (x + v)) = ∑' x : Fin N → ℤ, f x :=
  (Equiv.addRight v).tsum_eq f

private lemma tsum_add_sq_le_four_mul {N : ℕ} {v : (Fin N → ℤ) → ℝ}
    (hv : (Function.support v).Finite) (i : Fin N) :
    (∑' x : Fin N → ℤ, (v (x + Pi.single i 1) + v x) ^ 2) ≤
      4 * ∑' x : Fin N → ℤ, (v x) ^ 2 := by
  have hv_sq_fin : (Function.support fun x ↦ (v x) ^ 2).Finite := finite_support_sq hv
  have hv_sq_sum : Summable (fun x ↦ (v x) ^ 2) := summable_of_finiteSupport hv_sq_fin
  have hv_shift_sum : Summable (fun x ↦ (v (x + Pi.single i 1)) ^ 2) :=
    summable_of_finiteSupport (hv_sq_fin.preimage (add_left_injective (Pi.single i 1)).injOn)
  have hlhs_sum : Summable (fun x ↦ (v (x + Pi.single i 1) + v x) ^ 2) :=
    summable_of_finiteSupport
      (finite_support_shift_pair hv (Pi.single i 1) (fun y z ↦ (y + z) ^ 2) (by norm_num))
  have hrhs_sum : Summable (fun x ↦ 2 * (v (x + Pi.single i 1)) ^ 2 + 2 * (v x) ^ 2) :=
    (hv_shift_sum.mul_left 2).add (hv_sq_sum.mul_left 2)
  calc
    (∑' x : Fin N → ℤ, (v (x + Pi.single i 1) + v x) ^ 2)
        ≤ ∑' x : Fin N → ℤ, (2 * (v (x + Pi.single i 1)) ^ 2 + 2 * (v x) ^ 2) :=
          hlhs_sum.tsum_le_tsum
            (fun x ↦ by nlinarith [sq_nonneg (v (x + Pi.single i 1) - v x)]) hrhs_sum
    _ = 2 * (∑' x : Fin N → ℤ, (v (x + Pi.single i 1)) ^ 2) +
          2 * (∑' x : Fin N → ℤ, (v x) ^ 2) := by
        rw [(hv_shift_sum.mul_left 2).tsum_add (hv_sq_sum.mul_left 2), tsum_mul_left, tsum_mul_left]
    _ = 4 * ∑' x : Fin N → ℤ, (v x) ^ 2 := by
        rw [tsum_shift_eq (fun x ↦ (v x) ^ 2) (Pi.single i 1)]; ring

private lemma sq_tsum_abs_sq_sub_le {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : (Function.support u).Finite) (i : Fin N) :
    (∑' x : Fin N → ℤ, |(u (x + Pi.single i 1)) ^ 2 - (u x) ^ 2|) ^ 2 ≤
      4 * (∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) *
        (∑' x : Fin N → ℤ, (u x) ^ 2) := by
  have hdiff_sq : Summable fun x ↦ (u (x + Pi.single i 1) - u x) ^ 2 :=
    summable_of_finiteSupport
      (finite_support_shift_pair hu (Pi.single i 1) (fun y z ↦ (y - z) ^ 2) (by norm_num))
  have hsum_sq : Summable fun x ↦ (u (x + Pi.single i 1) + u x) ^ 2 :=
    summable_of_finiteSupport
      (finite_support_shift_pair hu (Pi.single i 1) (fun y z ↦ (y + z) ^ 2) (by norm_num))
  have hdiff_sum : Summable fun x ↦ |u (x + Pi.single i 1) - u x| ^ (2 : ℝ) :=
    hdiff_sq.congr fun _ ↦ by rw [Real.rpow_two, sq_abs]
  have hsum_sum : Summable fun x ↦ |u (x + Pi.single i 1) + u x| ^ (2 : ℝ) :=
    hsum_sq.congr fun _ ↦ by rw [Real.rpow_two, sq_abs]
  have hcs : ∑' x, |(u (x + Pi.single i 1)) ^ 2 - (u x) ^ 2| ≤
      (∑' x, |u (x + Pi.single i 1) - u x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∑' x, |u (x + Pi.single i 1) + u x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have hfactor : ∀ x, |(u (x + Pi.single i 1)) ^ 2 - (u x) ^ 2| =
        |u (x + Pi.single i 1) - u x| * |u (x + Pi.single i 1) + u x| := fun x ↦ by
      rw [sq_sub_sq, abs_mul, mul_comm]
    simp_rw [hfactor]
    exact Real.inner_le_Lp_mul_Lq_tsum_of_nonneg holderConjugate_two_two
      (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) hdiff_sum hsum_sum
  have hsq_half : ∀ z : ℝ, 0 ≤ z → (z ^ (1 / 2 : ℝ)) ^ 2 = z := fun z hz ↦ by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hz]; norm_num
  calc
    (∑' x, |(u (x + Pi.single i 1)) ^ 2 - (u x) ^ 2|) ^ 2
        ≤ ((∑' x, |u (x + Pi.single i 1) - u x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (∑' x, |u (x + Pi.single i 1) + u x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (tsum_nonneg fun _ ↦ abs_nonneg _) hcs 2
    _ = (∑' x, (u (x + Pi.single i 1) - u x) ^ 2) *
          (∑' x, (u (x + Pi.single i 1) + u x) ^ 2) := by
        rw [mul_pow, hsq_half _ (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          hsq_half _ (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
        simp_rw [Real.rpow_two, sq_abs]
    _ ≤ (∑' x, (u (x + Pi.single i 1) - u x) ^ 2) * (4 * ∑' x, (u x) ^ 2) :=
        mul_le_mul_of_nonneg_left (tsum_add_sq_le_four_mul hu i) (tsum_nonneg fun _ ↦ sq_nonneg _)
    _ = 4 * (∑' x, (u (x + Pi.single i 1) - u x) ^ 2) * (∑' x, (u x) ^ 2) := by ring

/-- **One-Dimensional Discrete Gagliardo–Nirenberg Inequality (`N = 1`, Finite Support)**: for any
finitely supported function `u : (Fin 1 → ℤ) → ℝ`, the `ℓ⁶` sixth-power sum of `u` is bounded by
the product of the discrete Dirichlet energy and the square of the `ℓ²` mass (sharp constant `1`).
-/
theorem tsum_rpow_six_le_of_finiteSupport
    {u : (Fin 1 → ℤ) → ℝ} (hu : (Function.support u).Finite) :
    ∑' x : Fin 1 → ℤ, |u x| ^ (6 : ℝ) ≤
      (∑ i : Fin 1, ∑' x : Fin 1 → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) *
        (∑' x : Fin 1 → ℤ, (u x) ^ 2) ^ 2 := by
  let w : (Fin 1 → ℤ) → ℝ := fun x ↦ (u x) ^ 2
  have hw_fin : (Function.support w).Finite := finite_support_sq hu
  let e : ℤ ≃ (Fin 1 → ℤ) :=
    { toFun := fun t _ ↦ t
      invFun := fun x ↦ x 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
  have hl1_sq : (∑' x : Fin 1 → ℤ, |w (x + Pi.single 0 1) - w x|) ^ 2 ≤
      4 * (∑ i : Fin 1, ∑' x : Fin 1 → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) *
        (∑' x : Fin 1 → ℤ, (u x) ^ 2) := by
    rw [Fin.sum_univ_one]
    exact sq_tsum_abs_sq_sub_le hu 0
  have hpt4 : ∀ x : Fin 1 → ℤ, (u x) ^ 4 ≤
      (∑ i : Fin 1, ∑' y : Fin 1 → ℤ, (u (y + Pi.single i 1) - u y) ^ 2) *
        (∑' y : Fin 1 → ℤ, (u y) ^ 2) := fun x ↦ by
    have hline : Summable fun t : ℤ ↦ w (Function.update x 0 t) :=
      summable_of_finiteSupport (hw_fin.preimage (Function.update_injective x 0).injOn)
    have htel := two_mul_abs_le_tsum_abs_sub_update (i := 0) (x := x) hline
    have htel_eq : (∑' t : ℤ, |w (Function.update x 0 (t + 1)) - w (Function.update x 0 t)|) =
        ∑' y : Fin 1 → ℤ, |w (y + Pi.single 0 1) - w y| := by
      rw [← e.tsum_eq]
      refine tsum_congr fun t ↦ ?_
      have h0 : Function.update x 0 t = e t := funext fun i ↦ by rw [Fin.eq_zero i]; simp [e]
      have h1 : Function.update x 0 (t + 1) = e t + Pi.single 0 1 :=
        funext fun i ↦ by rw [Fin.eq_zero i]; simp [e]
      rw [h0, h1]
    rw [htel_eq, show |w x| = (u x) ^ 2 from abs_of_nonneg (sq_nonneg (u x))] at htel
    have hsq4 : 4 * (u x) ^ 4 ≤ (∑' y : Fin 1 → ℤ, |w (y + Pi.single 0 1) - w y|) ^ 2 := by
      have hpow := pow_le_pow_left₀ (by positivity) htel 2
      linarith
    linarith
  have hsum6 : Summable fun x : Fin 1 → ℤ ↦ |u x| ^ (6 : ℝ) :=
    summable_of_finiteSupport (finite_support_rpow hu (by norm_num))
  have hsq_u : Summable fun x : Fin 1 → ℤ ↦ (u x) ^ 2 :=
    summable_of_finiteSupport (finite_support_sq hu)
  set K : ℝ := (∑ i : Fin 1, ∑' y : Fin 1 → ℤ, (u (y + Pi.single i 1) - u y) ^ 2) *
    (∑' y : Fin 1 → ℤ, (u y) ^ 2)
  calc
    ∑' x : Fin 1 → ℤ, |u x| ^ (6 : ℝ)
        ≤ ∑' x : Fin 1 → ℤ, K * (u x) ^ 2 := by
          refine hsum6.tsum_le_tsum (fun x ↦ ?_) (hsq_u.mul_left K)
          have h6 : |u x| ^ (6 : ℝ) = (u x) ^ 4 * (u x) ^ 2 := by
            rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have h2 : |u x| ^ 6 = (|u x| ^ 2) ^ 3 := by ring
            rw [h2, sq_abs]; ring
          rw [h6]
          exact mul_le_mul_of_nonneg_right (hpt4 x) (sq_nonneg _)
    _ = K * ∑' x : Fin 1 → ℤ, (u x) ^ 2 := tsum_mul_left
    _ = (∑ i : Fin 1, ∑' x : Fin 1 → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) *
          (∑' x : Fin 1 → ℤ, (u x) ^ 2) ^ 2 := by dsimp [K]; ring

/-- **Planar Discrete Nirenberg Inequality (`N = 2`)**: for any finitely supported function
`u : (Fin 2 → ℤ) → ℝ`, the `ℓ⁴` fourth-power sum of `u` is bounded by `(1 / 2)` times the product
of the discrete Dirichlet energy and the `ℓ²` mass. -/
theorem tsum_rpow_four_le_of_finiteSupport
    {u : (Fin 2 → ℤ) → ℝ} (hu : (Function.support u).Finite) :
    ∑' x : Fin 2 → ℤ, |u x| ^ (4 : ℝ) ≤
      (1 / 2 : ℝ) * (∑ i : Fin 2, ∑' x : Fin 2 → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) *
        (∑' x : Fin 2 → ℤ, (u x) ^ 2) := by
  let w : (Fin 2 → ℤ) → ℝ := fun x ↦ (u x) ^ 2
  have hw_fin : (Function.support w).Finite := finite_support_sq hu
  have hgag := tsum_rpow_le_sum_tsum_abs_sub (N := 2) le_rfl hw_fin
  have hexp1 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
  have hexp2 : (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  have hexp3 : (1 : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 1 / 4 := by norm_num
  rw [hexp1, hexp2, hexp3] at hgag
  have hwx : ∀ x : Fin 2 → ℤ, |w x| ^ (2 : ℝ) = |u x| ^ (4 : ℝ) := fun x ↦ by
    dsimp [w]; rw [abs_sq, ← sq_abs, ← Real.rpow_natCast |u x| 2, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  simp_rw [hwx] at hgag
  let A : Fin 2 → ℝ := fun i ↦ ∑' x : Fin 2 → ℤ, |w (x + Pi.single i 1) - w x|
  have hA_bound : ∀ i : Fin 2, A i ^ 2 ≤
      4 * (∑' x : Fin 2 → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) *
        (∑' x : Fin 2 → ℤ, (u x) ^ 2) := sq_tsum_abs_sq_sub_le hu
  have hlhs_nn : 0 ≤ ∑' x : Fin 2 → ℤ, |u x| ^ (4 : ℝ) :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  calc
    ∑' x : Fin 2 → ℤ, |u x| ^ (4 : ℝ)
        = ((∑' x : Fin 2 → ℤ, |u x| ^ (4 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlhs_nn]; norm_num
    _ ≤ ((1 / 4 : ℝ) * ∑ i : Fin 2, A i) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hlhs_nn _) hgag 2
    _ = (1 / 16 : ℝ) * (∑ i : Fin 2, A i) ^ 2 := by ring
    _ ≤ (1 / 16 : ℝ) * (2 * ∑ i : Fin 2, A i ^ 2) := by
        gcongr
        rw [Fin.sum_univ_two, Fin.sum_univ_two]; nlinarith [sq_nonneg (A 0 - A 1)]
    _ = (1 / 8 : ℝ) * ∑ i : Fin 2, A i ^ 2 := by ring
    _ ≤ (1 / 8 : ℝ) * ∑ i : Fin 2,
          4 * (∑' x : Fin 2 → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) *
            (∑' x : Fin 2 → ℤ, (u x) ^ 2) := by
        gcongr with i; exact hA_bound i
    _ = (1 / 2 : ℝ) * (∑ i : Fin 2, ∑' x : Fin 2 → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) *
          (∑' x : Fin 2 → ℤ, (u x) ^ 2) := by
        rw [Fin.sum_univ_two, Fin.sum_univ_two]; ring

private lemma abs_rpow_sub_rpow_le {r a b : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ r - b ^ r| ≤ r * (a ^ (r - 1) + b ^ (r - 1)) * |a - b| := by
  have aux : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      |y ^ r - x ^ r| ≤ r * (y ^ (r - 1) + x ^ (r - 1)) * |y - x| := by
    intro x y hx hxy
    have hr0 : 0 ≤ r := zero_le_one.trans hr
    have hr1 : 0 ≤ r - 1 := sub_nonneg.mpr hr
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun t : ℝ ↦ t ^ r) (f' := fun t : ℝ ↦ r * t ^ (r - 1))
      (a := x) (b := y) (C := r * (y ^ (r - 1) + x ^ (r - 1)))
      (fun t _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hr)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := hx.trans ht.1
        rw [Real.norm_of_nonneg (mul_nonneg hr0 (Real.rpow_nonneg ht0 _))]
        exact mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow ht0 ht.2.le hr1).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg hx _))) hr0)
      y ⟨hxy, le_rfl⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using hmvt
  rcases le_total b a with hba | hab
  · exact aux hb hba
  · rw [abs_sub_comm, add_comm, abs_sub_comm a b]; exact aux ha hab

private lemma tsum_abs_rpow_sub_le {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : (Function.support u).Finite) {r : ℝ} (hr : 1 < r) (i : Fin N) :
    ∑' x : Fin N → ℤ, |(|u (x + Pi.single i 1)| ^ r - |u x| ^ r)| ≤
      2 * r * (∑' x : Fin N → ℤ, |u x| ^ (2 * (r - 1))) ^ (1 / 2 : ℝ) *
        (∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) ^ (1 / 2 : ℝ) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr_sub1_pos : 0 < r - 1 := sub_pos.mpr hr
  let w : (Fin N → ℤ) → ℝ := fun x ↦ |u x| ^ r
  let v : (Fin N → ℤ) → ℝ := fun x ↦ |u x| ^ (r - 1)
  have hw_fin : (Function.support w).Finite := finite_support_rpow hu hr_pos.ne'
  have hv_fin : (Function.support v).Finite := finite_support_rpow hu hr_sub1_pos.ne'
  have hlhs_sum : Summable (fun x ↦ |w (x + Pi.single i 1) - w x|) :=
    summable_of_finiteSupport
      (finite_support_shift_pair hw_fin (Pi.single i 1) (fun y z ↦ |y - z|) (by norm_num))
  have hvsum_sq_nat : Summable (fun x ↦ (v (x + Pi.single i 1) + v x) ^ 2) :=
    summable_of_finiteSupport
      (finite_support_shift_pair hv_fin (Pi.single i 1) (fun y z ↦ (y + z) ^ 2) (by norm_num))
  have hudiff_sq_nat : Summable (fun x ↦ (u (x + Pi.single i 1) - u x) ^ 2) :=
    summable_of_finiteSupport
      (finite_support_shift_pair hu (Pi.single i 1) (fun y z ↦ (y - z) ^ 2) (by norm_num))
  have hvsum_sq : Summable (fun x ↦ |v (x + Pi.single i 1) + v x| ^ (2 : ℝ)) :=
    hvsum_sq_nat.congr fun _ ↦ by rw [Real.rpow_two, sq_abs]
  have hudiff_sq : Summable (fun x ↦ |u (x + Pi.single i 1) - u x| ^ (2 : ℝ)) :=
    hudiff_sq_nat.congr fun _ ↦ by rw [Real.rpow_two, sq_abs]
  have hprod_sum :
      Summable (fun x ↦ r * ((v (x + Pi.single i 1) + v x) * |u (x + Pi.single i 1) - u x|)) := by
    refine Summable.mul_left r ?_
    refine (Real.summable_mul_of_Lp_Lq_of_nonneg holderConjugate_two_two
      (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) hvsum_sq hudiff_sq).congr fun x ↦ ?_
    rw [abs_of_nonneg
      (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))]
  have hpt : ∀ x : Fin N → ℤ, |w (x + Pi.single i 1) - w x| ≤
      r * ((v (x + Pi.single i 1) + v x) * |u (x + Pi.single i 1) - u x|) := fun x ↦ by
    dsimp [w, v]
    calc
      |(|u (x + Pi.single i 1)| ^ r - |u x| ^ r)|
          ≤ r * (|u (x + Pi.single i 1)| ^ (r - 1) + |u x| ^ (r - 1)) *
              |(|u (x + Pi.single i 1)| - |u x|)| :=
            abs_rpow_sub_rpow_le hr.le (abs_nonneg _) (abs_nonneg _)
      _ ≤ r * (|u (x + Pi.single i 1)| ^ (r - 1) + |u x| ^ (r - 1)) *
            |u (x + Pi.single i 1) - u x| :=
          mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (by positivity)
      _ = r * ((|u (x + Pi.single i 1)| ^ (r - 1) + |u x| ^ (r - 1)) *
            |u (x + Pi.single i 1) - u x|) := mul_assoc _ _ _
  have hcs := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg holderConjugate_two_two
    (f := fun x ↦ v (x + Pi.single i 1) + v x) (g := fun x ↦ |u (x + Pi.single i 1) - u x|)
    (fun _ ↦ add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
    (fun _ ↦ abs_nonneg _) (hvsum_sq_nat.congr fun _ ↦ (Real.rpow_two _).symm) hudiff_sq
  have hv_sq : ∀ x : Fin N → ℤ, (v x) ^ 2 = |u x| ^ (2 * (r - 1)) := fun x ↦ by
    dsimp [v]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; push_cast; ring
  have hv_energy : (∑' x, (v (x + Pi.single i 1) + v x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      2 * (∑' x, |u x| ^ (2 * (r - 1))) ^ (1 / 2 : ℝ) := by
    have h4 : ∑' x, (v (x + Pi.single i 1) + v x) ^ (2 : ℝ) ≤ 4 * ∑' x, |u x| ^ (2 * (r - 1)) := by
      simpa [Real.rpow_two, hv_sq] using tsum_add_sq_le_four_mul hv_fin i
    calc
      (∑' x, (v (x + Pi.single i 1) + v x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
          ≤ (4 * ∑' x, |u x| ^ (2 * (r - 1))) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow
              (tsum_nonneg fun _ ↦ Real.rpow_nonneg
                (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
                  (Real.rpow_nonneg (abs_nonneg _) _)) _) h4 (by positivity)
      _ = 2 * (∑' x, |u x| ^ (2 * (r - 1))) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by positivity)
            (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]; norm_num
  calc
    ∑' x : Fin N → ℤ, |(|u (x + Pi.single i 1)| ^ r - |u x| ^ r)|
        ≤ ∑' x : Fin N → ℤ, r * ((v (x + Pi.single i 1) + v x) * |u (x + Pi.single i 1) - u x|) :=
          hlhs_sum.tsum_le_tsum hpt hprod_sum
    _ = r * ∑' x : Fin N → ℤ, (v (x + Pi.single i 1) + v x) * |u (x + Pi.single i 1) - u x| :=
        tsum_mul_left
    _ ≤ r * ((∑' x : Fin N → ℤ, (v (x + Pi.single i 1) + v x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∑' x : Fin N → ℤ, |u (x + Pi.single i 1) - u x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hcs hr_pos.le
    _ ≤ r * ((2 * (∑' x : Fin N → ℤ, |u x| ^ (2 * (r - 1))) ^ (1 / 2 : ℝ)) *
          (∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) ^ (1 / 2 : ℝ)) := by
        simp_rw [Real.rpow_two, sq_abs]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by simpa [Real.rpow_two] using hv_energy)
            (Real.rpow_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) _)) hr_pos.le
    _ = 2 * r * (∑' x : Fin N → ℤ, |u x| ^ (2 * (r - 1))) ^ (1 / 2 : ℝ) *
          (∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) ^ (1 / 2 : ℝ) := by ring

/-- Explicit squared-norm constant in the spatial (`N ≥ 3`) discrete `ℓ²`-Sobolev inequality
`‖u‖_{ℓ^{2*}}^2 ≤ sobolevSqConst N * dirichletEnergy u` on `Fin N → ℤ`:
`sobolevSqConst N = 4 * (N - 1) ^ 2 / (N * (N - 2) ^ 2)`. -/
@[expose] def sobolevSqConst (N : ℕ) : ℝ :=
  4 * ((N : ℝ) - 1) ^ 2 / ((N : ℝ) * ((N : ℝ) - 2) ^ 2)

theorem sobolevSqConst_def (N : ℕ) :
    sobolevSqConst N = 4 * ((N : ℝ) - 1) ^ 2 / ((N : ℝ) * ((N : ℝ) - 2) ^ 2) := rfl

@[simp, grind =] theorem sobolevSqConst_three : sobolevSqConst 3 = 16 / 3 := by
  rw [sobolevSqConst_def]; norm_num

/-- `sobolevSqConst N` is strictly positive in every spatial dimension `N ≥ 3`. -/
theorem sobolevSqConst_pos {N : ℕ} (hN : 3 ≤ N) : 0 < sobolevSqConst N := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  rw [sobolevSqConst_def]; positivity

/-- Explicit power-sum constant in the spatial (`N ≥ 3`) discrete Sobolev inequality on `Fin N → ℤ`:
`discreteSobolevConst N = sobolevSqConst N ^ (N / (N - 2))`. -/
@[expose] def discreteSobolevConst (N : ℕ) : ℝ :=
  sobolevSqConst N ^ ((N : ℝ) / ((N : ℝ) - 2))

theorem discreteSobolevConst_def (N : ℕ) :
    discreteSobolevConst N = sobolevSqConst N ^ ((N : ℝ) / ((N : ℝ) - 2)) := rfl

@[simp, grind =] theorem discreteSobolevConst_three : discreteSobolevConst 3 = 4096 / 27 := by
  rw [discreteSobolevConst_def, sobolevSqConst_three]
  have hexp : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 2) = ((3 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]; norm_num

/-- `discreteSobolevConst N` is strictly positive in every spatial dimension `N ≥ 3`. -/
theorem discreteSobolevConst_pos {N : ℕ} (hN : 3 ≤ N) : 0 < discreteSobolevConst N := by
  rw [discreteSobolevConst_def]
  exact Real.rpow_pos_of_pos (sobolevSqConst_pos hN) _

private lemma sum_fin_rpow_half_le (N : ℕ) (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i : Fin N, (f i) ^ (1 / 2 : ℝ) ≤
      (N : ℝ) ^ (1 / 2 : ℝ) * (∑ i : Fin N, f i) ^ (1 / 2 : ℝ) := by
  have hcs := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (Fin N))
    holderConjugate_two_two (f := fun _ ↦ (1 : ℝ)) (g := fun i ↦ (f i) ^ (1 / 2 : ℝ))
    (fun _ _ ↦ zero_le_one) (fun i _ ↦ Real.rpow_nonneg (hf i) _)
  have hsq : ∀ i : Fin N, ((f i) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = f i := fun i ↦ by
    rw [← Real.rpow_mul (hf i)]; norm_num
  simp only [one_mul, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hsq] at hcs
  exact hcs

/-- **Spatial Discrete Sobolev Inequality in Squared-Norm Form (`N ≥ 3`, Finite Support)**: for
`N ≥ 3` and any finitely supported function `u : (Fin N → ℤ) → ℝ`, the squared `ℓ^{2N/(N-2)}` norm
of `u` is bounded by `sobolevSqConst N` times the discrete Dirichlet energy. -/
theorem rpow_tsum_rpow_sobolev_le_of_finiteSupport {N : ℕ} (hN : 3 ≤ N)
    {u : (Fin N → ℤ) → ℝ} (hu : (Function.support u).Finite) :
    (∑' x : Fin N → ℤ, |u x| ^ (2 * (N : ℝ) / ((N : ℝ) - 2))) ^ (((N : ℝ) - 2) / (N : ℝ)) ≤
      sobolevSqConst N *
        (∑ i : Fin N, ∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) := by
  have hN2_nat : 2 ≤ N := by omega
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  set pstar : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2)
  set r : ℝ := 2 * ((N : ℝ) - 1) / ((N : ℝ) - 2)
  have hr_pos : 0 < r := by positivity
  have hr_gt1 : 1 < r := by dsimp [r]; rw [one_lt_div hN2_pos]; linarith
  have hr_two_sub : 2 * (r - 1) = pstar := by
    dsimp [r, pstar]; field_simp [hN2_pos.ne']; ring
  have hr_mul_gag : r * ((N : ℝ) / ((N : ℝ) - 1)) = pstar := by
    dsimp [r, pstar]; field_simp [hN1_pos.ne', hN2_pos.ne']
  set S : ℝ := ∑' x : Fin N → ℤ, |u x| ^ pstar
  set D : ℝ := ∑ i : Fin N, ∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) ^ 2
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · rw [← hS0, Real.zero_rpow (div_pos hN2_pos hN_pos).ne']
    exact mul_nonneg (sobolevSqConst_pos hN).le hD_nn
  let w : (Fin N → ℤ) → ℝ := fun x ↦ |u x| ^ r
  have hw_fin : (Function.support w).Finite := finite_support_rpow hu hr_pos.ne'
  have hgag := tsum_rpow_le_sum_tsum_abs_sub hN2_nat hw_fin
  have hwx : ∀ x : Fin N → ℤ, |w x| ^ ((N : ℝ) / ((N : ℝ) - 1)) = |u x| ^ pstar := fun x ↦ by
    dsimp [w]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
      hr_mul_gag]
  simp_rw [hwx] at hgag
  set K : ℝ := r / (N : ℝ) ^ (1 / 2 : ℝ)
  have hN_half_sq : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]; norm_num
  have hK_eq : (1 / (2 * (N : ℝ))) * (2 * r * (N : ℝ) ^ (1 / 2 : ℝ)) = K := by
    dsimp [K]
    have hsqrt_pos : (0 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := by positivity
    apply mul_right_cancel₀ hsqrt_pos.ne'
    calc
      (1 / (2 * (N : ℝ))) * (2 * r * (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ)
          = (1 / (2 * (N : ℝ))) * (2 * r * ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2) := by ring
      _ = r := by rw [hN_half_sq]; field_simp [hN_pos.ne']
      _ = r / (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
          (div_mul_cancel₀ r hsqrt_pos.ne').symm
  have hmain_prod :
      S ^ (((N : ℝ) - 2) / (2 * (N : ℝ))) * S ^ (1 / 2 : ℝ) ≤
        K * D ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) := by
    have hexp_split : ((N : ℝ) - 2) / (2 * (N : ℝ)) + 1 / 2 = ((N : ℝ) - 1) / (N : ℝ) := by
      field_simp [hN_pos.ne']; ring
    rw [← Real.rpow_add hS_pos, hexp_split]
    calc
      S ^ (((N : ℝ) - 1) / (N : ℝ))
          ≤ (1 / (2 * (N : ℝ))) *
              ∑ i : Fin N, ∑' x : Fin N → ℤ, |w (x + Pi.single i 1) - w x| := hgag
      _ ≤ (1 / (2 * (N : ℝ))) * ∑ i : Fin N, 2 * r * S ^ (1 / 2 : ℝ) *
            (∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) ^ (1 / 2 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          have hb := tsum_abs_rpow_sub_le hu hr_gt1 i
          rwa [hr_two_sub] at hb
      _ = (1 / (2 * (N : ℝ))) * (2 * r * S ^ (1 / 2 : ℝ) *
            ∑ i : Fin N, (∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) ^ (1 / 2 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / (2 * (N : ℝ))) *
            (2 * r * S ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (sum_fin_rpow_half_le N _ fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (by positivity))
            (by positivity)
      _ = K * D ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) := by
          rw [← hK_eq]; ring
  have hS_pow_le : S ^ (((N : ℝ) - 2) / (2 * (N : ℝ))) ≤ K * D ^ (1 / 2 : ℝ) :=
    le_of_mul_le_mul_right hmain_prod (Real.rpow_pos_of_pos hS_pos _)
  have hsq_D : (D ^ (1 / 2 : ℝ)) ^ 2 = D := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hD_nn]; norm_num
  have hK_sq : K ^ 2 = sobolevSqConst N := by
    dsimp [K]
    rw [div_pow, hN_half_sq, sobolevSqConst_def]
    dsimp [r]
    field_simp [hN_pos.ne', hN2_pos.ne']
    ring
  calc
    S ^ (((N : ℝ) - 2) / (N : ℝ))
        = (S ^ (((N : ℝ) - 2) / (2 * (N : ℝ)))) ^ 2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hS_nn]
          congr 1; push_cast; ring
    _ ≤ (K * D ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hS_nn _) hS_pow_le 2
    _ = sobolevSqConst N * D := by rw [mul_pow, hsq_D, hK_sq]

/-- **Spatial Discrete Sobolev Inequality (`N ≥ 3`)**: for `N ≥ 3` and any finitely supported
function `u : (Fin N → ℤ) → ℝ`, the critical `ℓ^{2N/(N-2)}` power sum of `u` is bounded by
`discreteSobolevConst N` times the `N / (N - 2)`-th power of the discrete Dirichlet energy. -/
theorem tsum_rpow_sobolev_le_of_finiteSupport {N : ℕ} (hN : 3 ≤ N)
    {u : (Fin N → ℤ) → ℝ} (hu : (Function.support u).Finite) :
    ∑' x : Fin N → ℤ, |u x| ^ (2 * (N : ℝ) / ((N : ℝ) - 2)) ≤
      discreteSobolevConst N *
        (∑ i : Fin N, ∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) ^
          ((N : ℝ) / ((N : ℝ) - 2)) := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  set S : ℝ := ∑' x : Fin N → ℤ, |u x| ^ (2 * (N : ℝ) / ((N : ℝ) - 2))
  set D : ℝ := ∑ i : Fin N, ∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) ^ 2
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _
  have hsq := rpow_tsum_rpow_sobolev_le_of_finiteSupport hN hu
  calc
    S = (S ^ (((N : ℝ) - 2) / (N : ℝ))) ^ ((N : ℝ) / ((N : ℝ) - 2)) := by
        rw [← Real.rpow_mul hS_nn]
        have hexp : ((N : ℝ) - 2) / (N : ℝ) * ((N : ℝ) / ((N : ℝ) - 2)) = 1 := by
          field_simp [hN_pos.ne', hN2_pos.ne']
        rw [hexp, Real.rpow_one]
    _ ≤ (sobolevSqConst N * D) ^ ((N : ℝ) / ((N : ℝ) - 2)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hS_nn _) hsq (by positivity)
    _ = discreteSobolevConst N * D ^ ((N : ℝ) / ((N : ℝ) - 2)) := by
        rw [Real.mul_rpow (sobolevSqConst_pos hN).le hD_nn, discreteSobolevConst_def]

/-- Explicit constant in the unified `L²`-critical discrete Gagliardo–Nirenberg inequality across
all dimensions `N ≥ 1`: equal to `1` when `N = 1`, `1 / 2` when `N = 2`, and `sobolevSqConst N`
when `N ≥ 3`. -/
@[expose] def discreteGNConst (N : ℕ) : ℝ :=
  if N = 1 then 1 else if N = 2 then 1 / 2 else sobolevSqConst N

theorem discreteGNConst_def (N : ℕ) :
    discreteGNConst N = if N = 1 then 1 else if N = 2 then 1 / 2 else sobolevSqConst N := rfl

@[simp, grind =]
theorem discreteGNConst_one : discreteGNConst 1 = 1 := by simp [discreteGNConst_def]

@[simp, grind =]
theorem discreteGNConst_two : discreteGNConst 2 = 1 / 2 := by simp [discreteGNConst_def]

/-- For `N ≥ 3`, `discreteGNConst N` equals `sobolevSqConst N`. -/
theorem discreteGNConst_of_three_le {N : ℕ} (hN : 3 ≤ N) :
    discreteGNConst N = sobolevSqConst N := by
  have hne1 : N ≠ 1 := by omega
  have hne2 : N ≠ 2 := by omega
  simp [discreteGNConst_def, hne1, hne2]

@[simp, grind =] theorem discreteGNConst_three : discreteGNConst 3 = 16 / 3 := by
  rw [discreteGNConst_of_three_le le_rfl, sobolevSqConst_three]

/-- `discreteGNConst N` is strictly positive for all `N ≥ 1`. -/
theorem discreteGNConst_pos {N : ℕ} (hN : 1 ≤ N) : 0 < discreteGNConst N := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN2) with rfl | hN3
    · simp
    · rw [discreteGNConst_of_three_le hN3]
      exact sobolevSqConst_pos hN3

/-- **Unified `L²`-Critical Discrete Gagliardo–Nirenberg Inequality (`N ≥ 1`, Finite Support)**:
for all `N ≥ 1` and every finitely supported function `u : (Fin N → ℤ) → ℝ`, the `ℓ^{2 + 4/N}`
power sum of `u` is bounded by `discreteGNConst N` times the discrete Dirichlet energy times the
`(2 / N)`-th power of the `ℓ²` mass. -/
theorem tsum_rpow_critical_le_of_finiteSupport {N : ℕ} (hN : 1 ≤ N)
    {u : (Fin N → ℤ) → ℝ} (hu : (Function.support u).Finite) :
    ∑' x : Fin N → ℤ, |u x| ^ (2 + (4 : ℝ) / (N : ℝ)) ≤
      discreteGNConst N *
        (∑ i : Fin N, ∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) *
        (∑' x : Fin N → ℤ, (u x) ^ 2) ^ ((2 : ℝ) / (N : ℝ)) := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have hexp1 : (2 : ℝ) + (4 : ℝ) / ((1 : ℕ) : ℝ) = 6 := by norm_num
    have hexp2 : (2 : ℝ) / ((1 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hexp1, hexp2, Real.rpow_natCast, discreteGNConst_one, one_mul]
    exact tsum_rpow_six_le_of_finiteSupport hu
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN2) with rfl | hN3
    · have hexp1 : (2 : ℝ) + (4 : ℝ) / ((2 : ℕ) : ℝ) = 4 := by norm_num
      have hexp2 : (2 : ℝ) / ((2 : ℕ) : ℝ) = 1 := by norm_num
      rw [hexp1, hexp2, Real.rpow_one, discreteGNConst_two]
      exact tsum_rpow_four_le_of_finiteSupport hu
    · have hN3_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
      have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
      set p : ℝ := (N : ℝ) / ((N : ℝ) - 2)
      set q : ℝ := (N : ℝ) / 2
      have hp_gt1 : 1 < p := by dsimp [p]; rw [one_lt_div hN2_pos]; linarith
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        exact ⟨hp_gt1, by dsimp [p, q]; field_simp [hN_pos.ne', hN2_pos.ne']; ring⟩
      have hf_pow : ∀ x : Fin N → ℤ,
          (|u x| ^ (2 : ℝ)) ^ p = |u x| ^ (2 * (N : ℝ) / ((N : ℝ) - 2)) := fun x ↦ by
        rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; dsimp [p]; ring
      have hg_pow : ∀ x : Fin N → ℤ, (|u x| ^ ((4 : ℝ) / (N : ℝ))) ^ q = (u x) ^ 2 := fun x ↦ by
        rw [← Real.rpow_mul (abs_nonneg _)]
        have hmul : (4 : ℝ) / (N : ℝ) * q = 2 := by dsimp [q]; field_simp [hN_pos.ne']; ring
        rw [hmul, Real.rpow_two, sq_abs]
      have hf_sum : Summable (fun x : Fin N → ℤ ↦ (|u x| ^ (2 : ℝ)) ^ p) := by
        simp_rw [hf_pow]
        exact summable_of_finiteSupport (finite_support_rpow hu (by positivity))
      have hg_sum : Summable (fun x : Fin N → ℤ ↦ (|u x| ^ ((4 : ℝ) / (N : ℝ))) ^ q) := by
        simp_rw [hg_pow]; exact summable_of_finiteSupport (finite_support_sq hu)
      set D : ℝ := ∑ i : Fin N, ∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) ^ 2
      have hsplit : ∀ x : Fin N → ℤ,
          |u x| ^ (2 + (4 : ℝ) / (N : ℝ)) =
            |u x| ^ (2 : ℝ) * |u x| ^ ((4 : ℝ) / (N : ℝ)) := fun x ↦
        Real.rpow_add' (abs_nonneg _) (by positivity)
      have hinv_p : 1 / p = ((N : ℝ) - 2) / (N : ℝ) := by
        dsimp [p]; field_simp [hN_pos.ne', hN2_pos.ne']
      have hinv_q : 1 / q = (2 : ℝ) / (N : ℝ) := by dsimp [q]; field_simp [hN_pos.ne']
      calc
        ∑' x : Fin N → ℤ, |u x| ^ (2 + (4 : ℝ) / (N : ℝ))
            = ∑' x : Fin N → ℤ, |u x| ^ (2 : ℝ) * |u x| ^ ((4 : ℝ) / (N : ℝ)) :=
              tsum_congr hsplit
        _ ≤ (∑' x : Fin N → ℤ, (|u x| ^ (2 : ℝ)) ^ p) ^ (1 / p) *
              (∑' x : Fin N → ℤ, (|u x| ^ ((4 : ℝ) / (N : ℝ))) ^ q) ^ (1 / q) :=
            Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
              (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hf_sum hg_sum
        _ = (∑' x : Fin N → ℤ, |u x| ^ (2 * (N : ℝ) / ((N : ℝ) - 2))) ^
                (((N : ℝ) - 2) / (N : ℝ)) *
              (∑' x : Fin N → ℤ, (u x) ^ 2) ^ ((2 : ℝ) / (N : ℝ)) := by
            simp_rw [hf_pow, hg_pow, hinv_p, hinv_q]
        _ ≤ (sobolevSqConst N * D) *
              (∑' x : Fin N → ℤ, (u x) ^ 2) ^ ((2 : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (rpow_tsum_rpow_sobolev_le_of_finiteSupport hN3 hu)
              (Real.rpow_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) _)
        _ = discreteGNConst N * D *
              (∑' x : Fin N → ℤ, (u x) ^ 2) ^ ((2 : ℝ) / (N : ℝ)) := by
            rw [discreteGNConst_of_three_le hN3]

end SobolevNirenberg

/-! ### 4. Concrete Benchmark on the Unit Lattice Impulse `Pi.single 0 1` -/

section Benchmark

/-- Exact `ℓ^p` power sum (`p ≠ 0`) of the unit lattice impulse `Pi.single 0 1` on `Fin N → ℤ`. -/
theorem tsum_rpow_single_zero (N : ℕ) {p : ℝ} (hp : p ≠ 0) :
    (∑' x : Fin N → ℤ, |(Pi.single 0 1 : (Fin N → ℤ) → ℝ) x| ^ p) = 1 := by
  rw [tsum_eq_single (0 : Fin N → ℤ)]; · simp
  exact fun _ hx ↦ by simp [hx, Real.zero_rpow hp]

/-- Exact discrete Dirichlet energy of the unit lattice impulse `Pi.single 0 1` on `Fin N → ℤ`:
each of the `N` coordinate directions contributes `2`, giving `2 * N`. -/
theorem tsum_sq_sub_single_zero (N : ℕ) :
    (∑ i : Fin N, ∑' x : Fin N → ℤ, ((Pi.single 0 1 : (Fin N → ℤ) → ℝ) (x + Pi.single i 1) -
      (Pi.single 0 1 : (Fin N → ℤ) → ℝ) x) ^ 2) = 2 * (N : ℝ) := by
  have hdir : ∀ i : Fin N, (∑' x : Fin N → ℤ,
      ((Pi.single 0 1 : (Fin N → ℤ) → ℝ) (x + Pi.single i 1) -
        (Pi.single 0 1 : (Fin N → ℤ) → ℝ) x) ^ 2) = 2 := fun i ↦ by
    set e : Fin N → ℤ := Pi.single i 1
    have he0 : e ≠ 0 := fun h ↦ by have hi : e i = 0 := congrFun h i; simp [e] at hi
    have hne0 : -e ≠ (0 : Fin N → ℤ) := neg_ne_zero.mpr he0
    rw [tsum_eq_sum (s := ({0, -e} : Finset (Fin N → ℤ)))]
    · rw [Finset.sum_pair hne0.symm, zero_add, neg_add_cancel]
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne he0, Pi.single_eq_of_ne hne0]; norm_num
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact by simp [hx.1, show x + e ≠ 0 from fun h ↦ hx.2 (eq_neg_of_add_eq_zero_left h)]
  simp_rw [hdir]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Concrete benchmark specialization of `tsum_rpow_critical_le_of_finiteSupport` on the unit
lattice impulse `Pi.single 0 1` for `N ≥ 1`, certifying `1 ≤ 2 * N * discreteGNConst N`. -/
theorem one_le_two_mul_nat_mul_discreteGNConst {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ 2 * (N : ℝ) * discreteGNConst N := by
  let u : (Fin N → ℤ) → ℝ := Pi.single 0 1
  have hu : (Function.support u).Finite := (Set.finite_singleton (0 : Fin N → ℤ)).subset fun _ hx ↦
    by by_contra hne; exact hx (Pi.single_eq_of_ne hne 1)
  have hcrit := tsum_rpow_critical_le_of_finiteSupport hN hu
  have hp_ne : (2 + (4 : ℝ) / (N : ℝ)) ≠ 0 := by positivity
  have hu_sq : (∑' x : Fin N → ℤ, (u x) ^ 2) = 1 := by
    simpa [u, Real.rpow_two, sq_abs] using tsum_rpow_single_zero N (p := 2) two_ne_zero
  dsimp [u] at hcrit hu_sq
  rw [tsum_rpow_single_zero N hp_ne, tsum_sq_sub_single_zero N, hu_sq, Real.one_rpow,
    mul_one] at hcrit
  linarith

end Benchmark

end LatticeSobolev

