/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Discrete.Basic
public import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
public import Mathlib.Analysis.Normed.Operator.Extend

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Discrete Sobolev Embedding, Optimal Constant, and Cutoff Characterization on `ℤ^N`

This module establishes the discrete Gagliardo--Nirenberg--Sobolev inequality on
`(Fin N → ℤ) →₀ ℝ` (`1 ≤ p < N`), the continuous injective embedding of `DiscreteSobolev.LatticeD1p
N p hp`
into `lp (fun _ : Fin N → ℤ ↦ ℝ) (ENNReal.ofReal (sobolevConjugate N p))` and higher
`ℓ^q(ℤ^N)` spaces (`q ≥ p*`), the optimal discrete Sobolev constant
`DiscreteSobolev.latticeSobolevConst`,
the cutoff characterization of `D^{1,p}(ℤ^N)` for finite-energy `ℓ^{p*}` functions, and a
non-vacuity and sharpness witness at `N = 3, p = 2`.

## Main declarations

- `DiscreteSobolev.abs_le_half_sum_fwdDiff_line`: one-dimensional line-telescoping bound
  `2 * |φ x| ≤ ∑' t : ℤ, |DiscreteBox.fwdDiff i φ (Function.update x i t)|`.
- `DiscreteSobolev.sum_prod_rpow_inv_sub_one_le_prod_sum_box`: discrete Loomis--Whitney inequality
  on a
  finite box `Fintype.piFinset (fun _ : Fin (n + 1) ↦ s)` (`1 ≤ n`).
- `DiscreteSobolev.discreteSobolevConst`, `DiscreteSobolev.discreteSobolevConst_pos`,
  `DiscreteSobolev.norm_lp_sobolevConjugate_le_of_finsupp`: explicit Sobolev constant and discrete
  Gagliardo--Nirenberg--Sobolev inequality on finitely supported lattice functions (`1 ≤ p < N`).
- `DiscreteSobolev.LatticeD1p.toLpStar`, `DiscreteSobolev.LatticeD1p.toFun`,
  `DiscreteSobolev.LatticeD1p.toLp`,
  `DiscreteSobolev.LatticeD1p.fwdVal_eq_fwdDiff_toFun`,
  `DiscreteSobolev.LatticeD1p.edgeDiff_eq_sub_toFun`,
  `DiscreteSobolev.LatticeD1p.toFun_injective`, `DiscreteSobolev.LatticeD1p.toLpStar_injective`,
  `DiscreteSobolev.LatticeD1p.continuous_eval`,
  `DiscreteSobolev.LatticeD1p.tendsto_toFun_of_tendsto_weakSpace`:
  continuous injective embedding of `LatticeD1p N p hp` into `ℓ^{p*}(ℤ^N)` and `ℓ^q(ℤ^N)`,
  identification of recorded gradients with true differences, and norm/weak coordinate continuity.
- `DiscreteSobolev.latticeSobolevConst`, `DiscreteSobolev.latticeSobolevConst_pos`,
  `DiscreteSobolev.latticeSobolevConst_mul_norm_toLpStar_rpow_le`,
  `DiscreteSobolev.latticeSobolevConst_le_div`: optimal discrete Sobolev constant and variational
  bounds.
- `DiscreteSobolev.exists_latticeD1p_of_memℓp_of_summable_edgeEnergy`: cutoff characterization of
  `D^{1,p}(ℤ^N)` for `ℓ^{p*}` functions with summable edge `p`-energy.
- `DiscreteSobolev.witness_latticeSobolevConst_three_two`: positivity and upper bound `≤ 6` at
  `N = 3, p = 2`.

## References

* Chao Ji, Kai Sheng, *Sharp Born--Infeld Sobolev inequality and extremal functions on the
  lattice graph $\mathbb Z^N$*, arXiv:2609.18142 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology

namespace DiscreteSobolev

open TauCeti

/-! ### 1D telescoping and finite-box Loomis--Whitney inequality -/

section LoomisWhitney

private lemma sum_Ico_telescope (g : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (g (t + 1) - g t) = g b - g a := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ico a (a + ↑(k + 1)) =
        insert (a + (k : ℤ)) (Finset.Ico a (a + (k : ℤ))) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih (by omega),
      show a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1 by omega]
    ring

private lemma fwdDiff_update_eq {N : ℕ} (φ : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) (i : Fin N) (t : ℤ) :
    PaperLib.DiscreteBox.fwdDiff i φ (Function.update x i t) =
      φ (Function.update x i (t + 1)) - φ (Function.update x i t) := by
  have hupd : Function.update x i t + Pi.single i (1 : ℤ) = Function.update x i (t + 1) := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [PaperLib.DiscreteBox.fwdDiff_def, hupd]

/-- One-dimensional line-telescoping inequality for finitely supported functions on `ℤ^N`:
`2 * |φ x| ≤ ∑' t : ℤ, |PaperLib.DiscreteBox.fwdDiff i φ (Function.update x i t)|`. -/
theorem abs_le_half_sum_fwdDiff_line {N : ℕ} (φ : (Fin N → ℤ) →₀ ℝ)
    (x : Fin N → ℤ) (i : Fin N) :
    2 * |φ x| ≤
      ∑' t : ℤ, |PaperLib.DiscreteBox.fwdDiff i (φ : (Fin N → ℤ) → ℝ) (Function.update x i t)| := by
  let M : ℕ := (φ.support.image fun y : Fin N → ℤ ↦ (y i).natAbs).sup id + (x i).natAbs + 1
  let a : ℤ := -(M : ℤ); let b : ℤ := (M : ℤ)
  let g : ℤ → ℝ := fun t ↦ φ (Function.update x i t)
  have hzero : ∀ t : ℤ, M ≤ t.natAbs → g t = 0 := fun t ht ↦
    Finsupp.notMem_support_iff.mp fun hmem ↦ by
      have hle : t.natAbs ≤ (φ.support.image fun y : Fin N → ℤ ↦ (y i).natAbs).sup id := by
        simpa using Finset.le_sup (f := id)
          (Finset.mem_image.mpr ⟨Function.update x i t, hmem, by simp⟩)
      omega
  have hax : a ≤ x i := by dsimp [a, M]; omega
  have hxb : x i ≤ b := by dsimp [b, M]; omega
  have hleft : |φ x| ≤ ∑ t ∈ Finset.Ico a (x i), |g (t + 1) - g t| := by
    calc |φ x| = |g (x i) - g a| := by simp [g, hzero a (by simp [a])]
      _ = |∑ t ∈ Finset.Ico a (x i), (g (t + 1) - g t)| := by rw [sum_Ico_telescope g hax]
      _ ≤ ∑ t ∈ Finset.Ico a (x i), |g (t + 1) - g t| := Finset.abs_sum_le_sum_abs _ _
  have hright : |φ x| ≤ ∑ t ∈ Finset.Ico (x i) b, |g (t + 1) - g t| := by
    calc |φ x| = |g b - g (x i)| := by simp [g, hzero b (by simp [b])]
      _ = |∑ t ∈ Finset.Ico (x i) b, (g (t + 1) - g t)| := by rw [sum_Ico_telescope g hxb]
      _ ≤ ∑ t ∈ Finset.Ico (x i) b, |g (t + 1) - g t| := Finset.abs_sum_le_sum_abs _ _
  have htsum : ∑' t : ℤ, |PaperLib.DiscreteBox.fwdDiff i (φ : (Fin N → ℤ) →
    ℝ) (Function.update x i t)| =
      ∑ t ∈ Finset.Ico a b, |g (t + 1) - g t| := by
    rw [tsum_eq_sum (s := Finset.Ico a b)]
    · exact Finset.sum_congr rfl fun t _ ↦ by rw [fwdDiff_update_eq]
    · intro t ht
      simp only [Finset.mem_Ico, not_and, not_lt] at ht
      rw [fwdDiff_update_eq]
      have h1 : M ≤ t.natAbs := by dsimp [a, b] at ht; omega
      have h2 : M ≤ (t + 1).natAbs := by dsimp [a, b] at ht; omega
      rw [show φ (Function.update x i (t + 1)) = g (t + 1) from rfl,
        show φ (Function.update x i t) = g t from rfl, hzero (t + 1) h2, hzero t h1,
        sub_zero, abs_zero]
  have hsplit : (∑ t ∈ Finset.Ico a (x i), |g (t + 1) - g t|) +
      ∑ t ∈ Finset.Ico (x i) b, |g (t + 1) - g t| = ∑ t ∈ Finset.Ico a b, |g (t + 1) - g t| := by
    rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a (x i) b),
      Finset.Ico_union_Ico_eq_Ico hax hxb]
  linarith

private lemma sum_prod_rpow_inv_card_le_prod_sum {ι : Type*} (s : Finset ι) {k : ℕ} (hk : 1 ≤ k)
    (F : Fin k → ι → ℝ) (hF : ∀ j i, 0 ≤ F j i) :
    ∑ i ∈ s, ∏ j : Fin k, F j i ^ ((1 : ℝ) / (k : ℝ)) ≤
      ∏ j : Fin k, (∑ i ∈ s, F j i) ^ ((1 : ℝ) / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk0 : (1 : ℝ) / (k : ℝ) ≠ 0 := one_div_ne_zero hkpos.ne'
  by_cases hex : ∃ j₀ : Fin k, ∑ i ∈ s, F j₀ i = 0
  · obtain ⟨j₀, hj₀⟩ := hex
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hF j₀ i).mp hj₀
    rw [Finset.sum_eq_zero fun i hi ↦ Finset.prod_eq_zero (Finset.mem_univ j₀)
        (by rw [hall i hi, Real.zero_rpow hk0]),
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hj₀, Real.zero_rpow hk0])]
  · push Not at hex
    let S : Fin k → ℝ := fun j ↦ ∑ i ∈ s, F j i
    have hSpos : ∀ j, 0 < S j := fun j ↦
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hF j i) (Ne.symm (hex j))
    have hPpos : 0 < ∏ j : Fin k, S j ^ ((1 : ℝ) / (k : ℝ)) :=
      Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hSpos j) _
    have hamgm : ∀ i ∈ s, (∏ j : Fin k, F j i ^ ((1 : ℝ) / (k : ℝ))) /
        (∏ j : Fin k, S j ^ ((1 : ℝ) / (k : ℝ))) ≤
        ∑ j : Fin k, ((1 : ℝ) / (k : ℝ)) * (F j i / S j) := fun i _ ↦ by
      have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin k ↦ (1 : ℝ) / (k : ℝ)) (fun j ↦ F j i / S j) (fun _ _ ↦ by positivity)
        (by simp [hkpos.ne']) (fun j _ ↦ div_nonneg (hF j i) (hSpos j).le)
      have hprod : (∏ j : Fin k, (F j i / S j) ^ ((1 : ℝ) / (k : ℝ))) =
          (∏ j : Fin k, F j i ^ ((1 : ℝ) / (k : ℝ))) /
            (∏ j : Fin k, S j ^ ((1 : ℝ) / (k : ℝ))) := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ Real.div_rpow (hF j i) (hSpos j).le _
      rwa [← hprod]
    have hsum : (∑ i ∈ s, ∏ j : Fin k, F j i ^ ((1 : ℝ) / (k : ℝ))) /
        (∏ j : Fin k, S j ^ ((1 : ℝ) / (k : ℝ))) ≤ 1 := calc
      _ = ∑ i ∈ s, (∏ j : Fin k, F j i ^ ((1 : ℝ) / (k : ℝ))) /
            (∏ j : Fin k, S j ^ ((1 : ℝ) / (k : ℝ))) := by rw [Finset.sum_div]
      _ ≤ ∑ i ∈ s, ∑ j : Fin k, ((1 : ℝ) / (k : ℝ)) * (F j i / S j) := Finset.sum_le_sum hamgm
      _ = ∑ j : Fin k, ((1 : ℝ) / (k : ℝ)) * ((∑ i ∈ s, F j i) / S j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, ← Finset.sum_div]
      _ = 1 := by simp [S, (hSpos _).ne', hkpos.ne']
    exact (div_le_one hPpos).mp hsum

private lemma sum_piFinset_succ {α : Type*} {n : ℕ} (s : Finset α)
    (F : (Fin (n + 1) → α) → ℝ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ s), F x =
      ∑ t ∈ s, ∑ y ∈ Fintype.piFinset (fun _ : Fin n ↦ s), F (Fin.cons t y) := by
  let e : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) :=
    ⟨fun p ↦ Fin.cons p.1 p.2, fun x ↦ (x 0, Fin.tail x),
      fun ⟨_, _⟩ ↦ by simp, fun x ↦ by simp [Fin.cons_self_tail]⟩
  have hbij : ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ s), F x =
      ∑ p ∈ s ×ˢ Fintype.piFinset (fun _ : Fin n ↦ s), F (e p) := by
    symm
    refine Finset.sum_bij' (fun p _ ↦ e p) (fun x _ ↦ e.symm x) ?_ ?_
      (fun p _ ↦ e.symm_apply_apply p) (fun x _ ↦ e.apply_symm_apply x) (fun _ _ ↦ rfl)
    · intro ⟨t, y⟩ hp
      rcases Finset.mem_product.mp hp with ⟨ht, hy⟩
      rw [Fintype.mem_piFinset] at hy ⊢; exact Fin.forall_fin_succ.mpr ⟨ht, hy⟩
    · intro x hx
      rw [Fintype.mem_piFinset] at hx
      exact Finset.mem_product.mpr ⟨hx 0, Fintype.mem_piFinset.mpr fun j ↦ hx j.succ⟩
  rw [hbij, Finset.sum_product]; rfl

private lemma sum_prod_rpow_inv_sub_one_succ {α : Type*} {k : ℕ} (hk : 1 ≤ k) (s : Finset α)
    (f : Fin (k + 2) → (Fin (k + 1) → α) → ℝ) (hf : ∀ i y, 0 ≤ f i y)
    (ih : ∀ h : Fin (k + 1) → (Fin k → α) → ℝ, (∀ j w, 0 ≤ h j w) →
      ∑ z ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ s),
          ∏ j : Fin (k + 1), h j (Fin.removeNth j z) ^ ((1 : ℝ) / (k : ℝ)) ≤
        ∏ j : Fin (k + 1),
          (∑ w ∈ Fintype.piFinset (fun _ : Fin k ↦ s), h j w) ^ ((1 : ℝ) / (k : ℝ))) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (k + 2) ↦ s),
        ∏ i : Fin (k + 2), f i (Fin.removeNth i x) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
      ∏ i : Fin (k + 2), (∑ y ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ s), f i y) ^
        ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  let h : Fin (k + 1) → (Fin k → α) → ℝ := fun j w ↦ ∑ t ∈ s, f j.succ (Fin.cons t w)
  have hh : ∀ j w, 0 ≤ h j w := fun j w ↦ Finset.sum_nonneg fun t _ ↦ hf j.succ _
  have hstep1 :
      ∑ x ∈ Fintype.piFinset (fun _ : Fin (k + 2) ↦ s),
          ∏ i : Fin (k + 2), f i (Fin.removeNth i x) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
        ∑ z ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ s),
          f 0 z ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) *
            ∏ j : Fin (k + 1), h j (Fin.removeNth j z) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    rw [sum_piFinset_succ, Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have hprod_eq : ∀ t : α,
        ∏ i : Fin (k + 2), f i (Fin.removeNth (α := fun _ ↦ α) i (Fin.cons t z)) ^
            ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) =
          f 0 z ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) *
            ∏ j : Fin (k + 1), f j.succ (Fin.cons t (Fin.removeNth (α := fun _ ↦ α) j z)) ^
              ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := fun t ↦ by
      rw [Fin.prod_univ_succ]; refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun j _ ↦ ?_)
      rw [show Fin.removeNth (α := fun _ ↦ α) j.succ (Fin.cons t z) =
        Fin.cons t (Fin.removeNth (α := fun _ ↦ α) j z) from Fin.cons_comp_succ_succAbove t z j]
    simp_rw [hprod_eq, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_prod_rpow_inv_card_le_prod_sum s (Nat.succ_pos k)
      (fun j t ↦ f j.succ (Fin.cons t (Fin.removeNth j z))) (fun j t ↦ hf j.succ _))
      (Real.rpow_nonneg (hf 0 z) _)
  have hpq : Real.HolderConjugate ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by exact_mod_cast (by omega : 1 < k + 1), ?_⟩
    field_simp [hk1pos.ne', hkpos.ne']; push_cast; ring
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (Fintype.piFinset (fun _ : Fin (k + 1) ↦ s))
    (f := fun z ↦ f 0 z ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)))
    (g := fun z ↦ ∏ j : Fin (k + 1),
      h j (Fin.removeNth j z) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)))
    hpq (fun z _ ↦ Real.rpow_nonneg (hf 0 z) _)
    (fun z _ ↦ Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hh j _) _)
  have hlhs_pow : ∑ z ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ s),
      (f 0 z ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) ^ ((k + 1 : ℕ) : ℝ) =
      ∑ z ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ s), f 0 z :=
    Finset.sum_congr rfl fun z _ ↦ by
      rw [← Real.rpow_mul (hf 0 z), one_div_mul_cancel hk1pos.ne', Real.rpow_one]
  have hrhs_pow : ∑ z ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ s),
      (∏ j : Fin (k + 1), h j (Fin.removeNth j z) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) ^
        (((k + 1 : ℕ) : ℝ) / (k : ℝ)) =
      ∑ z ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ s),
        ∏ j : Fin (k + 1), h j (Fin.removeNth j z) ^ ((1 : ℝ) / (k : ℝ)) :=
    Finset.sum_congr rfl fun z _ ↦ by
      rw [← Real.finsetProd_rpow Finset.univ
        (fun j ↦ h j (Fin.removeNth j z) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)))
        (fun j _ ↦ Real.rpow_nonneg (hh j _) _) (((k + 1 : ℕ) : ℝ) / (k : ℝ))]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [← Real.rpow_mul (hh j _)]; congr 1; field_simp [hk1pos.ne']
  have hih_pow : (∑ z ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ s),
        ∏ j : Fin (k + 1), h j (Fin.removeNth j z) ^ ((1 : ℝ) / (k : ℝ))) ^
        ((1 : ℝ) / (((k + 1 : ℕ) : ℝ) / (k : ℝ))) ≤
      ∏ j : Fin (k + 1), (∑ y ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ s), f j.succ y) ^
        ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    rw [one_div_div]
    have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun z _ ↦ Finset.prod_nonneg fun j _ ↦
      Real.rpow_nonneg (hh j _) _) (ih h hh) (div_nonneg hkpos.le hk1pos.le)
    refine hpow.trans_eq ?_
    rw [← Real.finsetProd_rpow Finset.univ
      (fun j ↦ (∑ w ∈ Fintype.piFinset (fun _ : Fin k ↦ s), h j w) ^ ((1 : ℝ) / (k : ℝ)))
      (fun j _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun w _ ↦ hh j w) _)
      ((k : ℝ) / ((k + 1 : ℕ) : ℝ))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_mul (Finset.sum_nonneg fun w _ ↦ hh j w),
      show (1 : ℝ) / (k : ℝ) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = 1 / ((k + 1 : ℕ) : ℝ) by
        field_simp [hkpos.ne', hk1pos.ne']]
    congr 1; dsimp [h]; rw [Finset.sum_comm, ← sum_piFinset_succ]
  refine hstep1.trans (hholder.trans ?_)
  rw [hlhs_pow, hrhs_pow, Fin.prod_univ_succ]
  exact mul_le_mul_of_nonneg_left hih_pow (Real.rpow_nonneg (Finset.sum_nonneg fun z _ ↦ hf 0 z) _)

/-- Discrete Loomis--Whitney inequality on a finite box `s^{n+1}` (`1 ≤ n`):
the box sum of `∏ i, f i (Fin.removeNth i x) ^ (1 / n)` is at most the product of the
`n`-dimensional slice-sum powers `∏ i, (∑ y ∈ s^n, f i y) ^ (1 / n)`. -/
theorem sum_prod_rpow_inv_sub_one_le_prod_sum_box {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    (s : Finset α) (f : Fin (n + 1) → (Fin n → α) → ℝ) (hf : ∀ i y, 0 ≤ f i y) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ s),
        ∏ i : Fin (n + 1), f i (Fin.removeNth i x) ^ ((1 : ℝ) / (n : ℝ)) ≤
      ∏ i : Fin (n + 1),
        (∑ y ∈ Fintype.piFinset (fun _ : Fin n ↦ s), f i y) ^ ((1 : ℝ) / (n : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero =>
    rw [sum_piFinset_succ]
    have hsplit : ∀ t : α, ∀ y : Fin 1 → α,
        ∏ i : Fin 2, f i (Fin.removeNth (α := fun _ ↦ α) i (Fin.cons t y)) ^
          ((1 : ℝ) / ((0 + 1 : ℕ) : ℝ)) = f 0 y * f 1 (fun _ : Fin 1 ↦ t) := fun t y ↦ by
      rw [Fin.prod_univ_two]
      have h0 : Fin.removeNth (α := fun _ ↦ α) (0 : Fin 2) (Fin.cons t y) = y := rfl
      have h1 : Fin.removeNth (α := fun _ ↦ α) (1 : Fin 2) (Fin.cons t y) = fun _ ↦ t := by
        ext k; fin_cases k; rfl
      simp [h0, h1]
    have hsum1 : ∑ y ∈ Fintype.piFinset (fun _ : Fin 1 ↦ s), f 1 y =
        ∑ t ∈ s, f 1 (fun _ : Fin 1 ↦ t) := by
      rw [sum_piFinset_succ]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have huniv : Fintype.piFinset (fun _ : Fin 0 ↦ s) = {Fin.elim0} := by
        ext z; simp only [Finset.mem_singleton, Fintype.mem_piFinset, IsEmpty.forall_iff, true_iff]
        ext k; fin_cases k
      rw [huniv, Finset.sum_singleton]; congr 1; ext k; fin_cases k; rfl
    simp_rw [hsplit]; rw [Fin.prod_univ_two]
    simp only [zero_add, Nat.cast_one, div_one, Real.rpow_one, hsum1, ← Finset.sum_mul,
      ← Finset.mul_sum]
    ring_nf; rfl
  | succ m ih => exact sum_prod_rpow_inv_sub_one_succ (Nat.succ_pos m) s f hf ih

end LoomisWhitney

/-! ### Discrete Sobolev inequality on `(Fin N → ℤ) →₀ ℝ` (`1 ≤ p < N`) -/

section DiscreteSobolevFinsupp

/-- Explicit constant in the discrete Gagliardo--Nirenberg--Sobolev inequality on `ℤ^N`
(`1 ≤ p < N`): `p * (N - 1) / (N - p) * (2 * N) ^ (-1 / p)`. Equals `1 / (2 * N)` at `p = 1`. -/
noncomputable def discreteSobolevConst (N : ℕ) (p : ℝ) : ℝ :=
  p * ((N : ℝ) - 1) / ((N : ℝ) - p) * (2 * (N : ℝ)) ^ (-1 / p)

/-- Definitional unfolding of `DiscreteSobolev.discreteSobolevConst`. -/
lemma discreteSobolevConst_def (N : ℕ) (p : ℝ) :
    discreteSobolevConst N p = p * ((N : ℝ) - 1) / ((N : ℝ) - p) * (2 * (N : ℝ)) ^ (-1 / p) :=
  rfl

/-- Strict positivity of `discreteSobolevConst N p` for `1 ≤ p < N`. -/
theorem discreteSobolevConst_pos {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N) :
    0 < discreteSobolevConst N p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hNp : (0 : ℝ) < (N : ℝ) - p := sub_pos.mpr hpN
  have h2N : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  rw [discreteSobolevConst_def]; positivity

/-- At `p = 1` and `1 < N`, `discreteSobolevConst N 1` simplifies to `1 / (2 * N)`. -/
@[simp]
lemma discreteSobolevConst_one {N : ℕ} (hN : 1 < N) :
    discreteSobolevConst N 1 = 1 / (2 * (N : ℝ)) := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < N := by exact_mod_cast hN
    linarith
  rw [discreteSobolevConst_def]
  simp only [one_mul, div_self hN1, div_one, Real.rpow_neg_one, one_div]

private lemma norm_lp_sobolevConjugate_one_le_of_finsupp {n : ℕ} (hn : 1 ≤ n)
    (φ : (Fin (n + 1) → ℤ) →₀ ℝ) :
    ‖(⟨(φ : (Fin (n + 1) → ℤ) → ℝ), (memℓp_zero φ.hasFiniteSupport).of_exponent_ge bot_le⟩ :
        lp (fun _ : Fin (n + 1) → ℤ ↦ ℝ) (ENNReal.ofReal (sobolevConjugate (n + 1) 1)))‖ ≤
      discreteSobolevConst (n + 1) 1 * ‖latticeFwdDiffCc (n + 1) 1 le_rfl φ‖ := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN1 : 1 < n + 1 := by omega
  have hpstar_eq : sobolevConjugate (n + 1) 1 = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
    rw [sobolevConjugate_def, mul_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  let M : ℕ := φ.support.sup (fun x ↦ Finset.univ.sup fun i : Fin (n + 1) ↦ (x i).natAbs) + 1
  let s : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hsupp_box : φ.support ⊆ Fintype.piFinset (fun _ : Fin (n + 1) ↦ s) := fun x hx ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (by
      have h1 : (x i).natAbs ≤ M - 1 :=
        (Finset.le_sup (f := fun j : Fin (n + 1) ↦ (x j).natAbs) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun y ↦ Finset.univ.sup fun j : Fin (n + 1) ↦ (y j).natAbs) hx)
      omega)
  let f : Fin (n + 1) → (Fin n → ℤ) → ℝ := fun i y ↦
    ∑' t : ℤ, |PaperLib.DiscreteBox.fwdDiff i (φ : (Fin (n + 1) → ℤ) → ℝ) (Fin.insertNth i t y)|
  have hf_nonneg : ∀ i y, 0 ≤ f i y := fun _ _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _
  have hpoint : ∀ x : Fin (n + 1) → ℤ, (2 * |φ x|) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
      ∏ i : Fin (n + 1), f i (Fin.removeNth i x) ^ ((1 : ℝ) / (n : ℝ)) := fun x ↦ by
    have hline : ∀ i : Fin (n + 1), 2 * |φ x| ≤ f i (Fin.removeNth i x) := fun i ↦
      (abs_le_half_sum_fwdDiff_line φ x i).trans_eq (tsum_congr fun t ↦ by
        rw [Fin.insertNth_removeNth])
    have hprod_le : ∏ _i : Fin (n + 1), (2 * |φ x|) ^ ((1 : ℝ) / (n : ℝ)) ≤
        ∏ i : Fin (n + 1), f i (Fin.removeNth i x) ^ ((1 : ℝ) / (n : ℝ)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
        fun i _ ↦ Real.rpow_le_rpow (by positivity) (hline i) (by positivity)
    refine le_trans (le_of_eq ?_) hprod_le
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hfwd_summ : Summable fun q : (Fin (n + 1) → ℤ) × Fin (n + 1) ↦
      |PaperLib.DiscreteBox.fwdDiff q.2 (φ : (Fin (n + 1) → ℤ) → ℝ) q.1| := by
    simpa using
      (memℓp_iff_summable_rpow zero_lt_one _).mp (latticeFwdDiffCc (n + 1) 1 le_rfl φ).memℓp
  let G : Fin (n + 1) → ℝ := fun i ↦
    ∑' x : Fin (n + 1) → ℤ, |PaperLib.DiscreteBox.fwdDiff i (φ : (Fin (n + 1) → ℤ) → ℝ) x|
  have hslice_le : ∀ i : Fin (n + 1),
      ∑ y ∈ Fintype.piFinset (fun _ : Fin n ↦ s), f i y ≤ G i := fun i ↦ by
    let e : (Fin n → ℤ) × ℤ ≃ (Fin (n + 1) → ℤ) :=
      (Equiv.prodComm (Fin n → ℤ) ℤ).trans (Fin.insertNthEquiv (fun _ ↦ ℤ) i)
    have he_sum : Summable fun p : (Fin n → ℤ) × ℤ ↦
        |PaperLib.DiscreteBox.fwdDiff i (φ : (Fin (n + 1) → ℤ) → ℝ) (Fin.insertNth i p.2 p.1)| :=
      (e.summable_iff).mpr (hfwd_summ.comp_injective (i := fun x ↦ (x, i))
        fun _ _ h ↦ (Prod.mk.inj h).1)
    refine (he_sum.prod.sum_le_tsum _ fun _ _ ↦ hf_nonneg i _).trans_eq ?_
    dsimp [f, G]; rw [← he_sum.tsum_prod]
    exact e.tsum_eq fun z ↦ |PaperLib.DiscreteBox.fwdDiff i (φ : (Fin (n + 1) → ℤ) → ℝ) z|
  have hG_nonneg : ∀ i, 0 ≤ G i := fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _
  have hG_sum : ∑ i : Fin (n + 1), G i = ‖latticeFwdDiffCc (n + 1) 1 le_rfl φ‖ := by
    rw [norm_latticeFwdDiffCc_eq, ← Real.rpow_one (latticeD1pNorm (n + 1) 1 φ),
      latticeD1pNorm_rpow_eq_tsum_fwd zero_lt_one]
    simp only [Real.rpow_one]
    let sw := Equiv.prodComm (Fin (n + 1)) (Fin (n + 1) → ℤ)
    have hsumm' : Summable fun p : Fin (n + 1) × (Fin (n + 1) → ℤ) ↦
        |PaperLib.DiscreteBox.fwdDiff p.1 (φ : (Fin (n + 1) → ℤ) → ℝ) p.2| :=
          sw.summable_iff.mpr hfwd_summ
    have hsw : ∑' q : (Fin (n + 1) → ℤ) × Fin (n + 1),
        |PaperLib.DiscreteBox.fwdDiff q.2 (φ : (Fin (n + 1) → ℤ) → ℝ) q.1| =
        ∑' p : Fin (n + 1) × (Fin (n + 1) → ℤ),
          |PaperLib.DiscreteBox.fwdDiff p.1 (φ : (Fin (n + 1) → ℤ) → ℝ) p.2| :=
      (sw.tsum_eq fun q ↦ |PaperLib.DiscreteBox.fwdDiff q.2 (φ : (Fin (n + 1) → ℤ) → ℝ) q.1|).symm
    rw [hsw, hsumm'.tsum_prod, tsum_fintype]
  let u : lp (fun _ : Fin (n + 1) → ℤ ↦ ℝ) (ENNReal.ofReal (sobolevConjugate (n + 1) 1)) :=
    ⟨(φ : (Fin (n + 1) → ℤ) → ℝ), (memℓp_zero φ.hasFiniteSupport).of_exponent_ge bot_le⟩
  have hu_rpow : ‖u‖ ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) =
      ∑' x : Fin (n + 1) → ℤ, |φ x| ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    have hge1 : (1 : ℝ) ≤ sobolevConjugate (n + 1) 1 := by
      rw [hpstar_eq, one_le_div hn0]; exact_mod_cast Nat.le_succ n
    rw [← hpstar_eq, norm_lp_rpow_eq_tsum hge1 u]
    exact tsum_congr fun x ↦ by simp only [u, lp.coe_mk]
  have h2pow : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
      ‖u‖ ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ ∏ i : Fin (n + 1), G i ^ ((1 : ℝ) / (n : ℝ)) := by
    have htsum_eq : ∑' x : Fin (n + 1) → ℤ, (2 * |φ x|) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) =
        ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ s),
          (2 * |φ x|) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := tsum_eq_sum fun x hx ↦ by
      have hx0 : φ x = 0 := Finsupp.notMem_support_iff.mp fun hxs ↦ hx (hsupp_box hxs)
      rw [hx0, abs_zero, mul_zero, Real.zero_rpow (div_pos (by positivity) hn0).ne']
    calc (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ‖u‖ ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ))
        = ∑' x : Fin (n + 1) → ℤ, (2 * |φ x|) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
            rw [hu_rpow, ← tsum_mul_left]
            exact tsum_congr fun x ↦ by rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
      _ ≤ ∏ i : Fin (n + 1),
            (∑ y ∈ Fintype.piFinset (fun _ : Fin n ↦ s), f i y) ^ ((1 : ℝ) / (n : ℝ)) := by
          rw [htsum_eq]
          exact (Finset.sum_le_sum fun x _ ↦ hpoint x).trans
            (sum_prod_rpow_inv_sub_one_le_prod_sum_box hn s f hf_nonneg)
      _ ≤ ∏ i : Fin (n + 1), G i ^ ((1 : ℝ) / (n : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
            hf_nonneg _ _) _) fun i _ ↦ Real.rpow_le_rpow
              (Finset.sum_nonneg fun _ _ ↦ hf_nonneg _ _) (hslice_le i) (by positivity)
  have h2u_le : 2 * ‖u‖ ≤ ∏ i : Fin (n + 1), G i ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    have hnonneg : 0 ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
        ‖u‖ ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (lp.norm_nonneg' u) _)
    have h1 := Real.rpow_le_rpow hnonneg h2pow (div_nonneg hn0.le (Nat.cast_nonneg (n + 1)))
    have hleft : ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ‖u‖ ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ))) ^
        ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) = 2 * ‖u‖ := by
      rw [← Real.mul_rpow (by norm_num) (lp.norm_nonneg' u),
        ← Real.rpow_mul (mul_nonneg (by norm_num) (lp.norm_nonneg' u)),
        show (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1 by
          field_simp [hn0.ne'], Real.rpow_one]
    have hright : (∏ i : Fin (n + 1), G i ^ ((1 : ℝ) / (n : ℝ))) ^ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        ∏ i : Fin (n + 1), G i ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.finsetProd_rpow Finset.univ (fun i ↦ G i ^ ((1 : ℝ) / (n : ℝ)))
        (fun i _ ↦ Real.rpow_nonneg (hG_nonneg i) _) ((n : ℝ) / ((n + 1 : ℕ) : ℝ))]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← Real.rpow_mul (hG_nonneg i)]; congr 1; field_simp [hn0.ne']
    rwa [hleft, hright] at h1
  have hamgm : ∏ i : Fin (n + 1), G i ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
      (1 / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), G i := by
    have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hw1 : ∑ _i ∈ (Finset.univ : Finset (Fin (n + 1))), 1 / ((n + 1 : ℕ) : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
        mul_inv_cancel₀ hNpos.ne']
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin (n + 1) ↦ 1 / ((n + 1 : ℕ) : ℝ)) G (fun _ _ ↦ by positivity)
      hw1 (fun i _ ↦ hG_nonneg i)
    rwa [← Finset.mul_sum] at h
  rw [discreteSobolevConst_one hN1, ← hG_sum]
  change ‖u‖ ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), G i
  have hhalf := mul_le_mul_of_nonneg_left (h2u_le.trans hamgm) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  linarith [show (2 : ℝ)⁻¹ * (2 * ‖u‖) = ‖u‖ by ring,
    show (2 : ℝ)⁻¹ * (1 / ((n + 1 : ℕ) : ℝ) * ∑ i : Fin (n + 1), G i) =
      1 / (2 * ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), G i by ring]

private lemma abs_rpow_sub_rpow_le {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 1 ≤ γ) :
    |a ^ γ - b ^ γ| ≤ γ * max a b ^ (γ - 1) * |a - b| := by
  suffices h : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ^ γ - u ^ γ ≤ γ * v ^ (γ - 1) * (v - u) by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, abs_sub_comm (a ^ γ), abs_sub_comm a b,
        abs_of_nonneg (sub_nonneg.mpr hab),
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hab (by positivity)))]
      exact h a b ha hab
    · rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba),
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba (by positivity)))]
      exact h b a hb hba
  intro u v hu huv
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · simp
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ γ) (Set.Icc u v) :=
    (Real.continuous_rpow_const (by positivity)).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo u v, HasDerivAt (fun x : ℝ ↦ x ^ γ) (γ * t ^ (γ - 1)) t :=
    fun t ht ↦ by
      simpa using Real.hasDerivAt_rpow_const (p := γ) (Or.inl (lt_of_le_of_lt hu ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ γ) _ huv_lt hcont hderiv
  exact (div_le_iff₀ (sub_pos.mpr huv_lt)).mp (hslope ▸ mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hu.trans hc.1.le) hc.2.le (sub_nonneg.mpr hγ)) (by positivity))

private lemma finsupp_box_edges_vanish {n : ℕ} (φ : (Fin (n + 1) → ℤ) →₀ ℝ) :
    let M : ℕ := φ.support.sup (fun x ↦ Finset.univ.sup fun i : Fin (n + 1) ↦ (x i).natAbs) + 2
    let S : Finset ((Fin (n + 1) → ℤ) × Fin (n + 1)) :=
      (Fintype.piFinset fun _ : Fin (n + 1) ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ Finset.univ
    ∀ (x : Fin (n + 1) → ℤ) (i : Fin (n + 1)),
      (x, i) ∉ S → φ x = 0 ∧ φ (x + Pi.single i (1 : ℤ)) = 0 := by
  intro M S x i hqS
  simp only [S, Finset.mem_product, Finset.mem_univ, and_true, Fintype.mem_piFinset,
    Finset.mem_Icc, not_forall, not_and, not_le] at hqS
  have hbound : ∀ y ∈ φ.support, ∀ j : Fin (n + 1), (y j).natAbs ≤ M - 2 := fun y hy j ↦
    (Finset.le_sup (f := fun k : Fin (n + 1) ↦ (y k).natAbs) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun z ↦ Finset.univ.sup fun k : Fin (n + 1) ↦ (z k).natAbs) hy)
  obtain ⟨j, hj⟩ := hqS
  have hxj : M < (x j).natAbs := by
    by_cases hneg : -(M : ℤ) ≤ x j <;> [have := hj hneg; skip] <;> omega
  refine ⟨Finsupp.notMem_support_iff.mp fun hx ↦ by have := hbound x hx j; omega,
    Finsupp.notMem_support_iff.mp fun hxp ↦ ?_⟩
  let y : Fin (n + 1) → ℤ := x + Pi.single i (1 : ℤ)
  have hbxp : (y j).natAbs ≤ M - 2 := hbound y hxp j
  have hdiff : (y j - x j).natAbs ≤ 1 := by
    change ((x j + (Pi.single i (1 : ℤ) : Fin (n + 1) → ℤ) j) - x j).natAbs ≤ 1
    rw [add_sub_cancel_left]
    by_cases hji : j = i
    · subst hji; simp
    · rw [Pi.single_eq_of_ne hji]; simp
  omega

private lemma sum_box_max_rpow_le {n : ℕ} {p pstar γ : ℝ} (hpstar_pos : 0 < pstar)
    (hγ_conj : (γ - 1) * (p / (p - 1)) = pstar) (B : Finset (Fin (n + 1) → ℤ))
    (φ : (Fin (n + 1) → ℤ) →₀ ℝ) :
    ∑ q ∈ B ×ˢ (Finset.univ : Finset (Fin (n + 1))),
        (max |φ (q.1 + Pi.single q.2 (1 : ℤ))| |φ q.1| ^ (γ - 1)) ^ (p / (p - 1)) ≤
      2 * ((n + 1 : ℕ) : ℝ) * ∑' x : Fin (n + 1) → ℤ, |φ x| ^ pstar := by
  have hle_sum : ∑ q ∈ B ×ˢ (Finset.univ : Finset (Fin (n + 1))),
      (max |φ (q.1 + Pi.single q.2 (1 : ℤ))| |φ q.1| ^ (γ - 1)) ^ (p / (p - 1)) ≤
      ∑ q ∈ B ×ˢ (Finset.univ : Finset (Fin (n + 1))),
        (|φ (q.1 + Pi.single q.2 (1 : ℤ))| ^ pstar + |φ q.1| ^ pstar) :=
    Finset.sum_le_sum fun q _ ↦ by
      rw [← Real.rpow_mul (le_max_of_le_left (abs_nonneg _)), hγ_conj]
      rcases le_total |φ (q.1 + Pi.single q.2 (1 : ℤ))| |φ q.1| with hle | hle
      · rw [max_eq_right hle]; exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
      · rw [max_eq_left hle]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  refine hle_sum.trans ?_; rw [Finset.sum_product_right]
  have hsumm_u : Summable fun x : Fin (n + 1) → ℤ ↦ |φ x| ^ pstar :=
    summable_of_ne_finset_zero (s := φ.support) fun x hx ↦ by
      rw [Finsupp.notMem_support_iff.mp hx, abs_zero, Real.zero_rpow hpstar_pos.ne']
  have hsum_i : ∀ i : Fin (n + 1),
      ∑ x ∈ B, (|φ (x + Pi.single i (1 : ℤ))| ^ pstar + |φ x| ^ pstar) ≤
        2 * ∑' x : Fin (n + 1) → ℤ, |φ x| ^ pstar := fun i ↦ by
    rw [Finset.sum_add_distrib]
    let e : (Fin (n + 1) → ℤ) ≃ (Fin (n + 1) → ℤ) := Equiv.addRight (Pi.single i (1 : ℤ))
    have h1' := ((e.summable_iff.mpr hsumm_u).sum_le_tsum B fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _).trans_eq
      (e.tsum_eq fun x : Fin (n + 1) → ℤ ↦ |φ x| ^ pstar)
    have h2' := hsumm_u.sum_le_tsum B fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    exact (add_le_add h1' h2').trans_eq (two_mul _).symm
  refine (Finset.sum_le_sum fun i _ ↦ hsum_i i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Discrete Gagliardo--Nirenberg--Sobolev inequality on `(Fin N → ℤ) →₀ ℝ` (`1 ≤ p < N`):
`‖φ‖_{ℓ^{p*}} ≤ discreteSobolevConst N p * ‖latticeFwdDiffCc N p hp1 φ‖`. -/
theorem norm_lp_sobolevConjugate_le_of_finsupp {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (φ : (Fin N → ℤ) →₀ ℝ) :
    ‖(⟨(φ : (Fin N → ℤ) → ℝ), (memℓp_zero φ.hasFiniteSupport).of_exponent_ge bot_le⟩ :
        lp (fun _ : Fin N → ℤ ↦ ℝ) (ENNReal.ofReal (sobolevConjugate N p)))‖ ≤
      discreteSobolevConst N p * ‖latticeFwdDiffCc N p hp1 φ‖ := by
  have hN2 : 2 ≤ N := by
    have : (1 : ℝ) < N := hp1.trans_lt hpN
    have : 1 < N := by exact_mod_cast this
    omega
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 1 := ⟨N - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
  · exact norm_lp_sobolevConjugate_one_le_of_finsupp hn φ
  have hp0 : 0 < p := zero_lt_one.trans hp1_lt
  have hN0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hNp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - p := sub_pos.mpr hpN
  let pstar : ℝ := sobolevConjugate (n + 1) p
  have hpstar_pos : 0 < pstar := sobolevConjugate_pos hp0 hpN
  have hpstar_gt1 : 1 < pstar := one_lt_sobolevConjugate hp1_lt hpN
  let u : lp (fun _ : Fin (n + 1) → ℤ ↦ ℝ) (ENNReal.ofReal pstar) :=
    ⟨(φ : (Fin (n + 1) → ℤ) → ℝ), (memℓp_zero φ.hasFiniteSupport).of_exponent_ge bot_le⟩
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]; exact mul_nonneg (discreteSobolevConst_pos hp1 hpN).le (lp.norm_nonneg' _)
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (lp.norm_nonneg' u) (Ne.symm hu0)
  let γ : ℝ := p * (n : ℝ) / (((n + 1 : ℕ) : ℝ) - p)
  have hγ_gt1 : 1 < γ := by
    dsimp [γ]; rw [one_lt_div hNp]
    have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    nlinarith
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ_gt1
  let ψ : (Fin (n + 1) → ℤ) →₀ ℝ :=
    Finsupp.onFinset φ.support (fun x ↦ |φ x| ^ γ) fun x hx ↦
      Finsupp.mem_support_iff.mpr fun h0 ↦ hx (by simp [h0, Real.zero_rpow hγ_pos.ne'])
  have hψ_apply : ∀ x, ψ x = |φ x| ^ γ := fun x ↦ by simp [ψ]
  let wψ : lp (fun _ : Fin (n + 1) → ℤ ↦ ℝ) (ENNReal.ofReal (sobolevConjugate (n + 1) 1)) :=
    ⟨(ψ : (Fin (n + 1) → ℤ) → ℝ), (memℓp_zero ψ.hasFiniteSupport).of_exponent_ge bot_le⟩
  have h1 := norm_lp_sobolevConjugate_one_le_of_finsupp hn ψ
  have hpstar1 : sobolevConjugate (n + 1) 1 = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
    rw [sobolevConjugate_def, mul_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hγ_star : γ * (((n + 1 : ℕ) : ℝ) / (n : ℝ)) = pstar := by
    dsimp [γ, pstar]; rw [sobolevConjugate_def]; field_simp [hn0.ne', hNp.ne']
  have hu_tsum : ∑' x : Fin (n + 1) → ℤ, |φ x| ^ pstar = ‖u‖ ^ pstar :=
    (norm_lp_rpow_eq_tsum hpstar_gt1.le u).symm
  have hwψ_norm : ‖wψ‖ = ‖u‖ ^ (pstar * (n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    have hnorm_pow : ‖wψ‖ ^ sobolevConjugate (n + 1) 1 = ‖u‖ ^ pstar := by
      rw [norm_lp_rpow_eq_tsum (by rw [hpstar1, one_le_div hn0]; exact_mod_cast Nat.le_succ n),
        norm_lp_rpow_eq_tsum hpstar_gt1.le]
      refine tsum_congr fun x ↦ ?_
      change |ψ x| ^ sobolevConjugate (n + 1) 1 = |φ x| ^ pstar
      rw [hψ_apply, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), hpstar1, hγ_star]
    have hpow' := congrArg (· ^ ((1 : ℝ) / sobolevConjugate (n + 1) 1)) hnorm_pow
    rw [← Real.rpow_mul (lp.norm_nonneg' wψ),
      mul_one_div_cancel (by rw [hpstar1]; positivity), Real.rpow_one,
      ← Real.rpow_mul (lp.norm_nonneg' u)] at hpow'
    exact hpow'.trans (congrArg (‖u‖ ^ ·) (by rw [hpstar1, one_div_div]; ring))
  have hq : Real.HolderConjugate (p / (p - 1)) p := (Real.HolderConjugate.conjExponent hp1_lt).symm
  have hγ_conj : (γ - 1) * (p / (p - 1)) = pstar := by
    have hp1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp1_lt).ne'
    have hN_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hNp' : (n : ℝ) + 1 - p ≠ 0 := by rw [← hN_cast]; exact hNp.ne'
    dsimp [γ, pstar]; rw [sobolevConjugate_def, hN_cast]; field_simp; ring
  let M : ℕ := φ.support.sup (fun x ↦ Finset.univ.sup fun i : Fin (n + 1) ↦ (x i).natAbs) + 2
  let B : Finset (Fin (n + 1) → ℤ) :=
    Fintype.piFinset fun _ : Fin (n + 1) ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let S : Finset ((Fin (n + 1) → ℤ) × Fin (n + 1)) := B ×ˢ Finset.univ
  have hψ_grad : ‖latticeFwdDiffCc (n + 1) 1 le_rfl ψ‖ =
      ∑ q ∈ S, |ψ (q.1 + Pi.single q.2 (1 : ℤ)) - ψ q.1| := by
    rw [norm_latticeFwdDiffCc_eq, ← Real.rpow_one (latticeD1pNorm (n + 1) 1 ψ),
      latticeD1pNorm_rpow_eq_tsum_fwd zero_lt_one, tsum_eq_sum (s := S)]
    · exact Finset.sum_congr rfl fun q _ ↦ by simp [PaperLib.DiscreteBox.fwdDiff_def]
    · intro q hqS
      obtain ⟨h0, h1⟩ := finsupp_box_edges_vanish φ q.1 q.2 hqS
      simp [PaperLib.DiscreteBox.fwdDiff_def, hψ_apply, h0, h1, Real.zero_rpow hγ_pos.ne']
  have hfirst : ∑ q ∈ S, (max |φ (q.1 + Pi.single q.2 (1 : ℤ))| |φ q.1| ^ (γ - 1)) ^ (p / (p - 1)) ≤
      2 * ((n + 1 : ℕ) : ℝ) * ‖u‖ ^ pstar := by
    simpa only [hu_tsum] using sum_box_max_rpow_le hpstar_pos hγ_conj B φ
  have hsecond :
      (∑ q ∈ S, |PaperLib.DiscreteBox.fwdDiff q.2 (φ : (Fin (n + 1) → ℤ) → ℝ) q.1| ^ p) ^ (1 / p) ≤
        ‖latticeFwdDiffCc (n + 1) p hp1 φ‖ := by
    have hsumm : Summable fun q : (Fin (n + 1) → ℤ) × Fin (n + 1) ↦
        |PaperLib.DiscreteBox.fwdDiff q.2 (φ : (Fin (n + 1) → ℤ) → ℝ) q.1| ^ p :=
      (memℓp_iff_summable_rpow hp0 _).mp (latticeFwdDiffCc (n + 1) p hp1 φ).memℓp
    rw [norm_latticeFwdDiffCc_eq, latticeD1pNorm_def, ← latticeD1pNorm_rpow_eq hp0,
      latticeD1pNorm_rpow_eq_tsum_fwd hp0]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (hsumm.sum_le_tsum S fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (one_div_nonneg.mpr hp0.le)
  have hgrad_le : ‖latticeFwdDiffCc (n + 1) 1 le_rfl ψ‖ ≤
      γ * ((2 * ((n + 1 : ℕ) : ℝ)) ^ ((p - 1) / p) * ‖u‖ ^ (pstar * ((p - 1) / p))) *
        ‖latticeFwdDiffCc (n + 1) p hp1 φ‖ := by
    have hpt : ∀ q ∈ S, |ψ (q.1 + Pi.single q.2 (1 : ℤ)) - ψ q.1| ≤
        γ * max |φ (q.1 + Pi.single q.2 (1 : ℤ))| |φ q.1| ^ (γ - 1) *
          |PaperLib.DiscreteBox.fwdDiff q.2 (φ : (Fin (n + 1) → ℤ) → ℝ) q.1| := fun q _ ↦ by
      rw [hψ_apply, hψ_apply]
      refine (abs_rpow_sub_rpow_le (abs_nonneg _) (abs_nonneg _) hγ_gt1.le).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [PaperLib.DiscreteBox.fwdDiff_def]; exact abs_abs_sub_abs_le_abs_sub _ _
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg S
      (f := fun q ↦ max |φ (q.1 + Pi.single q.2 (1 : ℤ))| |φ q.1| ^ (γ - 1))
      (g := fun q ↦ |PaperLib.DiscreteBox.fwdDiff q.2 (φ : (Fin (n + 1) → ℤ) → ℝ) q.1|) hq
      (fun q _ ↦ Real.rpow_nonneg (le_max_of_le_left (abs_nonneg _)) _) (fun _ _ ↦ abs_nonneg _)
    have hfirst_rpow : (∑ q ∈ S, (max |φ (q.1 + Pi.single q.2 (1 : ℤ))| |φ q.1| ^ (γ - 1)) ^
        (p / (p - 1))) ^ (1 / (p / (p - 1))) ≤
        (2 * ((n + 1 : ℕ) : ℝ)) ^ ((p - 1) / p) * ‖u‖ ^ (pstar * ((p - 1) / p)) := by
      rw [one_div_div]
      refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
        (Real.rpow_nonneg (le_max_of_le_left (abs_nonneg _)) _) _) hfirst
        (div_nonneg (sub_nonneg.mpr hp1) hp0.le)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (lp.norm_nonneg' u) _),
        ← Real.rpow_mul (lp.norm_nonneg' u)]
    have hprod_le := mul_le_mul hfirst_rpow hsecond
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (lp.norm_nonneg' u) _))
    have h1' : ∑ q ∈ S, |ψ (q.1 + Pi.single q.2 (1 : ℤ)) - ψ q.1| ≤
        γ * ∑ q ∈ S, max |φ (q.1 + Pi.single q.2 (1 : ℤ))| |φ q.1| ^ (γ - 1) *
          |PaperLib.DiscreteBox.fwdDiff q.2 (φ : (Fin (n + 1) → ℤ) → ℝ) q.1| := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun q hqS ↦ (hpt q hqS).trans_eq (by ring)
    rw [hψ_grad]
    exact (h1'.trans (mul_le_mul_of_nonneg_left (hholder.trans hprod_le) hγ_pos.le)).trans_eq
      (by ring)
  have hconst_eq : discreteSobolevConst (n + 1) 1 * γ * (2 * ((n + 1 : ℕ) : ℝ)) ^ ((p - 1) / p) =
      discreteSobolevConst (n + 1) p := by
    rw [discreteSobolevConst_one (by omega : 1 < n + 1), discreteSobolevConst_def]
    have h2N : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) := by positivity
    have hrpow : (2 * ((n + 1 : ℕ) : ℝ)) ^ (-1 / p) =
        (1 / (2 * ((n + 1 : ℕ) : ℝ))) * (2 * ((n + 1 : ℕ) : ℝ)) ^ ((p - 1) / p) := by
      rw [one_div, ← Real.rpow_neg_one (2 * ((n + 1 : ℕ) : ℝ)), ← Real.rpow_add h2N]
      congr 1; field_simp [hp0.ne']; ring
    rw [hrpow, show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring]; dsimp [γ]; ring
  have hcomb : ‖u‖ ^ (pstar * (n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
      discreteSobolevConst (n + 1) p * ‖u‖ ^ (pstar * ((p - 1) / p)) *
        ‖latticeFwdDiffCc (n + 1) p hp1 φ‖ :=
    ((hwψ_norm.symm.le.trans h1).trans (mul_le_mul_of_nonneg_left hgrad_le
      (discreteSobolevConst_pos le_rfl (by exact_mod_cast (by omega : 1 < n + 1))).le)).trans_eq
      (by rw [← hconst_eq]; ring)
  have hexp_u : pstar * (n : ℝ) / ((n + 1 : ℕ) : ℝ) = pstar * ((p - 1) / p) + 1 := by
    dsimp [pstar]; rw [sobolevConjugate_def]
    have hN_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    field_simp [hN0.ne', hp0.ne', hNp.ne']; rw [hN_cast]; ring
  rw [hexp_u, Real.rpow_add_one hu_pos.ne'] at hcomb
  exact le_of_mul_le_mul_left (hcomb.trans_eq (by ring)) (Real.rpow_pos_of_pos hu_pos _)

end DiscreteSobolevFinsupp

/-! ### Continuous injective embedding `toLpStar` and `toFun` (`1 ≤ p < N`) -/

section LatticeD1pEmbedding

private lemma one_le_sobolevConjugate_aux {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N) :
    1 ≤ sobolevConjugate N p :=
  hp1.trans (lt_sobolevConjugate (zero_lt_one.trans_le hp1) hpN).le

/-- Continuous Sobolev embedding `D^{1,p}(ℤ^N) →L[ℝ] ℓ^{p*}(ℤ^N)` (`1 ≤ p < N`), obtained by
extending `φ ↦ φ` from `LatticeD1p.ofCc` via `LinearMap.extendOfNorm`. -/
noncomputable def LatticeD1p.toLpStar {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N) :
    let : Fact (1 ≤ ENNReal.ofReal (sobolevConjugate N p)) :=
      ⟨ENNReal.one_le_ofReal.mpr
        (hp1.trans (lt_sobolevConjugate (zero_lt_one.trans_le hp1) hpN).le)⟩
    LatticeD1p N p hp1 →L[ℝ]
      lp (fun _ : Fin N → ℤ ↦ ℝ) (ENNReal.ofReal (sobolevConjugate N p)) :=
  let : Fact (1 ≤ ENNReal.ofReal (sobolevConjugate N p)) :=
    ⟨ENNReal.one_le_ofReal.mpr
      (hp1.trans (lt_sobolevConjugate (zero_lt_one.trans_le hp1) hpN).le)⟩
  let cc : ((Fin N → ℤ) →₀ ℝ) →ₗ[ℝ]
      lp (fun _ : Fin N → ℤ ↦ ℝ) (ENNReal.ofReal (sobolevConjugate N p)) :=
    { toFun φ := ⟨(φ : (Fin N → ℤ) → ℝ), (memℓp_zero φ.hasFiniteSupport).of_exponent_ge bot_le⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  cc.extendOfNorm (LatticeD1p.ofCc N p hp1)

private lemma LatticeD1p.norm_cc_le {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (φ : (Fin N → ℤ) →₀ ℝ) :
    ‖(⟨(φ : (Fin N → ℤ) → ℝ), (memℓp_zero φ.hasFiniteSupport).of_exponent_ge bot_le⟩ :
        lp (fun _ : Fin N → ℤ ↦ ℝ) (ENNReal.ofReal (sobolevConjugate N p)))‖ ≤
      discreteSobolevConst N p * ‖LatticeD1p.ofCc N p hp1 φ‖ := by
  rw [LatticeD1p.norm_ofCc_eq, ← norm_latticeFwdDiffCc_eq]
  exact norm_lp_sobolevConjugate_le_of_finsupp hp1 hpN φ

/-- On finitely supported functions, `LatticeD1p.toLpStar` coincides with the function itself
in `ℓ^{p*}(ℤ^N)`. -/
@[simp]
theorem LatticeD1p.toLpStar_ofCc {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (φ : (Fin N → ℤ) →₀ ℝ) :
    LatticeD1p.toLpStar hp1 hpN (LatticeD1p.ofCc N p hp1 φ) =
      ⟨(φ : (Fin N → ℤ) → ℝ), (memℓp_zero φ.hasFiniteSupport).of_exponent_ge bot_le⟩ := by
  let : Fact (1 ≤ ENNReal.ofReal (sobolevConjugate N p)) :=
    ⟨ENNReal.one_le_ofReal.mpr (one_le_sobolevConjugate_aux hp1 hpN)⟩
  exact LinearMap.extendOfNorm_eq (LatticeD1p.denseRange_ofCc N p hp1)
    ⟨discreteSobolevConst N p, LatticeD1p.norm_cc_le hp1 hpN⟩ φ

/-- Quantitative discrete Sobolev inequality on `LatticeD1p N p hp1`:
`‖LatticeD1p.toLpStar hp1 hpN u‖ ≤ discreteSobolevConst N p * ‖u‖`. -/
theorem LatticeD1p.norm_toLpStar_le {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (u : LatticeD1p N p hp1) :
    ‖LatticeD1p.toLpStar hp1 hpN u‖ ≤ discreteSobolevConst N p * ‖u‖ := by
  let : Fact (1 ≤ ENNReal.ofReal (sobolevConjugate N p)) :=
    ⟨ENNReal.one_le_ofReal.mpr (one_le_sobolevConjugate_aux hp1 hpN)⟩
  exact LinearMap.norm_extendOfNorm_apply_le (LatticeD1p.denseRange_ofCc N p hp1)
    (discreteSobolevConst N p) (LatticeD1p.norm_cc_le hp1 hpN) u

/-- The canonical lattice function `(Fin N → ℤ) → ℝ` represented by `u : LatticeD1p N p hp1`
(`1 ≤ p < N`). -/
noncomputable def LatticeD1p.toFun {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (u : LatticeD1p N p hp1) : (Fin N → ℤ) → ℝ :=
  fun x ↦ LatticeD1p.toLpStar hp1 hpN u x

/-- Definitional unfolding of `DiscreteSobolev.LatticeD1p.toFun`. -/
lemma LatticeD1p.toFun_def {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (u : LatticeD1p N p hp1) :
    LatticeD1p.toFun hp1 hpN u = fun x ↦ LatticeD1p.toLpStar hp1 hpN u x := rfl

@[simp]
lemma LatticeD1p.toFun_zero {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N) :
    LatticeD1p.toFun hp1 hpN (0 : LatticeD1p N p hp1) = 0 := by
  ext x; simp [LatticeD1p.toFun_def]

@[simp]
lemma LatticeD1p.toFun_add {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (u v : LatticeD1p N p hp1) :
    LatticeD1p.toFun hp1 hpN (u + v) =
      LatticeD1p.toFun hp1 hpN u + LatticeD1p.toFun hp1 hpN v := by
  ext x; simp [LatticeD1p.toFun_def]

@[simp]
lemma LatticeD1p.toFun_sub {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (u v : LatticeD1p N p hp1) :
    LatticeD1p.toFun hp1 hpN (u - v) =
      LatticeD1p.toFun hp1 hpN u - LatticeD1p.toFun hp1 hpN v := by
  ext x; simp [LatticeD1p.toFun_def]

@[simp]
lemma LatticeD1p.toFun_neg {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (u : LatticeD1p N p hp1) :
    LatticeD1p.toFun hp1 hpN (-u) = -LatticeD1p.toFun hp1 hpN u := by
  ext x; simp [LatticeD1p.toFun_def]

@[simp]
lemma LatticeD1p.toFun_smul {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (c : ℝ) (u : LatticeD1p N p hp1) :
    LatticeD1p.toFun hp1 hpN (c • u) = c • LatticeD1p.toFun hp1 hpN u := by
  ext x; simp [LatticeD1p.toFun_def]

/-- On finitely supported functions, `LatticeD1p.toFun` recovers the underlying function. -/
@[simp, grind =]
theorem LatticeD1p.toFun_ofCc {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (φ : (Fin N → ℤ) →₀ ℝ) :
    LatticeD1p.toFun hp1 hpN (LatticeD1p.ofCc N p hp1 φ) = φ := by
  ext x; rw [LatticeD1p.toFun_def, LatticeD1p.toLpStar_ofCc, lp.coe_mk]

/-- Every `u : LatticeD1p N p hp1` (`1 ≤ p < N`) represents an `ℓ^{p*}` function. -/
theorem LatticeD1p.memℓp_toFun {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (u : LatticeD1p N p hp1) :
    Memℓp (LatticeD1p.toFun hp1 hpN u) (ENNReal.ofReal (sobolevConjugate N p)) :=
  (LatticeD1p.toLpStar hp1 hpN u).memℓp

/-- `‖LatticeD1p.toLpStar hp1 hpN u‖ ^ p*` equals the infinite `ℓ^{p*}` sum of
`LatticeD1p.toFun hp1 hpN u`. -/
theorem LatticeD1p.norm_toLpStar_rpow_eq_tsum {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (u : LatticeD1p N p hp1) :
    ‖LatticeD1p.toLpStar hp1 hpN u‖ ^ sobolevConjugate N p =
      ∑' x : Fin N → ℤ, |LatticeD1p.toFun hp1 hpN u x| ^ sobolevConjugate N p :=
  norm_lp_rpow_eq_tsum (one_le_sobolevConjugate_aux hp1 hpN) (LatticeD1p.toLpStar hp1 hpN u)

/-- Pointwise bound on `LatticeD1p.toFun hp1 hpN u x` in terms of `‖u‖`. -/
theorem LatticeD1p.abs_toFun_le {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (u : LatticeD1p N p hp1) (x : Fin N → ℤ) :
    |LatticeD1p.toFun hp1 hpN u x| ≤ discreteSobolevConst N p * ‖u‖ := by
  have hpstar_ne : ENNReal.ofReal (sobolevConjugate N p) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sobolevConjugate_pos (zero_lt_one.trans_le hp1) hpN)).ne'
  have h1 : |LatticeD1p.toFun hp1 hpN u x| ≤ ‖LatticeD1p.toLpStar hp1 hpN u‖ := by
    simpa only [LatticeD1p.toFun_def, Real.norm_eq_abs] using
      lp.norm_apply_le_norm hpstar_ne (LatticeD1p.toLpStar hp1 hpN u) x
  exact h1.trans (LatticeD1p.norm_toLpStar_le hp1 hpN u)

/-- Continuous linear evaluation functional `u ↦ LatticeD1p.toFun hp1 hpN u x` on
`LatticeD1p N p hp1`. -/
noncomputable def LatticeD1p.evalCLM {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (x : Fin N → ℤ) : LatticeD1p N p hp1 →L[ℝ] ℝ :=
  let : Fact (1 ≤ ENNReal.ofReal (sobolevConjugate N p)) :=
    ⟨ENNReal.one_le_ofReal.mpr
      (hp1.trans (lt_sobolevConjugate (zero_lt_one.trans_le hp1) hpN).le)⟩
  (lp.evalCLM ℝ (fun _ : Fin N → ℤ ↦ ℝ) (ENNReal.ofReal (sobolevConjugate N p)) x).comp
    (LatticeD1p.toLpStar hp1 hpN)

@[simp]
lemma LatticeD1p.evalCLM_apply {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (x : Fin N → ℤ) (u : LatticeD1p N p hp1) :
    LatticeD1p.evalCLM hp1 hpN x u = LatticeD1p.toFun hp1 hpN u x := rfl

/-- Pointwise evaluation `u ↦ LatticeD1p.toFun hp1 hpN u x` is continuous on
`LatticeD1p N p hp1`. -/
theorem LatticeD1p.continuous_eval {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N) (x : Fin N → ℤ) :
    Continuous (fun u : LatticeD1p N p hp1 ↦ LatticeD1p.toFun hp1 hpN u x) :=
  (LatticeD1p.evalCLM hp1 hpN x).continuous

/-- Weak convergence in `WeakSpace ℝ (LatticeD1p N p hp1)` implies pointwise convergence of
`LatticeD1p.toFun hp1 hpN` at every lattice vertex. -/
theorem LatticeD1p.tendsto_toFun_of_tendsto_weakSpace {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    {α : Type*} {l : Filter α} {u : α → LatticeD1p N p hp1} {v : LatticeD1p N p hp1}
    (h : Filter.Tendsto (toWeakSpace ℝ (LatticeD1p N p hp1) ∘ u) l
      (𝓝 (toWeakSpace ℝ (LatticeD1p N p hp1) v))) :
    ∀ x : Fin N → ℤ,
      Filter.Tendsto (fun n ↦ LatticeD1p.toFun hp1 hpN (u n) x) l
        (𝓝 (LatticeD1p.toFun hp1 hpN v x)) := fun x ↦ by
  let f : StrongDual ℝ (LatticeD1p N p hp1) := LatticeD1p.evalCLM hp1 hpN x
  have hcont : Continuous fun w : WeakSpace ℝ (LatticeD1p N p hp1) ↦
      (topDualPairing ℝ (LatticeD1p N p hp1)).flip w f :=
    LinearMap.IsWeak.continuous_eval
      (WeakBilin.pairing (topDualPairing ℝ (LatticeD1p N p hp1)).flip) f
  exact (hcont.tendsto _).comp h

/-- The recorded forward difference `LatticeD1p.fwdVal u x i` equals the true forward difference
of the represented function `LatticeD1p.toFun hp1 hpN u`. -/
theorem LatticeD1p.fwdVal_eq_fwdDiff_toFun {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (u : LatticeD1p N p hp1) (x : Fin N → ℤ) (i : Fin N) :
    LatticeD1p.fwdVal u x i = PaperLib.DiscreteBox.fwdDiff i (LatticeD1p.toFun hp1 hpN u) x := by
  have hcont_lhs : Continuous fun v : LatticeD1p N p hp1 ↦ LatticeD1p.fwdVal v x i := by
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
    exact ((lp.evalCLM ℝ (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p) (x, i)).comp
      (Submodule.subtypeL (LatticeD1p N p hp1))).continuous
  have hcont_rhs : Continuous fun v : LatticeD1p N p hp1 ↦
      PaperLib.DiscreteBox.fwdDiff i (LatticeD1p.toFun hp1 hpN v) x := by
    simp only [PaperLib.DiscreteBox.fwdDiff_def]
    exact (LatticeD1p.continuous_eval hp1 hpN _).sub (LatticeD1p.continuous_eval hp1 hpN _)
  refine (LatticeD1p.denseRange_ofCc N p hp1).induction_on u (isClosed_eq hcont_lhs hcont_rhs)
    fun φ ↦ ?_
  rw [LatticeD1p.fwdVal_ofCc, LatticeD1p.toFun_ofCc]

/-- For adjacent lattice points `(x, y)`, the recorded edge gradient `LatticeD1p.edgeDiff u x y`
equals the true difference `LatticeD1p.toFun hp1 hpN u y - LatticeD1p.toFun hp1 hpN u x`. -/
theorem LatticeD1p.edgeDiff_eq_sub_toFun {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (u : LatticeD1p N p hp1) {x y : Fin N → ℤ}
    (hxy : (SimpleGraph.intLatticeGraph N).Adj x y) :
    LatticeD1p.edgeDiff u x y =
      LatticeD1p.toFun hp1 hpN u y - LatticeD1p.toFun hp1 hpN u x := by
  rw [← SimpleGraph.mem_intLatticeNeighbors, SimpleGraph.intLatticeNeighbors_def] at hxy
  simp only [Combinatorics.Grid.intAxisPoint_def, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hxy
  rcases hxy with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [LatticeD1p.edgeDiff_add_single, LatticeD1p.fwdVal_eq_fwdDiff_toFun hp1 hpN,
      PaperLib.DiscreteBox.fwdDiff_def]
  · rw [LatticeD1p.edgeDiff_sub_single, LatticeD1p.fwdVal_eq_fwdDiff_toFun hp1 hpN,
      PaperLib.DiscreteBox.fwdDiff_def, sub_add_cancel]; ring

/-- The canonical function representation `LatticeD1p.toFun hp1 hpN` is injective. -/
theorem LatticeD1p.toFun_injective {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N) :
    Function.Injective (LatticeD1p.toFun hp1 hpN) := fun u v huv ↦ by
  have hsub : LatticeD1p.toFun hp1 hpN (u - v) = 0 := by rw [LatticeD1p.toFun_sub, huv, sub_self]
  have huv0 : u - v = 0 := by
    apply Subtype.ext; ext ⟨x, i⟩
    change LatticeD1p.fwdVal (u - v) x i = 0
    rw [LatticeD1p.fwdVal_eq_fwdDiff_toFun hp1 hpN, hsub, PaperLib.DiscreteBox.fwdDiff_def]; simp
  exact sub_eq_zero.mp huv0

/-- The Sobolev embedding `LatticeD1p.toLpStar hp1 hpN` is injective. -/
theorem LatticeD1p.toLpStar_injective {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N) :
    Function.Injective (LatticeD1p.toLpStar hp1 hpN) := fun _ _ huv ↦
  LatticeD1p.toFun_injective hp1 hpN (funext fun x ↦
    congrArg (fun f : lp (fun _ : Fin N → ℤ ↦ ℝ) (ENNReal.ofReal (sobolevConjugate N p)) ↦ f x)
      huv)

/-- Supercritical Sobolev embedding `LatticeD1p N p hp1 →L[ℝ] ℓ^q(ℤ^N)` for `p* ≤ q`
(`1 ≤ p < N`). -/
noncomputable def LatticeD1p.toLp {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (q : ℝ) (hq : sobolevConjugate N p ≤ q) :
    let : Fact (1 ≤ ENNReal.ofReal q) :=
      ⟨ENNReal.one_le_ofReal.mpr
        ((hp1.trans (lt_sobolevConjugate (zero_lt_one.trans_le hp1) hpN).le).trans hq)⟩
    LatticeD1p N p hp1 →L[ℝ] lp (fun _ : Fin N → ℤ ↦ ℝ) (ENNReal.ofReal q) :=
  let h1pstar : 1 ≤ sobolevConjugate N p :=
    hp1.trans (lt_sobolevConjugate (zero_lt_one.trans_le hp1) hpN).le
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (h1pstar.trans hq)⟩
  let f : LatticeD1p N p hp1 →ₗ[ℝ] lp (fun _ : Fin N → ℤ ↦ ℝ) (ENNReal.ofReal q) :=
    { toFun u := ⟨LatticeD1p.toFun hp1 hpN u,
        memℓp_of_le_exponent h1pstar hq (LatticeD1p.memℓp_toFun hp1 hpN u)⟩
      map_add' u v := by ext x; exact congrFun (LatticeD1p.toFun_add hp1 hpN u v) x
      map_smul' c u := by ext x; exact congrFun (LatticeD1p.toFun_smul hp1 hpN c u) x }
  f.mkContinuous (discreteSobolevConst N p) fun u ↦
    (norm_lp_le_of_le_exponent h1pstar hq (fun _ ↦ rfl)).trans
      (LatticeD1p.norm_toLpStar_le hp1 hpN u)

@[simp]
lemma LatticeD1p.toLp_apply {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (q : ℝ) (hq : sobolevConjugate N p ≤ q) (u : LatticeD1p N p hp1) (x : Fin N → ℤ) :
    LatticeD1p.toLp hp1 hpN q hq u x = LatticeD1p.toFun hp1 hpN u x := rfl

/-- Quantitative discrete Sobolev inequality in `ℓ^q(ℤ^N)` (`p* ≤ q`, `1 ≤ p < N`). -/
theorem LatticeD1p.norm_toLp_le {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (q : ℝ) (hq : sobolevConjugate N p ≤ q) (u : LatticeD1p N p hp1) :
    ‖LatticeD1p.toLp hp1 hpN q hq u‖ ≤ discreteSobolevConst N p * ‖u‖ := by
  have h1pstar : 1 ≤ sobolevConjugate N p := one_le_sobolevConjugate_aux hp1 hpN
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (h1pstar.trans hq)⟩
  exact (norm_lp_le_of_le_exponent h1pstar hq (fun _ ↦ rfl)).trans
    (LatticeD1p.norm_toLpStar_le hp1 hpN u)

end LatticeD1pEmbedding

/-! ### Optimal discrete Sobolev constant `latticeSobolevConst` -/

section OptimalSobolevConst

/-- The optimal constant `S_p` in the critical discrete Sobolev inequality on `ℤ^N`
(`1 ≤ p < N`): `inf_{u ∈ D^{1,p} \ {0}} ‖u‖^p / ‖u‖_{ℓ^{p*}}^p`. -/
noncomputable def latticeSobolevConst (N : ℕ) (p : ℝ) (hp1 : 1 ≤ p) (hpN : p < N) : ℝ :=
  sInf {r : ℝ | ∃ u : LatticeD1p N p hp1, u ≠ 0 ∧
    r = ‖u‖ ^ p / ‖LatticeD1p.toLpStar hp1 hpN u‖ ^ p}

/-- Definitional unfolding of `DiscreteSobolev.latticeSobolevConst`. -/
lemma latticeSobolevConst_def (N : ℕ) (p : ℝ) (hp1 : 1 ≤ p) (hpN : p < N) :
    latticeSobolevConst N p hp1 hpN =
      sInf {r : ℝ | ∃ u : LatticeD1p N p hp1, u ≠ 0 ∧
        r = ‖u‖ ^ p / ‖LatticeD1p.toLpStar hp1 hpN u‖ ^ p} := rfl

private lemma norm_toLpStar_rpow_pos {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    {u : LatticeD1p N p hp1} (hu : u ≠ 0) : 0 < ‖LatticeD1p.toLpStar hp1 hpN u‖ ^ p := by
  let : Fact (1 ≤ ENNReal.ofReal (sobolevConjugate N p)) :=
    ⟨ENNReal.one_le_ofReal.mpr (one_le_sobolevConjugate_aux hp1 hpN)⟩
  have hto : ‖LatticeD1p.toLpStar hp1 hpN u‖ ≠ 0 := fun h0 ↦ by
    have heq : LatticeD1p.toLpStar hp1 hpN u = LatticeD1p.toLpStar hp1 hpN 0 := by
      rw [norm_eq_zero.mp h0, map_zero]
    exact hu (LatticeD1p.toLpStar_injective hp1 hpN heq)
  exact Real.rpow_pos_of_pos (lt_of_le_of_ne (lp.norm_nonneg' _) (Ne.symm hto)) p

private lemma inv_discreteSobolevConst_rpow_le_div {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    {u : LatticeD1p N p hp1} (hu : u ≠ 0) :
    discreteSobolevConst N p ^ (-p) ≤ ‖u‖ ^ p / ‖LatticeD1p.toLpStar hp1 hpN u‖ ^ p := by
  have hC : 0 < discreteSobolevConst N p := discreteSobolevConst_pos hp1 hpN
  have hto_pos : 0 < ‖LatticeD1p.toLpStar hp1 hpN u‖ ^ p := norm_toLpStar_rpow_pos hp1 hpN hu
  have hbound : ‖LatticeD1p.toLpStar hp1 hpN u‖ ^ p ≤ ‖u‖ ^ p * discreteSobolevConst N p ^ p := by
    rw [mul_comm (‖u‖ ^ p), ← Real.mul_rpow hC.le (norm_nonneg u)]
    exact Real.rpow_le_rpow (lp.norm_nonneg' _) (LatticeD1p.norm_toLpStar_le hp1 hpN u)
      (zero_lt_one.trans_le hp1).le
  rw [Real.rpow_neg hC.le, inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hC p) hto_pos,
    one_mul]
  exact hbound

private lemma latticeSobolevConst_bddBelow {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N) :
    BddBelow {r : ℝ | ∃ u : LatticeD1p N p hp1, u ≠ 0 ∧
      r = ‖u‖ ^ p / ‖LatticeD1p.toLpStar hp1 hpN u‖ ^ p} :=
  ⟨discreteSobolevConst N p ^ (-p), by
    rintro r ⟨u, hu, rfl⟩; exact inv_discreteSobolevConst_rpow_le_div hp1 hpN hu⟩

private lemma latticeSobolevConst_nonempty {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N) :
    {r : ℝ | ∃ u : LatticeD1p N p hp1, u ≠ 0 ∧
      r = ‖u‖ ^ p / ‖LatticeD1p.toLpStar hp1 hpN u‖ ^ p}.Nonempty := by
  let u₀ := LatticeD1p.ofCc N p hp1 (Finsupp.single (0 : Fin N → ℤ) (1 : ℝ))
  have hu₀ : u₀ ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrArg (LatticeD1p.toFun hp1 hpN) h0) 0; simp [u₀] at hval
  exact ⟨_, u₀, hu₀, rfl⟩

/-- Strict positivity of `latticeSobolevConst N p hp1 hpN` (`1 ≤ p < N`). -/
theorem latticeSobolevConst_pos {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N) :
    0 < latticeSobolevConst N p hp1 hpN := by
  have hC : 0 < discreteSobolevConst N p := discreteSobolevConst_pos hp1 hpN
  have hlow : discreteSobolevConst N p ^ (-p) ≤ latticeSobolevConst N p hp1 hpN := by
    rw [latticeSobolevConst_def]
    refine le_csInf (latticeSobolevConst_nonempty hp1 hpN) ?_
    rintro r ⟨u, hu, rfl⟩; exact inv_discreteSobolevConst_rpow_le_div hp1 hpN hu
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hC _) hlow

/-- Variational upper bound for `latticeSobolevConst`: for any nonzero `u : LatticeD1p N p hp1`,
`latticeSobolevConst N p hp1 hpN ≤ ‖u‖ ^ p / ‖LatticeD1p.toLpStar hp1 hpN u‖ ^ p`. -/
theorem latticeSobolevConst_le_div {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    {u : LatticeD1p N p hp1} (hu : u ≠ 0) :
    latticeSobolevConst N p hp1 hpN ≤ ‖u‖ ^ p / ‖LatticeD1p.toLpStar hp1 hpN u‖ ^ p := by
  rw [latticeSobolevConst_def]
  exact csInf_le (latticeSobolevConst_bddBelow hp1 hpN) ⟨u, hu, rfl⟩

/-- Optimal discrete Sobolev inequality:
`latticeSobolevConst N p hp1 hpN * ‖LatticeD1p.toLpStar hp1 hpN u‖ ^ p ≤ ‖u‖ ^ p`. -/
theorem latticeSobolevConst_mul_norm_toLpStar_rpow_le {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (u : LatticeD1p N p hp1) :
    latticeSobolevConst N p hp1 hpN * ‖LatticeD1p.toLpStar hp1 hpN u‖ ^ p ≤ ‖u‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  by_cases hu : u = 0
  · subst hu; simp [Real.zero_rpow hp0.ne']
  exact (le_div_iff₀ (norm_toLpStar_rpow_pos hp1 hpN hu)).mp (latticeSobolevConst_le_div hp1 hpN hu)

end OptimalSobolevConst

/-! ### Cutoff characterization of `D^{1,p}(ℤ^N)` -/

section FiniteEnergyCharacterization

private noncomputable def boxCutoff (N R : ℕ) (x : Fin N → ℤ) : ℝ :=
  max 0 (min 1 ((2 * (R : ℝ) - (Combinatorics.Grid.intLInfNorm x : ℝ)) / (R : ℝ)))

private lemma boxCutoff_eq_one {N R : ℕ} (hR : 1 ≤ R) {x : Fin N → ℤ}
    (hx : Combinatorics.Grid.intLInfNorm x ≤ R) : boxCutoff N R x = 1 := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hxR : (Combinatorics.Grid.intLInfNorm x : ℝ) ≤ (R : ℝ) := by exact_mod_cast hx
  have hge : 1 ≤ (2 * (R : ℝ) - (Combinatorics.Grid.intLInfNorm x : ℝ)) / (R : ℝ) :=
    (le_div_iff₀ hRpos).mpr (by linarith)
  simp [boxCutoff, min_eq_left hge]

private lemma boxCutoff_eq_zero {N R : ℕ} (hR : 1 ≤ R) {x : Fin N → ℤ}
    (hx : 2 * R ≤ Combinatorics.Grid.intLInfNorm x) : boxCutoff N R x = 0 := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hx2R : 2 * (R : ℝ) ≤ (Combinatorics.Grid.intLInfNorm x : ℝ) := by exact_mod_cast hx
  exact max_eq_left
    ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hRpos.le))

private lemma adj_add_single_left {N : ℕ} (x : Fin N → ℤ) (i : Fin N) :
    (SimpleGraph.intLatticeGraph N).Adj x (x + Pi.single i (1 : ℤ)) := by
  rw [← SimpleGraph.mem_intLatticeNeighbors, SimpleGraph.intLatticeNeighbors_def]
  simp only [Combinatorics.Grid.intAxisPoint_def]
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

private lemma abs_boxCutoff_sub_le {N R : ℕ} (hR : 1 ≤ R) {x y : Fin N → ℤ}
    (hxy : (SimpleGraph.intLatticeGraph N).Adj x y) :
    |boxCutoff N R x - boxCutoff N R y| ≤ 1 / (R : ℝ) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have h1 : (Combinatorics.Grid.intLInfNorm x : ℝ) ≤
      (Combinatorics.Grid.intLInfNorm y : ℝ) + 1 := by
    exact_mod_cast (by simpa [Combinatorics.Grid.intLInfDist_zero_left] using
      SimpleGraph.intLInfDist_le_add_one_of_adj (0 : Fin N → ℤ) hxy)
  have h2 : (Combinatorics.Grid.intLInfNorm y : ℝ) ≤
      (Combinatorics.Grid.intLInfNorm x : ℝ) + 1 := by
    exact_mod_cast (by simpa [Combinatorics.Grid.intLInfDist_zero_left] using
      SimpleGraph.intLInfDist_le_add_one_of_adj (0 : Fin N → ℤ) hxy.symm)
  have hdiff : |(2 * (R : ℝ) - (Combinatorics.Grid.intLInfNorm x : ℝ)) / (R : ℝ) -
      (2 * (R : ℝ) - (Combinatorics.Grid.intLInfNorm y : ℝ)) / (R : ℝ)| ≤ 1 / (R : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hRpos]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hRpos.le
  have hclamp : ∀ a b : ℝ, |max (0 : ℝ) (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := fun a b ↦ by
    have hmin : |min (1 : ℝ) a - min 1 b| ≤ |a - b| := by
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (sub_nonneg.mpr hb),
          abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]; linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (sub_nonpos.mpr ha),
          abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]; linarith
      · rw [min_eq_right ha, min_eq_right hb]
    rcases le_total 0 (min 1 a) with ha | ha <;> rcases le_total 0 (min 1 b) with hb | hb
    · rwa [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
      exact (le_trans (by linarith : min 1 a ≤ min 1 a - min 1 b) (le_abs_self _)).trans hmin
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
      exact (le_trans (by linarith : min 1 b ≤ -(min 1 a - min 1 b)) (neg_le_abs _)).trans hmin
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  exact (hclamp _ _).trans hdiff

private lemma boxCutoff_sub_adj_zero_of_lt {N R : ℕ} (hR : 1 ≤ R) {x : Fin N → ℤ}
    (i : Fin N) (hx : Combinatorics.Grid.intLInfNorm x < R) :
    boxCutoff N R x - boxCutoff N R (x + Pi.single i (1 : ℤ)) = 0 := by
  have hle := SimpleGraph.intLInfDist_le_add_one_of_adj (0 : Fin N → ℤ)
    (adj_add_single_left x i).symm
  simp only [Combinatorics.Grid.intLInfDist_zero_left] at hle
  rw [boxCutoff_eq_one hR hx.le, boxCutoff_eq_one hR (by omega), sub_self]

private lemma boxCutoff_sub_adj_zero_of_gt {N R : ℕ} (hR : 1 ≤ R) {x : Fin N → ℤ}
    (i : Fin N) (hx : 2 * R + 1 ≤ Combinatorics.Grid.intLInfNorm x) :
    boxCutoff N R x - boxCutoff N R (x + Pi.single i (1 : ℤ)) = 0 := by
  have hle := SimpleGraph.intLInfDist_le_add_one_of_adj (0 : Fin N → ℤ) (adj_add_single_left x i)
  simp only [Combinatorics.Grid.intLInfDist_zero_left] at hle
  rw [boxCutoff_eq_zero hR (by omega), boxCutoff_eq_zero hR (by omega), sub_self]

private lemma tendsto_tsum_tail_zero {α : Type*} {f : α → ℝ} (hf0 : ∀ a, 0 ≤ f a)
    (hf : Summable f) (g : α → ℕ) :
    Filter.Tendsto (fun R : ℕ ↦ ∑' a : α, if g a < R then 0 else f a) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hf (ε / 2) (half_pos hε)
  refine ⟨s.sup g + 1, fun R hR ↦ ?_⟩
  let h : α → ℝ := fun a ↦ if g a < R then 0 else f a
  have hh0 : ∀ a, 0 ≤ h a := fun a ↦ by dsimp [h]; split_ifs <;> [exact le_rfl; exact hf0 a]
  have hh_summ : Summable h :=
    hf.of_nonneg_of_le hh0 fun a ↦ by dsimp [h]; split_ifs <;> [exact hf0 a; exact le_rfl]
  have hsum_le : ∀ t : Finset α, ∑ a ∈ t, h a ≤ ε / 2 := fun t ↦ by
    classical
    let t' := t.filter fun a ↦ ¬ g a < R
    have hdisj : Disjoint t' s := Finset.disjoint_left.mpr fun a ha has ↦ by
      simp only [t', Finset.mem_filter] at ha
      have hle : g a ≤ s.sup g := Finset.le_sup (f := g) has
      omega
    have hsum_eq : ∑ a ∈ t, h a = ∑ a ∈ t', f a := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by dsimp [h]; split_ifs <;> simp [*]
    have hbound := hs t' hdisj
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun a _ ↦ hf0 a)] at hbound
    rw [hsum_eq]; exact hbound.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg hh0)]
  exact (le_of_tendsto hh_summ.hasSum (Filter.Eventually.of_forall hsum_le)).trans_lt
    (half_lt_self hε)

private lemma cutoff_grad_term_norm_le {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p)
    {G : (Fin N → ℤ) × Fin N → ℝ}
    (hfwd_summ : Summable fun q : (Fin N → ℤ) × Fin N ↦ |G q| ^ p) (R : ℕ) :
    let t1 : (Fin N → ℤ) × Fin N → ℝ := fun q ↦
      (1 - boxCutoff N (R + 1) (q.1 + Pi.single q.2 (1 : ℤ))) * G q
    ∃ hmem : Memℓp t1 (ENNReal.ofReal p),
      ‖(⟨t1, hmem⟩ : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p))‖ ≤
        (∑' q : (Fin N → ℤ) × Fin N,
          if Combinatorics.Grid.intLInfNorm q.1 < R + 1 then 0 else |G q| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  intro t1
  have ht1_le : ∀ q, |t1 q| ^ p ≤
      if Combinatorics.Grid.intLInfNorm q.1 < R + 1 then 0 else |G q| ^ p := fun q ↦ by
    dsimp [t1]
    by_cases hlt : Combinatorics.Grid.intLInfNorm q.1 < R + 1
    · have hle := SimpleGraph.intLInfDist_le_add_one_of_adj (0 : Fin N → ℤ)
        (adj_add_single_left q.1 q.2).symm
      simp only [Combinatorics.Grid.intLInfDist_zero_left] at hle
      have hx1 : Combinatorics.Grid.intLInfNorm (q.1 + Pi.single q.2 (1 : ℤ)) ≤ R + 1 := by omega
      simp only [hlt, ↓reduceIte]
      rw [boxCutoff_eq_one (Nat.succ_pos R) hx1, sub_self, zero_mul, abs_zero,
        Real.zero_rpow hp0.ne']
    · simp only [hlt, ↓reduceIte, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      refine mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_le_one
        (abs_nonneg _) ?_ hp0.le)
      have h0 : 0 ≤ boxCutoff N (R + 1) (q.1 + Pi.single q.2 (1 : ℤ)) := le_max_left _ _
      have h1 : boxCutoff N (R + 1) (q.1 + Pi.single q.2 (1 : ℤ)) ≤ 1 :=
        max_le zero_le_one (min_le_left _ _)
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
  have htail_summ : Summable fun q : (Fin N → ℤ) × Fin N ↦
      if Combinatorics.Grid.intLInfNorm q.1 < R + 1 then 0 else |G q| ^ p :=
    hfwd_summ.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
      (fun _ ↦ by split_ifs <;> [positivity; exact le_rfl])
  have ht1_summ : Summable fun q ↦ |t1 q| ^ p :=
    htail_summ.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ht1_le
  have hmem : Memℓp t1 (ENNReal.ofReal p) := (memℓp_iff_summable_rpow hp0 t1).mpr ht1_summ
  refine ⟨hmem, ?_⟩
  let T1 : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p) := ⟨t1, hmem⟩
  have hle_sum : ‖T1‖ ^ p ≤ ∑' q : (Fin N → ℤ) × Fin N,
      if Combinatorics.Grid.intLInfNorm q.1 < R + 1 then 0 else |G q| ^ p := by
    rw [norm_lp_rpow_eq_tsum hp1 T1]; exact ht1_summ.tsum_le_tsum ht1_le htail_summ
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (lp.norm_nonneg' T1) p) hle_sum
    (one_div_nonneg.mpr hp0.le)
  rwa [← Real.rpow_mul (lp.norm_nonneg' T1), mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow

private lemma cutoff_diff_term_norm_le {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    {u : (Fin N → ℤ) → ℝ} (hmem_tsum : Summable fun x : Fin N → ℤ ↦ |u x| ^ sobolevConjugate N p)
    (R : ℕ) :
    let t2 : (Fin N → ℤ) × Fin N → ℝ := fun q ↦
      (boxCutoff N (R + 1) q.1 - boxCutoff N (R + 1) (q.1 + Pi.single q.2 (1 : ℤ))) * u q.1
    ∃ hmem : Memℓp t2 (ENNReal.ofReal p),
      ‖(⟨t2, hmem⟩ : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p))‖ ≤
        ((N : ℝ) * (5 : ℝ) ^ p * (∑' x : Fin N → ℤ,
          if Combinatorics.Grid.intLInfNorm x < R + 1 then 0
          else |u x| ^ sobolevConjugate N p) ^ (((N : ℝ) - p) / (N : ℝ))) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hN0 : (0 : ℝ) < (N : ℝ) := hp0.trans hpN
  intro t2
  let A : Finset (Fin N → ℤ) :=
    (Combinatorics.Grid.intLInfBall (0 : Fin N → ℤ) (2 * (R + 1))).filter
      fun x ↦ R + 1 ≤ Combinatorics.Grid.intLInfNorm x
  have ht2_vanish : ∀ q : (Fin N → ℤ) × Fin N, q ∉ A ×ˢ Finset.univ → t2 q = 0 := by
    rintro ⟨x, i⟩ hq
    simp only [Finset.mem_product, Finset.mem_univ, and_true, A, Finset.mem_filter,
      Combinatorics.Grid.mem_intLInfBall, Combinatorics.Grid.intLInfDist_zero_left] at hq
    dsimp [t2]
    by_cases hle2 : Combinatorics.Grid.intLInfNorm x ≤ 2 * (R + 1)
    · rw [boxCutoff_sub_adj_zero_of_lt (by omega) i (by omega), zero_mul]
    · rw [boxCutoff_sub_adj_zero_of_gt (by omega) i (by omega), zero_mul]
  have hmem : Memℓp t2 (ENNReal.ofReal p) :=
    (memℓp_zero ((A ×ˢ Finset.univ).finite_toSet.subset fun q hne ↦ by
      by_contra hnot; exact hne (ht2_vanish q hnot))).of_exponent_ge bot_le
  refine ⟨hmem, ?_⟩
  let T2 : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p) := ⟨t2, hmem⟩
  have hT2_rpow : ‖T2‖ ^ p = ∑ x ∈ A, ∑ i : Fin N, |t2 (x, i)| ^ p := by
    rw [norm_lp_rpow_eq_tsum hp1 T2, tsum_eq_sum (s := A ×ˢ Finset.univ)]
    · rw [Finset.sum_product]; simp only [T2, lp.coe_mk]
    · intro q hq; change |t2 q| ^ p = 0; rw [ht2_vanish q hq, abs_zero, Real.zero_rpow hp0.ne']
  have hsum_A : ∑ x ∈ A, ∑ i : Fin N, |t2 (x, i)| ^ p ≤
      (N : ℝ) * (1 / ((R + 1 : ℕ) : ℝ)) ^ p * ∑ x ∈ A, |u x| ^ p := by
    have hpt : ∀ x ∈ A, ∀ i : Fin N,
        |t2 (x, i)| ^ p ≤ (1 / ((R + 1 : ℕ) : ℝ)) ^ p * |u x| ^ p := fun x _ i ↦ by
      have hcut := abs_boxCutoff_sub_le (N := N) (R := R + 1) (by omega) (adj_add_single_left x i)
      dsimp [t2]; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) hcut hp0.le) (Real.rpow_nonneg (abs_nonneg _) _)
    calc ∑ x ∈ A, ∑ i : Fin N, |t2 (x, i)| ^ p
        ≤ ∑ x ∈ A, ∑ _i : Fin N, ((1 / ((R + 1 : ℕ) : ℝ)) ^ p * |u x| ^ p) :=
          Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun i _ ↦ hpt x hx i
      _ = (N : ℝ) * (1 / ((R + 1 : ℕ) : ℝ)) ^ p * ∑ x ∈ A, |u x| ^ p := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]; ring
  have hconj : Real.HolderConjugate ((N : ℝ) / ((N : ℝ) - p)) ((N : ℝ) / p) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div (sub_pos.mpr hpN)).mpr (by linarith), ?_⟩
    field_simp [hN0.ne', hp0.ne', (sub_pos.mpr hpN).ne']; ring
  have hA_card : (A.card : ℝ) ^ (p / (N : ℝ)) ≤ (5 : ℝ) ^ p * ((R + 1 : ℕ) : ℝ) ^ p := by
    have hball_card : (Combinatorics.Grid.intLInfBall (0 : Fin N → ℤ) (2 * (R + 1))).card =
        (2 * (2 * (R + 1)) + 1) ^ N := by
      rw [Combinatorics.Grid.intLInfBall_def, Fintype.card_piFinset]
      have hcard : ∀ i : Fin N, (Finset.Icc ((0 : Fin N → ℤ) i - (2 * (R + 1) : ℕ))
          ((0 : Fin N → ℤ) i + (2 * (R + 1) : ℕ))).card = 2 * (2 * (R + 1)) + 1 := fun i ↦ by
        simp only [Pi.zero_apply, zero_sub, zero_add]; rw [Int.card_Icc]; omega
      rw [Finset.prod_congr rfl fun i _ ↦ hcard i, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hle1 : (A.card : ℝ) ≤ (5 * ((R + 1 : ℕ) : ℝ)) ^ N := by
      have hcard_le := Finset.card_le_card (Finset.filter_subset
        (fun x ↦ R + 1 ≤ Combinatorics.Grid.intLInfNorm x)
        (Combinatorics.Grid.intLInfBall (0 : Fin N → ℤ) (2 * (R + 1))))
      rw [hball_card] at hcard_le
      have hcast : (A.card : ℝ) ≤ (4 * ((R + 1 : ℕ) : ℝ) + 1) ^ N := by
        exact_mod_cast hcard_le.trans_eq (by ring)
      refine hcast.trans (pow_le_pow_left₀ (by positivity) ?_ N)
      have h1R : (1 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ R + 1)
      linarith
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hle1 (div_nonneg hp0.le hN0.le)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hN0.ne',
      Real.mul_rpow (by norm_num) (by positivity)]
  let massTail : ℝ := ∑' x : Fin N → ℤ,
    if Combinatorics.Grid.intLInfNorm x < R + 1 then 0 else |u x| ^ sobolevConjugate N p
  have hA_mass : ∑ x ∈ A, |u x| ^ sobolevConjugate N p ≤ massTail := by
    have htail_summ : Summable fun x : Fin N → ℤ ↦
        if Combinatorics.Grid.intLInfNorm x < R + 1 then 0 else |u x| ^ sobolevConjugate N p :=
      hmem_tsum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
        (fun _ ↦ by split_ifs <;> [positivity; exact le_rfl])
    have hsum_le : ∑ x ∈ A, |u x| ^ sobolevConjugate N p =
        ∑ x ∈ A, (if Combinatorics.Grid.intLInfNorm x < R + 1 then 0
          else |u x| ^ sobolevConjugate N p) := Finset.sum_congr rfl fun x hx ↦ by
      simp only [A, Finset.mem_filter] at hx
      have hnot : ¬ Combinatorics.Grid.intLInfNorm x < R + 1 := by omega
      simp [hnot]
    rw [hsum_le]
    exact htail_summ.sum_le_tsum A fun _ _ ↦ by split_ifs <;> [exact le_rfl; positivity]
  have hhold_final : ∑ x ∈ A, |u x| ^ p ≤
      massTail ^ (((N : ℝ) - p) / (N : ℝ)) * ((5 : ℝ) ^ p * ((R + 1 : ℕ) : ℝ) ^ p) := by
    have heq1 : (∑ x ∈ A, (|u x| ^ p) ^ ((N : ℝ) / ((N : ℝ) - p))) =
        ∑ x ∈ A, |u x| ^ sobolevConjugate N p := Finset.sum_congr rfl fun x _ ↦ by
      rw [← Real.rpow_mul (abs_nonneg _), sobolevConjugate_def]; congr 1; ring
    have heq2 : (∑ x ∈ A, (1 : ℝ) ^ ((N : ℝ) / p)) ^ (1 / ((N : ℝ) / p)) =
        (A.card : ℝ) ^ (p / (N : ℝ)) := by
      rw [Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one, one_div_div]
    calc ∑ x ∈ A, |u x| ^ p = ∑ x ∈ A, |u x| ^ p * 1 := by simp
      _ ≤ _ := Real.inner_le_Lp_mul_Lq_of_nonneg A hconj
          (fun x _ ↦ Real.rpow_nonneg (abs_nonneg (u x)) p) (fun _ _ ↦ zero_le_one)
      _ = (∑ x ∈ A, |u x| ^ sobolevConjugate N p) ^ (((N : ℝ) - p) / (N : ℝ)) *
            (A.card : ℝ) ^ (p / (N : ℝ)) := by rw [heq1, heq2, one_div_div]
      _ ≤ massTail ^ (((N : ℝ) - p) / (N : ℝ)) * ((5 : ℝ) ^ p * ((R + 1 : ℕ) : ℝ) ^ p) :=
          mul_le_mul (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (abs_nonneg _) _) hA_mass (div_nonneg (sub_pos.mpr hpN).le hN0.le))
            hA_card (by positivity) (by positivity)
  have hRpos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
  have hRp : (1 / ((R + 1 : ℕ) : ℝ)) ^ p * ((R + 1 : ℕ) : ℝ) ^ p = 1 := by
    rw [← Real.mul_rpow (by positivity) hRpos.le, one_div_mul_cancel hRpos.ne', Real.one_rpow]
  have hrpow_T2 : ‖T2‖ ^ p ≤ (N : ℝ) * (5 : ℝ) ^ p * massTail ^ (((N : ℝ) - p) / (N : ℝ)) := by
    calc ‖T2‖ ^ p = ∑ x ∈ A, ∑ i : Fin N, |t2 (x, i)| ^ p := hT2_rpow
      _ ≤ (N : ℝ) * (1 / ((R + 1 : ℕ) : ℝ)) ^ p * ∑ x ∈ A, |u x| ^ p := hsum_A
      _ ≤ (N : ℝ) * (1 / ((R + 1 : ℕ) : ℝ)) ^ p *
            (massTail ^ (((N : ℝ) - p) / (N : ℝ)) * ((5 : ℝ) ^ p * ((R + 1 : ℕ) : ℝ) ^ p)) :=
          mul_le_mul_of_nonneg_left hhold_final (by positivity)
      _ = (N : ℝ) * (5 : ℝ) ^ p * ((1 / ((R + 1 : ℕ) : ℝ)) ^ p * ((R + 1 : ℕ) : ℝ) ^ p) *
            massTail ^ (((N : ℝ) - p) / (N : ℝ)) := by ring
      _ = (N : ℝ) * (5 : ℝ) ^ p * massTail ^ (((N : ℝ) - p) / (N : ℝ)) := by rw [hRp, mul_one]
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (lp.norm_nonneg' T2) p) hrpow_T2
    (one_div_nonneg.mpr hp0.le)
  rwa [← Real.rpow_mul (lp.norm_nonneg' T2), mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow

/-- Cutoff characterization of `D^{1,p}(ℤ^N)` (`1 ≤ p < N`): any `u : (Fin N → ℤ) → ℝ` lying in
`ℓ^{p*}(ℤ^N)` with summable nearest-neighbor edge `p`-energy is represented by an element
`w : LatticeD1p N p hp1` with `LatticeD1p.toFun hp1 hpN w = u` and
`‖w‖ ^ p = latticeEdgeEnergySum N (fun x y ↦ |u y - u x| ^ p)`. -/
theorem exists_latticeD1p_of_memℓp_of_summable_edgeEnergy {N : ℕ} {p : ℝ}
    (hp1 : 1 ≤ p) (hpN : p < N) {u : (Fin N → ℤ) → ℝ}
    (hmem : Memℓp u (ENNReal.ofReal (sobolevConjugate N p)))
    (henergy : Summable fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p) :
    ∃ w : LatticeD1p N p hp1,
      LatticeD1p.toFun hp1 hpN w = u ∧
      ‖w‖ ^ p = latticeEdgeEnergySum N (fun x y ↦ |u y - u x| ^ p) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hN0 : (0 : ℝ) < (N : ℝ) := hp0.trans hpN
  have hsym : ∀ x y : Fin N → ℤ, |u y - u x| ^ p = |u x - u y| ^ p :=
    fun x y ↦ by rw [abs_sub_comm]
  have hfwd_summ : Summable fun q : (Fin N → ℤ) × Fin N ↦
      |PaperLib.DiscreteBox.fwdDiff q.2 u q.1| ^ p := by
    simpa [PaperLib.DiscreteBox.fwdDiff_def] using
      (summable_latticeEdgeEnergy_iff_fwd
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsym).mp henergy
  let G : (Fin N → ℤ) × Fin N → ℝ := fun q ↦ PaperLib.DiscreteBox.fwdDiff q.2 u q.1
  let G_lp : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p) :=
    ⟨G, (memℓp_iff_summable_rpow hp0 G).mpr hfwd_summ⟩
  let uCut : ℕ → (Fin N → ℤ) →₀ ℝ := fun R ↦
    Finsupp.onFinset (Combinatorics.Grid.intLInfBall (0 : Fin N → ℤ) (2 * R + 1))
      (fun x ↦ boxCutoff N (R + 1) x * u x)
      fun x hx ↦ Combinatorics.Grid.mem_intLInfBall.mpr (by
        simp only [ne_eq, mul_eq_zero, not_or] at hx
        rw [Combinatorics.Grid.intLInfDist_zero_left]
        by_contra hgt; push Not at hgt; exact hx.1 (boxCutoff_eq_zero (by omega) (by omega)))
  let wSeq : ℕ → LatticeD1p N p hp1 := fun R ↦ LatticeD1p.ofCc N p hp1 (uCut R)
  have htend_lp : Filter.Tendsto (fun R : ℕ ↦
      (wSeq R : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p)))
      Filter.atTop (𝓝 G_lp) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let tailGrad : ℕ → ℝ := fun R ↦ ∑' q : (Fin N → ℤ) × Fin N,
      if Combinatorics.Grid.intLInfNorm q.1 < R + 1 then 0 else |G q| ^ p
    have htailGrad : Filter.Tendsto tailGrad Filter.atTop (𝓝 0) :=
      (tendsto_tsum_tail_zero (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hfwd_summ
        (fun q ↦ Combinatorics.Grid.intLInfNorm q.1)).comp (Filter.tendsto_add_atTop_nat 1)
    have hmem_tsum : Summable fun x : Fin N → ℤ ↦ |u x| ^ sobolevConjugate N p :=
      (memℓp_iff_summable_rpow (sobolevConjugate_pos hp0 hpN) u).mp hmem
    let tailMass : ℕ → ℝ := fun R ↦ ∑' x : Fin N → ℤ,
      if Combinatorics.Grid.intLInfNorm x < R + 1 then 0 else |u x| ^ sobolevConjugate N p
    have htailMass : Filter.Tendsto tailMass Filter.atTop (𝓝 0) :=
      (tendsto_tsum_tail_zero (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hmem_tsum
        Combinatorics.Grid.intLInfNorm).comp (Filter.tendsto_add_atTop_nat 1)
    have hT1_norm : Filter.Tendsto (fun R ↦ tailGrad R ^ (1 / p)) Filter.atTop (𝓝 0) := by
      have h := (Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).continuousAt.tendsto.comp
        htailGrad
      simpa only [Function.comp_def, Real.zero_rpow (one_div_pos.mpr hp0).ne'] using h
    have hT2_rpow : Filter.Tendsto
        (fun R ↦ ((N : ℝ) * (5 : ℝ) ^ p * tailMass R ^ (((N : ℝ) - p) / (N : ℝ))) ^ (1 / p))
        Filter.atTop (𝓝 0) := by
      have hsub_pos : 0 < ((N : ℝ) - p) / (N : ℝ) := div_pos (sub_pos.mpr hpN) hN0
      have h1 : Filter.Tendsto (fun R ↦ (N : ℝ) * (5 : ℝ) ^ p *
          tailMass R ^ (((N : ℝ) - p) / (N : ℝ))) Filter.atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := (N : ℝ) * (5 : ℝ) ^ p)).mul
          ((Real.continuous_rpow_const hsub_pos.le).continuousAt.tendsto.comp htailMass)
        simpa only [Function.comp_def, Real.zero_rpow hsub_pos.ne', mul_zero] using h
      have h2 := (Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).continuousAt.tendsto.comp
        h1
      simpa only [Function.comp_def, Real.zero_rpow (one_div_pos.mpr hp0).ne'] using h2
    obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hT1_norm) (ε / 2) (half_pos hε)
    obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp hT2_rpow) (ε / 2) (half_pos hε)
    refine ⟨max R₁ R₂, fun R hR ↦ ?_⟩
    obtain ⟨ht1_mem, hT1_le⟩ := cutoff_grad_term_norm_le hp1 hfwd_summ R
    obtain ⟨ht2_mem, hT2_le⟩ := cutoff_diff_term_norm_le hp1 hpN hmem_tsum R
    let T1 : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p) := ⟨_, ht1_mem⟩
    let T2 : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p) := ⟨_, ht2_mem⟩
    have hdiff_eq : (wSeq R : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p)) - G_lp =
        -(T1 + T2) := by
      ext q
      simp only [wSeq, LatticeD1p.coe_ofCc, latticeFwdDiffCc_apply, FunLike.coe_sub,
        FunLike.coe_neg, FunLike.coe_add, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, T1, T2, G_lp,
        G, lp.coe_mk]
      rw [PaperLib.DiscreteBox.fwdDiff_def, PaperLib.DiscreteBox.fwdDiff_def]
      simp only [uCut, Finsupp.onFinset_apply]; ring
    have h1_lt : ‖T1‖ < ε / 2 := by
      have h := hR₁ R (le_trans (le_max_left _ _) hR)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg
        (tsum_nonneg fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) _)] at h
      exact hT1_le.trans_lt h
    have h2_lt : ‖T2‖ < ε / 2 := by
      have h := hR₂ R (le_trans (le_max_right _ _) hR)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg (tsum_nonneg fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) _))
        _)] at h
      exact hT2_le.trans_lt h
    rw [dist_eq_norm, hdiff_eq, norm_neg]
    exact (norm_add_le T1 T2).trans_lt (by linarith)
  have hG_mem : G_lp ∈ LatticeD1p N p hp1 :=
    (@ClosedSubmodule.isClosed ℝ _ _ _ _ _ (latticeD1pSubmodule N p hp1)).mem_of_tendsto
      htend_lp (Filter.Eventually.of_forall fun R ↦ (wSeq R).property)
  let w : LatticeD1p N p hp1 := ⟨G_lp, hG_mem⟩
  have hw_tend : Filter.Tendsto wSeq Filter.atTop (𝓝 w) := tendsto_subtype_rng.mpr htend_lp
  refine ⟨w, ?_, ?_⟩
  · ext x
    have hpt : Filter.Tendsto (fun R : ℕ ↦ LatticeD1p.toFun hp1 hpN (wSeq R) x)
        Filter.atTop (𝓝 (LatticeD1p.toFun hp1 hpN w x)) :=
      ((LatticeD1p.continuous_eval hp1 hpN x).tendsto w).comp hw_tend
    have hev : Filter.Tendsto (fun R : ℕ ↦ LatticeD1p.toFun hp1 hpN (wSeq R) x)
        Filter.atTop (𝓝 (u x)) := tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
      ⟨Combinatorics.Grid.intLInfNorm x, fun R hR ↦ by
        have hR1 : Combinatorics.Grid.intLInfNorm x ≤ R + 1 := Nat.le_succ_of_le hR
        simp [wSeq, uCut, boxCutoff_eq_one (by omega) hR1]⟩)
    exact tendsto_nhds_unique hpt hev
  · change ‖G_lp‖ ^ p = latticeEdgeEnergySum N (fun x y ↦ |u y - u x| ^ p)
    rw [norm_lp_rpow_eq_tsum hp1 G_lp,
      latticeEdgeEnergySum_eq_tsum_fwd (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsym]
    rfl

end FiniteEnergyCharacterization

/-! ### Non-vacuity and sharpness witness at `N = 3, p = 2` -/

section Witness

/-- Non-vacuity and sharpness witness for `latticeSobolevConst` at `N = 3, p = 2`:
`0 < latticeSobolevConst 3 2 _ _ ≤ 6` (from the Kronecker delta `Finsupp.single 0 1`). -/
theorem witness_latticeSobolevConst_three_two :
    0 < latticeSobolevConst 3 2 (by norm_num) (by norm_num) ∧
      latticeSobolevConst 3 2 (by norm_num) (by norm_num) ≤ 6 := by
  refine ⟨latticeSobolevConst_pos (by norm_num) (by norm_num), ?_⟩
  let φ : (Fin 3 → ℤ) →₀ ℝ := Finsupp.single (0 : Fin 3 → ℤ) (1 : ℝ)
  let u : LatticeD1p 3 2 (by norm_num) := LatticeD1p.ofCc 3 2 (by norm_num) φ
  have hw := witness_latticeD1p_three_two_single_zero
  have hstar_eq : sobolevConjugate 3 2 = 6 := by norm_num [sobolevConjugate_def]
  have hstar_rpow : ‖LatticeD1p.toLpStar (by norm_num) (by norm_num) u‖ ^ (6 : ℝ) = 1 := by
    have h6 : ‖LatticeD1p.toLpStar (by norm_num) (by norm_num) u‖ ^ (6 : ℝ) =
        ∑' x : Fin 3 → ℤ, |LatticeD1p.toFun (by norm_num) (by norm_num) u x| ^ (6 : ℝ) := by
      simpa only [hstar_eq] using
        LatticeD1p.norm_toLpStar_rpow_eq_tsum (by norm_num) (by norm_num) u
    rw [h6, tsum_eq_single (0 : Fin 3 → ℤ)]
    · simp [u, φ]
    · intro x hx; simp [u, φ, hx]
  have hstar_norm : ‖LatticeD1p.toLpStar (by norm_num) (by norm_num) u‖ = 1 :=
    Real.rpow_left_injOn (by norm_num : (6 : ℝ) ≠ 0) (lp.norm_nonneg' _) zero_le_one
      (by simpa [Real.one_rpow] using hstar_rpow)
  have hle := latticeSobolevConst_le_div (by norm_num) (by norm_num) hw.2.2.1
  change latticeSobolevConst 3 2 _ _ ≤ ‖u‖ ^ (2 : ℝ) / _ at hle
  rw [hw.1, hstar_norm, Real.one_rpow, div_one] at hle
  exact hle

end Witness

end DiscreteSobolev
