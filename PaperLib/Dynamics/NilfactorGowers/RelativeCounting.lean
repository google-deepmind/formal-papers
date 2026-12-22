module

public import PaperLib.Dynamics.NilfactorGowers.MajorantRemoval

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Complexity Relative Counting Lemma and `ZMod N` to `ℕ` Lifting

This module completes the fixed-complexity Conlon–Fox–Zhao (2014) relative counting lemma on
`ZMod N` using `HasGenLinearFormsCond (2 * k) (k * 2 ^ (k - 1)) k η ν` and `cfz_majorant_removal`,
and packages the no-wraparound lift from `ZMod N` arithmetic progressions to positive-step
arithmetic progressions in `ℕ`.

## Main declarations

* `Dynamics.abs_zmodAPCount_sub_le_fixed`: fixed-complexity relative counting / transference lemma
  approximating `zmodAPCountGF k f` by `zmodAPCountGF k g` for a `[0, 1]`-valued dense model `g`.
* `Dynamics.exists_nat_arithProg_of_zmod_pos`: lifting a nontrivial `ZMod N` arithmetic progression
  supported on `[0, M)` with `k * M ≤ N` to a positive-step progression in `ℕ`.
* `Dynamics.exists_nat_arithProg_of_genLinearForms`: master relative Szemerédi interface combining
  dense Szemerédi counting on `ZMod N` with fixed-complexity `HasGenLinearFormsCond`.
-/

@[expose] public section

namespace Dynamics

open scoped BigOperators

/-! ### Section 1: Clamping and Majorant Moment Helpers -/

private lemma abs_mul_sub_clamp_le (a b : ℝ) (hab : |a| ≤ b) :
    |a * (a - max (-2) (min 2 a))| ≤ 2 * (b - 1) ^ 2 := by
  by_cases h1 : a ≤ 2
  · by_cases h2 : -2 ≤ a
    · have hcl : max (-2) (min 2 a) = a := by
        rw [min_eq_right h1, max_eq_right h2]
      rw [hcl, sub_self, mul_zero, abs_zero]
      positivity
    · push Not at h2
      have hcl : max (-2) (min 2 a) = -2 := by
        rw [min_eq_right h1, max_eq_left h2.le]
      rw [hcl]
      have hnn : 0 ≤ a * (a - -2) := by nlinarith
      rw [abs_of_nonneg hnn]
      have hba : -a ≤ b := by linarith [(abs_le.mp hab).1]
      nlinarith
  · push Not at h1
    have hcl : max (-2) (min 2 a) = 2 := by
      rw [min_eq_left h1.le, max_eq_right (by norm_num)]
    rw [hcl]
    have hnn : 0 ≤ a * (a - 2) := by nlinarith
    rw [abs_of_nonneg hnn]
    have hba : a ≤ b := (abs_le.mp hab).2
    nlinarith

private lemma boxAvg_prod_subset_mix_sub_one_le {N k : ℕ} [NeZero N] (hk : 2 ≤ k)
    {η : ℝ} {ν : ZMod N → ℝ}
    (hν : HasGenLinearFormsCond (2 * k) (k * 2 ^ (k - 1)) k η ν)
    (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) :
    |boxAvg (fun x : Fin k → ZMod N ↦
        ∏ j : Fin k, (w j * ν (apForm j x) + (1 - w j))) - 1| ≤ η := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let w0 : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false} → ℝ := fun p ↦
    if p.val.2 = (fun _ ↦ false) then w p.val.1 else 0
  have hw0 : ∀ p, 0 ≤ w0 p ∧ w0 p ≤ 1 := fun p ↦ by
    dsimp only [w0]; split_ifs
    · exact hw p.val.1
    · exact ⟨le_rfl, zero_le_one⟩
  have hbd := abs_cube_prod_mix_sub_one_le hk hν w0 hw0
  let eSplit : (Fin k → Bool → ZMod N) ≃ (Fin k → ZMod N) × (Fin k → ZMod N) :=
    { toFun := fun x ↦ (fun i ↦ x i false, fun i ↦ x i true)
      invFun := fun p i b ↦ if b then p.2 i else p.1 i
      left_inv := fun x ↦ by ext i b; cases b <;> simp
      right_inv := fun p ↦ by refine Prod.ext ?_ ?_ <;> ext i <;> simp }
  have havg_eq :
      (∑ x : Fin k → Bool → ZMod N,
        ∏ p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false},
          (w0 p * ν (apForm p.val.1 (evalCube x p.val.2)) + (1 - w0 p))) /
        ((N : ℝ) ^ (2 * k)) =
      boxAvg (fun x : Fin k → ZMod N ↦
        ∏ j : Fin k, (w j * ν (apForm j x) + (1 - w j))) := by
    have hpt : ∀ x : Fin k → Bool → ZMod N,
        (∏ p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false},
          (w0 p * ν (apForm p.val.1 (evalCube x p.val.2)) + (1 - w0 p))) =
        ∏ j : Fin k, (w j * ν (apForm j (fun i ↦ x i false)) + (1 - w j)) := by
      intro x
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false} ↦
          p.val.2 = (fun _ ↦ false))]
      have hnot : (∏ p ∈ Finset.univ.filter
          (fun p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false} ↦
            p.val.2 ≠ (fun _ ↦ false)),
          (w0 p * ν (apForm p.val.1 (evalCube x p.val.2)) + (1 - w0 p))) = 1 :=
        Finset.prod_eq_one fun p hp ↦ by
          have hne := (Finset.mem_filter.mp hp).2
          simp [w0, hne]
      rw [hnot, mul_one]
      refine Finset.prod_bij
        (fun p _ ↦ p.val.1)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h12 ↦ by
          apply Subtype.ext
          exact Prod.ext h12
            ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))
        (fun j _ ↦ ⟨⟨(j, fun _ ↦ false), rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun p hp ↦ by
          have hω := (Finset.mem_filter.mp hp).2
          simp only [w0, hω, ↓reduceIte]
          rfl)
    simp_rw [hpt]
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    have hinner : ∀ xf : Fin k → ZMod N,
        (∑ _xt : Fin k → ZMod N,
          ∏ j : Fin k, (w j * ν (apForm j xf) + (1 - w j))) =
        (N : ℝ) ^ k * ∏ j : Fin k, (w j * ν (apForm j xf) + (1 - w j)) := fun xf ↦ by
      simp [Finset.sum_const, ZMod.card, nsmul_eq_mul]
    have hrew_f : ∀ (xf xt : Fin k → ZMod N),
        (fun i ↦ eSplit.symm (xf, xt) i false) = xf := fun xf xt ↦ by ext i; simp [eSplit]
    simp_rw [hrew_f, hinner, ← Finset.mul_sum]
    simp only [boxAvg_def]
    have hpow : (N : ℝ) ^ (2 * k) = (N : ℝ) ^ k * (N : ℝ) ^ k := by
      rw [← pow_add, two_mul]
    rw [hpow, mul_div_mul_left _ _ (pow_ne_zero _ hNpos.ne')]
  rwa [havg_eq] at hbd

private lemma boxAvg_sq_sub_one_avgCoord_le {N k : ℕ} [NeZero N] (hk : 2 ≤ k)
    {η : ℝ} {ν : ZMod N → ℝ}
    (hν : HasGenLinearFormsCond (2 * k) (k * 2 ^ (k - 1)) k η ν)
    (m : Fin k) (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) :
    boxAvg (fun x : Fin k → ZMod N ↦
        (avgCoord m (fun y ↦
            ∏ j ∈ Finset.univ.erase m, (w j * ν (apForm j y) + (1 - w j))) x - 1) ^ 2) ≤
      3 * η := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let W : Fin k → ZMod N → ℝ := fun j z ↦ w j * ν z + (1 - w j)
  let M : (Fin k → ZMod N) → ℝ :=
    avgCoord m (fun y ↦ ∏ j ∈ Finset.univ.erase m, W j (apForm j y))
  -- First moment: `|boxAvg M - 1| ≤ η`.
  have hM1 : |boxAvg M - 1| ≤ η := by
    have heq : boxAvg M = boxAvg (fun y : Fin k → ZMod N ↦
        ∏ j : Fin k, ((if j = m then 0 else w j) * ν (apForm j y) +
          (1 - (if j = m then 0 else w j)))) := by
      rw [boxAvg_avgCoord]
      simp only [boxAvg_def]; congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
      simp only [↓reduceIte, zero_mul, sub_zero, zero_add, one_mul]
      refine Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj, W]
    rw [heq]
    exact boxAvg_prod_subset_mix_sub_one_le hk hν (fun j ↦ if j = m then 0 else w j)
      (fun j ↦ by
        split_ifs
        · exact ⟨le_rfl, zero_le_one⟩
        · exact hw j)
  -- Second moment: `|boxAvg (M ^ 2) - 1| ≤ η`.
  have hM2 : |boxAvg (fun x ↦ (M x) ^ 2) - 1| ≤ η := by
    let w2 : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false} → ℝ := fun p ↦
      if p.val.1 ≠ m ∧ p.val.2 ∈ cfzCubes m p.val.1 0 then w p.val.1 else 0
    have hw2 : ∀ p, 0 ≤ w2 p ∧ w2 p ≤ 1 := fun p ↦ by
      dsimp only [w2]; split_ifs
      · exact hw p.val.1
      · exact ⟨le_rfl, zero_le_one⟩
    have hbd := abs_cube_prod_mix_sub_one_le hk hν w2 hw2
    let e0 : (Fin k → Bool → ZMod N) ≃
        (({i : Fin k // i ≠ m} → ZMod N) × ({i : Fin k // i ≠ m} → ZMod N)) ×
          (ZMod N × ZMod N) :=
      { toFun := fun x ↦ ((fun i ↦ x i.val false, fun i ↦ x i.val true), (x m false, x m true))
        invFun := fun ⟨⟨rf, rt⟩, ⟨vf, vt⟩⟩ i b ↦
          if h : i = m then (if b then vt else vf) else (if b then rt ⟨i, h⟩ else rf ⟨i, h⟩)
        left_inv := fun x ↦ by
          ext i b
          by_cases h : i = m
          · subst h; cases b <;> simp
          · cases b <;> simp [h]
        right_inv := fun ⟨⟨rf, rt⟩, ⟨vf, vt⟩⟩ ↦ by
          refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (by simp) (by simp))
          · ext i; simp [i.property]
          · ext i; simp [i.property] }
    have hcard_sub : Fintype.card {i : Fin k // i ≠ m} = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hlhs :
        boxAvg (fun x ↦ (M x) ^ 2) =
        (∑ rest : {i : Fin k // i ≠ m} → ZMod N,
          (∑ v : ZMod N,
            ∏ t : Fin (k - 1),
              W (dropEquiv m t).val (apForm (dropEquiv m t).val ((splitCoordEquiv m).symm
                  (rest, v)))) ^
            2) / ((N : ℝ) ^ (k + 1)) := by
      simp only [boxAvg_def]
      rw [← Equiv.sum_comp (splitCoordEquiv m).symm, Fintype.sum_prod_type]
      have hterm : ∀ rest : {i : Fin k // i ≠ m} → ZMod N,
          (∑ u0 : ZMod N, (M ((splitCoordEquiv m).symm (rest, u0))) ^ 2) =
          (N : ℝ) * ((∑ v : ZMod N,
            ∏ t : Fin (k - 1),
              W (dropEquiv m t).val (apForm (dropEquiv m t).val ((splitCoordEquiv m).symm
                  (rest, v)))) /
              (N : ℝ)) ^ 2 := by
        intro rest
        have hconst : ∀ u0 : ZMod N,
            (M ((splitCoordEquiv m).symm (rest, u0))) ^ 2 =
            ((∑ v : ZMod N,
              ∏ t : Fin (k - 1),
                W (dropEquiv m t).val
                  (apForm (dropEquiv m t).val ((splitCoordEquiv m).symm (rest, v)))) /
                (N : ℝ)) ^ 2 := by
          intro u0
          congr 1
          dsimp only [M]
          rw [avgCoord_def]
          congr 1
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hupd : Function.update ((splitCoordEquiv m).symm (rest, u0)) m v =
              (splitCoordEquiv m).symm (rest, v) := by
            ext i
            by_cases hi : i = m
            · subst hi; simp [splitCoordEquiv_symm_apply_self]
            · simp [splitCoordEquiv_symm_apply_ne, hi]
          rw [hupd]
          rw [Finset.prod_subtype (Finset.univ.erase m) (p := fun j : Fin k ↦ j ≠ m)
            (fun j ↦ by simp)
            (fun j ↦ W j (apForm j ((splitCoordEquiv m).symm (rest, v))))]
          exact (Fintype.prod_equiv (dropEquiv m) _ _ fun _ ↦ rfl).symm
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      simp_rw [hterm, ← Finset.mul_sum, div_pow, ← Finset.sum_div]
      have hne : (N : ℝ) ≠ 0 := hNpos.ne'
      have hpow : (N : ℝ) ^ (k + 1) = (N : ℝ) ^ k * (N : ℝ) := by rw [pow_succ]
      rw [hpow]
      field_simp [hne]
    have hrhs :
        (∑ x : Fin k → Bool → ZMod N,
          ∏ p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false},
            (w2 p * ν (apForm p.val.1 (evalCube x p.val.2)) + (1 - w2 p))) /
          ((N : ℝ) ^ (2 * k)) =
        (∑ rest : {i : Fin k // i ≠ m} → ZMod N,
          (∑ v : ZMod N,
            ∏ t : Fin (k - 1),
              W (dropEquiv m t).val (apForm (dropEquiv m t).val ((splitCoordEquiv m).symm
                  (rest, v)))) ^
            2) / ((N : ℝ) ^ (k + 1)) := by
      have hpt : ∀ x : Fin k → Bool → ZMod N,
          (∏ p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false},
            (w2 p * ν (apForm p.val.1 (evalCube x p.val.2)) + (1 - w2 p))) =
          ∏ t : Fin (k - 1),
            ∏ ω ∈ cfzCubes m (dropEquiv m t).val 0,
              W (dropEquiv m t).val (apForm (dropEquiv m t).val (evalCube x ω)) := by
        intro x
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false} ↦
            p.val.1 ≠ m ∧ p.val.2 ∈ cfzCubes m p.val.1 0)]
        have hnot : (∏ p ∈ Finset.univ.filter
            (fun p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false} ↦
              ¬ (p.val.1 ≠ m ∧ p.val.2 ∈ cfzCubes m p.val.1 0)),
            (w2 p * ν (apForm p.val.1 (evalCube x p.val.2)) + (1 - w2 p))) = 1 :=
          Finset.prod_eq_one fun p hp ↦ by
            have hnp := (Finset.mem_filter.mp hp).2
            simp [w2, hnp]
        rw [hnot, mul_one, Finset.prod_sigma']
        symm
        refine Finset.prod_bij
          (fun q hq ↦
            ⟨((dropEquiv m q.1).val, q.2),
              (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2.1⟩)
          (fun q hq ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (dropEquiv m q.1).property, (Finset.mem_sigma.mp hq).2⟩)
          (fun q₁ _ q₂ _ h ↦ by
            have h1 : q₁.1 = q₂.1 :=
              (dropEquiv m).injective (Subtype.ext (congrArg (fun p ↦ p.val.1) h))
            have h2 : q₁.2 = q₂.2 := congrArg (fun p ↦ p.val.2) h
            exact Sigma.ext h1 (heq_of_eq h2))
          (fun p hp ↦ by
            have hcond := (Finset.mem_filter.mp hp).2
            refine ⟨⟨(dropEquiv m).symm ⟨p.val.1, hcond.1⟩, p.val.2⟩, ?_, ?_⟩
            · refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
              simpa using hcond.2
            · apply Subtype.ext; refine Prod.ext ?_ rfl; simp)
          (fun q hq ↦ by
            have hmem : q.2 ∈ cfzCubes m (dropEquiv m q.1).val 0 := (Finset.mem_sigma.mp hq).2
            simp [w2, W, (dropEquiv m q.1).property, hmem])
      simp_rw [hpt]
      rw [← Equiv.sum_comp e0.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hbody : ∀ rf rt : {i : Fin k // i ≠ m} → ZMod N,
          (∑ p : ZMod N × ZMod N,
            ∏ t : Fin (k - 1),
              ∏ ω ∈ cfzCubes m (dropEquiv m t).val 0,
                W (dropEquiv m t).val
                  (apForm (dropEquiv m t).val (evalCube (e0.symm ((rf, rt), p)) ω))) =
          (∑ v : ZMod N,
            ∏ t : Fin (k - 1),
              W (dropEquiv m t).val (apForm (dropEquiv m t).val ((splitCoordEquiv m).symm
                  (rf, v)))) ^
            2 := by
        intro rf rt
        rw [Fintype.sum_prod_type]
        have hpair : ∀ vf vt : ZMod N,
            (∏ t : Fin (k - 1),
              ∏ ω ∈ cfzCubes m (dropEquiv m t).val 0,
                W (dropEquiv m t).val
                  (apForm (dropEquiv m t).val (evalCube (e0.symm ((rf, rt), (vf, vt))) ω))) =
            (∏ t : Fin (k - 1),
              W (dropEquiv m t).val (apForm (dropEquiv m t).val ((splitCoordEquiv m).symm
                  (rf, vf)))) *
            (∏ t : Fin (k - 1),
              W (dropEquiv m t).val
                (apForm (dropEquiv m t).val ((splitCoordEquiv m).symm (rf, vt)))) := by
          intro vf vt
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          rw [cfzCubes_zero_ne (dropEquiv m t).property]
          have hne_upd :
              (fun _ : Fin k ↦ false) ≠ Function.update (fun _ : Fin k ↦ false) m true := by
            intro h; have := congrFun h m; simp at this
          rw [Finset.prod_pair hne_upd]
          have hev0 : evalCube (e0.symm ((rf, rt), (vf, vt))) (fun _ ↦ false) =
              (splitCoordEquiv m).symm (rf, vf) := by
            ext i
            by_cases hi : i = m
            · subst hi; simp [evalCube_apply, e0, splitCoordEquiv_symm_apply_self]
            · simp [evalCube_apply, e0, splitCoordEquiv_symm_apply_ne, hi]
          have hev1 : evalCube (e0.symm ((rf, rt), (vf, vt)))
              (Function.update (fun _ ↦ false) m true) = (splitCoordEquiv m).symm (rf, vt) := by
            ext i
            by_cases hi : i = m
            · subst hi; simp [evalCube_apply, e0, splitCoordEquiv_symm_apply_self]
            · simp [evalCube_apply, e0, splitCoordEquiv_symm_apply_ne, hi]
          rw [hev0, hev1]
        simp_rw [hpair, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      simp_rw [hbody, Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcard_sub, ZMod.card,
        nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
      have hpow : (N : ℝ) ^ (2 * k) = (N : ℝ) ^ (k - 1) * (N : ℝ) ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, mul_div_mul_left _ _ (pow_ne_zero _ hNpos.ne')]
    rw [hlhs, ← hrhs]
    exact hbd
  -- Expand `(M x - 1)^2 = (M x)^2 - 2 * M x + 1`.
  have hexp :
      boxAvg (fun x ↦ (M x - 1) ^ 2) = boxAvg (fun x ↦ (M x) ^ 2) - 2 * boxAvg M + 1 := by
    simp only [boxAvg_def]
    have hpt : ∀ x, (M x - 1) ^ 2 = (M x) ^ 2 - 2 * M x + 1 := fun x ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      nsmul_eq_mul, mul_one, Nat.cast_pow]
    have hne : (N : ℝ) ^ k ≠ 0 := pow_ne_zero _ hNpos.ne'
    field_simp [hne]
  change boxAvg (fun x ↦ (M x - 1) ^ 2) ≤ 3 * η
  rw [hexp]
  have h1 := (abs_sub_le_iff.mp hM1).2
  have h2 := (abs_sub_le_iff.mp hM2).1
  linarith

/-! ### Section 2: Inductive CFZ Densification (`cfz_counting_ind`) -/

private lemma cfz_counting_base {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (hcop : Nat.Coprime N (k - 1).factorial) {ε : ℝ}
    {f g : ZMod N → ℝ}
    (happrox : ∀ (a : Fin (k - 1) → ZMod N), (∀ i, IsUnit (a i)) →
      ∀ φ ∈ prodTestSet N (k - 1),
        |boxAvg (fun y ↦
          (f (∑ i : Fin (k - 1), a i * y i) - g (∑ i : Fin (k - 1), a i * y i)) * φ y)| ≤ ε)
    (r : Fin k) (u : Fin k → (Fin k → ZMod N) → ℝ)
    (hur : u r = (fun x ↦ (f (apForm r x) - g (apForm r x)) / 2))
    (homit : ∀ j, OmitsCoord j (u j))
    (hbd1 : ∀ j, j ≠ r → ∀ x, |u j x| ≤ 1) :
    |boxAvg (fun x : Fin k → ZMod N ↦ ∏ j : Fin k, u j x)| ≤ ε / 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let eIns : (ZMod N × (Fin (k - 1) → ZMod N)) ≃ (Fin k → ZMod N) :=
    { toFun := fun p i ↦ if h : i = r then p.1 else p.2 ((dropEquiv r).symm ⟨i, h⟩)
      invFun := fun x ↦ (x r, fun t ↦ x (dropEquiv r t).val)
      left_inv := fun ⟨xr, y⟩ ↦ by
        refine Prod.ext (by simp) ?_
        ext t; simp [(dropEquiv r t).property]
      right_inv := fun x ↦ by
        ext i
        by_cases h : i = r
        · subst h; simp
        · simp [h] }
  let a : Fin (k - 1) → ZMod N := fun t ↦
    (((dropEquiv r t).val.val : ℤ) - (r.val : ℤ) : ZMod N)
  have ha_unit : ∀ t, IsUnit (a t) := fun t ↦
    isUnit_sub_natCast_of_coprime_factorial hcop (dropEquiv r t).property
  have hap_eq : ∀ (xr : ZMod N) (y : Fin (k - 1) → ZMod N),
      apForm r (eIns (xr, y)) = ∑ t : Fin (k - 1), a t * y t := by
    intro xr y
    rw [apForm_def]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    simp only [sub_self, zero_mul, zero_add]
    rw [Finset.sum_subtype (Finset.univ.erase r) (p := fun i : Fin k ↦ i ≠ r)
      (fun i ↦ by simp)]
    rw [← Equiv.sum_comp (dropEquiv r)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [a, eIns, (dropEquiv r t).property]
  have hslice : ∀ xr : ZMod N,
      |boxAvg (fun y : Fin (k - 1) → ZMod N ↦
        ∏ j : Fin k, u j (eIns (xr, y)))| ≤ ε / 2 := by
    intro xr
    let v : Fin (k - 1) → (Fin (k - 1) → ZMod N) → ℝ := fun t y ↦
      u (dropEquiv r t).val (eIns (xr, y))
    have hφ_mem : (fun y ↦ ∏ t : Fin (k - 1), v t y) ∈ prodTestSet N (k - 1) := by
      refine ⟨v, ?_, ?_, fun _ ↦ rfl⟩
      · intro t y₁ y₂ h12
        refine homit (dropEquiv r t).val _ _ fun i hi ↦ ?_
        by_cases hir : i = r
        · subst hir; simp [eIns]
        · have htne : (dropEquiv r).symm ⟨i, hir⟩ ≠ t := by
            intro heq
            apply hi
            have := congrArg (fun s ↦ (dropEquiv r s).val) heq
            simpa using this
          simp [eIns, hir, h12 _ htne]
      · intro t y
        exact hbd1 (dropEquiv r t).val (dropEquiv r t).property _
    have hpt : ∀ y : Fin (k - 1) → ZMod N,
        (∏ j : Fin k, u j (eIns (xr, y))) =
        ((f (∑ t : Fin (k - 1), a t * y t) - g (∑ t : Fin (k - 1), a t * y t)) *
          (∏ t : Fin (k - 1), v t y)) / 2 := by
      intro y
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), hur]
      dsimp only
      rw [hap_eq xr y]
      have hprod : (∏ j ∈ Finset.univ.erase r, u j (eIns (xr, y))) =
          ∏ t : Fin (k - 1), v t y := by
        rw [Finset.prod_subtype (Finset.univ.erase r) (p := fun j : Fin k ↦ j ≠ r)
          (fun j ↦ by simp) (fun j ↦ u j (eIns (xr, y)))]
        exact (Fintype.prod_equiv (dropEquiv r) _ _ fun _ ↦ rfl).symm
      rw [hprod]
      ring
    have havg :
        boxAvg (fun y : Fin (k - 1) → ZMod N ↦ ∏ j : Fin k, u j (eIns (xr, y))) =
        boxAvg (fun y ↦
          (f (∑ t : Fin (k - 1), a t * y t) - g (∑ t : Fin (k - 1), a t * y t)) *
            (∏ t : Fin (k - 1), v t y)) / 2 := by
      simp only [boxAvg_def]
      simp_rw [hpt, ← Finset.sum_div]
      ring
    rw [havg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (happrox a ha_unit _ hφ_mem) (by norm_num)
  have havg_eq :
      boxAvg (fun x : Fin k → ZMod N ↦ ∏ j : Fin k, u j x) =
      (∑ xr : ZMod N,
        boxAvg (fun y : Fin (k - 1) → ZMod N ↦
          ∏ j : Fin k, u j (eIns (xr, y)))) / (N : ℝ) := by
    simp only [boxAvg_def]
    rw [← Equiv.sum_comp eIns, Fintype.sum_prod_type, ← Finset.sum_div, div_div, mul_comm,
      ← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [havg_eq, abs_div, abs_of_pos hNpos]
  calc |∑ xr : ZMod N, _| / (N : ℝ)
    ≤ (∑ xr : ZMod N, |boxAvg (fun y ↦ ∏ j : Fin k, u j (eIns (xr, y)))|) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hNpos.le
    _ ≤ (∑ _xr : ZMod N, (ε / 2)) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun xr _ ↦ hslice xr) hNpos.le
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        exact mul_div_cancel_left₀ _ hNpos.ne'

private lemma cfz_counting_ind (k : ℕ) (hk : 3 ≤ k) (s : ℕ) :
    ∀ {τ : ℝ}, 0 < τ →
      ∃ ε > 0, ∃ η > 0,
        ∀ {N : ℕ} [NeZero N], Nat.Coprime N (k - 1).factorial →
          ∀ {ν f g : ZMod N → ℝ},
            (∀ z, 0 ≤ ν z) →
            HasGenLinearFormsCond (2 * k) (k * 2 ^ (k - 1)) k η ν →
            (∀ (a : Fin (k - 1) → ZMod N), (∀ i, IsUnit (a i)) →
              ∀ φ ∈ prodTestSet N (k - 1),
                |boxAvg (fun y ↦
                  (f (∑ i : Fin (k - 1), a i * y i) -
                    g (∑ i : Fin (k - 1), a i * y i)) * φ y)| ≤ ε) →
            ∀ (r : Fin k) (U : Finset (Fin k)),
              r ∉ U → U.card ≤ s →
              ∀ (w : Fin k → ℝ) (u : Fin k → (Fin k → ZMod N) → ℝ),
                (∀ j, 0 ≤ w j ∧ w j ≤ 1) →
                (∀ j ∈ U, w j = 1) →
                u r = (fun x ↦ (f (apForm r x) - g (apForm r x)) / 2) →
                (∀ j, OmitsCoord j (u j)) →
                (∀ j x, |u j x| ≤ w j * ν (apForm j x) + (1 - w j)) →
                (∀ j, j ≠ r → j ∉ U → ∀ x, |u j x| ≤ 1) →
                |boxAvg (fun x : Fin k → ZMod N ↦ ∏ j : Fin k, u j x)| ≤ τ := by
  induction s with
  | zero =>
    intro τ hτ
    refine ⟨2 * τ, by positivity, 1, zero_lt_one, ?_⟩
    intro N _ hcop ν f g _ _ happrox r U _ hcard _ u _ _ hur homit _ hbd1
    have hU : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hbd1' : ∀ j, j ≠ r → ∀ x, |u j x| ≤ 1 := fun j hj x ↦
      hbd1 j hj (by rw [hU]; exact Finset.notMem_empty j) x
    have hbase := cfz_counting_base hk hcop happrox r u hur homit hbd1'
    linarith
  | succ s ih =>
    intro τ hτ
    have hτ' : 0 < τ ^ 2 / 8 := by positivity
    obtain ⟨ε', hε', η', hη', hih⟩ := ih hτ'
    let ε : ℝ := min ε' (2 * τ)
    let η : ℝ := min η' (min 1 (min (τ ^ 2 / 48) ((τ ^ 2 / 32) ^ (2 ^ (k - 1)))))
    have hε : 0 < ε := lt_min hε' (by positivity)
    have hη : 0 < η :=
      lt_min hη' (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
    refine ⟨ε, hε, η, hη, ?_⟩
    intro N _ hcop ν f g hν0 hν happrox r U hrU hcard w u hw hwU hur homit hbd hbd1
    by_cases hUempty : U = ∅
    · have hbd1' : ∀ j, j ≠ r → ∀ x, |u j x| ≤ 1 := fun j hj x ↦
        hbd1 j hj (by rw [hUempty]; exact Finset.notMem_empty j) x
      have happrox2 : ∀ (a : Fin (k - 1) → ZMod N), (∀ i, IsUnit (a i)) →
          ∀ φ ∈ prodTestSet N (k - 1),
            |boxAvg (fun y ↦
              (f (∑ i : Fin (k - 1), a i * y i) - g (∑ i : Fin (k - 1), a i * y i)) * φ y)| ≤
              2 * τ := fun a ha φ hφ ↦ (happrox a ha φ hφ).trans (min_le_right _ _)
      have hbase := cfz_counting_base hk hcop happrox2 r u hur homit hbd1'
      linarith
    · obtain ⟨m, hmU⟩ := Finset.ne_empty_iff_nonempty.mp hUempty
      have hmr : m ≠ r := fun h ↦ hrU (h ▸ hmU)
      have hwm : w m = 1 := hwU m hmU
      have hum_bd : ∀ x, |u m x| ≤ ν (apForm m x) := fun x ↦ by
        have h1 := hbd m x
        rw [hwm] at h1
        simpa using h1
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
      have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos hNpos k
      let W : Fin k → ZMod N → ℝ := fun j z ↦ w j * ν z + (1 - w j)
      let F : (Fin k → ZMod N) → ℝ :=
        avgCoord m (fun y ↦ ∏ j ∈ Finset.univ.erase m, u j y)
      let M : (Fin k → ZMod N) → ℝ :=
        avgCoord m (fun y ↦ ∏ j ∈ Finset.univ.erase m, W j (apForm j y))
      let Ftilde : (Fin k → ZMod N) → ℝ := fun x ↦ max (-2) (min 2 (F x))
      -- Rewrite `boxAvg (∏ j, u j x) = boxAvg (u m x * F x)`.
      have hI_eq :
          boxAvg (fun x : Fin k → ZMod N ↦ ∏ j : Fin k, u j x) =
          boxAvg (fun x : Fin k → ZMod N ↦ u m x * F x) := by
        rw [boxAvg_mul_avgCoord m (homit m)]
        simp only [boxAvg_def]; congr 1
        refine Finset.sum_congr rfl fun x _ ↦
          (Finset.mul_prod_erase Finset.univ (fun j ↦ u j x) (Finset.mem_univ m)).symm
      -- Step A: Weighted Cauchy–Schwarz with weight `ν (apForm m x)`.
      have hcs_main :
          (boxAvg (fun x ↦ u m x * F x)) ^ 2 ≤
          boxAvg (fun x ↦ ν (apForm m x)) * boxAvg (fun x ↦ ν (apForm m x) * (F x) ^ 2) := by
        simp only [boxAvg_def]
        rw [div_pow, div_mul_div_comm, ← sq]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        have habs :
            (∑ x : Fin k → ZMod N, u m x * F x) ^ 2 ≤
            (∑ x : Fin k → ZMod N, ν (apForm m x) * |F x|) ^ 2 := by
          have h1 : |∑ x : Fin k → ZMod N, u m x * F x| ≤
              ∑ x : Fin k → ZMod N, ν (apForm m x) * |F x| := by
            calc |∑ x : Fin k → ZMod N, u m x * F x|
              ≤ ∑ x : Fin k → ZMod N, |u m x * F x| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ x : Fin k → ZMod N, ν (apForm m x) * |F x| := by
                  refine Finset.sum_le_sum fun x _ ↦ ?_
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_right (hum_bd x) (abs_nonneg _)
          rw [← sq_abs (∑ x : Fin k → ZMod N, u m x * F x)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hcs := sq_sum_mul_le Finset.univ (fun x : Fin k → ZMod N ↦ ν (apForm m x))
          (fun x ↦ |F x|) (fun x _ ↦ hν0 _)
        simpa only [sq_abs] using habs.trans hcs
      -- Step B: `boxAvg (ν ∘ apForm m) ≤ 1 + η ≤ 2`.
      have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hνm_le : boxAvg (fun x : Fin k → ZMod N ↦ ν (apForm m x)) ≤ 2 := by
        have heq : boxAvg (fun x : Fin k → ZMod N ↦ ν (apForm m x)) =
            boxAvg (fun x : Fin k → ZMod N ↦
              ∏ j : Fin k, ((if j = m then (1 : ℝ) else 0) * ν (apForm j x) +
                (1 - (if j = m then (1 : ℝ) else 0)))) := by
          simp only [boxAvg_def]; congr 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
          have hrest : (∏ j ∈ Finset.univ.erase m,
              ((if j = m then (1 : ℝ) else 0) * ν (apForm j x) +
                (1 - (if j = m then (1 : ℝ) else 0)))) = 1 :=
            Finset.prod_eq_one fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
          rw [hrest]; simp
        rw [heq]
        have h1 := boxAvg_prod_subset_mix_sub_one_le (by omega) hν
          (fun j ↦ if j = m then 1 else 0)
          (fun j ↦ by
            split_ifs
            · exact ⟨zero_le_one, le_rfl⟩
            · exact ⟨le_rfl, zero_le_one⟩)
        have h2 := (abs_sub_le_iff.mp h1).1
        linarith
      -- Step C: Majorant removal `|boxAvg ((ν_m - 1) * F^2)| ≤ τ^2 / 8`.
      have hrem_le :
          |boxAvg (fun x : Fin k → ZMod N ↦ (ν (apForm m x) - 1) * (F x) ^ 2)| ≤
            τ ^ 2 / 8 := by
        have hpow := cfz_majorant_removal (by omega) hη.le hη1 hν0 hν m w hw u homit hbd
        have hηpow : η ≤ (τ ^ 2 / 32) ^ (2 ^ (k - 1)) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        have hpow2 :
            |boxAvg (fun x : Fin k → ZMod N ↦
              (ν (apForm m x) - 1) * (F x) ^ 2)| ^ (2 ^ (k - 1)) ≤
            (τ ^ 2 / 8) ^ (2 ^ (k - 1)) := by
          calc _ ≤ 4 ^ (2 ^ (k - 1)) * η := hpow
            _ ≤ 4 ^ (2 ^ (k - 1)) * (τ ^ 2 / 32) ^ (2 ^ (k - 1)) :=
                mul_le_mul_of_nonneg_left hηpow (by positivity)
            _ = (4 * (τ ^ 2 / 32)) ^ (2 ^ (k - 1)) := (mul_pow _ _ _).symm
            _ = (τ ^ 2 / 8) ^ (2 ^ (k - 1)) := by ring
        exact le_of_pow_le_pow_left₀ (by positivity) (by positivity) hpow2
      -- Step D: Clamping `boxAvg (F^2) ≤ 2 * boxAvg (∏ j, u' j) + 6 * η`.
      have hFM : ∀ x, |F x| ≤ M x := fun x ↦ by
        dsimp only [F, M]
        simp only [avgCoord_def]
        rw [abs_div, abs_of_pos hNpos]
        refine div_le_div_of_nonneg_right ?_ hNpos.le
        calc |∑ v : ZMod N, ∏ j ∈ Finset.univ.erase m, u j (Function.update x m v)|
          ≤ ∑ v : ZMod N, |∏ j ∈ Finset.univ.erase m, u j (Function.update x m v)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ v : ZMod N, ∏ j ∈ Finset.univ.erase m,
                W j (apForm j (Function.update x m v)) := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              rw [Finset.abs_prod]
              exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ hbd j _)
      let u' : Fin k → (Fin k → ZMod N) → ℝ := Function.update u m (fun x ↦ Ftilde x / 2)
      let w' : Fin k → ℝ := Function.update w m 0
      have hclamp_le :
          boxAvg (fun x ↦ (F x) ^ 2) ≤
          2 * boxAvg (fun x ↦ ∏ j : Fin k, u' j x) + 6 * η := by
        have hFtilde_omit : OmitsCoord m Ftilde := fun x y hxy ↦ by
          dsimp only [Ftilde, F]
          rw [avgCoord_omitsCoord m _ x y hxy]
        have hpt : ∀ x, (F x) ^ 2 ≤ Ftilde x * F x + 2 * (M x - 1) ^ 2 := fun x ↦ by
          have h1 := abs_mul_sub_clamp_le (F x) (M x) (hFM x)
          have h2 := (abs_le.mp h1).2
          dsimp only [Ftilde]
          linarith
        have havg1 :
            boxAvg (fun x ↦ (F x) ^ 2) ≤
            boxAvg (fun x ↦ Ftilde x * F x) + 2 * boxAvg (fun x ↦ (M x - 1) ^ 2) := by
          have hadd :
              boxAvg (fun x ↦ Ftilde x * F x) + 2 * boxAvg (fun x ↦ (M x - 1) ^ 2) =
              boxAvg (fun x ↦ Ftilde x * F x + 2 * (M x - 1) ^ 2) := by
            simp only [boxAvg_def]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
          rw [hadd]
          simp only [boxAvg_def]
          exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ hpt x) hNpow_pos.le
        have havg2 :
            boxAvg (fun x ↦ Ftilde x * F x) =
            2 * boxAvg (fun x ↦ ∏ j : Fin k, u' j x) := by
          rw [boxAvg_mul_avgCoord m hFtilde_omit]
          simp only [boxAvg_def]
          rw [← mul_div_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ u' j x) (Finset.mem_univ m)]
          have hrest : (∏ j ∈ Finset.univ.erase m, u' j x) =
              ∏ j ∈ Finset.univ.erase m, u j x :=
            Finset.prod_congr rfl fun j hj ↦ by simp [u', Finset.ne_of_mem_erase hj]
          rw [hrest]; simp only [u', Function.update_self]; ring
        have hMvar := boxAvg_sq_sub_one_avgCoord_le (by omega) hν m w hw
        linarith
      -- Step E: Apply IH to `U' = U.erase m`, `w'`, `u'`.
      have hih_res :
          |boxAvg (fun x : Fin k → ZMod N ↦ ∏ j : Fin k, u' j x)| ≤ τ ^ 2 / 8 := by
        have hν' : HasGenLinearFormsCond (2 * k) (k * 2 ^ (k - 1)) k η' ν :=
          hν.mono le_rfl le_rfl le_rfl (min_le_left _ _)
        have happrox' : ∀ (a : Fin (k - 1) → ZMod N), (∀ i, IsUnit (a i)) →
            ∀ φ ∈ prodTestSet N (k - 1),
              |boxAvg (fun y ↦
                (f (∑ i : Fin (k - 1), a i * y i) -
                  g (∑ i : Fin (k - 1), a i * y i)) * φ y)| ≤ ε' :=
          fun a ha φ hφ ↦ (happrox a ha φ hφ).trans (min_le_left _ _)
        have hcard' : (U.erase m).card ≤ s := by
          have := Finset.card_erase_of_mem hmU
          omega
        have hFtilde_bd : ∀ x, |Ftilde x / 2| ≤ 1 := fun x ↦ by
          dsimp only [Ftilde]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_one (by norm_num), abs_le]
          constructor
          · exact le_max_left _ _
          · exact max_le (by norm_num) (min_le_left _ _)
        refine hih hcop hν0 hν' happrox' r (U.erase m)
          (fun h ↦ hrU (Finset.mem_of_mem_erase h)) hcard' w' u' ?_ ?_ ?_ ?_ ?_ ?_
        · intro j
          by_cases hj : j = m
          · subst hj; simp [w']
          · simp [w', hj, hw j]
        · intro j hj
          have hjm : j ≠ m := Finset.ne_of_mem_erase hj
          simp [w', hjm, hwU j (Finset.mem_of_mem_erase hj)]
        · simp [u', hmr.symm, hur]
        · intro j
          by_cases hj : j = m
          · subst hj
            intro x y hxy
            simp only [u', Function.update_self, Ftilde, F]
            rw [avgCoord_omitsCoord j _ x y hxy]
          · simpa [u', hj] using homit j
        · intro j x
          by_cases hj : j = m
          · subst hj
            simpa [u', w'] using hFtilde_bd x
          · simpa [u', w', hj] using hbd j x
        · intro j hjr hjU' x
          by_cases hj : j = m
          · subst hj
            simpa [u'] using hFtilde_bd x
          · have hjU : j ∉ U := fun h ↦ hjU' (Finset.mem_erase.mpr ⟨hj, h⟩)
            simpa [u', hj] using hbd1 j hjr hjU x
      -- Step F: Combine Steps A–E.
      have hsplit :
          boxAvg (fun x ↦ ν (apForm m x) * (F x) ^ 2) =
          boxAvg (fun x ↦ (ν (apForm m x) - 1) * (F x) ^ 2) +
            boxAvg (fun x ↦ (F x) ^ 2) := by
        simp only [boxAvg_def]
        rw [← add_div, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun x _ ↦ by ring
      have hη48 : η ≤ τ ^ 2 / 48 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hsq_le : boxAvg (fun x ↦ ν (apForm m x) * (F x) ^ 2) ≤ τ ^ 2 / 2 := by
        rw [hsplit]
        have h1 : boxAvg (fun x ↦ (ν (apForm m x) - 1) * (F x) ^ 2) ≤ τ ^ 2 / 8 :=
          (le_abs_self _).trans hrem_le
        have h2 : boxAvg (fun x ↦ ∏ j : Fin k, u' j x) ≤ τ ^ 2 / 8 :=
          (le_abs_self _).trans hih_res
        linarith
      have hnn_rhs : 0 ≤ boxAvg (fun x ↦ ν (apForm m x) * (F x) ^ 2) :=
        div_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hν0 _) (sq_nonneg _)) hNpow_pos.le
      have hIsq : (boxAvg (fun x : Fin k → ZMod N ↦ ∏ j : Fin k, u j x)) ^ 2 ≤ τ ^ 2 := by
        rw [hI_eq]
        calc (boxAvg (fun x ↦ u m x * F x)) ^ 2
          ≤ boxAvg (fun x ↦ ν (apForm m x)) * boxAvg (fun x ↦ ν (apForm m x) * (F x) ^ 2) :=
              hcs_main
          _ ≤ 2 * boxAvg (fun x ↦ ν (apForm m x) * (F x) ^ 2) :=
              mul_le_mul_of_nonneg_right hνm_le hnn_rhs
          _ ≤ 2 * (τ ^ 2 / 2) := by linarith
          _ = τ ^ 2 := by ring
      have habs_sq :
          |boxAvg (fun x : Fin k → ZMod N ↦ ∏ j : Fin k, u j x)| ^ 2 ≤ τ ^ 2 := by
        rwa [sq_abs]
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hτ.le habs_sq

/-! ### Section 3: Fixed-Complexity Relative Counting Lemma -/

private lemma prod_sub_prod_fin {k : ℕ} (a b : Fin k → ℝ) :
    (∏ j : Fin k, a j) - (∏ j : Fin k, b j) =
    ∑ r : Fin k, (a r - b r) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < r.val), b j) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ r.val < j.val), a j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit :
        (∏ i : Fin k, a i.castSucc) * a (Fin.last k) -
          (∏ i : Fin k, b i.castSucc) * b (Fin.last k) =
        ((∏ i : Fin k, a i.castSucc) - (∏ i : Fin k, b i.castSucc)) * a (Fin.last k) +
          (a (Fin.last k) - b (Fin.last k)) * (∏ i : Fin k, b i.castSucc) := by ring
    rw [hsplit, ih (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc), Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hlt :
          (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val < r.castSucc.val), b j) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < r.val), b j.castSucc := by
        refine Finset.prod_bij (fun j hj ↦ ⟨j.val, by
            have := (Finset.mem_filter.mp hj).2; simp at this; omega⟩)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
          (fun j hj ↦ ⟨j.castSucc, by
            have := (Finset.mem_filter.mp hj).2; simp [this], by ext; rfl⟩)
          (fun j _ ↦ rfl)
      have hgt :
          (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ r.castSucc.val < j.val), a j) =
          (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ r.val < j.val), a j.castSucc) *
            a (Fin.last k) := by
        have hlast_mem : Fin.last k ∈
            Finset.univ.filter (fun j : Fin (k + 1) ↦ r.castSucc.val < j.val) := by
          simp [r.isLt]
        rw [← Finset.mul_prod_erase _ _ hlast_mem, mul_comm]
        congr 1
        refine Finset.prod_bij (fun j hj ↦ ⟨j.val, by
            have hne : j ≠ Fin.last k := Finset.ne_of_mem_erase hj
            have hne' : j.val ≠ k := fun hv ↦ hne (Fin.ext hv)
            omega⟩)
          (fun j hj ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2⟩)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
          (fun j hj ↦ ⟨j.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, by
            have := (Finset.mem_filter.mp hj).2; simp [this]⟩, by ext; rfl⟩)
          (fun j _ ↦ rfl)
      rw [hlt, hgt]; ring
    · have hlt_last :
          (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val < (Fin.last k).val), b j) =
          ∏ i : Fin k, b i.castSucc := by
        refine Finset.prod_bij (fun j hj ↦ ⟨j.val, by
            have := (Finset.mem_filter.mp hj).2; simpa using this⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
          (fun i _ ↦ ⟨i.castSucc, by simp [i.isLt], by ext; rfl⟩)
          (fun _ _ ↦ rfl)
      have hgt_last :
          Finset.univ.filter (fun j : Fin (k + 1) ↦ (Fin.last k).val < j.val) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, Fin.val_last, not_lt]; omega
      rw [hlt_last, hgt_last, Finset.prod_empty, mul_one]

/-- **Fixed-Complexity Relative Counting / Transference Lemma**:
For every `k ≥ 3` and `τ > 0`, there exists `η > 0` such that whenever `N` is coprime to
`(k - 1)!` and `ν ≥ 0` satisfies `HasGenLinearFormsCond (2 * k) (k * 2 ^ (k - 1)) k η ν`, every
function `0 ≤ f ≤ ν` admits a bounded dense model `0 ≤ g ≤ 1` with
`|zmodAvgGF f - zmodAvgGF g| ≤ τ` and `|zmodAPCountGF k f - zmodAPCountGF k g| ≤ τ`. -/
theorem abs_zmodAPCount_sub_le_fixed (k : ℕ) (hk : 3 ≤ k) {τ : ℝ} (hτ : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {N : ℕ} [NeZero N], Nat.Coprime N (k - 1).factorial →
        ∀ {ν : ZMod N → ℝ}, (∀ z, 0 ≤ ν z) →
          HasGenLinearFormsCond (2 * k) (k * 2 ^ (k - 1)) k η ν →
          ∀ {f : ZMod N → ℝ}, (∀ x, 0 ≤ f x ∧ f x ≤ ν x) →
            ∃ g : ZMod N → ℝ,
              (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
              |zmodAvgGF f - zmodAvgGF g| ≤ τ ∧
              |zmodAPCountGF k f - zmodAPCountGF k g| ≤ τ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτ0 : 0 < τ / (2 * (k : ℝ)) := by positivity
  obtain ⟨ε₁, hε₁, η₁, hη₁, hcfz⟩ := cfz_counting_ind k hk (k - 1) hτ0
  let ε : ℝ := min ε₁ τ
  have hε : 0 < ε := lt_min hε₁ hτ
  obtain ⟨η₂, hη₂, hdense⟩ := exists_zmod_dense_model (k - 1) (by omega) hε
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  intro N _ hcop ν hν0 hν f hf
  have hν_dense : HasGenLinearFormsCond (2 * (k - 1)) (2 ^ (k - 1)) 1 η₂ ν := by
    refine hν.mono (by omega) ?_ (by omega) (min_le_right _ _)
    calc 2 ^ (k - 1) = 1 * 2 ^ (k - 1) := (one_mul _).symm
      _ ≤ k * 2 ^ (k - 1) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨g, hg, havg, happrox⟩ := hdense hν0 hν_dense hf
  refine ⟨g, hg, havg.trans (min_le_right _ _), ?_⟩
  have hν_cfz : HasGenLinearFormsCond (2 * k) (k * 2 ^ (k - 1)) k η₁ ν :=
    hν.mono le_rfl le_rfl le_rfl (min_le_left _ _)
  have happrox₁ : ∀ (a : Fin (k - 1) → ZMod N), (∀ i, IsUnit (a i)) →
      ∀ φ ∈ prodTestSet N (k - 1),
        |boxAvg (fun y ↦
          (f (∑ i : Fin (k - 1), a i * y i) -
            g (∑ i : Fin (k - 1), a i * y i)) * φ y)| ≤ ε₁ :=
    fun a ha φ hφ ↦ (happrox a ha φ hφ).trans (min_le_left _ _)
  rw [zmodAPCountGF_eq_hypergraph (by omega), zmodAPCountGF_eq_hypergraph (by omega)]
  -- Define the `r`-th telescoping term `u_r`.
  let u : Fin k → Fin k → (Fin k → ZMod N) → ℝ := fun r j x ↦
    if j.val < r.val then g (apForm j x)
    else if j = r then (f (apForm r x) - g (apForm r x)) / 2
    else f (apForm j x)
  have htele :
      boxAvg (fun x : Fin k → ZMod N ↦ ∏ j : Fin k, f (apForm j x)) -
        boxAvg (fun x : Fin k → ZMod N ↦ ∏ j : Fin k, g (apForm j x)) =
      2 * ∑ r : Fin k, boxAvg (fun x : Fin k → ZMod N ↦ ∏ j : Fin k, u r j x) := by
    have hpt : ∀ x : Fin k → ZMod N,
        (∏ j : Fin k, f (apForm j x)) - (∏ j : Fin k, g (apForm j x)) =
        2 * ∑ r : Fin k, ∏ j : Fin k, u r j x := by
      intro x
      rw [prod_sub_prod_fin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ u r j x) (Finset.mem_univ r)]
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase r)
        (fun j : Fin k ↦ j.val < r.val)]
      have hlt_eq :
          (Finset.univ.erase r).filter (fun j : Fin k ↦ j.val < r.val) =
          Finset.univ.filter (fun j : Fin k ↦ j.val < r.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          true_and, and_iff_right_iff_imp]
        intro hlt heq; subst heq; exact lt_irrefl _ hlt
      have hgt_eq :
          (Finset.univ.erase r).filter (fun j : Fin k ↦ ¬ j.val < r.val) =
          Finset.univ.filter (fun j : Fin k ↦ r.val < j.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          true_and, ne_eq, Fin.ext_iff]; omega
      rw [hlt_eq, hgt_eq]
      have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < r.val), u r j x) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < r.val), g (apForm j x) :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hlt : j.val < r.val := (Finset.mem_filter.mp hj).2
          simp only [u, hlt, ↓reduceIte]
      have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ r.val < j.val), u r j x) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ r.val < j.val), f (apForm j x) :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hgt := (Finset.mem_filter.mp hj).2
          have hnotlt : ¬ j.val < r.val := by omega
          have hne : j ≠ r := by intro h; subst h; exact lt_irrefl _ hgt
          simp only [u, hnotlt, hne, ↓reduceIte]
      have h0 : u r r x = (f (apForm r x) - g (apForm r x)) / 2 := by simp [u]
      rw [h0, h1, h2]; ring
    simp only [boxAvg_def]
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simp_rw [hpt, ← Finset.mul_sum]
    rw [Finset.sum_comm, mul_div_assoc, Finset.sum_div]
  -- Bound each telescoping term `r` via `hcfz`.
  have hterm : ∀ r : Fin k,
      |boxAvg (fun x : Fin k → ZMod N ↦ ∏ j : Fin k, u r j x)| ≤ τ / (2 * (k : ℝ)) := by
    intro r
    let Ur : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ r.val < j.val)
    let wr : Fin k → ℝ := fun j ↦
      if j.val < r.val then 0 else if j = r then 1 / 2 else 1
    have hrUr : r ∉ Ur := by simp [Ur]
    have hcardUr : Ur.card ≤ k - 1 := by
      have hsub : Ur ⊆ Finset.univ.erase r := fun j hj ↦
        Finset.mem_erase.mpr ⟨fun h ↦ by subst h; simp [Ur] at hj, Finset.mem_univ j⟩
      calc Ur.card ≤ (Finset.univ.erase r).card := Finset.card_le_card hsub
        _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
    refine hcfz hcop hν0 hν_cfz happrox₁ r Ur hrUr hcardUr wr (u r) ?_ ?_ ?_ ?_ ?_ ?_
    · intro j; dsimp only [wr]; split_ifs <;> norm_num
    · intro j hj
      have hgt := (Finset.mem_filter.mp hj).2
      have hnotlt : ¬ j.val < r.val := by omega
      have hne : j ≠ r := fun h ↦ by subst h; exact lt_irrefl _ hgt
      simp only [wr, hnotlt, hne, ↓reduceIte]
    · ext x; simp [u]
    · intro j
      dsimp only [u]
      split_ifs
      · exact apForm_omitsCoord j g
      · rename_i _ hEq; subst hEq
        exact apForm_omitsCoord j (fun z ↦ (f z - g z) / 2)
      · exact apForm_omitsCoord j f
    · intro j x
      dsimp only [u, wr]
      split_ifs with hlt hEq
      · simp only [zero_mul, sub_zero, zero_add]
        rw [abs_of_nonneg (hg _).1]; exact (hg _).2
      · subst hEq
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : |f (apForm j x) - g (apForm j x)| ≤ ν (apForm j x) + 1 := by
          rw [abs_le]
          have hf1 := hf (apForm j x)
          have hg1 := hg (apForm j x)
          constructor <;> linarith [hf1.1, hf1.2, hg1.1, hg1.2]
        linarith
      · simp only [one_mul, sub_self, add_zero]
        rw [abs_of_nonneg (hf _).1]; exact (hf _).2
    · intro j hjr hjUr x
      have hlt : j.val < r.val := by
        have hnotgt : ¬ r.val < j.val := fun h ↦
          hjUr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        have hne : j.val ≠ r.val := fun hv ↦ hjr (Fin.ext hv)
        omega
      simp only [u, hlt, ↓reduceIte]
      rw [abs_of_nonneg (hg _).1]; exact (hg _).2
  rw [htele, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |∑ r : Fin k, boxAvg (fun x ↦ ∏ j : Fin k, u r j x)|
    ≤ 2 * ∑ r : Fin k, |boxAvg (fun x ↦ ∏ j : Fin k, u r j x)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 2 * ∑ _r : Fin k, (τ / (2 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hterm r) (by norm_num)
    _ = τ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hk_pos.ne']

/-! ### Section 4: Lifting `ZMod N` Progressions to `ℕ` and Master Interface -/

/-- Lifting a strictly positive `ZMod N` `k`-AP count above the `d = 0` diagonal to an honest
positive-step `k`-term arithmetic progression in `ℕ` inside `[0, M)` whenever `k * M ≤ N`. -/
theorem exists_nat_arithProg_of_zmod_pos {N k M : ℕ} [NeZero N] (hk : 2 ≤ k) (hM : k * M ≤ N)
    {f : ZMod N → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hsupp : ∀ x, 0 < f x → x.val < M)
    (hcount : (∑ a : ZMod N, (f a) ^ k) / ((N : ℝ) ^ 2) < zmodAPCountGF k f) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d < M ∧ 0 < f ((a + i * d : ℕ) : ZMod N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum_gt :
      (∑ a : ZMod N, (f a) ^ k) <
      ∑ a : ZMod N, ∑ d : ZMod N, ∏ i : Fin k, f (a + (i.val : ZMod N) * d) := by
    rw [zmodAPCountGF_def] at hcount
    exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos hNpos)).mp hcount
  -- Isolate the `d = 0` contribution.
  have hdiag :
      (∑ a : ZMod N, ∑ d : ZMod N, ∏ i : Fin k, f (a + (i.val : ZMod N) * d)) =
      (∑ a : ZMod N, (f a) ^ k) +
        ∑ a : ZMod N, ∑ d ∈ Finset.univ.erase (0 : ZMod N),
          ∏ i : Fin k, f (a + (i.val : ZMod N) * d) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod N))]
    simp
  have hoff_pos :
      0 < ∑ a : ZMod N, ∑ d ∈ Finset.univ.erase (0 : ZMod N),
        ∏ i : Fin k, f (a + (i.val : ZMod N) * d) := by linarith
  have hex : ∃ a : ZMod N, ∃ d ∈ Finset.univ.erase (0 : ZMod N),
      0 < ∏ i : Fin k, f (a + (i.val : ZMod N) * d) := by
    by_contra! hall
    have hle : (∑ a : ZMod N, ∑ d ∈ Finset.univ.erase (0 : ZMod N),
        ∏ i : Fin k, f (a + (i.val : ZMod N) * d)) ≤ 0 :=
      Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun d hd ↦ hall a d hd
    linarith
  obtain ⟨a, d, hd_mem, hprod_pos⟩ := hex
  have hd_ne : d ≠ 0 := Finset.ne_of_mem_erase hd_mem
  have hall_pos : ∀ i < k, 0 < f (a + (i : ZMod N) * d) := by
    intro i hi
    by_contra hnot
    have hfzero : f (a + (i : ZMod N) * d) = 0 :=
      le_antisymm (not_lt.mp hnot) (hf0 _)
    have hzero : (∏ j : Fin k, f (a + (j.val : ZMod N) * d)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : Fin k)) hfzero
    linarith
  have hall_lt : ∀ i < k, (a + (i : ZMod N) * d).val < M := fun i hi ↦ hsupp _ (hall_pos i hi)
  have hx0 : a.val < M := by simpa using hall_lt 0 (by omega)
  have hx1 : (a + d).val < M := by simpa using hall_lt 1 (by omega)
  have h01_ne : a.val ≠ (a + d).val := by
    intro heq
    have h1 : a = a + d := calc
      a = (a.val : ZMod N) := (ZMod.natCast_zmod_val a).symm
      _ = ((a + d).val : ZMod N) := by rw [heq]
      _ = a + d := ZMod.natCast_zmod_val (a + d)
    exact hd_ne (add_left_cancel (h1.symm.trans (add_zero a).symm))
  rcases lt_or_gt_of_ne h01_ne with hlt | hgt
  · -- Forward progression: `d = (a + d).val - a.val`.
    let d₀ : ℕ := (a + d).val - a.val
    have hd₀_pos : 0 < d₀ := by omega
    have hd₀_lt : d₀ < M := by omega
    have hd_cast : (d₀ : ZMod N) = d := by
      have h1 : ((a.val + d₀ : ℕ) : ZMod N) = a + d := by
        have hsum : a.val + d₀ = (a + d).val := by omega
        rw [hsum, ZMod.natCast_zmod_val]
      rw [Nat.cast_add, ZMod.natCast_zmod_val] at h1
      exact add_left_cancel h1
    refine ⟨a.val, d₀, hd₀_pos, fun i hi ↦ ?_⟩
    have hltN : a.val + i * d₀ < N := by nlinarith
    have hcast : ((a.val + i * d₀ : ℕ) : ZMod N) = a + (i : ZMod N) * d := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, hd_cast]
    have hval : a.val + i * d₀ = (a + (i : ZMod N) * d).val := by
      rw [← hcast, ZMod.val_natCast_of_lt hltN]
    refine ⟨by rw [hval]; exact hall_lt i hi, by rw [hcast]; exact hall_pos i hi⟩
  · -- Backward progression: reverse `(a + (k - 1) * d)` with positive step `a.val - (a + d).val`.
    let d₀ : ℕ := a.val - (a + d).val
    let a₀ : ℕ := (a + ((k - 1 : ℕ) : ZMod N) * d).val
    have hd₀_pos : 0 < d₀ := by omega
    have hd₀_lt : d₀ < M := by omega
    have ha₀_lt : a₀ < M := hall_lt (k - 1) (by omega)
    have hd_cast : (d₀ : ZMod N) = -d := by
      have h1 : (((a + d).val + d₀ : ℕ) : ZMod N) = a := by
        have hsum : (a + d).val + d₀ = a.val := by omega
        rw [hsum, ZMod.natCast_zmod_val]
      rw [Nat.cast_add, ZMod.natCast_zmod_val] at h1
      have h2 : d + (d₀ : ZMod N) = 0 :=
        add_left_cancel (a := a) (by rw [← add_assoc, h1, add_zero])
      exact eq_neg_of_add_eq_zero_right h2
    refine ⟨a₀, d₀, hd₀_pos, fun i hi ↦ ?_⟩
    have hltN : a₀ + i * d₀ < N := by nlinarith
    have hcast : ((a₀ + i * d₀ : ℕ) : ZMod N) = a + ((k - 1 - i : ℕ) : ZMod N) * d := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, hd_cast]
      have hsub : ((k - 1 - i : ℕ) : ZMod N) = ((k - 1 : ℕ) : ZMod N) - (i : ZMod N) := by
        rw [Nat.cast_sub (by omega)]
      rw [hsub]; ring
    have hval : a₀ + i * d₀ = (a + ((k - 1 - i : ℕ) : ZMod N) * d).val := by
      rw [← hcast, ZMod.val_natCast_of_lt hltN]
    refine ⟨by rw [hval]; exact hall_lt (k - 1 - i) (by omega),
      by rw [hcast]; exact hall_pos (k - 1 - i) (by omega)⟩

/-- **Master Relative Szemerédi Transference Interface**:
Given a dense Szemerédi counting witness `(c > 0, N₀)` on `ZMod N` at density `δ / 2`, there
exists `η > 0` such that every function `0 ≤ f ≤ ν` supported on `[0, M)` (`k * M ≤ N`,
`N ≥ N₀`, `Nat.Coprime N (k - 1)!`) with `zmodAvgGF f ≥ δ`, negligible diagonal
`(∑ f^k) / N^2 < c / 2`, and `HasGenLinearFormsCond (2 * k) (k * 2 ^ (k - 1)) k η ν` contains a
positive-step `k`-term arithmetic progression in `ℕ` inside `[0, M)`. -/
theorem exists_nat_arithProg_of_genLinearForms (k : ℕ) (hk : 3 ≤ k)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (N₀ : ℕ)
    (hdense : ∀ {N : ℕ} [NeZero N], N₀ ≤ N →
      ∀ g : ZMod N → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
        δ / 2 ≤ zmodAvgGF g → c ≤ zmodAPCountGF k g) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {N M : ℕ} [NeZero N], N₀ ≤ N → Nat.Coprime N (k - 1).factorial → k * M ≤ N →
        ∀ {ν f : ZMod N → ℝ},
          (∀ z, 0 ≤ ν z) →
          HasGenLinearFormsCond (2 * k) (k * 2 ^ (k - 1)) k η ν →
          (∀ x, 0 ≤ f x ∧ f x ≤ ν x) →
          (∀ x, 0 < f x → x.val < M) →
          δ ≤ zmodAvgGF f →
          (∑ a : ZMod N, (f a) ^ k) / ((N : ℝ) ^ 2) < c / 2 →
          ∃ a d : ℕ, 0 < d ∧
            ∀ i < k, a + i * d < M ∧ 0 < f ((a + i * d : ℕ) : ZMod N) := by
  let τ : ℝ := min (δ / 2) (c / 2)
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  obtain ⟨η, hη, hrel⟩ := abs_zmodAPCount_sub_le_fixed k hk hτ
  refine ⟨η, hη, ?_⟩
  intro N M _ hN0 hcop hM ν f hν0 hν hf hsupp havg hdiag
  obtain ⟨g, hg, havg_diff, hcount_diff⟩ := hrel hcop hν0 hν hf
  have hg_avg : δ / 2 ≤ zmodAvgGF g := by
    have h1 := (abs_sub_le_iff.mp havg_diff).1
    have h2 : τ ≤ δ / 2 := min_le_left _ _
    linarith
  have hg_count : c ≤ zmodAPCountGF k g := hdense hN0 g hg hg_avg
  have hf_count : c / 2 ≤ zmodAPCountGF k f := by
    have h1 := (abs_sub_le_iff.mp hcount_diff).2
    have h2 : τ ≤ c / 2 := min_le_right _ _
    linarith
  exact exists_nat_arithProg_of_zmod_pos (by omega) hM (fun x ↦ (hf x).1) hsupp (by linarith)

end Dynamics
