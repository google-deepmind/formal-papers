module

public import PaperLib.Analysis.Normed.TsirelsonOne.SquareFunc
import PaperLib.Analysis.Normed.TsirelsonOne.Concentration
import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonLower
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Generalized Truncated Lattice Maximum (`LM_Q`) in `TsirelsonSpace 𝕜`

For any normalized unconditional Schauder basis `u` of `TsirelsonSpace 𝕜` (`p = 1`), we prove
`norm_le_latticeMax_trunc`: there exists `C_lm > 0` depending only on `u` such that for every
finite set `A`, scalars `a : ℕ → 𝕜`, and decidable predicate `Q : ℕ → ℕ → Prop` capturing at
least `1 / 4` of the real-part biorthogonal mass for every `n ∈ A`,
`‖∑ n ∈ A, a n • u n‖ ≤ C_lm * tNorm (latticeMaxFun A a u Q)`.
-/

public section

open Filter Function
open Set hiding restrict restrict_apply
open scoped BigOperators ENNReal NNReal InnerProductSpace

open Tsirelson

namespace PaperLib.TsirelsonOne

section LatticeMax

variable {𝕜 : Type*} [RCLike 𝕜]

private def shiftFin {m : ℕ} (hm : 1 ≤ m) (r : Fin m) : Fin m ≃ Fin m where
  toFun x := ⟨(x.val + r.val) % m, Nat.mod_lt _ (by omega)⟩
  invFun x := ⟨(x.val + (m - r.val)) % m, Nat.mod_lt _ (by omega)⟩
  left_inv x := by
    ext; dsimp only
    rw [Nat.mod_add_mod, show x.val + r.val + (m - r.val) = x.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  right_inv x := by
    ext; dsimp only
    rw [Nat.mod_add_mod, show x.val + (m - r.val) + r.val = x.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

private lemma avg_sqrt_subsample_ge {A : Finset ℕ} {m : ℕ} (hm : 1 ≤ m)
    (v : ℕ → ℝ) (hv : ∀ n ∈ A, 0 ≤ v n) {M_max : ℝ} (hM_nn : 0 ≤ M_max)
    (hv_le : ∀ n ∈ A, v n ≤ M_max) :
    Real.sqrt (∑ n ∈ A, (v n) ^ 2) ≤
      12 * Real.sqrt (m : ℝ) *
        ((∑ ω : A → Fin m,
          Real.sqrt (∑ i : A, if ω i = ⟨0, hm⟩ then (v i.val) ^ 2 else 0)) /
          (Fintype.card (A → Fin m) : ℝ)) +
        Real.sqrt (m : ℝ) * M_max := by
  classical
  set S : ℝ := Real.sqrt (∑ n ∈ A, (v n) ^ 2)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm_pos
  by_cases hsmall : S ≤ Real.sqrt (m : ℝ) * M_max
  · have hnn : 0 ≤ 12 * Real.sqrt (m : ℝ) *
        ((∑ ω : A → Fin m,
          Real.sqrt (∑ i : A, if ω i = ⟨0, hm⟩ then (v i.val) ^ 2 else 0)) /
          (Fintype.card (A → Fin m) : ℝ)) := by
      have hcard : 0 ≤ (Fintype.card (A → Fin m) : ℝ) := Nat.cast_nonneg _
      have hsum : 0 ≤ ∑ ω : A → Fin m,
          Real.sqrt (∑ i : A, if ω i = ⟨0, hm⟩ then (v i.val) ^ 2 else 0) :=
        Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
      positivity
    linarith
  have hbig : Real.sqrt (m : ℝ) * M_max < S := not_le.1 hsmall
  have hS_pos : 0 < S := lt_of_le_of_lt (mul_nonneg hrtm_pos.le hM_nn) hbig
  set N : ℕ := Fintype.card (A → Fin m)
  have hN_pos_nat : 0 < N := by
    dsimp only [N]; rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_pos (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  let W (ω : A → Fin m) : ℝ := ∑ i : A, if ω i = ⟨0, hm⟩ then (v i.val) ^ 2 else 0
  have hW_nn (ω : A → Fin m) : 0 ≤ W ω := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  -- Count `ω` with `ω i = 0` (`N / m`) and `ω i = 0 ∧ ω j = 0` (`N / m^2` for `i ≠ j`).
  have hcnt1 (i : A) :
      ((Finset.univ.filter fun ω : A → Fin m ↦ ω i = ⟨0, hm⟩).card : ℝ) = (N : ℝ) / (m : ℝ) := by
    have hmul : m * (Finset.univ.filter fun ω : A → Fin m ↦ ω i = ⟨0, hm⟩).card = N := by
      let e : Fin m × {ω : A → Fin m // ω i = ⟨0, hm⟩} ≃ (A → Fin m) :=
        { toFun := fun p ↦ Function.update p.2.val i p.1
          invFun := fun ω ↦ (ω i, ⟨Function.update ω i ⟨0, hm⟩, by simp⟩)
          left_inv := fun p ↦ Prod.ext (by simp) (Subtype.ext (by
            ext j; by_cases hj : j = i
            · subst hj; simp [p.2.property]
            · simp [hj]))
          right_inv := fun ω ↦ by ext j; by_cases hj : j = i <;> simp [hj] }
      have hcard := Fintype.card_congr e
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype] at hcard
      exact hcard
    have hmul_r : (m : ℝ) * ((Finset.univ.filter fun ω : A → Fin m ↦ ω i = ⟨0, hm⟩).card : ℝ) =
        (N : ℝ) := by exact_mod_cast hmul
    rw [eq_div_iff hm_pos.ne', mul_comm]; exact hmul_r
  have hcnt2 {i j : A} (hij : i ≠ j) :
      ((Finset.univ.filter fun ω : A → Fin m ↦ ω i = ⟨0, hm⟩ ∧ ω j = ⟨0, hm⟩).card : ℝ) =
        (N : ℝ) / (m : ℝ) ^ 2 := by
    have hmul : m ^ 2 *
        (Finset.univ.filter fun ω : A → Fin m ↦ ω i = ⟨0, hm⟩ ∧ ω j = ⟨0, hm⟩).card = N := by
      let e : (Fin m × Fin m) ×
            {ω : A → Fin m // ω i = ⟨0, hm⟩ ∧ ω j = ⟨0, hm⟩} ≃ (A → Fin m) :=
        { toFun := fun p ↦ Function.update (Function.update p.2.val i p.1.1) j p.1.2
          invFun := fun ω ↦ ((ω i, ω j),
            ⟨Function.update (Function.update ω i ⟨0, hm⟩) j ⟨0, hm⟩,
              ⟨by simp [hij], by simp⟩⟩)
          left_inv := fun p ↦ Prod.ext (Prod.ext (by simp [hij]) (by simp))
            (Subtype.ext (by
              ext k; by_cases hkj : k = j
              · subst hkj; simp [p.2.property.2]
              · by_cases hki : k = i
                · subst hki; simp [hkj, p.2.property.1]
                · simp [hkj, hki]))
          right_inv := fun ω ↦ by
            ext k; by_cases hkj : k = j
            · subst hkj; simp
            · by_cases hki : k = i
              · subst hki; simp [hkj]
              · simp [hkj, hki] }
      have hcard := Fintype.card_congr e
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ← sq,
        Fintype.card_subtype] at hcard
      exact hcard
    have hmul_r : (m : ℝ) ^ 2 *
        ((Finset.univ.filter fun ω : A → Fin m ↦ ω i = ⟨0, hm⟩ ∧ ω j = ⟨0, hm⟩).card : ℝ) =
        (N : ℝ) := by exact_mod_cast hmul
    rw [eq_div_iff (by positivity), mul_comm]; exact hmul_r
  have hS_sq : S ^ 2 = ∑ i : A, (v i.val) ^ 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← Finset.sum_coe_sort A (fun n ↦ (v n) ^ 2)]
  set μ : ℝ := S ^ 2 / (m : ℝ)
  have hμ_pos : 0 < μ := div_pos (sq_pos_of_pos hS_pos) hm_pos
  have hEW : (∑ ω : A → Fin m, W ω) / (N : ℝ) = μ := by
    rw [show ∑ ω : A → Fin m, W ω =
        ∑ i : A, ∑ ω : A → Fin m, if ω i = ⟨0, hm⟩ then (v i.val) ^ 2 else 0 from Finset.sum_comm]
    have hterm (i : A) : (∑ ω : A → Fin m, if ω i = ⟨0, hm⟩ then (v i.val) ^ 2 else 0) =
        ((N : ℝ) / (m : ℝ)) * (v i.val) ^ 2 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        hcnt1 i]
    simp_rw [hterm, ← Finset.mul_sum, ← hS_sq]
    dsimp only [μ]
    field_simp [hN_pos.ne', hm_pos.ne']
  have hEW2 : (∑ ω : A → Fin m, (W ω) ^ 2) / (N : ℝ) ≤ 2 * μ ^ 2 := by
    have hexp : ∑ ω : A → Fin m, (W ω) ^ 2 =
        ∑ i : A, ∑ j : A, ∑ ω : A → Fin m,
          if ω i = ⟨0, hm⟩ ∧ ω j = ⟨0, hm⟩ then (v i.val) ^ 2 * (v j.val) ^ 2 else 0 := by
      have hsq (ω : A → Fin m) : (W ω) ^ 2 = ∑ i : A, ∑ j : A,
          if ω i = ⟨0, hm⟩ ∧ ω j = ⟨0, hm⟩ then (v i.val) ^ 2 * (v j.val) ^ 2 else 0 := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hi : ω i = ⟨0, hm⟩ <;> by_cases hj : ω j = ⟨0, hm⟩ <;> simp [hi, hj]
      simp_rw [hsq]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hexp]
    have hterm (i j : A) :
        (∑ ω : A → Fin m,
          if ω i = ⟨0, hm⟩ ∧ ω j = ⟨0, hm⟩ then (v i.val) ^ 2 * (v j.val) ^ 2 else 0) ≤
          if i = j then ((N : ℝ) / (m : ℝ)) * (M_max ^ 2 * (v i.val) ^ 2)
          else ((N : ℝ) / (m : ℝ) ^ 2) * ((v i.val) ^ 2 * (v j.val) ^ 2) := by
      by_cases hij : i = j
      · subst hij
        simp only [and_self, ↓reduceIte, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, hcnt1 i]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hv i.val i.property) (hv_le i.val i.property) 2) (sq_nonneg _)
      · simp only [hij, ↓reduceIte, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, hcnt2 hij]
        exact le_rfl
    have hsum_le : ∑ i : A, ∑ j : A, ∑ ω : A → Fin m,
          (if ω i = ⟨0, hm⟩ ∧ ω j = ⟨0, hm⟩ then (v i.val) ^ 2 * (v j.val) ^ 2 else 0) ≤
        ((N : ℝ) / (m : ℝ)) * M_max ^ 2 * S ^ 2 + ((N : ℝ) / (m : ℝ) ^ 2) * S ^ 4 := by
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j).trans ?_
      have hsplit (i : A) :
          ∑ j : A, (if i = j then ((N : ℝ) / (m : ℝ)) * (M_max ^ 2 * (v i.val) ^ 2)
            else ((N : ℝ) / (m : ℝ) ^ 2) * ((v i.val) ^ 2 * (v j.val) ^ 2)) ≤
          ((N : ℝ) / (m : ℝ)) * (M_max ^ 2 * (v i.val) ^ 2) +
            ∑ j : A, ((N : ℝ) / (m : ℝ) ^ 2) * ((v i.val) ^ 2 * (v j.val) ^ 2) := by
        have hpt (j : A) :
            (if i = j then ((N : ℝ) / (m : ℝ)) * (M_max ^ 2 * (v i.val) ^ 2)
              else ((N : ℝ) / (m : ℝ) ^ 2) * ((v i.val) ^ 2 * (v j.val) ^ 2)) ≤
            (if i = j then ((N : ℝ) / (m : ℝ)) * (M_max ^ 2 * (v i.val) ^ 2) else 0) +
              ((N : ℝ) / (m : ℝ) ^ 2) * ((v i.val) ^ 2 * (v j.val) ^ 2) := by
          split_ifs
          · exact le_add_of_nonneg_right (by positivity)
          · rw [zero_add]
        refine (Finset.sum_le_sum fun j _ ↦ hpt j).trans_eq ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
      refine (Finset.sum_le_sum fun i _ ↦ hsplit i).trans_eq ?_
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [mul_assoc, hS_sq, Finset.mul_sum, Finset.mul_sum]
      · rw [show S ^ 4 = S ^ 2 * S ^ 2 by ring, hS_sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    have hMsq : (m : ℝ) * M_max ^ 2 ≤ S ^ 2 := by
      have h1 := pow_le_pow_left₀ (mul_nonneg hrtm_pos.le hM_nn) hbig.le 2
      rwa [mul_pow, Real.sq_sqrt hm_pos.le] at h1
    rw [div_le_iff₀ hN_pos]
    refine hsum_le.trans ?_
    dsimp only [μ]; rw [div_pow]
    have h1 : (N : ℝ) / (m : ℝ) * M_max ^ 2 * S ^ 2 ≤ (N : ℝ) / (m : ℝ) ^ 2 * S ^ 4 := by
      have hEq : (N : ℝ) / (m : ℝ) * M_max ^ 2 * S ^ 2 =
          ((N : ℝ) / (m : ℝ) ^ 2) * ((m : ℝ) * M_max ^ 2) * S ^ 2 := by
        field_simp [hm_pos.ne']
      rw [hEq, show (N : ℝ) / (m : ℝ) ^ 2 * S ^ 4 =
        ((N : ℝ) / (m : ℝ) ^ 2) * S ^ 2 * S ^ 2 by ring]
      have hnn : 0 ≤ (N : ℝ) / (m : ℝ) ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMsq hnn) (sq_nonneg S)
    calc (N : ℝ) / (m : ℝ) * M_max ^ 2 * S ^ 2 + (N : ℝ) / (m : ℝ) ^ 2 * S ^ 4
        ≤ (N : ℝ) / (m : ℝ) ^ 2 * S ^ 4 + (N : ℝ) / (m : ℝ) ^ 2 * S ^ 4 :=
          add_le_add_left h1 _
      _ = 2 * ((S ^ 2) ^ 2 / (m : ℝ) ^ 2) * (N : ℝ) := by ring
  -- Paley–Zygmund lower bound: `T = {ω | μ / 2 < W ω}` has `T.card / N ≥ 1 / 8`.
  let T : Finset (A → Fin m) := Finset.univ.filter fun ω ↦ μ / 2 < W ω
  have hT_ge : (N : ℝ) / 8 ≤ (T.card : ℝ) := by
    have hsplit : ∑ ω : A → Fin m, W ω ≤
        (N : ℝ) * (μ / 2) + ∑ ω ∈ T, W ω := by
      have hpt (ω : A → Fin m) : W ω ≤ μ / 2 + if μ / 2 < W ω then W ω else 0 := by
        split_ifs with h
        · linarith [hW_nn ω]
        · linarith [not_lt.1 h]
      refine (Finset.sum_le_sum fun ω _ ↦ hpt ω).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hcs : (∑ ω ∈ T, W ω) ^ 2 ≤ (T.card : ℝ) * ∑ ω : A → Fin m, (W ω) ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ ↦ (1 : ℝ)) W
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg _))
    have hsum_T_ge : (N : ℝ) * (μ / 2) ≤ ∑ ω ∈ T, W ω := by
      have hsum_eq : ∑ ω : A → Fin m, W ω = (N : ℝ) * μ := by
        rw [← hEW, mul_div_cancel₀ _ hN_pos.ne']
      linarith
    have hsq_le : ((N : ℝ) * (μ / 2)) ^ 2 ≤ (T.card : ℝ) * (2 * μ ^ 2 * (N : ℝ)) := by
      calc ((N : ℝ) * (μ / 2)) ^ 2
          ≤ (∑ ω ∈ T, W ω) ^ 2 := pow_le_pow_left₀ (by positivity) hsum_T_ge 2
        _ ≤ (T.card : ℝ) * ∑ ω : A → Fin m, (W ω) ^ 2 := hcs
        _ ≤ (T.card : ℝ) * (2 * μ ^ 2 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left ((div_le_iff₀ hN_pos).1 hEW2) (Nat.cast_nonneg _)
    have hmu2_pos : 0 < μ ^ 2 * (N : ℝ) := by positivity
    nlinarith
  have havg_ge : S / (12 * Real.sqrt (m : ℝ)) ≤
      (∑ ω : A → Fin m, Real.sqrt (W ω)) / (N : ℝ) := by
    have hmarkov : (T.card : ℝ) * Real.sqrt (μ / 2) ≤ ∑ ω : A → Fin m, Real.sqrt (W ω) := by
      calc (T.card : ℝ) * Real.sqrt (μ / 2)
          = ∑ _ω ∈ T, Real.sqrt (μ / 2) := by simp
        _ ≤ ∑ ω ∈ T, Real.sqrt (W ω) :=
            Finset.sum_le_sum fun ω hω ↦ Real.sqrt_le_sqrt (Finset.mem_filter.1 hω).2.le
        _ ≤ ∑ ω : A → Fin m, Real.sqrt (W ω) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.sqrt_nonneg _
    have hrt : Real.sqrt (μ / 2) = S / (Real.sqrt 2 * Real.sqrt (m : ℝ)) := by
      dsimp only [μ]
      rw [div_div, Real.sqrt_div (sq_nonneg S), Real.sqrt_sq hS_nn,
        Real.sqrt_mul hm_pos.le, mul_comm (Real.sqrt (m : ℝ))]
    have h8rt2 : 8 * Real.sqrt 2 ≤ 12 := by
      have h1 : (8 * Real.sqrt 2) ^ 2 ≤ (12 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      exact (sq_le_sq₀ (by positivity) (by norm_num)).1 h1
    rw [div_le_div_iff₀ (by positivity) hN_pos]
    calc S * (N : ℝ)
        ≤ (12 * Real.sqrt (m : ℝ)) * (((N : ℝ) / 8) * (S / (Real.sqrt 2 * Real.sqrt (m : ℝ)))) := by
          have hEq : (12 * Real.sqrt (m : ℝ)) *
              (((N : ℝ) / 8) * (S / (Real.sqrt 2 * Real.sqrt (m : ℝ)))) =
              (12 / (8 * Real.sqrt 2)) * (S * (N : ℝ)) := by
            field_simp [hrtm_pos.ne', (Real.sqrt_pos.2 two_pos).ne']
          rw [hEq]
          have hge1 : 1 ≤ 12 / (8 * Real.sqrt 2) := (one_le_div (by positivity)).2 h8rt2
          nlinarith [mul_nonneg hS_nn hN_pos.le]
      _ ≤ (12 * Real.sqrt (m : ℝ)) * ((T.card : ℝ) * Real.sqrt (μ / 2)) := by
          rw [hrt]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hT_ge (by positivity)) (by positivity)
      _ ≤ (12 * Real.sqrt (m : ℝ)) * ∑ ω : A → Fin m, Real.sqrt (W ω) :=
          mul_le_mul_of_nonneg_left hmarkov (by positivity)
      _ = (∑ ω : A → Fin m, Real.sqrt (W ω)) * (12 * Real.sqrt (m : ℝ)) := mul_comm _ _
  have h1 : S ≤ 12 * Real.sqrt (m : ℝ) *
      ((∑ ω : A → Fin m, Real.sqrt (W ω)) / (N : ℝ)) := by
    have := (div_le_iff₀ (by positivity : 0 < 12 * Real.sqrt (m : ℝ))).1 havg_ge
    linarith
  have h2 : 0 ≤ Real.sqrt (m : ℝ) * M_max := mul_nonneg hrtm_pos.le hM_nn
  linarith

/-- Average norm upper bound for random partitions applied to a unit vector `c ∈ ℓ₂^m`:
splitting `c = c_bar • 1 + c₀` (`∑ r, c₀ r = 0`) and applying `2`-concavity gives
`𝔼_ω [‖∑ r, c r • y_ω r‖] ≤ 4325 * K / √m`. -/
private lemma avg_norm_partition_lincomb_le
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (A : Finset ℕ) (b : ℕ → 𝕜)
    {m : ℕ} (hm : 1 ≤ m) (c : EuclideanSpace 𝕜 (Fin m)) (hc : ‖c‖ ≤ 1) :
    let y_ω (ω : A → Fin m) (r : Fin m) : TsirelsonSpace 𝕜 :=
      ∑ i ∈ Finset.univ.filter (fun i : A ↦ ω i = r), b i.val • u i.val
    (∑ ω : A → Fin m, ‖∑ r : Fin m, c.ofLp r • y_ω ω r‖) / (Fintype.card (A → Fin m) : ℝ) ≤
      4325 * (u.nnNormProjBound : ℝ) * ‖∑ n ∈ A, b n • u n‖ / Real.sqrt (m : ℝ) := by
  classical
  intro y_ω
  set K : ℝ := (u.nnNormProjBound : ℝ)
  have hK1 : 1 ≤ K := one_le_nnnormProjBound_one u
  set y : TsirelsonSpace 𝕜 := ∑ n ∈ A, b n • u n
  set N : ℕ := Fintype.card (A → Fin m)
  have hN_pos_nat : 0 < N := by
    dsimp only [N]; rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_pos (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm_pos
  have hc_sq : ∑ r : Fin m, ‖c.ofLp r‖ ^ 2 ≤ 1 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg c) hc 2
    rwa [PiLp.norm_sq_eq_of_L2, one_pow] at h1
  let cBar : 𝕜 := ((m : 𝕜)⁻¹) * ∑ r : Fin m, c.ofLp r
  let c₀ (r : Fin m) : 𝕜 := c.ofLp r - cBar
  have hcBar_norm : ‖cBar‖ ≤ 1 / Real.sqrt (m : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ ↦ (1 : ℝ)) (fun r ↦ ‖c.ofLp r‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hsum_le : ∑ r : Fin m, ‖c.ofLp r‖ ≤ Real.sqrt (m : ℝ) :=
      Real.le_sqrt_of_sq_le (hcs.trans (by nlinarith))
    rw [norm_mul, norm_inv, RCLike.norm_natCast]
    calc (m : ℝ)⁻¹ * ‖∑ r : Fin m, c.ofLp r‖
        ≤ (m : ℝ)⁻¹ * ∑ r : Fin m, ‖c.ofLp r‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (m : ℝ)⁻¹ * Real.sqrt (m : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 / Real.sqrt (m : ℝ) := by
          field_simp [hm_pos.ne', hrtm_pos.ne']
          exact Real.sq_sqrt hm_pos.le
  have hc0_sum : ∑ r : Fin m, c₀ r = 0 := by
    have hm_ne : (m : 𝕜) ≠ 0 := by exact_mod_cast hm_pos.ne'
    simp only [c₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, cBar, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul, sub_self]
  have hc0_sq : ∑ r : Fin m, ‖c₀ r‖ ^ 2 ≤ 1 := by
    have hEq : ∑ r : Fin m, ‖c.ofLp r‖ ^ 2 =
        ∑ r : Fin m, ‖c₀ r‖ ^ 2 + (m : ℝ) * ‖cBar‖ ^ 2 := by
      have hstep (r : Fin m) : ‖c.ofLp r‖ ^ 2 =
          ‖c₀ r‖ ^ 2 + ‖cBar‖ ^ 2 + 2 * RCLike.re (c₀ r * starRingEnd 𝕜 cBar) := by
        have hdecomp : c.ofLp r = c₀ r + cBar := by simp [c₀]
        rw [hdecomp, norm_add_sq (𝕜 := 𝕜)]
        have hip : RCLike.re ⟪c₀ r, cBar⟫_𝕜 = RCLike.re (c₀ r * starRingEnd 𝕜 cBar) := by
          rw [RCLike.inner_apply, ← RCLike.conj_re (cBar * starRingEnd 𝕜 (c₀ r)), map_mul,
            starRingEnd_self_apply, mul_comm]
        rw [hip]; ring
      simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← map_sum, ← Finset.sum_mul, hc0_sum, zero_mul, map_zero,
        mul_zero, add_zero]
    nlinarith [sq_nonneg ‖cBar‖]
  -- Rewrite `∑ r, c r • y_ω ω r = cBar • y + ∑ i : A, (c₀ (ω i) * b i.1) • u i.1`.
  let z₀ (ω : A → Fin m) : TsirelsonSpace 𝕜 := ∑ i : A, (c₀ (ω i) * b i.val) • u i.val
  have hdecomp_ω (ω : A → Fin m) :
      ∑ r : Fin m, c.ofLp r • y_ω ω r = cBar • y + z₀ ω := by
    have h1 : ∑ r : Fin m, c.ofLp r • y_ω ω r = ∑ i : A, (c.ofLp (ω i) * b i.val) • u i.val := by
      simp only [y_ω, Finset.smul_sum, smul_smul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := ω) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.1 hi).2]
    have h2 : cBar • y = ∑ i : A, (cBar * b i.val) • u i.val := by
      dsimp only [y]
      rw [← Finset.sum_coe_sort A (fun n ↦ b n • u n), Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [← add_smul, ← add_mul]; simp [c₀]
  have htri_avg : (∑ ω : A → Fin m, ‖∑ r : Fin m, c.ofLp r • y_ω ω r‖) / (N : ℝ) ≤
      ‖y‖ / Real.sqrt (m : ℝ) + (∑ ω : A → Fin m, ‖z₀ ω‖) / (N : ℝ) := by
    have hsum_le : ∑ ω : A → Fin m, ‖∑ r : Fin m, c.ofLp r • y_ω ω r‖ ≤
        (N : ℝ) * (‖y‖ / Real.sqrt (m : ℝ)) + ∑ ω : A → Fin m, ‖z₀ ω‖ := by
      calc ∑ ω : A → Fin m, ‖∑ r : Fin m, c.ofLp r • y_ω ω r‖
          ≤ ∑ ω : A → Fin m, (‖cBar • y‖ + ‖z₀ ω‖) :=
            Finset.sum_le_sum fun ω _ ↦ by rw [hdecomp_ω ω]; exact norm_add_le _ _
        _ = (N : ℝ) * (‖cBar‖ * ‖y‖) + ∑ ω : A → Fin m, ‖z₀ ω‖ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              norm_smul]
        _ ≤ (N : ℝ) * (1 / Real.sqrt (m : ℝ) * ‖y‖) + ∑ ω : A → Fin m, ‖z₀ ω‖ :=
            add_le_add (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcBar_norm (norm_nonneg _)) hN_pos.le) le_rfl
        _ = (N : ℝ) * (‖y‖ / Real.sqrt (m : ℝ)) + ∑ ω : A → Fin m, ‖z₀ ω‖ := by ring
    rw [div_le_iff₀ hN_pos, add_mul, div_mul_cancel₀ _ hN_pos.ne', mul_comm _ (N : ℝ)]
    exact hsum_le
  -- Bound `(∑ ω, ‖z₀ ω‖) / N` via `2`-concavity (`sqrt_sum_norm_sq_le_two_concave`).
  let eFin : Fin N ≃ (A → Fin m) := (Fintype.equivFin (A → Fin m)).symm
  let zScaled (t : Fin N) : TsirelsonSpace 𝕜 := ((Real.sqrt (N : ℝ))⁻¹ : 𝕜) • z₀ (eFin t)
  have havg_le_l2 : (∑ ω : A → Fin m, ‖z₀ ω‖) / (N : ℝ) ≤
      Real.sqrt ((∑ ω : A → Fin m, ‖z₀ ω‖ ^ 2) / (N : ℝ)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (A → Fin m))
      (fun _ ↦ (1 : ℝ)) (fun ω ↦ ‖z₀ ω‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) hN_pos]
    calc (∑ ω : A → Fin m, ‖z₀ ω‖) ^ 2 * (N : ℝ)
        ≤ ((N : ℝ) * ∑ ω : A → Fin m, ‖z₀ ω‖ ^ 2) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hcs hN_pos.le
      _ = (∑ ω : A → Fin m, ‖z₀ ω‖ ^ 2) * (N : ℝ) ^ 2 := by ring
  have hconc := sqrt_sum_norm_sq_le_two_concave zScaled
  have hlhs_eq : Real.sqrt (∑ t : Fin N, ‖zScaled t‖ ^ 2) =
      Real.sqrt ((∑ ω : A → Fin m, ‖z₀ ω‖ ^ 2) / (N : ℝ)) := by
    congr 1
    rw [← Equiv.sum_comp eFin (fun ω ↦ ‖z₀ ω‖ ^ 2), div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (Real.sqrt_pos.2 hN_pos), mul_pow,
      inv_pow, Real.sq_sqrt hN_pos.le]
  -- Coordinate `ℓ²` variance identity using `∑ r, c₀ r = 0` and independence.
  have hcoord_sq (k : ℕ) :
      Real.sqrt (∑ t : Fin N, ‖zScaled t k‖ ^ 2) ≤
        (1 / Real.sqrt (m : ℝ)) * Real.sqrt (∑ n ∈ A, ‖b n * u n k‖ ^ 2) := by
    have hsq_eq : ∑ t : Fin N, ‖zScaled t k‖ ^ 2 = (∑ ω : A → Fin m, ‖z₀ ω k‖ ^ 2) / (N : ℝ) := by
      rw [← Equiv.sum_comp eFin (fun ω ↦ ‖z₀ ω k‖ ^ 2), div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [zScaled, TsirelsonConvexified.smul_apply, norm_mul, norm_inv,
        RCLike.norm_ofReal, abs_of_pos (Real.sqrt_pos.2 hN_pos), mul_pow, inv_pow,
        Real.sq_sqrt hN_pos.le]
    rw [hsq_eq, ← Real.sqrt_sq (by positivity : 0 ≤ 1 / Real.sqrt (m : ℝ)),
      ← Real.sqrt_mul (sq_nonneg _), div_pow, one_pow, Real.sq_sqrt hm_pos.le]
    refine Real.sqrt_le_sqrt ?_
    let w (i : A) : 𝕜 := b i.val * u i.val k
    have hz_k (ω : A → Fin m) : z₀ ω k = ∑ i : A, c₀ (ω i) * w i := by
      simp only [z₀, TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply, w]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hexp_k : ((∑ ω : A → Fin m, ‖z₀ ω k‖ ^ 2 : ℝ) : 𝕜) =
        ∑ i : A, ∑ j : A, (∑ ω : A → Fin m, c₀ (ω i) * starRingEnd 𝕜 (c₀ (ω j))) *
          (w i * starRingEnd 𝕜 (w j)) := by
      push_cast
      have hterm (ω : A → Fin m) : ((‖z₀ ω k‖ : 𝕜) ^ 2) =
          ∑ i : A, ∑ j : A, (c₀ (ω i) * starRingEnd 𝕜 (c₀ (ω j))) *
            (w i * starRingEnd 𝕜 (w j)) := by
        rw [← RCLike.mul_conj, hz_k ω, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul]; ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    have hoff {i j : A} (hij : i ≠ j) :
        ∑ ω : A → Fin m, c₀ (ω i) * starRingEnd 𝕜 (c₀ (ω j)) = 0 := by
      let e : Fin m × (A → Fin m) ≃ Fin m × (A → Fin m) :=
        { toFun := fun p ↦ (p.1, Function.update p.2 i (shiftFin hm p.1 (p.2 i)))
          invFun := fun p ↦ (p.1, Function.update p.2 i ((shiftFin hm p.1).symm (p.2 i)))
          left_inv := fun p ↦ Prod.ext rfl (by
            ext l; by_cases hl : l = i <;> simp [hl])
          right_inv := fun p ↦ Prod.ext rfl (by
            ext l; by_cases hl : l = i <;> simp [hl]) }
      have hm_ne : (m : 𝕜) ≠ 0 := by exact_mod_cast hm_pos.ne'
      have hmul : (m : 𝕜) * ∑ ω : A → Fin m, c₀ (ω i) * starRingEnd 𝕜 (c₀ (ω j)) = 0 := by
        calc (m : 𝕜) * ∑ ω : A → Fin m, c₀ (ω i) * starRingEnd 𝕜 (c₀ (ω j))
            = ∑ p : Fin m × (A → Fin m), c₀ (p.2 i) * starRingEnd 𝕜 (c₀ (p.2 j)) := by
              symm
              rw [Fintype.sum_prod_type]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ∑ p : Fin m × (A → Fin m),
                c₀ ((e p).2 i) * starRingEnd 𝕜 (c₀ ((e p).2 j)) := (Equiv.sum_comp e _).symm
          _ = ∑ ω : A → Fin m, (∑ r : Fin m, c₀ (shiftFin hm r (ω i))) *
                starRingEnd 𝕜 (c₀ (ω j)) := by
              rw [Fintype.sum_prod_type_right]
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun r _ ↦ by
                simp [e, Function.update_of_ne hij.symm]
          _ = 0 := Finset.sum_eq_zero fun ω _ ↦ by
              have hshift : ∑ r : Fin m, c₀ (shiftFin hm r (ω i)) = ∑ r : Fin m, c₀ r := by
                have hcomm (r : Fin m) : shiftFin hm r (ω i) = shiftFin hm (ω i) r :=
                  Fin.ext (by simp [shiftFin, Nat.add_comm])
                calc ∑ r : Fin m, c₀ (shiftFin hm r (ω i))
                    = ∑ r : Fin m, c₀ (shiftFin hm (ω i) r) :=
                      Finset.sum_congr rfl fun r _ ↦ by rw [hcomm r]
                  _ = ∑ r : Fin m, c₀ r := Equiv.sum_comp (shiftFin hm (ω i)) c₀
              rw [hshift, hc0_sum, zero_mul]
      exact (mul_eq_zero.1 hmul).resolve_left hm_ne
    have hdiag (i : A) :
        ∑ ω : A → Fin m, c₀ (ω i) * starRingEnd 𝕜 (c₀ (ω i)) =
          ((N : 𝕜) / (m : 𝕜)) * ∑ r : Fin m, ((‖c₀ r‖ ^ 2 : ℝ) : 𝕜) := by
      have hm_ne : (m : 𝕜) ≠ 0 := by exact_mod_cast hm_pos.ne'
      let e : Fin m × (A → Fin m) ≃ Fin m × (A → Fin m) :=
        { toFun := fun p ↦ (p.1, Function.update p.2 i (shiftFin hm p.1 (p.2 i)))
          invFun := fun p ↦ (p.1, Function.update p.2 i ((shiftFin hm p.1).symm (p.2 i)))
          left_inv := fun p ↦ Prod.ext rfl (by ext l; by_cases hl : l = i <;> simp [hl])
          right_inv := fun p ↦ Prod.ext rfl (by ext l; by_cases hl : l = i <;> simp [hl]) }
      have hmul : (m : 𝕜) * ∑ ω : A → Fin m, c₀ (ω i) * starRingEnd 𝕜 (c₀ (ω i)) =
          (N : 𝕜) * ∑ r : Fin m, ((‖c₀ r‖ ^ 2 : ℝ) : 𝕜) := by
        calc (m : 𝕜) * ∑ ω : A → Fin m, c₀ (ω i) * starRingEnd 𝕜 (c₀ (ω i))
            = ∑ p : Fin m × (A → Fin m), c₀ (p.2 i) * starRingEnd 𝕜 (c₀ (p.2 i)) := by
              symm
              rw [Fintype.sum_prod_type]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ∑ p : Fin m × (A → Fin m),
                c₀ ((e p).2 i) * starRingEnd 𝕜 (c₀ ((e p).2 i)) := (Equiv.sum_comp e _).symm
          _ = ∑ ω : A → Fin m, ∑ r : Fin m,
                c₀ (shiftFin hm r (ω i)) * starRingEnd 𝕜 (c₀ (shiftFin hm r (ω i))) := by
              rw [Fintype.sum_prod_type_right]
              exact Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun r _ ↦ by simp [e]
          _ = ∑ _ω : A → Fin m, ∑ r : Fin m, ((‖c₀ r‖ ^ 2 : ℝ) : 𝕜) :=
              Finset.sum_congr rfl fun ω _ ↦ by
                have hcomm (r : Fin m) : shiftFin hm r (ω i) = shiftFin hm (ω i) r :=
                  Fin.ext (by simp [shiftFin, Nat.add_comm])
                have hsh := Equiv.sum_comp (shiftFin hm (ω i))
                  (fun r ↦ c₀ r * starRingEnd 𝕜 (c₀ r))
                calc ∑ r : Fin m,
                      c₀ (shiftFin hm r (ω i)) * starRingEnd 𝕜 (c₀ (shiftFin hm r (ω i)))
                    = ∑ r : Fin m,
                      c₀ (shiftFin hm (ω i) r) * starRingEnd 𝕜 (c₀ (shiftFin hm (ω i) r)) :=
                      Finset.sum_congr rfl fun r _ ↦ by rw [hcomm r]
                  _ = ∑ r : Fin m, c₀ r * starRingEnd 𝕜 (c₀ r) := hsh
                  _ = ∑ r : Fin m, ((‖c₀ r‖ ^ 2 : ℝ) : 𝕜) :=
                      Finset.sum_congr rfl fun r _ ↦ by rw [RCLike.mul_conj, ← RCLike.ofReal_pow]
          _ = (N : 𝕜) * ∑ r : Fin m, ((‖c₀ r‖ ^ 2 : ℝ) : 𝕜) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hm_ne, mul_comm]; exact hmul
    have hsum_exact : ∑ ω : A → Fin m, ‖z₀ ω k‖ ^ 2 =
        ((N : ℝ) / (m : ℝ)) * (∑ r : Fin m, ‖c₀ r‖ ^ 2) * ∑ i : A, ‖w i‖ ^ 2 := by
      have hK : ((∑ ω : A → Fin m, ‖z₀ ω k‖ ^ 2 : ℝ) : 𝕜) =
          ((((N : ℝ) / (m : ℝ)) * (∑ r : Fin m, ‖c₀ r‖ ^ 2) * ∑ i : A, ‖w i‖ ^ 2 : ℝ) : 𝕜) := by
        rw [hexp_k]
        have h1 : ∀ i : A, ∑ j : A, (∑ ω : A → Fin m, c₀ (ω i) * starRingEnd 𝕜 (c₀ (ω j))) *
              (w i * starRingEnd 𝕜 (w j)) =
            (((N : 𝕜) / (m : 𝕜)) * ∑ r : Fin m, ((‖c₀ r‖ ^ 2 : ℝ) : 𝕜)) *
              ((‖w i‖ ^ 2 : ℝ) : 𝕜) := fun i ↦ by
          rw [Finset.sum_eq_single i]
          · rw [hdiag i, RCLike.mul_conj, ← RCLike.ofReal_pow]
          · intro j _ hji; rw [hoff hji.symm, zero_mul]
          · intro h; exact absurd (Finset.mem_univ i) h
        simp_rw [h1, ← Finset.mul_sum]; push_cast; ring
      exact RCLike.ofReal_injective hK
    rw [hsum_exact, ← Finset.sum_coe_sort A (fun n ↦ ‖b n * u n k‖ ^ 2)]
    have hdiv : ((N : ℝ) / (m : ℝ)) * (∑ r : Fin m, ‖c₀ r‖ ^ 2) * (∑ i : A, ‖w i‖ ^ 2) / (N : ℝ) =
        (1 / (m : ℝ)) * (∑ r : Fin m, ‖c₀ r‖ ^ 2) * (∑ i : A, ‖w i‖ ^ 2) := by
      field_simp [hN_pos.ne', hm_pos.ne']
    rw [hdiv]
    have hnn : 0 ≤ ∑ i : A, ‖w i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : (1 / (m : ℝ)) * (∑ r : Fin m, ‖c₀ r‖ ^ 2) ≤ 1 / (m : ℝ) := by
      calc (1 / (m : ℝ)) * (∑ r : Fin m, ‖c₀ r‖ ^ 2) ≤ (1 / (m : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hc0_sq (by positivity)
        _ = 1 / (m : ℝ) := mul_one _
    exact mul_le_mul_of_nonneg_right h1 hnn
  have hconc_le : Real.sqrt ((∑ ω : A → Fin m, ‖z₀ ω‖ ^ 2) / (N : ℝ)) ≤
      4324 * K * ‖y‖ / Real.sqrt (m : ℝ) := by
    rw [← hlhs_eq]
    refine hconc.trans ?_
    have hsq_fin : tENorm (fun k ↦ Real.sqrt (∑ n ∈ A, ‖b n * u n k‖ ^ 2)) < ⊤ := by
      have hle2 : tENorm (fun k ↦ Real.sqrt (∑ n ∈ A, ‖b n * u n k‖ ^ 2)) ≤
          ∑ n ∈ A, ENNReal.ofReal ‖b n‖ * tENorm (fun k ↦ ‖u n k‖) := by
        have hpt2 (k : ℕ) : |Real.sqrt (∑ n ∈ A, ‖b n * u n k‖ ^ 2)| ≤
            |∑ n ∈ A, ‖b n‖ * ‖u n k‖| := by
          rw [abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
          have h1 : ∀ n ∈ A, ‖b n * u n k‖ ^ 2 ≤
              (‖b n‖ * ‖u n k‖) * ∑ m ∈ A, ‖b m‖ * ‖u m k‖ := fun n hn ↦ by
            rw [norm_mul, sq]
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun m ↦ ‖b m‖ * ‖u m k‖)
                (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hn)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          exact (Finset.sum_le_sum h1).trans_eq (by rw [← Finset.sum_mul, sq])
        refine (tENorm_mono hpt2).trans ((tENorm_finset_sum_le A (fun n k ↦ ‖b n‖ * ‖u n k‖)).trans
          (Finset.sum_le_sum fun n _ ↦ ?_))
        change tENorm (‖b n‖ • fun k ↦ ‖u n k‖) ≤ _
        rw [show tENorm (‖b n‖ • fun k ↦ ‖u n k‖) = ‖‖b n‖‖ₑ * tENorm (fun k ↦ ‖u n k‖) from
          convexENorm_smul (p := 1) _ _, ← ofReal_norm, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _)]
      exact lt_of_le_of_lt hle2 (ENNReal.sum_lt_top.2 fun n _ ↦
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tENorm_norm_lt_top_one (u n)))
    have htNorm_le : tNorm (fun k ↦ Real.sqrt (∑ t : Fin N, ‖zScaled t k‖ ^ 2)) ≤
        (1 / Real.sqrt (m : ℝ)) * tNorm (fun k ↦ Real.sqrt (∑ n ∈ A, ‖b n * u n k‖ ^ 2)) := by
      have hsc_fin : tENorm ((1 / Real.sqrt (m : ℝ)) •
          fun k ↦ Real.sqrt (∑ n ∈ A, ‖b n * u n k‖ ^ 2)) < ⊤ := by
        rw [show tENorm ((1 / Real.sqrt (m : ℝ)) • _) = ‖1 / Real.sqrt (m : ℝ)‖ₑ * tENorm _ from
          convexENorm_smul (p := 1) _ _]
        exact ENNReal.mul_lt_top eNorm_lt_top hsq_fin
      have hle := ENNReal.toReal_mono hsc_fin.ne (tENorm_mono fun k ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Pi.smul_apply, smul_eq_mul,
          abs_of_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))]
        exact hcoord_sq k)
      change tNorm _ ≤ tNorm ((1 / Real.sqrt (m : ℝ)) • _) at hle
      rwa [tNorm_smul, abs_of_pos (div_pos one_pos hrtm_pos)] at hle
    calc 1081 * tNorm (fun k ↦ Real.sqrt (∑ t : Fin N, ‖zScaled t k‖ ^ 2))
        ≤ 1081 * ((1 / Real.sqrt (m : ℝ)) *
            tNorm (fun k ↦ Real.sqrt (∑ n ∈ A, ‖b n * u n k‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left htNorm_le (by norm_num)
      _ ≤ 1081 * ((1 / Real.sqrt (m : ℝ)) * (4 * K * ‖y‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (tNorm_sqFunc_le_one u A b) (by positivity)) (by norm_num)
      _ = 4324 * K * ‖y‖ / Real.sqrt (m : ℝ) := by ring
  have h1 : ‖y‖ / Real.sqrt (m : ℝ) + 4324 * K * ‖y‖ / Real.sqrt (m : ℝ) ≤
      4325 * K * ‖y‖ / Real.sqrt (m : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg y]) hrtm_pos.le
  linarith [havg_le_l2.trans hconc_le]

/-- **Generalized Truncated Lattice Maximum (`LM_Q`)**: for any normalized unconditional basis `u`
of `TsirelsonSpace 𝕜`, there exists `C_lm > 0` such that whenever `Q` captures at least `1 / 4` of
the real-part biorthogonal mass for every `n ∈ A`,
`‖∑ n ∈ A, a n • u n‖ ≤ C_lm * tNorm (latticeMaxFun A a u Q)`. -/
theorem norm_le_latticeMax_trunc
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (hu : u.IsNormalized) :
    ∃ C_lm > 0, ∀ (A : Finset ℕ) (a : ℕ → 𝕜) (Q : ℕ → ℕ → Prop) [∀ n j, Decidable (Q n j)],
      (∀ n ∈ A, (1 / 4 : ℝ) ≤ ∑' j, if Q n j then biorthRe u n j else 0) →
        ‖∑ n ∈ A, a n • u n‖ ≤ C_lm * tNorm (latticeMaxFun A a u Q) := by
  classical
  obtain ⟨C_wl1, hCwl1_pos, hwl1⟩ := sum_norm_sq_le_max_mul_norm u hu
  set K : ℝ := (u.nnNormProjBound : ℝ)
  have hK1 : 1 ≤ K := one_le_nnnormProjBound_one u
  set c_low : ℝ := (1660416 * K ^ 2)⁻¹
  have hclow_pos : 0 < c_low := by positivity
  set C_upp : ℝ := 4325 * K
  have hCupp_pos : 0 < C_upp := by positivity
  set C_ae : ℝ := max (8 * C_upp / c_low) (4324 * K ^ 2)
  have hCae1 : 1 ≤ C_ae := le_trans (by nlinarith : (1 : ℝ) ≤ 4324 * K ^ 2) (le_max_right _ _)
  obtain ⟨m, hm1, hno_l2⟩ := not_complemented_l2_tsirelson (𝕜 := 𝕜) hCae1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm_pos
  obtain ⟨Snet, hSnet_ball, hSnet_card, hSnet_cov⟩ := exists_half_net_euclidean (𝕜 := 𝕜) hm1
  -- Pick `C_lm` large enough that `δ = C_lm⁻¹` makes both concentration probabilities `< 1 / 2`.
  set τ₁ : ℝ := c_low / (2 * Real.sqrt (m : ℝ))
  set τ₂ : ℝ := C_upp / Real.sqrt (m : ℝ)
  have hτ1_pos : 0 < τ₁ := by positivity
  have hτ2_pos : 0 < τ₂ := by positivity
  set M_net : ℝ := (((8 * m) ^ 2) ^ m : ℝ) + 1
  have hMnet_pos : 0 < M_net := by positivity
  set R₁ : ℝ := 34592 * K * Real.sqrt (m : ℝ) + 1
  set R₂ : ℝ := (2 * K * C_wl1 * (Real.log (2 * (m : ℝ)) + 1)) / τ₁ ^ 2 + 1
  set R₃ : ℝ := (8 * K * C_wl1 * (Real.log (2 * M_net) + 1)) / τ₂ ^ 2 + 1
  let C_lm : ℝ := max (max R₁ R₂) R₃
  have hClm_pos : 0 < C_lm := lt_of_lt_of_le (by positivity : 0 < R₁)
    ((le_max_left R₁ R₂).trans (le_max_left _ _))
  refine ⟨C_lm, hClm_pos, fun A a Q _ hQ ↦ ?_⟩
  set x : TsirelsonSpace 𝕜 := ∑ n ∈ A, a n • u n
  by_contra hlt
  push Not at hlt
  have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt
    (mul_nonneg hClm_pos.le ENNReal.toReal_nonneg) hlt
  -- Normalize `y = ‖x‖⁻¹ • x` (`‖y‖ = 1`) and `δ = tNorm L_lat < C_lm⁻¹`.
  let b (n : ℕ) : 𝕜 := ((‖x‖ : 𝕜)⁻¹) * a n
  let y : TsirelsonSpace 𝕜 := ∑ n ∈ A, b n • u n
  have hy_eq : y = ((‖x‖ : 𝕜)⁻¹) • x := by
    simp only [y, x, b, Finset.smul_sum, smul_smul]
  have hy_norm : ‖y‖ = 1 := by
    rw [hy_eq, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos,
      inv_mul_cancel₀ hx_pos.ne']
  set L_lat : ℕ → ℝ := latticeMaxFun A b u Q
  have hLlat_eq : L_lat = ‖x‖⁻¹ • latticeMaxFun A a u Q := by
    ext j; simp only [L_lat, latticeMaxFun_eq, Pi.smul_apply, smul_eq_mul, b]
    have hinv_nn : (‖x‖⁻¹ : ℝ) = ((‖x‖₊⁻¹ : ℝ≥0) : ℝ) := by simp
    rw [hinv_nn, ← NNReal.coe_mul]
    congr 1
    have hnorm_b (n : ℕ) : ‖((‖x‖ : 𝕜)⁻¹) * a n‖₊ = ‖x‖₊⁻¹ * ‖a n‖₊ := by
      apply NNReal.eq
      simp only [coe_nnNorm, NNReal.coe_mul, NNReal.coe_inv, norm_mul, norm_inv,
        RCLike.norm_ofReal, abs_of_pos hx_pos]
    apply le_antisymm
    · refine Finset.sup_le fun n hn ↦ ?_
      by_cases hqj : Q n j
      · have hle : (if Q n j then ‖a n‖₊ * ‖u n j‖₊ else 0) ≤
            A.sup (fun m ↦ if Q m j then ‖a m‖₊ * ‖u m j‖₊ else 0) :=
          Finset.le_sup (f := fun m ↦ if Q m j then ‖a m‖₊ * ‖u m j‖₊ else 0) hn
        simp only [hqj, ↓reduceIte] at hle ⊢
        rw [hnorm_b n, mul_assoc]
        exact mul_le_mul_right hle _
      · simp [hqj]
    · by_cases hA : A.Nonempty
      · obtain ⟨n, hn, hmax⟩ := Finset.exists_mem_eq_sup A hA
          (fun m ↦ if Q m j then ‖a m‖₊ * ‖u m j‖₊ else 0)
        rw [hmax]
        by_cases hqj : Q n j
        · simp only [hqj, ↓reduceIte]
          have hle : (if Q n j then ‖((‖x‖ : 𝕜)⁻¹) * a n‖₊ * ‖u n j‖₊ else 0) ≤
              A.sup (fun m ↦ if Q m j then ‖((‖x‖ : 𝕜)⁻¹) * a m‖₊ * ‖u m j‖₊ else 0) :=
            Finset.le_sup
              (f := fun m ↦ if Q m j then ‖((‖x‖ : 𝕜)⁻¹) * a m‖₊ * ‖u m j‖₊ else 0) hn
          simp only [hqj, ↓reduceIte, hnorm_b n, mul_assoc] at hle
          exact hle
        · simp [hqj]
      · rw [Finset.not_nonempty_iff_eq_empty.1 hA]; simp
  set δ : ℝ := tNorm L_lat
  have hδ_nn : 0 ≤ δ := ENNReal.toReal_nonneg
  have hδ_lt : δ < C_lm⁻¹ := by
    have h1 : δ = ‖x‖⁻¹ * tNorm (latticeMaxFun A a u Q) := by
      dsimp only [δ]; rw [hLlat_eq, tNorm_smul, abs_of_pos (inv_pos.2 hx_pos)]
    rw [h1, inv_mul_lt_iff₀ hx_pos, lt_mul_inv_iff₀ hClm_pos, mul_comm]
    exact hlt
  -- Step 1: Individual coefficient bound `‖b n‖ ≤ 4 * K * δ` and `ℓ²` bound via `(W-ℓ₁)`.
  have hb_le (n : ℕ) (hn : n ∈ A) : ‖b n‖ ≤ 4 * K * δ := by
    let wFun (j : ℕ) : 𝕜 := if Q n j then b n * u n j else 0
    have hw_enorm : convexENorm 1 wFun ≤ ENNReal.ofReal δ := by
      have h1 : convexENorm 1 wFun = tENorm (fun j ↦ ‖wFun j‖) := by
        have h := convexENorm_rpow_eq_one (p := 1) wFun
        simpa only [ENNReal.rpow_one, Real.rpow_one] using h
      rw [h1]
      have hfin : tENorm L_lat < ⊤ := tENorm_latticeMaxFun_lt_top A b u Q
      dsimp only [δ]; rw [tNorm_def, ENNReal.ofReal_toReal hfin.ne]
      exact tENorm_mono fun j ↦ by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (latticeMaxFun_nonneg A b u Q j)]
        dsimp only [wFun]; split_ifs with hqj
        · rw [norm_mul]; exact mul_norm_le_latticeMaxFun hn hqj
        · rw [norm_zero]; exact latticeMaxFun_nonneg A b u Q j
    let w : TsirelsonSpace 𝕜 := ⟨wFun, lt_of_le_of_lt hw_enorm ENNReal.ofReal_lt_top⟩
    have hw_norm : ‖w‖ ≤ δ := by
      rw [TsirelsonConvexified.norm_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hw_enorm).trans_eq
        (ENNReal.toReal_ofReal hδ_nn)
    have hcoord_w : HasSum (fun j ↦ if Q n j then
        b n * (u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j)) else 0) (u.coord n w) := by
      have hexp := (TsirelsonConvexified.unconditionalBasis 𝕜 1).expansion w
      have hmap := hexp.map (u.coord n) (u.coord n).continuous
      refine hmap.congr_fun fun j ↦ ?_
      simp only [Function.comp_apply, TsirelsonConvexified.unconditionalBasis_coord,
        TsirelsonConvexified.unconditionalBasis_apply, TsirelsonConvexified.coordCLM_apply,
        map_smul, smul_eq_mul]
      change _ = wFun j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j)
      dsimp only [wFun]; split_ifs <;> ring
    have hsum_Q : HasSum (fun j ↦ if Q n j then
        u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j) else 0)
        (∑' j, if Q n j then u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j) else 0) := by
      have hsumm : Summable (fun j ↦ if Q n j then
          u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j) else 0) :=
        Summable.of_norm_bounded (summable_biorthWeight1_row u hu n) fun j ↦ by
          split_ifs
          · simp [biorthWeight1_eq, norm_mul]
          · simp
      exact hsumm.hasSum
    have hval : u.coord n w = b n *
        ∑' j, if Q n j then u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j) else 0 := by
      have hmul := hsum_Q.mul_left (b n)
      have hcongr : (fun j ↦ b n * if Q n j then
          u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j) else 0) =
          fun j ↦ if Q n j then
            b n * (u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j)) else 0 := by
        ext j; split_ifs <;> ring
      rw [hcongr] at hmul
      exact hcoord_w.unique hmul
    have hre_ge : (1 / 4 : ℝ) ≤ RCLike.re (∑' j, if Q n j then
        u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j) else 0) := by
      have hre := hsum_Q.map RCLike.reCLM RCLike.reCLM.continuous
      rw [RCLike.reCLM_apply] at hre
      have hcongr : (fun j ↦ RCLike.re (if Q n j then
          u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j) else 0)) =
          fun j ↦ if Q n j then biorthRe u n j else 0 := by
        ext j; split_ifs <;> simp [biorthRe_eq]
      have hEq : RCLike.re (∑' j, if Q n j then
          u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j) else 0) =
          ∑' j, if Q n j then biorthRe u n j else 0 := by
        rw [← hcongr]; exact (hre.tsum_eq).symm
      rw [hEq]; exact hQ n hn
    have hnorm_ge : (1 / 4 : ℝ) ≤ ‖∑' j, if Q n j then
        u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j) else 0‖ :=
      hre_ge.trans ((le_abs_self _).trans (RCLike.abs_re_le_norm _))
    have h1 : (1 / 4 : ℝ) * ‖b n‖ ≤ K * δ := by
      calc (1 / 4 : ℝ) * ‖b n‖
          = ‖b n‖ * (1 / 4 : ℝ) := mul_comm _ _
        _ ≤ ‖b n‖ * ‖∑' j, if Q n j then
              u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j) else 0‖ :=
            mul_le_mul_of_nonneg_left hnorm_ge (norm_nonneg _)
        _ = ‖u.coord n w‖ := by rw [hval]; exact (norm_mul (b n) _).symm
        _ ≤ K * ‖w‖ := ((u.coord n).le_opNorm w).trans
            (mul_le_mul_of_nonneg_right (norm_coord_le_one u hu n) (norm_nonneg _))
        _ ≤ K * δ := mul_le_mul_of_nonneg_left hw_norm (by positivity)
    linarith
  have hV_le : ∑ i : A, ‖b i.val‖ ^ 2 ≤ 4 * K * C_wl1 * δ := by
    rw [Finset.sum_coe_sort A (fun n ↦ ‖b n‖ ^ 2)]
    have h := hwl1 A b (by positivity : 0 ≤ 4 * K * δ) hb_le
    rw [show ∑ n ∈ A, b n • u n = y from rfl, hy_norm, mul_one] at h
    linarith
  have hV_pos : 0 < ∑ i : A, ‖b i.val‖ ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : ∑ i : A, ‖b i.val‖ ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hall : ∀ i : A, b i.val = 0 := fun i ↦ by
      have hsq0 : ‖b i.val‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1 h0 i (Finset.mem_univ i)
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
    have hy0 : y = 0 := Finset.sum_eq_zero fun n hn ↦ by simp [hall ⟨n, hn⟩]
    rw [hy0, norm_zero] at hy_norm; norm_num at hy_norm
  -- Step 2: Average lower bound `𝔼_ω [‖y_ω r‖] ≥ c_low / √m` for every `r : Fin m`.
  let y_ω (ω : A → Fin m) (r : Fin m) : TsirelsonSpace 𝕜 :=
    ∑ i ∈ Finset.univ.filter (fun i : A ↦ ω i = r), b i.val • u i.val
  set N : ℕ := Fintype.card (A → Fin m)
  have hN_pos_nat : 0 < N := by
    dsimp only [N]; rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_pos (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  have havg_low0 : c_low / Real.sqrt (m : ℝ) ≤
      (∑ ω : A → Fin m, ‖y_ω ω ⟨0, hm1⟩‖) / (N : ℝ) := by
    set S_Q : ℕ → ℝ := fun j ↦ Real.sqrt (∑ n ∈ A, if Q n j then ‖b n * u n j‖ ^ 2 else 0)
    have hlb : (17296 * K)⁻¹ ≤ tNorm S_Q := by
      have h := norm_le_tNorm_sqFunc_trunc_one u hu A b Q hQ
      rw [show ∑ n ∈ A, b n • u n = y from rfl, hy_norm] at h
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    let W_fun (ω : A → Fin m) (j : ℕ) : ℝ :=
      Real.sqrt (∑ i : A,
        if ω i = ⟨0, hm1⟩ then (if Q i.val j then ‖b i.val * u i.val j‖ else 0) ^ 2 else 0)
    have hpt (j : ℕ) : S_Q j ≤
        12 * Real.sqrt (m : ℝ) * ((∑ ω : A → Fin m, W_fun ω j) / (N : ℝ)) +
          Real.sqrt (m : ℝ) * L_lat j := by
      let v (n : ℕ) : ℝ := if Q n j then ‖b n * u n j‖ else 0
      have hv_nn (n : ℕ) (_ : n ∈ A) : 0 ≤ v n := by dsimp only [v]; split_ifs <;> positivity
      have hv_le (n : ℕ) (hn : n ∈ A) : v n ≤ L_lat j := by
        dsimp only [v]; split_ifs with hqj
        · rw [norm_mul]; exact mul_norm_le_latticeMaxFun hn hqj
        · exact latticeMaxFun_nonneg A b u Q j
      have hEq_SQ : S_Q j = Real.sqrt (∑ n ∈ A, (v n) ^ 2) := by
        dsimp only [S_Q]; congr 1; exact Finset.sum_congr rfl fun n _ ↦ by
          by_cases hqj : Q n j <;> simp [v, hqj]
      rw [hEq_SQ]
      exact avg_sqrt_subsample_ge hm1 v hv_nn (latticeMaxFun_nonneg A b u Q j) hv_le
    have hW_norm (ω : A → Fin m) :
        tENorm (W_fun ω) ≤ ENNReal.ofReal (4 * K * ‖y_ω ω ⟨0, hm1⟩‖) := by
      let A₀ : Finset ℕ := (Finset.univ.filter fun i : A ↦ ω i = ⟨0, hm1⟩).image Subtype.val
      have hA0_sum : ∑ n ∈ A₀, b n • u n = y_ω ω ⟨0, hm1⟩ := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      have hW_le (j : ℕ) : |W_fun ω j| ≤ |Real.sqrt (∑ n ∈ A₀, ‖b n * u n j‖ ^ 2)| := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h), Finset.sum_filter]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs
        · exact le_rfl
        · rw [zero_pow (by norm_num)]; exact sq_nonneg _
        · exact le_rfl
      have hfull_fin : tENorm (fun j ↦ Real.sqrt (∑ n ∈ A₀, ‖b n * u n j‖ ^ 2)) < ⊤ := by
        have hle2 : tENorm (fun j ↦ Real.sqrt (∑ n ∈ A₀, ‖b n * u n j‖ ^ 2)) ≤
            ∑ n ∈ A₀, ENNReal.ofReal ‖b n‖ * tENorm (fun j ↦ ‖u n j‖) := by
          have hpt2 (j : ℕ) : |Real.sqrt (∑ n ∈ A₀, ‖b n * u n j‖ ^ 2)| ≤
              |∑ n ∈ A₀, ‖b n‖ * ‖u n j‖| := by
            rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
            have h1 : ∀ n ∈ A₀, ‖b n * u n j‖ ^ 2 ≤
                (‖b n‖ * ‖u n j‖) * ∑ k ∈ A₀, ‖b k‖ * ‖u k j‖ := fun n hn ↦ by
              rw [norm_mul, sq]
              exact mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (f := fun k ↦ ‖b k‖ * ‖u k j‖)
                  (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hn)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            exact (Finset.sum_le_sum h1).trans_eq (by rw [← Finset.sum_mul, sq])
          refine (tENorm_mono hpt2).trans
            ((tENorm_finset_sum_le A₀ (fun n j ↦ ‖b n‖ * ‖u n j‖)).trans
            (Finset.sum_le_sum fun n _ ↦ ?_))
          change tENorm (‖b n‖ • fun j ↦ ‖u n j‖) ≤ _
          rw [show tENorm (‖b n‖ • fun j ↦ ‖u n j‖) =
              ‖‖b n‖‖ₑ * tENorm (fun j ↦ ‖u n j‖) from convexENorm_smul (p := 1) _ _,
            ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact lt_of_le_of_lt hle2 (ENNReal.sum_lt_top.2 fun n _ ↦
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tENorm_norm_lt_top_one (u n)))
      refine (tENorm_mono hW_le).trans ?_
      rw [← ENNReal.ofReal_toReal hfull_fin.ne]
      exact ENNReal.ofReal_le_ofReal (hA0_sum ▸ tNorm_sqFunc_le_one u A₀ b)
    have htNorm_SQ_le : tNorm S_Q ≤
        48 * K * Real.sqrt (m : ℝ) * ((∑ ω : A → Fin m, ‖y_ω ω ⟨0, hm1⟩‖) / (N : ℝ)) +
          Real.sqrt (m : ℝ) * δ := by
      have hLlat_fin : tENorm L_lat < ⊤ := tENorm_latticeMaxFun_lt_top A b u Q
      have henorm : tENorm S_Q ≤ ENNReal.ofReal
          (48 * K * Real.sqrt (m : ℝ) * ((∑ ω : A → Fin m, ‖y_ω ω ⟨0, hm1⟩‖) / (N : ℝ)) +
            Real.sqrt (m : ℝ) * δ) := by
        have h1 : tENorm S_Q ≤
            tENorm (((12 * Real.sqrt (m : ℝ) / (N : ℝ)) • fun j ↦ ∑ ω : A → Fin m, W_fun ω j) +
              (Real.sqrt (m : ℝ) • L_lat)) :=
          tENorm_mono fun j ↦ by
            rw [abs_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
              smul_eq_mul, smul_eq_mul]
            have hnn : 0 ≤ (12 * Real.sqrt (m : ℝ) / (N : ℝ)) * (∑ ω : A → Fin m, W_fun ω j) +
                Real.sqrt (m : ℝ) * L_lat j := add_nonneg
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _))
              (mul_nonneg hrtm_pos.le (latticeMaxFun_nonneg A b u Q j))
            rw [abs_of_nonneg hnn]
            exact (hpt j).trans_eq (by ring)
        refine (h1.trans (tENorm_add_le _ _)).trans ?_
        have hterm1 : tENorm ((12 * Real.sqrt (m : ℝ) / (N : ℝ)) •
              fun j ↦ ∑ ω : A → Fin m, W_fun ω j) ≤
            ENNReal.ofReal (48 * K * Real.sqrt (m : ℝ) *
              ((∑ ω : A → Fin m, ‖y_ω ω ⟨0, hm1⟩‖) / (N : ℝ))) := by
          rw [show tENorm ((12 * Real.sqrt (m : ℝ) / (N : ℝ)) • _) =
              ‖12 * Real.sqrt (m : ℝ) / (N : ℝ)‖ₑ * tENorm _ from convexENorm_smul (p := 1) _ _,
            ← ofReal_norm, Real.norm_eq_abs, abs_of_pos (by positivity)]
          refine (mul_le_mul_right ((tENorm_finset_sum_le Finset.univ W_fun).trans
            (Finset.sum_le_sum fun ω _ ↦ hW_norm ω)) _).trans_eq ?_
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← Finset.mul_sum,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        have hterm2 : tENorm (Real.sqrt (m : ℝ) • L_lat) =
            ENNReal.ofReal (Real.sqrt (m : ℝ) * δ) := by
          rw [show tENorm (Real.sqrt (m : ℝ) • L_lat) = ‖Real.sqrt (m : ℝ)‖ₑ * tENorm L_lat from
            convexENorm_smul (p := 1) _ _, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos hrtm_pos,
            ← ENNReal.ofReal_toReal hLlat_fin.ne, ← ENNReal.ofReal_mul hrtm_pos.le]
          rfl
        rw [hterm2, ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add_left hterm1 _
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    have hδ_R1 : Real.sqrt (m : ℝ) * δ ≤ (34592 * K)⁻¹ := by
      have hR1_le : R₁ ≤ C_lm := (le_max_left R₁ R₂).trans (le_max_left _ _)
      have h1 : 34592 * K * Real.sqrt (m : ℝ) < C_lm := by dsimp only [R₁] at hR1_le; linarith
      have h2 : δ < (34592 * K * Real.sqrt (m : ℝ))⁻¹ :=
        hδ_lt.trans (inv_strictAnti₀ (by positivity) h1)
      have h3 : Real.sqrt (m : ℝ) * δ < Real.sqrt (m : ℝ) * (34592 * K * Real.sqrt (m : ℝ))⁻¹ :=
        mul_lt_mul_of_pos_left h2 hrtm_pos
      have hEq : Real.sqrt (m : ℝ) * (34592 * K * Real.sqrt (m : ℝ))⁻¹ = (34592 * K)⁻¹ := by
        field_simp [hrtm_pos.ne', (by positivity : (34592 * K) ≠ 0)]
      linarith
    have hdiff : (34592 * K)⁻¹ ≤
        48 * K * Real.sqrt (m : ℝ) * ((∑ ω : A → Fin m, ‖y_ω ω ⟨0, hm1⟩‖) / (N : ℝ)) := by
      have hEq : (17296 * K)⁻¹ - (34592 * K)⁻¹ = (34592 * K)⁻¹ := by
        have hK0 : K ≠ 0 := by positivity
        field_simp [hK0]; ring
      linarith
    rw [div_le_iff₀ hrtm_pos]
    have hEq : c_low = (34592 * K)⁻¹ / (48 * K) := by
      dsimp only [c_low]; have hK0 : K ≠ 0 := by positivity
      field_simp [hK0]; ring
    rw [hEq, div_le_iff₀ (by positivity)]
    linarith
  have havg_low (r : Fin m) : c_low / Real.sqrt (m : ℝ) ≤
      (∑ ω : A → Fin m, ‖y_ω ω r‖) / (N : ℝ) := by
    let swap : (A → Fin m) ≃ (A → Fin m) :=
      { toFun := fun ω i ↦ shiftFin hm1 r (ω i)
        invFun := fun ω i ↦ (shiftFin hm1 r).symm (ω i)
        left_inv := fun ω ↦ by ext i; exact congrArg Fin.val ((shiftFin hm1 r).symm_apply_apply _)
        right_inv :=
            fun ω ↦ by ext i; exact congrArg Fin.val ((shiftFin hm1 r).apply_symm_apply _) }
    have hEq : ∑ ω : A → Fin m, ‖y_ω ω r‖ = ∑ ω : A → Fin m, ‖y_ω ω ⟨0, hm1⟩‖ := by
      rw [← Equiv.sum_comp swap (fun ω ↦ ‖y_ω ω r‖)]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      congr 1; simp only [y_ω, swap]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change shiftFin hm1 r (ω i) = r ↔ ω i = ⟨0, hm1⟩
      constructor
      · intro h
        have h0 : shiftFin hm1 r ⟨0, hm1⟩ = r :=
          Fin.ext (by simp [shiftFin, Nat.mod_eq_of_lt r.isLt])
        exact (shiftFin hm1 r).injective (h.trans h0.symm)
      · intro h; rw [h]; exact Fin.ext (by simp [shiftFin, Nat.mod_eq_of_lt r.isLt])
    rw [hEq]; exact havg_low0
  -- Step 3: McDiarmid union bound yields `ω₀` good for all `r : Fin m` and all `s ∈ Snet`.
  let badLow (r : Fin m) : Finset (A → Fin m) :=
    Finset.univ.filter fun ω ↦ ‖y_ω ω r‖ < c_low / (2 * Real.sqrt (m : ℝ))
  let badNet (s : EuclideanSpace 𝕜 (Fin m)) : Finset (A → Fin m) :=
    Finset.univ.filter fun ω ↦ 2 * C_upp / Real.sqrt (m : ℝ) < ‖∑ r : Fin m, s.ofLp r • y_ω ω r‖
  have hbadLow_le (r : Fin m) : ((badLow r).card : ℝ) / (N : ℝ) < 1 / (2 * (m : ℝ)) := by
    let f (ω : A → Fin m) : ℝ := -‖y_ω ω r‖
    have hdiff (ω : A → Fin m) (i : A) (r' : Fin m) :
        |f (Function.update ω i r') - f ω| ≤ ‖b i.val‖ := by
      have h1 : |f (Function.update ω i r') - f ω| =
          |‖y_ω (Function.update ω i r') r‖ - ‖y_ω ω r‖| := by
        dsimp only [f]; rw [show -‖y_ω (Function.update ω i r') r‖ - -‖y_ω ω r‖ =
          -(‖y_ω (Function.update ω i r') r‖ - ‖y_ω ω r‖) by ring, abs_neg]
      rw [h1]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have hsub : y_ω (Function.update ω i r') r - y_ω ω r =
          (if r' = r then b i.val • u i.val else 0) - (if ω i =
              r then b i.val • u i.val else 0) := by
        simp only [y_ω, Finset.sum_filter]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Function.update_of_ne hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsub]
      by_cases h1' : r' = r <;> by_cases h2' : ω i = r <;>
        simp [h1', h2', norm_smul, GeneralSchauderBasis.isNormalized_iff.1 hu i.val]
    have hmc := mcdiarmid_fin_pi A hm1 f (fun i ↦ ‖b i.val‖)
      (fun _ ↦ norm_nonneg _) hdiff hτ1_pos hV_pos
    dsimp only at hmc
    have hsub : badLow r ⊆ Finset.univ.filter (fun ω ↦ τ₁ < f ω - (∑ ω', f ω') / (N : ℝ)) := by
      intro ω hω
      have hlt' := (Finset.mem_filter.1 hω).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have havg_f : (∑ ω' : A → Fin m, f ω') / (N : ℝ) =
          -((∑ ω' : A → Fin m, ‖y_ω ω' r‖) / (N : ℝ)) := by
        simp only [f, Finset.sum_neg_distrib, neg_div]
      rw [havg_f]; dsimp only [f, τ₁]
      have hlow := havg_low r
      linarith [show c_low / Real.sqrt (m : ℝ) = 2 * (c_low / (2 * Real.sqrt (m : ℝ))) by ring]
    have hcard_le : ((badLow r).card : ℝ) / (N : ℝ) ≤
        Real.exp (-2 * τ₁ ^ 2 / ∑ i : A, ‖b i.val‖ ^ 2) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hN_pos.le).trans hmc
    have hexp_lt : Real.exp (-2 * τ₁ ^ 2 / ∑ i : A, ‖b i.val‖ ^ 2) < 1 / (2 * (m : ℝ)) := by
      have hR2_le : R₂ ≤ C_lm := (le_max_right R₁ R₂).trans (le_max_left _ _)
      have hlog_lt : Real.log (2 * (m : ℝ)) < 2 * τ₁ ^ 2 / ∑ i : A, ‖b i.val‖ ^ 2 := by
        have hδ_pos_or : ∑ i : A, ‖b i.val‖ ^ 2 < 4 * K * C_wl1 * C_lm⁻¹ :=
          lt_of_le_of_lt hV_le (mul_lt_mul_of_pos_left hδ_lt (by positivity))
        have h1 : (2 * K * C_wl1 * (Real.log (2 * (m : ℝ)) + 1)) / τ₁ ^ 2 < C_lm := by
          dsimp only [R₂] at hR2_le; linarith
        have h2 : Real.log (2 * (m : ℝ)) + 1 < 2 * τ₁ ^ 2 / (4 * K * C_wl1 * C_lm⁻¹) := by
          rw [lt_div_iff₀ (by positivity)]
          have h1' := (div_lt_iff₀ (by positivity : 0 < τ₁ ^ 2)).1 h1
          have hEq : (Real.log (2 * (m : ℝ)) + 1) * (4 * K * C_wl1 * C_lm⁻¹) =
              2 * (2 * K * C_wl1 * (Real.log (2 * (m : ℝ)) + 1)) * C_lm⁻¹ := by ring
          rw [hEq]
          have h3 := mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_left h1' two_pos) (inv_pos.2 hClm_pos)
          have hEq2 : 2 * (C_lm * τ₁ ^ 2) * C_lm⁻¹ = 2 * τ₁ ^ 2 := by field_simp [hClm_pos.ne']
          linarith
        have h3 : 2 * τ₁ ^ 2 / (4 * K * C_wl1 * C_lm⁻¹) ≤ 2 * τ₁ ^ 2 / ∑ i : A, ‖b i.val‖ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hV_pos hδ_pos_or.le
        linarith
      rw [show -2 * τ₁ ^ 2 / ∑ i : A, ‖b i.val‖ ^ 2 =
          -(2 * τ₁ ^ 2 / ∑ i : A, ‖b i.val‖ ^ 2) by ring,
        Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ)) (by
        have := Real.exp_lt_exp.2 hlog_lt
        rwa [Real.exp_log (by positivity : 0 < 2 * (m : ℝ))] at this)
    exact lt_of_le_of_lt hcard_le hexp_lt
  have hbadNet_le (s : EuclideanSpace 𝕜 (Fin m)) (hs : s ∈ Snet) :
      ((badNet s).card : ℝ) / (N : ℝ) < 1 / (2 * M_net) := by
    have hs_ball : ‖s‖ ≤ 1 := hSnet_ball s hs
    let g (ω : A → Fin m) : ℝ := ‖∑ r : Fin m, s.ofLp r • y_ω ω r‖
    have hg_eq (ω : A → Fin m) : g ω = ‖∑ i : A, (s.ofLp (ω i) * b i.val) • u i.val‖ := by
      dsimp only [g]; congr 1
      simp only [y_ω, Finset.smul_sum, smul_smul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := ω) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.1 hi).2]
    have hdiff (ω : A → Fin m) (i : A) (r' : Fin m) :
        |g (Function.update ω i r') - g ω| ≤ 2 * ‖b i.val‖ := by
      rw [hg_eq, hg_eq]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have hsub : (∑ j : A, (s.ofLp (Function.update ω i r' j) * b j.val) • u j.val) -
          (∑ j : A, (s.ofLp (ω j) * b j.val) • u j.val) =
          ((s.ofLp r' - s.ofLp (ω i)) * b i.val) • u i.val := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [sub_mul, sub_smul]
        · intro j _ hji; simp [Function.update_of_ne hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsub, norm_smul, norm_mul, GeneralSchauderBasis.isNormalized_iff.1 hu i.val, mul_one]
      have hsr : ‖s.ofLp r' - s.ofLp (ω i)‖ ≤ 2 := by
        have h1 : ‖s.ofLp r'‖ ≤ 1 := (PiLp.norm_apply_le s r').trans hs_ball
        have h2 : ‖s.ofLp (ω i)‖ ≤ 1 := (PiLp.norm_apply_le s (ω i)).trans hs_ball
        exact (norm_sub_le _ _).trans (by linarith)
      exact mul_le_mul_of_nonneg_right hsr (norm_nonneg _)
    have hV2_pos : 0 < ∑ i : A, (2 * ‖b i.val‖) ^ 2 := by
      have hEq : ∑ i : A, (2 * ‖b i.val‖) ^ 2 = 4 * ∑ i : A, ‖b i.val‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hEq]; positivity
    have hmc := mcdiarmid_fin_pi A hm1 g (fun i ↦ 2 * ‖b i.val‖)
      (fun _ ↦ by positivity) hdiff hτ2_pos hV2_pos
    dsimp only at hmc
    have havg_le := avg_norm_partition_lincomb_le u A b hm1 s hs_ball
    dsimp only at havg_le
    rw [show ∑ n ∈ A, b n • u n = y from rfl, hy_norm, mul_one] at havg_le
    have hsub : badNet s ⊆ Finset.univ.filter (fun ω ↦ τ₂ < g ω - (∑ ω', g ω') / (N : ℝ)) := by
      intro ω hω
      have hlt' := (Finset.mem_filter.1 hω).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      dsimp only [g, τ₂, C_upp] at hlt' havg_le ⊢
      linarith [show 2 * (4325 * K) / Real.sqrt (m : ℝ) =
        4325 * K / Real.sqrt (m : ℝ) + 4325 * K / Real.sqrt (m : ℝ) by ring]
    have hcard_le : ((badNet s).card : ℝ) / (N : ℝ) ≤
        Real.exp (-2 * τ₂ ^ 2 / ∑ i : A, (2 * ‖b i.val‖) ^ 2) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hN_pos.le).trans hmc
    have hexp_lt : Real.exp (-2 * τ₂ ^ 2 / ∑ i : A, (2 * ‖b i.val‖) ^ 2) < 1 / (2 * M_net) := by
      have hR3_le : R₃ ≤ C_lm := le_max_right _ _
      have hV2_eq : ∑ i : A, (2 * ‖b i.val‖) ^ 2 = 4 * ∑ i : A, ‖b i.val‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hV2_lt : ∑ i : A, (2 * ‖b i.val‖) ^ 2 < 16 * K * C_wl1 * C_lm⁻¹ := by
        rw [hV2_eq]
        have := lt_of_le_of_lt hV_le (mul_lt_mul_of_pos_left hδ_lt (by positivity))
        linarith
      have hlog_lt : Real.log (2 * M_net) < 2 * τ₂ ^ 2 / ∑ i : A, (2 * ‖b i.val‖) ^ 2 := by
        have h1 : (8 * K * C_wl1 * (Real.log (2 * M_net) + 1)) / τ₂ ^ 2 < C_lm := by
          dsimp only [R₃] at hR3_le; linarith
        have h2 : Real.log (2 * M_net) + 1 < 2 * τ₂ ^ 2 / (16 * K * C_wl1 * C_lm⁻¹) := by
          rw [lt_div_iff₀ (by positivity)]
          have h1' := (div_lt_iff₀ (by positivity : 0 < τ₂ ^ 2)).1 h1
          have hEq : (Real.log (2 * M_net) + 1) * (16 * K * C_wl1 * C_lm⁻¹) =
              2 * (8 * K * C_wl1 * (Real.log (2 * M_net) + 1)) * C_lm⁻¹ := by ring
          rw [hEq]
          have h3 := mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_left h1' two_pos) (inv_pos.2 hClm_pos)
          have hEq2 : 2 * (C_lm * τ₂ ^ 2) * C_lm⁻¹ = 2 * τ₂ ^ 2 := by field_simp [hClm_pos.ne']
          linarith
        have h3 : 2 * τ₂ ^ 2 / (16 * K * C_wl1 * C_lm⁻¹) ≤
            2 * τ₂ ^ 2 / ∑ i : A, (2 * ‖b i.val‖) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hV2_pos hV2_lt.le
        linarith
      rw [show -2 * τ₂ ^ 2 / ∑ i : A, (2 * ‖b i.val‖) ^ 2 =
          -(2 * τ₂ ^ 2 / ∑ i : A, (2 * ‖b i.val‖) ^ 2) by ring, Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by positivity : (0 : ℝ) < 2 * M_net) (by
        have := Real.exp_lt_exp.2 hlog_lt
        rwa [Real.exp_log (by positivity : 0 < 2 * M_net)] at this)
    exact lt_of_le_of_lt hcard_le hexp_lt
  let badAll : Finset (A → Fin m) :=
    (Finset.univ.biUnion badLow) ∪ (Snet.biUnion badNet)
  have hbadAll_lt : (badAll.card : ℝ) < (N : ℝ) := by
    have hcard_union : (badAll.card : ℝ) ≤
        ∑ r : Fin m, ((badLow r).card : ℝ) + ∑ s ∈ Snet, ((badNet s).card : ℝ) := by
      have h1 : badAll.card ≤ (Finset.univ.biUnion badLow).card + (Snet.biUnion badNet).card :=
        Finset.card_union_le _ _
      have h2 : (Finset.univ.biUnion badLow).card ≤ ∑ r : Fin m, (badLow r).card :=
        Finset.card_biUnion_le
      have h3 : (Snet.biUnion badNet).card ≤ ∑ s ∈ Snet, (badNet s).card :=
        Finset.card_biUnion_le
      have h4 : badAll.card ≤ ∑ r : Fin m, (badLow r).card + ∑ s ∈ Snet, (badNet s).card := by
        omega
      exact_mod_cast h4
    have hlow_sum : ∑ r : Fin m, ((badLow r).card : ℝ) < (N : ℝ) / 2 := by
      have h1 : ∑ r : Fin m, ((badLow r).card : ℝ) / (N : ℝ) < 1 / 2 := by
        calc ∑ r : Fin m, ((badLow r).card : ℝ) / (N : ℝ)
            < ∑ _r : Fin m, (1 / (2 * (m : ℝ))) :=
              Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm1⟩, Finset.mem_univ _⟩
                fun r _ ↦ hbadLow_le r
          _ = (m : ℝ) * (1 / (2 * (m : ℝ))) := by simp
          _ = 1 / 2 := by field_simp [hm_pos.ne']
      rw [← Finset.sum_div, div_lt_iff₀ hN_pos] at h1; linarith
    have hnet_sum : ∑ s ∈ Snet, ((badNet s).card : ℝ) ≤ (N : ℝ) / 2 := by
      have h1 : ∑ s ∈ Snet, ((badNet s).card : ℝ) / (N : ℝ) ≤ 1 / 2 := by
        calc ∑ s ∈ Snet, ((badNet s).card : ℝ) / (N : ℝ)
            ≤ ∑ _s ∈ Snet, (1 / (2 * M_net)) :=
              Finset.sum_le_sum fun s hs ↦ (hbadNet_le s hs).le
          _ = (Snet.card : ℝ) * (1 / (2 * M_net)) := by simp
          _ ≤ M_net * (1 / (2 * M_net)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hsc : (Snet.card : ℝ) ≤ (((8 * m) ^ 2) ^ m : ℝ) := by exact_mod_cast hSnet_card
              dsimp only [M_net]; linarith
          _ = 1 / 2 := by field_simp [hMnet_pos.ne']
      rw [← Finset.sum_div, div_le_iff₀ hN_pos] at h1; linarith
    linarith
  have hex_good : ∃ ω₀ : A → Fin m, ω₀ ∉ badAll := by
    by_contra hall; push Not at hall
    have huniv : Finset.univ ⊆ badAll := fun ω _ ↦ hall ω
    have hle : N ≤ badAll.card := by
      simpa only [N, Finset.card_univ] using Finset.card_le_card huniv
    have hle_r : (N : ℝ) ≤ (badAll.card : ℝ) := by exact_mod_cast hle
    linarith
  obtain ⟨ω₀, hω₀⟩ := hex_good
  -- Step 4: Build `C_ae`-complemented `ℓ₂^m` copy `(J, Q_proj)` from `ω₀` and contradict `hno_l2`.
  set α : ℝ := c_low / (2 * Real.sqrt (m : ℝ))
  have hα_pos : 0 < α := by positivity
  have hω₀_low (r : Fin m) : α ≤ ‖y_ω ω₀ r‖ := by
    by_contra hlt'; push Not at hlt'
    exact hω₀ (Finset.mem_union_left _ (Finset.mem_biUnion.2
      ⟨r, Finset.mem_univ r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'⟩⟩))
  have hω₀_net (s : EuclideanSpace 𝕜 (Fin m)) (hs : s ∈ Snet) :
      ‖∑ r : Fin m, s.ofLp r • y_ω ω₀ r‖ ≤ 2 * C_upp / Real.sqrt (m : ℝ) := by
    by_contra hgt; push Not at hgt
    exact hω₀ (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨s, hs, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩⟩))
  -- Define `J₀ c = ∑ r, c r • y_ω ω₀ r`, bound `‖J₀‖ ≤ 4 * C_upp / √m` via `1 / 2`-net.
  let J₀Lin : EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] TsirelsonSpace 𝕜 :=
    { toFun := fun c ↦ ∑ r : Fin m, c.ofLp r • y_ω ω₀ r
      map_add' := fun c₁ c₂ ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun t c ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  let J₀ : EuclideanSpace 𝕜 (Fin m) →L[𝕜] TsirelsonSpace 𝕜 := J₀Lin.toContinuousLinearMap
  have hJ₀_norm : ‖J₀‖ ≤ 4 * C_upp / Real.sqrt (m : ℝ) := by
    have hstep : ‖J₀‖ ≤ 2 * C_upp / Real.sqrt (m : ℝ) + (1 / 2 : ℝ) * ‖J₀‖ := by
      refine ContinuousLinearMap.opNorm_le_bound J₀ (by positivity) fun c ↦ ?_
      by_cases hc0 : c = 0
      · subst hc0; simp
      have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
      let cUnit : EuclideanSpace 𝕜 (Fin m) := ((‖c‖ : 𝕜)⁻¹) • c
      have hcUnit_norm : ‖cUnit‖ ≤ 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hcpos,
          inv_mul_cancel₀ hcpos.ne']
      obtain ⟨s, hs, hdist⟩ := hSnet_cov cUnit hcUnit_norm
      have hunit_le : ‖J₀ cUnit‖ ≤ 2 * C_upp / Real.sqrt (m : ℝ) + (1 / 2 : ℝ) * ‖J₀‖ := by
        have htri : ‖J₀ cUnit‖ ≤ ‖J₀ s‖ + ‖J₀ (cUnit - s)‖ := by
          have := norm_add_le (J₀ s) (J₀ (cUnit - s))
          rwa [← map_add, add_sub_cancel] at this
        have h1 : ‖J₀ s‖ ≤ 2 * C_upp / Real.sqrt (m : ℝ) := hω₀_net s hs
        have h2 : ‖J₀ (cUnit - s)‖ ≤ (1 / 2 : ℝ) * ‖J₀‖ := by
          calc ‖J₀ (cUnit - s)‖ ≤ ‖J₀‖ * ‖cUnit - s‖ := J₀.le_opNorm _
            _ ≤ ‖J₀‖ * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
            _ = (1 / 2 : ℝ) * ‖J₀‖ := mul_comm _ _
        linarith
      have hscale : ‖J₀ c‖ = ‖c‖ * ‖J₀ cUnit‖ := by
        rw [show J₀ cUnit = ((‖c‖ : 𝕜)⁻¹) • J₀ c from map_smul J₀ _ c, norm_smul, norm_inv,
          RCLike.norm_ofReal, abs_of_pos hcpos, ← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
      rw [hscale, mul_comm]
      exact mul_le_mul_of_nonneg_right hunit_le hcpos.le
    linarith [show 4 * C_upp / Real.sqrt (m : ℝ) = 2 * (2 * C_upp / Real.sqrt (m : ℝ)) by ring]
  let J : EuclideanSpace 𝕜 (Fin m) →L[𝕜] TsirelsonSpace 𝕜 := ((α : 𝕜)⁻¹) • J₀
  have hJ_norm : ‖J‖ ≤ C_ae := by
    calc ‖J‖ = α⁻¹ * ‖J₀‖ := by
          rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hα_pos]
      _ ≤ α⁻¹ * (4 * C_upp / Real.sqrt (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hJ₀_norm (inv_nonneg.2 hα_pos.le)
      _ = 8 * C_upp / c_low := by
          dsimp only [α]; field_simp [hclow_pos.ne', hrtm_pos.ne']; ring
      _ ≤ C_ae := le_max_left _ _
  -- Build left inverse `Q_proj` via Hahn–Banach on each `y_ω ω₀ r`.
  have hHB (r : Fin m) : ∃ φ : TsirelsonSpace 𝕜 →L[𝕜] 𝕜, ‖φ‖ ≤ 1 ∧ φ (y_ω ω₀ r) = ‖y_ω ω₀ r‖ :=
    exists_dual_vector'' 𝕜 (y_ω ω₀ r)
  choose φ hφ_norm hφ_val using hHB
  let A_r (r : Fin m) : Finset ℕ := (Finset.univ.filter fun i : A ↦ ω₀ i = r).image Subtype.val
  let Q_lin : TsirelsonSpace 𝕜 →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m) :=
    { toFun := fun z ↦ WithLp.toLp 2 fun r : Fin m ↦
        ((α / ‖y_ω ω₀ r‖ : ℝ) : 𝕜) * φ r (u.proj (A_r r) z)
      map_add' := fun z₁ z₂ ↦ by
        ext r; simp only [map_add, PiLp.add_apply, mul_add]
      map_smul' := fun t z ↦ by
        ext r; simp only [map_smul, smul_eq_mul, PiLp.smul_apply, RingHom.id_apply]; ring }
  have hQ_bound (z : TsirelsonSpace 𝕜) : ‖Q_lin z‖ ≤ 4324 * K ^ 2 * ‖z‖ := by
    have hpart := sqrt_sum_norm_partition_le_one u A (fun n ↦ u.coord n z) ω₀
    dsimp only at hpart
    have hproj_eq (r : Fin m) :
        u.proj (A_r r) z =
          ∑ i ∈ Finset.univ.filter (fun i : A ↦ ω₀ i = r), u.coord i.val z • u i.val := by
      simp only [GeneralSchauderBasis.proj_apply, A_r]
      exact Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h
    have hnorm_Q : ‖Q_lin z‖ ≤ Real.sqrt (∑ r : Fin m, ‖u.proj (A_r r) z‖ ^ 2) := by
      rw [PiLp.norm_eq_of_L2]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ ↦ ?_)
      have hyr_pos : 0 < ‖y_ω ω₀ r‖ := lt_of_lt_of_le hα_pos (hω₀_low r)
      have hrat_le : α / ‖y_ω ω₀ r‖ ≤ 1 := (div_le_one hyr_pos).2 (hω₀_low r)
      have hterm : ‖((α / ‖y_ω ω₀ r‖ : ℝ) : 𝕜) * φ r (u.proj (A_r r) z)‖ ≤
          ‖u.proj (A_r r) z‖ := by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (div_pos hα_pos hyr_pos)]
        calc (α / ‖y_ω ω₀ r‖) * ‖φ r (u.proj (A_r r) z)‖
            ≤ 1 * (1 * ‖u.proj (A_r r) z‖) :=
              mul_le_mul hrat_le (((φ r).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (hφ_norm r) (norm_nonneg _)))
                (norm_nonneg _) zero_le_one
          _ = ‖u.proj (A_r r) z‖ := by ring
      exact pow_le_pow_left₀ (norm_nonneg _) hterm 2
    refine hnorm_Q.trans ?_
    simp_rw [hproj_eq]
    refine hpart.trans ?_
    have hprojA : ‖∑ n ∈ A, u.coord n z • u n‖ ≤ K * ‖z‖ := by
      rw [← GeneralSchauderBasis.proj_apply]
      exact ((u.proj A).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (u.norm_proj_le_nnNormProjBound A) (norm_nonneg _))
    calc 4324 * K * ‖∑ n ∈ A, u.coord n z • u n‖
        ≤ 4324 * K * (K * ‖z‖) := mul_le_mul_of_nonneg_left hprojA (by positivity)
      _ = 4324 * K ^ 2 * ‖z‖ := by ring
  let Q_proj : TsirelsonSpace 𝕜 →L[𝕜] EuclideanSpace 𝕜 (Fin m) :=
    Q_lin.mkContinuous (4324 * K ^ 2) hQ_bound
  have hQ_norm : ‖Q_proj‖ ≤ C_ae :=
    (LinearMap.mkContinuous_norm_le Q_lin (by positivity) hQ_bound).trans (le_max_right _ _)
  have hQJ (c : EuclideanSpace 𝕜 (Fin m)) : Q_proj (J c) = c := by
    ext r
    change ((α / ‖y_ω ω₀ r‖ : ℝ) : 𝕜) * φ r (u.proj (A_r r) (((α : 𝕜)⁻¹) • J₀ c)) = c.ofLp r
    have hproj_J : u.proj (A_r r) (J₀ c) = c.ofLp r • y_ω ω₀ r := by
      have hJ0_eq : J₀ c = ∑ i : A, (c.ofLp (ω₀ i) * b i.val) • u i.val := by
        change ∑ s : Fin m, c.ofLp s • y_ω ω₀ s = _
        simp only [y_ω, Finset.smul_sum, smul_smul]
        rw [← Finset.sum_fiberwise_of_maps_to (g := ω₀) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.1 hi).2]
      rw [hJ0_eq, GeneralSchauderBasis.proj_apply, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      simp only [y_ω, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hci : u.coord i.val (∑ j : A, (c.ofLp (ω₀ j) * b j.val) • u j.val) =
          c.ofLp r * b i.val := by
        simp only [map_sum, map_smul, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · rw [(Finset.mem_filter.1 hi).2]; simp [u.ortho i.val i.val]
        · intro j _ hji
          have hne : i.val ≠ j.val := fun h ↦ hji (Subtype.ext h.symm)
          simp [u.ortho i.val j.val, hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hci]
    rw [map_smul, hproj_J, map_smul, map_smul, hφ_val r, smul_eq_mul, smul_eq_mul]
    have hα_ne : (α : 𝕜) ≠ 0 := by exact_mod_cast hα_pos.ne'
    have hyr_ne : (‖y_ω ω₀ r‖ : 𝕜) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le hα_pos (hω₀_low r)).ne'
    push_cast; field_simp [hα_ne, hyr_ne]
  exact hno_l2 J Q_proj hQJ hJ_norm hQ_norm

end LatticeMax

end PaperLib.TsirelsonOne
