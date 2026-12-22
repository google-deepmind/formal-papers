module

public import PaperLib.Analysis.GreedyBasis.Basic
public import PaperLib.Analysis.NormedSpace.QuasiBanachConvexity

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

/-!
# Truncation Operators and Uniform Boundedness for Quasi-Greedy Bases

Develops the unit sign scalar `unitSign`, restricted/full/level truncation operators
`U(x, A)`, `T(x, A)`, `T_α(x, A)`, the sharp `p`-Banach truncation constant `etaP p u`,
equivalent-norm transfer via `WithRenorm`, and the Albiac–Ansorena–Berná–Wojtaszczyk uniform
boundedness theorem for truncation operators of quasi-greedy bases in `p`-Banach and general
quasi-Banach spaces over `𝕜 ∈ {ℝ, ℂ}`.

## Main declarations

- `GreedyBasis.unitSign`, `GreedyBasis.norm_unitSign`, `GreedyBasis.unitSign_mul_norm`
- `GreedyBasis.etaPIntegrand`, `GreedyBasis.etaP`, `GreedyBasis.one_le_etaP`,
  `GreedyBasis.etaP_pos`, `GreedyBasis.exists_isMinOn_etaP`
- `GreedyBasis.MarkushevichBasis.restrictedTruncation`, `GreedyBasis.MarkushevichBasis.truncation`,
  `GreedyBasis.MarkushevichBasis.levelTruncation`,
  `GreedyBasis.MarkushevichBasis.restrictedTruncationNorm`,
  `GreedyBasis.MarkushevichBasis.truncationNorm`,
  `GreedyBasis.MarkushevichBasis.IsStrongQuasiGreedyWith`,
  `GreedyBasis.MarkushevichBasis.IsQuasiGreedyWith.isStrongQuasiGreedyWith_of_isPSubadditiveNorm`
- `GreedyBasis.MarkushevichBasis.norm_restrictedTruncation_le_of_isPSubadditiveNorm`,
  `GreedyBasis.MarkushevichBasis.IsStrongQuasiGreedyWith.restrictedTruncationNorm_le`,
  `GreedyBasis.MarkushevichBasis.IsQuasiGreedyWith.restrictedTruncationNorm_le`,
  `GreedyBasis.MarkushevichBasis.IsQuasiGreedyWith.restrictedTruncationNorm_le_banach`,
  `GreedyBasis.MarkushevichBasis.IsQuasiGreedyWith.truncationNorm_le`,
  `GreedyBasis.MarkushevichBasis.IsStrongQuasiGreedyWith.truncationNorm_le`,
  `GreedyBasis.MarkushevichBasis.IsQuasiGreedyWith.norm_levelTruncation_le`,
  `GreedyBasis.MarkushevichBasis.IsStrongQuasiGreedyWith.norm_levelTruncation_le`,
  `GreedyBasis.MarkushevichBasis.IsStrongQuasiGreedyWith.norm_levelTruncation_le_two_rpow`
- `GreedyBasis.MarkushevichBasis.WithRenorm`,
  `GreedyBasis.MarkushevichBasis.WithRenorm.isQuasiNormedSpace`,
  `GreedyBasis.MarkushevichBasis.WithRenorm.transferBasis`,
  `GreedyBasis.MarkushevichBasis.WithRenorm.aokiRolewiczNorm`,
  `GreedyBasis.MarkushevichBasis.IsQuasiGreedy.exists_truncation_bound`
- `ZeroAtInftyContinuousMap.markushevichBasis_isStrongQuasiGreedyWith_one`,
  `ZeroAtInftyContinuousMap.markushevichBasis_restrictedTruncationNorm_eq_one`
-/

public section

open Filter Finset Function Set
open scoped Topology Uniformity ZeroAtInfty

namespace GreedyBasis

/-! ### Section 1: Unit sign scalar -/

section UnitSign

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The unit-modulus sign scalar `sgn(c) = c / ‖c‖` for `c ≠ 0` and `1` for `c = 0`. -/
noncomputable def unitSign (c : 𝕜) : 𝕜 := if c = 0 then 1 else ((‖c‖ : ℝ) : 𝕜)⁻¹ * c

theorem unitSign_def (c : 𝕜) : unitSign c = if c = 0 then 1 else ((‖c‖ : ℝ) : 𝕜)⁻¹ * c := (rfl)

@[simp, grind =] theorem unitSign_zero : unitSign (0 : 𝕜) = 1 := by simp [unitSign_def]

@[simp, grind =] theorem unitSign_one : unitSign (1 : 𝕜) = 1 := by simp [unitSign_def]

/-- Every `unitSign c` has modulus `1`. -/
@[simp, grind =] theorem norm_unitSign (c : 𝕜) : ‖unitSign c‖ = 1 := by
  rw [unitSign_def]; split_ifs with h0
  · exact norm_one
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr h0
    rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

/-- Polar factorization: `unitSign c * (‖c‖ : 𝕜) = c`. -/
@[simp, grind =] theorem unitSign_mul_norm (c : 𝕜) : unitSign c * ((‖c‖ : ℝ) : 𝕜) = c := by
  rw [unitSign_def]; split_ifs with h0
  · simp [h0]
  · have hne : ((‖c‖ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
    rw [mul_assoc, mul_comm c, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Polar factorization: `(‖c‖ : 𝕜) * unitSign c = c`. -/
@[simp, grind =] theorem norm_mul_unitSign (c : 𝕜) : ((‖c‖ : ℝ) : 𝕜) * unitSign c = c := by
  rw [mul_comm, unitSign_mul_norm]

/-- Polar factorization with real scalar multiplication: `‖c‖ • unitSign c = c`. -/
@[simp, grind =] theorem norm_smul_unitSign (c : 𝕜) : ‖c‖ • unitSign c = c := by
  rw [RCLike.real_smul_eq_coe_mul, norm_mul_unitSign]

/-- Oddness of `unitSign` away from `0`: `unitSign (-c) = -unitSign c` for `c ≠ 0`. -/
theorem unitSign_neg {c : 𝕜} (hc : c ≠ 0) : unitSign (-c) = -unitSign c := by
  rw [unitSign_def, unitSign_def, ite_eq_right (neg_ne_zero.mpr hc), ite_eq_right hc, norm_neg,
    mul_neg]

/-- Positive homogeneity of `unitSign`: for `0 < t`, `unitSign ((t : 𝕜) * c) = unitSign c`. -/
theorem unitSign_ofReal_mul {t : ℝ} (ht : 0 < t) (c : 𝕜) :
    unitSign ((t : 𝕜) * c) = unitSign c := by
  rw [unitSign_def, unitSign_def]
  have ht' : (t : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr ht.ne'
  by_cases hc : c = 0
  · subst hc; simp
  · rw [ite_eq_right (mul_ne_zero ht' hc), ite_eq_right hc, norm_mul, RCLike.norm_ofReal,
      abs_of_pos ht, RCLike.ofReal_mul, mul_inv]
    calc ((t : 𝕜)⁻¹ * ((‖c‖ : ℝ) : 𝕜)⁻¹) * ((t : 𝕜) * c)
        = (((t : 𝕜)⁻¹ * (t : 𝕜)) * ((‖c‖ : ℝ) : 𝕜)⁻¹) * c := by ring
      _ = ((‖c‖ : ℝ) : 𝕜)⁻¹ * c := by rw [inv_mul_cancel₀ ht', one_mul]

end UnitSign

/-! ### Section 2: The sharp `p`-Banach truncation constant `etaP` -/

section EtaP

/-- The objective function inside `etaP p u`. -/
noncomputable def etaPIntegrand (p u t : ℝ) : ℝ :=
  (1 - t ^ p) ^ (-(1 / p)) *
    (1 - (1 + (NormedSpace.pConvexityConst p)⁻¹ * u⁻¹ * t) ^ (-p)) ^ (-(1 / p))

theorem etaPIntegrand_def (p u t : ℝ) : etaPIntegrand p u t =
    (1 - t ^ p) ^ (-(1 / p)) *
      (1 - (1 + (NormedSpace.pConvexityConst p)⁻¹ * u⁻¹ * t) ^ (-p)) ^ (-(1 / p)) := (rfl)

/-- The sharp `p`-Banach truncation constant `η_p(u)`. -/
noncomputable def etaP (p u : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ r = etaPIntegrand p u t}

theorem etaP_def (p u : ℝ) :
    etaP p u = sInf {r : ℝ | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ r = etaPIntegrand p u t} := (rfl)

private lemma one_sub_rpow_pos_of_Ioo {p t : ℝ} (hp : 0 < p) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < 1 - t ^ p := sub_pos.mpr (Real.rpow_lt_one ht0.le ht1 hp)

private lemma one_sub_shift_neg_rpow_pos {p u t : ℝ} (hp : 0 < p) (hu : 0 < u) (ht0 : 0 < t) :
    0 < 1 - (1 + (NormedSpace.pConvexityConst p)⁻¹ * u⁻¹ * t) ^ (-p) := by
  have hgt : 1 < 1 + (NormedSpace.pConvexityConst p)⁻¹ * u⁻¹ * t := by
    linarith [mul_pos (mul_pos (inv_pos.mpr (NormedSpace.pConvexityConst_pos hp))
      (inv_pos.mpr hu)) ht0]
  have hlt : (1 + (NormedSpace.pConvexityConst p)⁻¹ * u⁻¹ * t) ^ (-p) < 1 := by
    rw [Real.rpow_neg (by linarith)]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hgt hp)
  linarith

private lemma one_le_neg_inv_rpow {p x : ℝ} (hp : 0 < p) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 ≤ x ^ (-(1 / p)) := by
  rw [Real.rpow_neg hx0.le, ← Real.inv_rpow hx0.le]
  exact Real.one_le_rpow ((one_le_inv₀ hx0).mpr hx1) (one_div_pos.mpr hp).le

private lemma one_le_etaPIntegrand {p u t : ℝ} (hp : 0 < p) (hu : 0 < u)
    (ht0 : 0 < t) (ht1 : t < 1) : 1 ≤ etaPIntegrand p u t := by
  rw [etaPIntegrand_def]
  have hAp := inv_pos.mpr (NormedSpace.pConvexityConst_pos hp)
  have hbase : 0 < 1 + (NormedSpace.pConvexityConst p)⁻¹ * u⁻¹ * t := by positivity
  exact one_le_mul_of_one_le_of_one_le
    (one_le_neg_inv_rpow hp (one_sub_rpow_pos_of_Ioo hp ht0 ht1)
      (by linarith [Real.rpow_pos_of_pos ht0 p]))
    (one_le_neg_inv_rpow hp (one_sub_shift_neg_rpow_pos hp hu ht0)
      (by linarith [Real.rpow_pos_of_pos hbase (-p)]))

private lemma etaP_set_nonempty (p u : ℝ) :
    {r : ℝ | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ r = etaPIntegrand p u t}.Nonempty :=
  ⟨etaPIntegrand p u (1 / 2), 1 / 2, by norm_num, by norm_num, rfl⟩

private lemma etaP_set_bddBelow {p u : ℝ} (hp : 0 < p) (hu : 0 < u) :
    BddBelow {r : ℝ | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ r = etaPIntegrand p u t} :=
  ⟨1, fun _ ⟨_, ht0, ht1, hr⟩ ↦ hr ▸ one_le_etaPIntegrand hp hu ht0 ht1⟩

/-- For `0 < p` and `0 < u`, the truncation constant satisfies `1 ≤ etaP p u`. -/
theorem one_le_etaP {p u : ℝ} (hp : 0 < p) (hu : 0 < u) : 1 ≤ etaP p u :=
  le_csInf (etaP_set_nonempty p u) fun _ ⟨_, ht0, ht1, hr⟩ ↦
    hr ▸ one_le_etaPIntegrand hp hu ht0 ht1

/-- For `0 < p` and `0 < u`, the truncation constant is strictly positive. -/
theorem etaP_pos {p u : ℝ} (hp : 0 < p) (hu : 0 < u) : 0 < etaP p u :=
  zero_lt_one.trans_le (one_le_etaP hp hu)

/-- Upper bound on `etaP p u` by evaluating at any `t ∈ (0, 1)`. -/
theorem etaP_le_etaPIntegrand {p u t : ℝ} (hp : 0 < p) (hu : 0 < u)
    (ht0 : 0 < t) (ht1 : t < 1) : etaP p u ≤ etaPIntegrand p u t :=
  csInf_le (etaP_set_bddBelow hp hu) ⟨t, ht0, ht1, rfl⟩

private lemma continuousOn_etaPIntegrand {p u : ℝ} (hp : 0 < p) (hu : 0 < u) :
    ContinuousOn (etaPIntegrand p u) (Set.Ioo 0 1) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ (1 - t ^ p) ^ (-(1 / p))) (Set.Ioo 0 1) :=
    (continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp.le)).rpow_const
      fun _ ht ↦ Or.inl (one_sub_rpow_pos_of_Ioo hp ht.1 ht.2).ne'
  have hAp := inv_pos.mpr (NormedSpace.pConvexityConst_pos hp)
  have h2 : ContinuousOn
      (fun t : ℝ ↦ (1 - (1 + (NormedSpace.pConvexityConst p)⁻¹ * u⁻¹ * t) ^ (-p)) ^ (-(1 / p)))
      (Set.Ioo 0 1) :=
    (continuousOn_const.sub ((continuousOn_const.add (continuousOn_const.mul
      continuousOn_id)).rpow_const fun t ht ↦ Or.inl (by have := ht.1; positivity :
        (0 : ℝ) < 1 + (NormedSpace.pConvexityConst p)⁻¹ * u⁻¹ * t).ne')).rpow_const
      fun _ ht ↦ Or.inl (one_sub_shift_neg_rpow_pos hp hu ht.1).ne'
  exact h1.mul h2

/-- The infimum defining `etaP p u` is attained at some `t₀ ∈ (0, 1)`. -/
theorem exists_isMinOn_etaP {p u : ℝ} (hp : 0 < p) (hu : 0 < u) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
      IsMinOn (etaPIntegrand p u) (Set.Ioo 0 1) t₀ ∧ etaP p u = etaPIntegrand p u t₀ := by
  set M : ℝ := etaPIntegrand p u (1 / 2)
  have hAp := inv_pos.mpr (NormedSpace.pConvexityConst_pos hp)
  have hcpos : 0 < (NormedSpace.pConvexityConst p)⁻¹ * u⁻¹ := mul_pos hAp (inv_pos.mpr hu)
  have hMgt1 : 1 < M := by
    have h1pos := one_sub_rpow_pos_of_Ioo hp (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have h1lt : (1 : ℝ) < (1 - (1 / 2 : ℝ) ^ p) ^ (-(1 / p)) := by
      rw [Real.rpow_neg h1pos.le, ← Real.inv_rpow h1pos.le]
      exact Real.one_lt_rpow ((one_lt_inv₀ h1pos).mpr
        (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) p])) (one_div_pos.mpr hp)
    have h2ge := one_le_neg_inv_rpow hp
      (one_sub_shift_neg_rpow_pos hp hu (by norm_num : (0 : ℝ) < 1 / 2))
      (by have : 0 < 1 + (NormedSpace.pConvexityConst p)⁻¹ * u⁻¹ * (1 / 2 : ℝ) := by positivity
          linarith [Real.rpow_pos_of_pos this (-p)])
    exact lt_of_lt_of_le h1lt (le_mul_of_one_le_right (by linarith) h2ge)
  have hMpos : 0 < M := zero_lt_one.trans hMgt1
  have h1Mp_pos : 0 < 1 - M ^ (-p) := sub_pos.mpr <| by
    rw [Real.rpow_neg hMpos.le]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hMgt1 hp)
  set s₀ : ℝ := (1 - M ^ (-p)) ^ (-(1 / p)) - 1
  have hs₀_pos : 0 < s₀ := by
    have hgt1 : 1 < (1 - M ^ (-p)) ^ (-(1 / p)) := by
      rw [Real.rpow_neg h1Mp_pos.le, ← Real.inv_rpow h1Mp_pos.le]
      exact Real.one_lt_rpow ((one_lt_inv₀ h1Mp_pos).mpr
        (sub_lt_self 1 (Real.rpow_pos_of_pos hMpos (-p)))) (one_div_pos.mpr hp)
    linarith
  set a : ℝ := min (1 / 2) (s₀ / ((NormedSpace.pConvexityConst p)⁻¹ * u⁻¹))
  set b : ℝ := max (1 / 2) ((1 - M ^ (-p)) ^ (1 / p))
  have ha_pos : 0 < a := lt_min (by norm_num) (div_pos hs₀_pos hcpos)
  have hb_lt1 : b < 1 := max_lt (by norm_num) (Real.rpow_lt_one h1Mp_pos.le
    (sub_lt_self 1 (Real.rpow_pos_of_pos hMpos (-p))) (one_div_pos.mpr hp))
  have hsub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun _ ht ↦
    ⟨ha_pos.trans_le ht.1, ht.2.trans_lt hb_lt1⟩
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr ((min_le_left _ _).trans (le_max_left _ _)))
    ((continuousOn_etaPIntegrand hp hu).mono hsub)
  have ht₀_le_M : etaPIntegrand p u t₀ ≤ M := ht₀_min ⟨min_le_left _ _, le_max_left _ _⟩
  have hM_of_le_Mp : ∀ {y : ℝ}, 0 < y → y ≤ M ^ (-p) → M ≤ y ^ (-(1 / p)) := fun {y} hy0 hyM ↦ by
    have hpow := Real.rpow_le_rpow (inv_nonneg.mpr (Real.rpow_nonneg hMpos.le _))
      (inv_anti₀ hy0 hyM) (one_div_pos.mpr hp).le
    rwa [Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le, Real.rpow_neg hMpos.le, inv_inv,
      ← Real.rpow_mul hMpos.le, mul_one_div_cancel hp.ne', Real.rpow_one] at hpow
  have hglobal : IsMinOn (etaPIntegrand p u) (Set.Ioo 0 1) t₀ := fun t ht ↦ by
    by_cases ht_ab : t ∈ Set.Icc a b
    · exact ht₀_min ht_ab
    · refine ht₀_le_M.trans ?_; rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht_ab
      have h1pos := one_sub_rpow_pos_of_Ioo hp ht.1 ht.2
      have h2pos := one_sub_shift_neg_rpow_pos hp hu ht.1
      have hbase_pos : 0 < 1 + (NormedSpace.pConvexityConst p)⁻¹ * u⁻¹ * t := by
        have := ht.1; positivity
      rw [etaPIntegrand_def]
      rcases ht_ab with hlt_a | hgt_b
      · have hct_lt := (lt_div_iff₀' hcpos).mp (hlt_a.trans_le (min_le_right _ _))
        have hpow := Real.rpow_le_rpow hbase_pos.le (by linarith :
          1 + (NormedSpace.pConvexityConst p)⁻¹ * u⁻¹ * t ≤ (1 - M ^ (-p)) ^ (-(1 / p))) hp.le
        rw [← Real.rpow_mul h1Mp_pos.le, show -(1 / p) * p = -1 by field_simp [hp.ne'],
          Real.rpow_neg_one] at hpow
        have hneg_ge : 1 - M ^ (-p) ≤ (1 + (NormedSpace.pConvexityConst p)⁻¹ * u⁻¹ * t) ^ (-p) := by
          rw [Real.rpow_neg hbase_pos.le]
          exact (le_inv_comm₀ h1Mp_pos (Real.rpow_pos_of_pos hbase_pos p)).mpr hpow
        have hf1 := one_le_neg_inv_rpow hp h1pos (by linarith [Real.rpow_pos_of_pos ht.1 p])
        exact (le_mul_of_one_le_left hMpos.le hf1).trans
          (mul_le_mul_of_nonneg_left (hM_of_le_Mp h2pos (by linarith)) (by linarith))
      · have htp_ge : 1 - M ^ (-p) ≤ t ^ p := by
          have hpow := Real.rpow_le_rpow (Real.rpow_nonneg h1Mp_pos.le _)
            ((le_max_right _ _).trans_lt hgt_b).le hp.le
          rwa [← Real.rpow_mul h1Mp_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one] at hpow
        have hf2 := one_le_neg_inv_rpow hp h2pos (by linarith [Real.rpow_pos_of_pos hbase_pos (-p)])
        exact (le_mul_of_one_le_right hMpos.le hf2).trans
          (mul_le_mul_of_nonneg_right (hM_of_le_Mp h1pos (by linarith)) (by linarith))
  exact ⟨t₀, hsub ht₀_mem, hglobal, le_antisymm
    (etaP_le_etaPIntegrand hp hu (hsub ht₀_mem).1 (hsub ht₀_mem).2)
    (le_csInf (etaP_set_nonempty p u) fun _ ⟨_, ht0, ht1, hr⟩ ↦ hr ▸ hglobal ⟨ht0, ht1⟩)⟩

end EtaP

/-! ### Section 3: Truncation operators and strong quasi-greediness -/

namespace MarkushevichBasis

section TruncationOps

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
  [UniformSpace X] [Bornology X] (b : MarkushevichBasis 𝕜 X)

/-- Restricted truncation operator `U(x, A)`. -/
noncomputable def restrictedTruncation (x : X) (A : Finset ℕ) : X :=
  if h : A.Nonempty then
    ((A.inf' h (fun n ↦ ‖b.coord n x‖) : ℝ) : 𝕜) • ∑ n ∈ A, unitSign (b.coord n x) • b n
  else 0

theorem restrictedTruncation_def (x : X) (A : Finset ℕ) : b.restrictedTruncation x A =
    if h : A.Nonempty then
      ((A.inf' h (fun n ↦ ‖b.coord n x‖) : ℝ) : 𝕜) • ∑ n ∈ A, unitSign (b.coord n x) • b n
    else 0 := (rfl)

@[simp, grind =] theorem restrictedTruncation_empty (x : X) : b.restrictedTruncation x ∅ = 0 := by
  simp [restrictedTruncation_def]

theorem restrictedTruncation_of_nonempty (x : X) {A : Finset ℕ} (h : A.Nonempty) :
    b.restrictedTruncation x A = ((A.inf' h (fun n ↦ ‖b.coord n x‖) : ℝ) : 𝕜) •
      b.indicatorSum (fun n ↦ unitSign (b.coord n x)) A := by
  simp [restrictedTruncation_def, h, indicatorSum_def]

/-- Full truncation operator `T(x, A) = U(x, A) + (x - P_A(x))`. -/
noncomputable def truncation (x : X) (A : Finset ℕ) : X :=
  b.restrictedTruncation x A + (x - b.proj A x)

theorem truncation_def (x : X) (A : Finset ℕ) :
    b.truncation x A = b.restrictedTruncation x A + (x - b.proj A x) := (rfl)

@[simp, grind =] theorem truncation_empty (x : X) : b.truncation x ∅ = x := by simp [truncation_def]

/-- Level-`α` truncation operator `T_α(x, A)`. -/
noncomputable def levelTruncation (α : ℝ) (x : X) (A : Finset ℕ) : X :=
  (α : 𝕜) • b.indicatorSum (fun n ↦ unitSign (b.coord n x)) A + (x - b.proj A x)

theorem levelTruncation_def (α : ℝ) (x : X) (A : Finset ℕ) : b.levelTruncation α x A =
    (α : 𝕜) • b.indicatorSum (fun n ↦ unitSign (b.coord n x)) A + (x - b.proj A x) := (rfl)

@[simp, grind =] theorem levelTruncation_empty (α : ℝ) (x : X) : b.levelTruncation α x ∅ = x := by
  simp [levelTruncation_def]

@[simp, grind =] theorem coord_levelTruncation (α : ℝ) (x : X) (A : Finset ℕ) (i : ℕ) :
    b.coord i (b.levelTruncation α x A) =
      if i ∈ A then (α : 𝕜) * unitSign (b.coord i x) else b.coord i x := by
  rw [levelTruncation_def, map_add, map_smul, map_sub, indicatorSum_def, proj_def,
    b.coord_sum, b.coord_sum, smul_eq_mul]; split_ifs <;> simp

theorem coord_restrictedTruncation (x : X) {A : Finset ℕ} (h : A.Nonempty) (i : ℕ) :
    b.coord i (b.restrictedTruncation x A) =
      if i ∈ A then ((A.inf' h (fun n ↦ ‖b.coord n x‖) : ℝ) : 𝕜) * unitSign (b.coord i x)
      else 0 := by
  rw [restrictedTruncation_of_nonempty _ _ h, map_smul, indicatorSum_def, b.coord_sum, smul_eq_mul]
  split_ifs <;> simp

/-- Restricted truncation operator norm `Γ`. -/
noncomputable def restrictedTruncationNorm : ℝ :=
  sSup {r : ℝ | ∃ (x : X) (A : Finset ℕ), ‖x‖ ≤ 1 ∧ b.IsGreedySet x A ∧
    r = ‖b.restrictedTruncation x A‖}

theorem restrictedTruncationNorm_def : b.restrictedTruncationNorm =
    sSup {r : ℝ | ∃ (x : X) (A : Finset ℕ), ‖x‖ ≤ 1 ∧ b.IsGreedySet x A ∧
      r = ‖b.restrictedTruncation x A‖} := (rfl)

/-- Full truncation operator norm `Υ`. -/
noncomputable def truncationNorm : ℝ :=
  sSup {r : ℝ | ∃ (x : X) (A : Finset ℕ), ‖x‖ ≤ 1 ∧ b.IsGreedySet x A ∧ r = ‖b.truncation x A‖}

theorem truncationNorm_def : b.truncationNorm =
    sSup {r : ℝ | ∃ (x : X) (A : Finset ℕ), ‖x‖ ≤ 1 ∧ b.IsGreedySet x A ∧
      r = ‖b.truncation x A‖} := (rfl)

/-- Strong `C_q`-quasi-greediness: both `‖P_A(x)‖ ≤ C_q * ‖x‖` and `‖x - P_A(x)‖ ≤ C_q * ‖x‖`
for every `x` and greedy set `A` of `x`. -/
def IsStrongQuasiGreedyWith (C_q : ℝ) : Prop :=
  0 < C_q ∧ ∀ (x : X) (A : Finset ℕ), b.IsGreedySet x A →
    ‖b.proj A x‖ ≤ C_q * ‖x‖ ∧ ‖x - b.proj A x‖ ≤ C_q * ‖x‖

@[simp, grind =] theorem isStrongQuasiGreedyWith_iff (C_q : ℝ) :
    b.IsStrongQuasiGreedyWith C_q ↔ 0 < C_q ∧ ∀ (x : X) (A : Finset ℕ), b.IsGreedySet x A →
      ‖b.proj A x‖ ≤ C_q * ‖x‖ ∧ ‖x - b.proj A x‖ ≤ C_q * ‖x‖ := Iff.rfl

theorem IsQuasiGreedyWith.norm_sub_proj_le {b : MarkushevichBasis 𝕜 X} {K C_q : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (h : b.IsQuasiGreedyWith C_q)
    (x : X) {A : Finset ℕ} (hA : b.IsGreedySet x A) : ‖x - b.proj A x‖ ≤ C_q * ‖x‖ := by
  have hle := ((b.isQuasiGreedyWith_iff C_q).mp h).2 A.card x
  rw [b.gammaError_def] at hle
  exact (le_csSup (b.bddAbove_gammaError_set hX A.card x) ⟨A, rfl, hA, rfl⟩).trans hle

theorem IsStrongQuasiGreedyWith.isQuasiGreedyWith {b : MarkushevichBasis 𝕜 X} {K C_q : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (h : b.IsStrongQuasiGreedyWith C_q) :
    b.IsQuasiGreedyWith C_q := by
  rw [b.isQuasiGreedyWith_iff]; refine ⟨h.1, fun m x ↦ ?_⟩
  obtain ⟨A₀, hA₀c, hA₀g⟩ := b.exists_isGreedySet_card hX m x
  rw [b.gammaError_def]
  exact csSup_le ⟨‖x - b.proj A₀ x‖, A₀, hA₀c, hA₀g, rfl⟩ fun _ ⟨A, _, hAg, hr⟩ ↦
    hr ▸ (h.2 x A hAg).2

theorem IsStrongQuasiGreedyWith.one_le {b : MarkushevichBasis 𝕜 X} {C_q : ℝ}
    (h : b.IsStrongQuasiGreedyWith C_q) : 1 ≤ C_q := by
  have hle := (h.2 (b 0) ∅ (b.isGreedySet_empty (b 0))).2
  rw [b.proj_empty, sub_zero] at hle; have := b.norm_basis_pos 0; nlinarith

/-- In a `p`-subadditive quasi-normed space, `b.IsQuasiGreedyWith C_q` implies
`b.IsStrongQuasiGreedyWith ((1 + C_q ^ p) ^ (1 / p))`. -/
theorem IsQuasiGreedyWith.isStrongQuasiGreedyWith_of_isPSubadditiveNorm
    {b : MarkushevichBasis 𝕜 X} {K p C_q : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (h : b.IsQuasiGreedyWith C_q) :
    b.IsStrongQuasiGreedyWith ((1 + C_q ^ p) ^ (1 / p)) := by
  have hCq0 : 0 < C_q := ((b.isQuasiGreedyWith_iff C_q).mp h).1
  have hCpos : 0 < (1 + C_q ^ p) ^ (1 / p) :=
    Real.rpow_pos_of_pos (add_pos zero_lt_one (Real.rpow_pos_of_pos hCq0 p)) _
  have hCle : C_q ≤ (1 + C_q ^ p) ^ (1 / p) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hCq0.le p)
      (by linarith : C_q ^ p ≤ 1 + C_q ^ p) (one_div_pos.mpr hp.pos).le
    rwa [← Real.rpow_mul hCq0.le, mul_one_div_cancel hp.pos.ne', Real.rpow_one] at hpow
  refine ⟨hCpos, fun x A hA ↦ ?_⟩
  have hcomp : ‖x - b.proj A x‖ ≤ C_q * ‖x‖ := h.norm_sub_proj_le hX x hA
  refine ⟨?_, hcomp.trans (mul_le_mul_of_nonneg_right hCle (hX.norm_nonneg x))⟩
  rw [show b.proj A x = x - (x - b.proj A x) by abel]
  exact hp.norm_sub_le_rpow_of_le hX.norm_neg hCq0.le hcomp

/-! ### Section 4: Sharp `p`-Banach truncation bounds -/

private lemma geom_sum_neg_rpow_le {r p : ℝ} (hr : 1 < r) (hp : 0 < p) (N : ℕ) :
    ∑ k ∈ Finset.range N, (r ^ (-((k : ℝ)))) ^ p ≤ (1 - r ^ (-p))⁻¹ := by
  set q : ℝ := r ^ (-p)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hq0 : 0 < q := Real.rpow_pos_of_pos hr0 (-p)
  have hq1 : q < 1 := by
    rw [show q = (r ^ p)⁻¹ from Real.rpow_neg hr0.le p]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hr hp)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hterm : ∀ k : ℕ, (r ^ (-((k : ℝ)))) ^ p = q ^ k := fun k ↦ by
    rw [← Real.rpow_mul hr0.le, ← Real.rpow_natCast q k, ← Real.rpow_mul hr0.le]; congr 1; ring
  simp_rw [hterm]; rw [geom_sum_eq hq1.ne]
  have heq : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
    have : q - 1 ≠ 0 := by linarith
    have : 1 - q ≠ 0 := h1q.ne'
    field_simp; ring
  rw [heq, div_eq_mul_inv]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hq0.le N] : 1 - q ^ N ≤ 1)
      (inv_nonneg.mpr h1q.le)

/-- **Sharp `p`-Banach restricted truncation theorem**:
if `‖P_G(y)‖ ≤ Λ_q * ‖y‖` for greedy `G` and `b` is `C_q`-quasi-greedy in a `p`-Banach space, then
`‖U(x, A)‖ ≤ Λ_q * C_q * etaP p C_q * ‖x‖` for every `x` and greedy set `A` of `x`. -/
theorem norm_restrictedTruncation_le_of_isPSubadditiveNorm
    {K p Λ_q C_q : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (hΛ_pos : 0 < Λ_q) (hΛ : ∀ (y : X) (G : Finset ℕ), b.IsGreedySet y G → ‖b.proj G y‖ ≤ Λ_q * ‖y‖)
    (hC : b.IsQuasiGreedyWith C_q) (x : X) {A : Finset ℕ} (hA : b.IsGreedySet x A) :
    ‖b.restrictedTruncation x A‖ ≤ Λ_q * C_q * etaP p C_q * ‖x‖ := by
  classical
  have hCpos : 0 < C_q := ((b.isQuasiGreedyWith_iff C_q).mp hC).1
  have hAg : ∀ n ∈ A, ∀ k ∉ A, ‖b.coord k x‖ ≤ ‖b.coord n x‖ := (b.isGreedySet_iff x A).mp hA
  have hAp_pos : 0 < NormedSpace.pConvexityConst p := NormedSpace.pConvexityConst_pos hp.pos
  have heta_pos : 0 < etaP p C_q := etaP_pos hp.pos hCpos
  by_cases hAne : A.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, b.restrictedTruncation_empty, hX.norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hΛ_pos.le hCpos.le) heta_pos.le) (hX.norm_nonneg x)
  set α : ℝ := A.inf' hAne (fun n ↦ ‖b.coord n x‖)
  have hα_nn : 0 ≤ α := (Finset.le_inf'_iff hAne _).mpr fun _ _ ↦ norm_nonneg _
  by_cases hα0 : α = 0
  · rw [b.restrictedTruncation_of_nonempty x hAne]
    change ‖((α : ℝ) : 𝕜) • b.indicatorSum (fun n ↦ unitSign (b.coord n x)) A‖ ≤ _
    rw [hα0, RCLike.ofReal_zero, zero_smul, hX.norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hΛ_pos.le hCpos.le) heta_pos.le) (hX.norm_nonneg x)
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nn (Ne.symm hα0)
  obtain ⟨t, ht_mem, _, heta_eq⟩ := exists_isMinOn_etaP hp.pos hCpos
  rw [heta_eq]; have ht0 : 0 < t := ht_mem.1; have ht1 : t < 1 := ht_mem.2
  set r : ℝ := 1 + (NormedSpace.pConvexityConst p)⁻¹ * C_q⁻¹ * t
  have hr_gt1 : 1 < r := by
    linarith [mul_pos (mul_pos (inv_pos.mpr hAp_pos) (inv_pos.mpr hCpos)) ht0]
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  set M : ℝ := A.sup' hAne (fun n ↦ ‖b.coord n x‖)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, M < α * r ^ (N + 1) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (M / (α * (r - 1)))
    have hbern : 1 + (N + 1 : ℕ) * (r - 1) ≤ r ^ (N + 1) := by
      simpa using one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ r) (N + 1)
    have h1 : M < α * (r - 1) * N := (div_lt_iff₀' (mul_pos hα_pos (sub_pos.mpr hr_gt1))).mp hN
    have h2 : (N + 1 : ℕ) * (r - 1) = (N : ℝ) * (r - 1) + (r - 1) := by push_cast; ring
    exact ⟨N, by nlinarith⟩
  let D : ℕ → Finset ℕ := fun k ↦
    A.filter (fun n ↦ α * r ^ k ≤ ‖b.coord n x‖ ∧ ‖b.coord n x‖ < α * r ^ (k + 1))
  let E : ℕ → Finset ℕ := fun k ↦ A.filter (fun n ↦ α * r ^ k ≤ ‖b.coord n x‖)
  have hD_sub_A : ∀ k, D k ⊆ A := fun k ↦ Finset.filter_subset _ A
  have hshell_exists : ∀ n ∈ A, ∃ k ∈ Finset.range (N + 1), n ∈ D k := fun n hn ↦ by
    have hge0 : α * r ^ 0 ≤ ‖b.coord n x‖ := by
      simpa using Finset.inf'_le (fun m ↦ ‖b.coord m x‖) hn
    have hltN : ‖b.coord n x‖ < α * r ^ (N + 1) :=
      (Finset.le_sup' (fun m ↦ ‖b.coord m x‖) hn).trans_lt hN
    have hex : ∃ m : ℕ, ‖b.coord n x‖ < α * r ^ m := ⟨N + 1, hltN⟩
    let m₀ : ℕ := Nat.find hex
    have hm₀_lt : ‖b.coord n x‖ < α * r ^ m₀ := Nat.find_spec hex
    have hm₀_le : m₀ ≤ N + 1 := Nat.find_min' hex hltN
    have hm₀_pos : 0 < m₀ := by
      by_contra h0; have : m₀ = 0 := by omega
      rw [this] at hm₀_lt; linarith
    exact ⟨m₀ - 1, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hn,
      not_lt.mp (Nat.find_min hex (by omega : m₀ - 1 < m₀)),
      by rwa [show m₀ - 1 + 1 = m₀ by omega]⟩⟩
  have hD_disj : Set.Pairwise (Finset.range (N + 1) : Set ℕ) (Disjoint on D) := fun i _ j _ hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro n hni hnj
    have hi := (Finset.mem_filter.mp hni).2; have hj := (Finset.mem_filter.mp hnj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : α * r ^ (i + 1) ≤ α * r ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr_gt1.le (Nat.succ_le_of_lt hlt)) hα_pos.le
      linarith
    · have hle : α * r ^ (j + 1) ≤ α * r ^ i :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr_gt1.le (Nat.succ_le_of_lt hgt)) hα_pos.le
      linarith
  have hbiUnion_D : (Finset.range (N + 1)).biUnion D = A := by
    ext n; simp only [Finset.mem_biUnion]
    exact ⟨fun ⟨k, _, hnk⟩ ↦ hD_sub_A k hnk, hshell_exists n⟩
  have hE_greedy : ∀ k : ℕ, b.IsGreedySet x (E k) := fun k ↦
    (b.isGreedySet_iff x (E k)).mpr fun n hn j hj ↦ by
      have hnA := (Finset.mem_filter.mp hn).1; have hn_ge := (Finset.mem_filter.mp hn).2
      by_cases hjA : j ∈ A
      · exact (not_lt.mp fun hgt ↦ hj (Finset.mem_filter.mpr ⟨hjA, hgt.le⟩)).trans hn_ge
      · exact hAg n hnA j hjA
  have hD_greedy : ∀ k : ℕ, b.IsGreedySet (x - b.proj (E (k + 1)) x) (D k) := fun k ↦
    (b.isGreedySet_iff _ _).mpr fun n hn j hj ↦ by
      have hnA := (Finset.mem_filter.mp hn).1; have hnb := (Finset.mem_filter.mp hn).2
      have hn_not_E : n ∉ E (k + 1) := fun hm ↦ by linarith [(Finset.mem_filter.mp hm).2]
      have hcs : ∀ i, b.coord i (x - b.proj (E (k + 1)) x) =
          if i ∈ E (k + 1) then 0 else b.coord i x := fun i ↦ by
        rw [map_sub, proj_def, b.coord_sum]; split_ifs <;> simp
      rw [hcs n, ite_eq_right hn_not_E, hcs j]
      split_ifs with hjE
      · rw [norm_zero]; exact norm_nonneg _
      · by_cases hjA : j ∈ A
        · have hj1 : ‖b.coord j x‖ < α * r ^ (k + 1) :=
            lt_of_not_ge fun hge ↦ hjE (Finset.mem_filter.mpr ⟨hjA, hge⟩)
          have hj0 : ‖b.coord j x‖ < α * r ^ k :=
            lt_of_not_ge fun hge ↦ hj (Finset.mem_filter.mpr ⟨hjA, hge, hj1⟩)
          exact hj0.le.trans hnb.1
        · exact hAg n hnA j hjA
  have hnorm_proj_D : ∀ k : ℕ, ‖b.proj (D k) x‖ ≤ Λ_q * C_q * ‖x‖ := fun k ↦ by
    have heq : b.proj (D k) x = b.proj (D k) (x - b.proj (E (k + 1)) x) := by
      simp only [proj_def]; refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_not_E : n ∉ E (k + 1) := fun hm ↦ by
        linarith [(Finset.mem_filter.mp hn).2.2, (Finset.mem_filter.mp hm).2]
      rw [map_sub, b.coord_sum, ite_eq_right hn_not_E, sub_zero]
    rw [heq]
    exact (hΛ _ _ (hD_greedy k)).trans ((mul_le_mul_of_nonneg_left
      (hC.norm_sub_proj_le hX x (hE_greedy (k + 1))) hΛ_pos.le).trans_eq (by ring))
  let U : X := b.restrictedTruncation x A
  let shellIdx : ℕ → ℕ := fun n ↦ if h : n ∈ A then Classical.choose (hshell_exists n h) else 0
  have hshell_mem : ∀ n ∈ A, shellIdx n ∈ Finset.range (N + 1) ∧ n ∈ D (shellIdx n) := fun n hn ↦ by
    simpa only [shellIdx, dite_eq_left hn] using Classical.choose_spec (hshell_exists n hn)
  have hshell_eq : ∀ k ∈ Finset.range (N + 1), ∀ n ∈ D k, shellIdx n = k := fun k hk n hnk ↦ by
    have hsp := hshell_mem n (hD_sub_A k hnk)
    by_contra hne; exact Finset.disjoint_left.mp (hD_disj hsp.1 hk hne) hsp.2 hnk
  let term1 : X := ∑ k ∈ Finset.range (N + 1), ((r ^ (-((k : ℝ))) : ℝ) : 𝕜) • b.proj (D k) x
  let coeff : ℕ → ℝ := fun n ↦ (r ^ (-((shellIdx n : ℝ))) * ‖b.coord n x‖ - α) / ((r - 1) * α)
  let term2 : X := ∑ n ∈ A, (((r - 1) * coeff n : ℝ) : 𝕜) •
    (((α : ℝ) : 𝕜) • (unitSign (b.coord n x) • b n))
  have hU_s : U = ∑ n ∈ A, ((α : ℝ) : 𝕜) • (unitSign (b.coord n x) • b n) := by
    simp only [U, b.restrictedTruncation_of_nonempty x hAne, indicatorSum_def, Finset.smul_sum]; rfl
  have hU_eq : U = term1 - term2 := by
    have ht1_s : term1 = ∑ n ∈ A, ((r ^ (-((shellIdx n : ℝ))) * ‖b.coord n x‖ : ℝ) : 𝕜) •
        (unitSign (b.coord n x) • b n) := by
      dsimp only [term1]; rw [← hbiUnion_D, Finset.sum_biUnion hD_disj]
      refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [proj_def, Finset.smul_sum]
      exact Finset.sum_congr rfl fun n hn ↦ by
        rw [hshell_eq k hk n hn, smul_smul, smul_smul, RCLike.ofReal_mul, mul_assoc,
          norm_mul_unitSign]
    have ht2_s : term2 = ∑ n ∈ A, ((r ^ (-((shellIdx n : ℝ))) * ‖b.coord n x‖ - α : ℝ) : 𝕜) •
        (unitSign (b.coord n x) • b n) := by
      dsimp only [term2, coeff]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [smul_smul, ← RCLike.ofReal_mul]; congr 2
      have hr1 : r - 1 ≠ 0 := (sub_pos.mpr hr_gt1).ne'; field_simp [hr1, hα_pos.ne']
    rw [hU_s, ht1_s, ht2_s, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [← sub_smul, ← RCLike.ofReal_sub, sub_sub_cancel]
  have hterm1_pow : ‖term1‖ ^ p ≤ (1 - r ^ (-p))⁻¹ * (Λ_q * C_q * ‖x‖) ^ p := by
    calc ‖term1‖ ^ p ≤ ∑ k ∈ Finset.range (N + 1),
            ‖((r ^ (-((k : ℝ))) : ℝ) : 𝕜) • b.proj (D k) x‖ ^ p :=
          hp.norm_sum_rpow_le hX.norm_zero _ _
      _ ≤ ∑ k ∈ Finset.range (N + 1), (r ^ (-((k : ℝ)))) ^ p * (Λ_q * C_q * ‖x‖) ^ p := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hrk : 0 < r ^ (-((k : ℝ))) := Real.rpow_pos_of_pos hr_pos _
          rw [hX.norm_smul, RCLike.norm_ofReal, abs_of_pos hrk,
            Real.mul_rpow hrk.le (hX.norm_nonneg _)]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hX.norm_nonneg _) (hnorm_proj_D k) hp.pos.le)
            (Real.rpow_nonneg hrk.le p)
      _ = (∑ k ∈ Finset.range (N + 1), (r ^ (-((k : ℝ)))) ^ p) * (Λ_q * C_q * ‖x‖) ^ p := by
          rw [← Finset.sum_mul]
      _ ≤ (1 - r ^ (-p))⁻¹ * (Λ_q * C_q * ‖x‖) ^ p :=
          mul_le_mul_of_nonneg_right (geom_sum_neg_rpow_le hr_gt1 hp.pos (N + 1))
            (Real.rpow_nonneg (mul_nonneg (mul_nonneg hΛ_pos.le hCpos.le) (hX.norm_nonneg x)) p)
  have hcoeff_Icc : ∀ n ∈ A, 0 ≤ coeff n ∧ coeff n ≤ 1 := fun n hn ↦ by
    have hb := (Finset.mem_filter.mp (hshell_mem n hn).2).2
    have hrk_pos : 0 < r ^ (shellIdx n) := pow_pos hr_pos _
    have hrk_eq : r ^ (-((shellIdx n : ℝ))) = (r ^ (shellIdx n))⁻¹ := by
      rw [Real.rpow_neg hr_pos.le, Real.rpow_natCast]
    have hlow : α ≤ r ^ (-((shellIdx n : ℝ))) * ‖b.coord n x‖ := by
      rw [hrk_eq, inv_mul_eq_div, le_div_iff₀ hrk_pos]; exact hb.1
    have hhi : r ^ (-((shellIdx n : ℝ))) * ‖b.coord n x‖ ≤ r * α := by
      rw [hrk_eq, inv_mul_eq_div, div_le_iff₀ hrk_pos]
      exact hb.2.le.trans_eq (by rw [pow_succ]; ring)
    have hden : 0 < (r - 1) * α := mul_pos (sub_pos.mpr hr_gt1) hα_pos
    exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
  have hsubset_bound : ∀ F ⊆ A,
      ‖∑ n ∈ F, ((α : ℝ) : 𝕜) • (unitSign (b.coord n x) • b n)‖ ≤ C_q * ‖U‖ := fun F hFA ↦ by
    have hgAF : b.IsGreedySet U (A \ F) := (b.isGreedySet_iff U (A \ F)).mpr fun i hi j _ ↦ by
      rw [b.coord_restrictedTruncation x hAne i, ite_eq_left (Finset.mem_sdiff.mp hi).1,
        b.coord_restrictedTruncation x hAne j]; split_ifs <;> simp
    have hsub_eq : ∑ n ∈ F, ((α : ℝ) : 𝕜) • (unitSign (b.coord n x) • b n) =
        U - b.proj (A \ F) U := by
      have hpAF : b.proj (A \ F) U =
          ∑ n ∈ A \ F, ((α : ℝ) : 𝕜) • (unitSign (b.coord n x) • b n) := by
        rw [proj_def]; exact Finset.sum_congr rfl fun n hn ↦ by
          rw [b.coord_restrictedTruncation x hAne n, ite_eq_left (Finset.mem_sdiff.mp hn).1,
            smul_smul]
      rw [hpAF, hU_s, ← Finset.sum_sdiff hFA, add_sub_cancel_left]
    rw [hsub_eq]; exact hC.norm_sub_proj_le hX U hgAF
  have hterm2_le : ‖term2‖ ≤ t * ‖U‖ := by
    have hfact : term2 = ((r - 1 : ℝ) : 𝕜) • ∑ n ∈ A, ((coeff n : ℝ) : 𝕜) •
        (((α : ℝ) : 𝕜) • (unitSign (b.coord n x) • b n)) := by
      dsimp only [term2]; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [RCLike.ofReal_mul, mul_smul]
    rw [hfact, hX.norm_smul, RCLike.norm_ofReal, abs_of_pos (sub_pos.mpr hr_gt1)]
    have hconv := hp.norm_sum_smul_le_of_mem_Icc hX.isQuasiNorm A
      (fun n ↦ ((α : ℝ) : 𝕜) • (unitSign (b.coord n x) • b n)) coeff hcoeff_Icc hsubset_bound
    have hceq : (r - 1) * (NormedSpace.pConvexityConst p * C_q) = t := by
      dsimp only [r]; field_simp [hAp_pos.ne', hCpos.ne']; ring
    exact (mul_le_mul_of_nonneg_left hconv (sub_pos.mpr hr_gt1).le).trans_eq
      (by rw [← mul_assoc, ← mul_assoc, mul_assoc (r - 1), hceq])
  have hUp_le : ‖U‖ ^ p ≤ ‖term1‖ ^ p + t ^ p * ‖U‖ ^ p := by
    calc ‖U‖ ^ p = ‖term1 - term2‖ ^ p := by rw [hU_eq]
      _ ≤ ‖term1‖ ^ p + ‖term2‖ ^ p := hp.norm_sub_rpow_le hX.norm_neg term1 term2
      _ ≤ ‖term1‖ ^ p + (t * ‖U‖) ^ p :=
          add_le_add_right (Real.rpow_le_rpow (hX.norm_nonneg _) hterm2_le hp.pos.le) _
      _ = ‖term1‖ ^ p + t ^ p * ‖U‖ ^ p := by rw [Real.mul_rpow ht0.le (hX.norm_nonneg U)]
  have h1tp := one_sub_rpow_pos_of_Ioo hp.pos ht0 ht1
  have h1rp := one_sub_shift_neg_rpow_pos hp.pos hCpos ht0
  have hmain_p : ‖U‖ ^ p ≤ (1 - t ^ p)⁻¹ * (1 - r ^ (-p))⁻¹ * (Λ_q * C_q * ‖x‖) ^ p := by
    have := (le_inv_mul_iff₀ h1tp).mpr (by linarith :
      (1 - t ^ p) * ‖U‖ ^ p ≤ (1 - r ^ (-p))⁻¹ * (Λ_q * C_q * ‖x‖) ^ p)
    simpa only [mul_assoc] using this
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (hX.norm_nonneg U) p) hmain_p
    (one_div_pos.mpr hp.pos).le
  have hB : 0 ≤ Λ_q * C_q * ‖x‖ := mul_nonneg (mul_nonneg hΛ_pos.le hCpos.le) (hX.norm_nonneg x)
  rw [← Real.rpow_mul (hX.norm_nonneg U), mul_one_div_cancel hp.pos.ne', Real.rpow_one,
    Real.mul_rpow (mul_nonneg (inv_nonneg.mpr h1tp.le) (inv_nonneg.mpr h1rp.le))
      (Real.rpow_nonneg hB p),
    Real.mul_rpow (inv_nonneg.mpr h1tp.le) (inv_nonneg.mpr h1rp.le),
    ← Real.rpow_mul hB, mul_one_div_cancel hp.pos.ne', Real.rpow_one,
    Real.inv_rpow h1tp.le, ← Real.rpow_neg h1tp.le,
    Real.inv_rpow h1rp.le, ← Real.rpow_neg h1rp.le] at hroot
  rw [etaPIntegrand_def]; linarith

theorem IsStrongQuasiGreedyWith.norm_restrictedTruncation_le
    {b : MarkushevichBasis 𝕜 X} {K p C_q : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (h : b.IsStrongQuasiGreedyWith C_q) (x : X) {A : Finset ℕ} (hA : b.IsGreedySet x A) :
    ‖b.restrictedTruncation x A‖ ≤ C_q ^ 2 * etaP p C_q * ‖x‖ := by
  have hle := b.norm_restrictedTruncation_le_of_isPSubadditiveNorm hX hp h.1
    (fun y G hG ↦ (h.2 y G hG).1) (h.isQuasiGreedyWith hX) x hA
  linarith [show C_q * C_q * etaP p C_q * ‖x‖ = C_q ^ 2 * etaP p C_q * ‖x‖ by ring]

theorem IsQuasiGreedyWith.norm_restrictedTruncation_le_of_isPSubadditiveNorm
    {b : MarkushevichBasis 𝕜 X} {K p C_q : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (h : b.IsQuasiGreedyWith C_q) (x : X) {A : Finset ℕ} (hA : b.IsGreedySet x A) :
    ‖b.restrictedTruncation x A‖ ≤ (1 + C_q ^ p) ^ (1 / p) * C_q * etaP p C_q * ‖x‖ :=
  have hS := h.isStrongQuasiGreedyWith_of_isPSubadditiveNorm hX hp
  b.norm_restrictedTruncation_le_of_isPSubadditiveNorm hX hp hS.1
    (fun y G hG ↦ (hS.2 y G hG).1) h x hA

theorem IsStrongQuasiGreedyWith.bddAbove_restrictedTruncation_set
    {b : MarkushevichBasis 𝕜 X} {K p C_q : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (h : b.IsStrongQuasiGreedyWith C_q) :
    BddAbove {r : ℝ | ∃ (x : X) (A : Finset ℕ), ‖x‖ ≤ 1 ∧ b.IsGreedySet x A ∧
      r = ‖b.restrictedTruncation x A‖} :=
  ⟨C_q ^ 2 * etaP p C_q, fun _ ⟨x, A, hx, hA, hr⟩ ↦ hr ▸
    (h.norm_restrictedTruncation_le hX hp x hA).trans
      (by nlinarith [mul_nonneg (sq_nonneg C_q) (etaP_pos hp.pos h.1).le])⟩

theorem IsQuasiGreedyWith.bddAbove_restrictedTruncation_set_of_isPSubadditiveNorm
    {b : MarkushevichBasis 𝕜 X} {K p C_q : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (h : b.IsQuasiGreedyWith C_q) :
    BddAbove {r : ℝ | ∃ (x : X) (A : Finset ℕ), ‖x‖ ≤ 1 ∧ b.IsGreedySet x A ∧
      r = ‖b.restrictedTruncation x A‖} :=
  (h.isStrongQuasiGreedyWith_of_isPSubadditiveNorm hX hp).bddAbove_restrictedTruncation_set hX hp

/-- Upper bound on the restricted truncation operator norm `Γ` under strong `C_q`-quasi-greediness
in a `p`-subadditive quasi-normed space: `Γ ≤ C_q ^ 2 * etaP p C_q`. -/
theorem IsStrongQuasiGreedyWith.restrictedTruncationNorm_le
    {b : MarkushevichBasis 𝕜 X} {K p C_q : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (h : b.IsStrongQuasiGreedyWith C_q) :
    b.restrictedTruncationNorm ≤ C_q ^ 2 * etaP p C_q := by
  rw [restrictedTruncationNorm_def]
  refine csSup_le ⟨0, 0, ∅, by rw [hX.norm_zero]; exact zero_le_one, b.isGreedySet_empty 0,
    by simp [hX.norm_zero]⟩ fun _ ⟨x, A, hx, hA, hr⟩ ↦ hr ▸
    (h.norm_restrictedTruncation_le hX hp x hA).trans
      (by nlinarith [mul_nonneg (sq_nonneg C_q) (etaP_pos hp.pos h.1).le])

/-- Upper bound on the restricted truncation operator norm `Γ` under `C_q`-quasi-greediness
in a `p`-subadditive quasi-normed space: `Γ ≤ (1 + C_q ^ p) ^ (1 / p) * C_q * etaP p C_q`. -/
theorem IsQuasiGreedyWith.restrictedTruncationNorm_le
    {b : MarkushevichBasis 𝕜 X} {K p C_q : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (h : b.IsQuasiGreedyWith C_q) :
    b.restrictedTruncationNorm ≤ (1 + C_q ^ p) ^ (1 / p) * C_q * etaP p C_q := by
  have hCpos : 0 < C_q := ((b.isQuasiGreedyWith_iff C_q).mp h).1
  have hM0 : 0 ≤ (1 + C_q ^ p) ^ (1 / p) * C_q * etaP p C_q := by
    have := etaP_pos hp.pos hCpos; positivity
  rw [restrictedTruncationNorm_def]
  refine csSup_le ⟨0, 0, ∅, by rw [hX.norm_zero]; exact zero_le_one, b.isGreedySet_empty 0,
    by simp [hX.norm_zero]⟩ fun _ ⟨x, A, hx, hA, hr⟩ ↦ hr ▸
    (h.norm_restrictedTruncation_le_of_isPSubadditiveNorm hX hp x hA).trans (by nlinarith)

/-- Banach (`p = 1`) specialization of the restricted truncation norm bound under
`C_q`-quasi-greediness: `Γ ≤ (1 + C_q) * C_q * etaP 1 C_q`. -/
theorem IsQuasiGreedyWith.restrictedTruncationNorm_le_banach
    {b : MarkushevichBasis 𝕜 X} {K C_q : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X 1)
    (h : b.IsQuasiGreedyWith C_q) :
    b.restrictedTruncationNorm ≤ (1 + C_q) * C_q * etaP 1 C_q := by
  simpa only [Real.rpow_one, div_one] using h.restrictedTruncationNorm_le hX hp

theorem restrictedTruncationNorm_nonneg {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) :
    0 ≤ b.restrictedTruncationNorm :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ hX.norm_nonneg _

/-- Pointwise restricted truncation bound in terms of `Γ`: `‖U(x, A)‖ ≤ Γ * ‖x‖`. -/
theorem norm_restrictedTruncation_le_restrictedTruncationNorm
    {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (hbdd : BddAbove {r : ℝ | ∃ (x : X) (A : Finset ℕ), ‖x‖ ≤ 1 ∧ b.IsGreedySet x A ∧
      r = ‖b.restrictedTruncation x A‖})
    (x : X) {A : Finset ℕ} (hA : b.IsGreedySet x A) :
    ‖b.restrictedTruncation x A‖ ≤ b.restrictedTruncationNorm * ‖x‖ := by
  by_cases hx : x = 0
  · subst hx; by_cases hAne : A.Nonempty
    · rw [b.restrictedTruncation_of_nonempty 0 hAne]
      simp [map_zero, hX.norm_zero]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, b.restrictedTruncation_empty, hX.norm_zero,
        mul_zero]
  · have hx_pos : 0 < ‖x‖ :=
      lt_of_le_of_ne (hX.norm_nonneg x) (Ne.symm (mt (hX.norm_eq_zero x).mp hx))
    let u : X := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
    have hu_norm : ‖u‖ ≤ 1 := by
      rw [hX.norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hx_pos),
        inv_mul_cancel₀ hx_pos.ne']
    have hu_greedy : b.IsGreedySet u A := (b.isGreedySet_iff u A).mpr fun n hn k hk ↦ by
      simp only [u, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hx_pos)]
      exact mul_le_mul_of_nonneg_left ((b.isGreedySet_iff x A).mp hA n hn k hk)
        (inv_pos.mpr hx_pos).le
    have hu_trunc : ‖b.restrictedTruncation u A‖ = ‖x‖⁻¹ * ‖b.restrictedTruncation x A‖ := by
      by_cases hAne : A.Nonempty
      · rw [b.restrictedTruncation_of_nonempty u hAne, b.restrictedTruncation_of_nonempty x hAne]
        have hinf : A.inf' hAne (fun n ↦ ‖b.coord n u‖) =
            ‖x‖⁻¹ * A.inf' hAne (fun n ↦ ‖b.coord n x‖) := by
          have hfn : (fun n ↦ ‖b.coord n u‖) = fun n ↦ ‖x‖⁻¹ * ‖b.coord n x‖ := by
            ext n; simp only [u, map_smul, norm_smul, RCLike.norm_ofReal,
              abs_of_pos (inv_pos.mpr hx_pos)]
          rw [hfn]; refine le_antisymm ?_ ((Finset.le_inf'_iff hAne _).mpr fun n hn ↦
            mul_le_mul_of_nonneg_left (Finset.inf'_le (fun m ↦ ‖b.coord m x‖) hn)
              (inv_pos.mpr hx_pos).le)
          obtain ⟨n₀, hn₀, hmin⟩ := Finset.exists_mem_eq_inf' hAne (fun n ↦ ‖b.coord n x‖)
          rw [hmin]; exact Finset.inf'_le (fun n ↦ ‖x‖⁻¹ * ‖b.coord n x‖) hn₀
        have hsign : b.indicatorSum (fun n ↦ unitSign (b.coord n u)) A =
            b.indicatorSum (fun n ↦ unitSign (b.coord n x)) A := by
          simp only [indicatorSum_def]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [map_smul, smul_eq_mul, unitSign_ofReal_mul (inv_pos.mpr hx_pos)]
        rw [hinf, hsign, RCLike.ofReal_mul, mul_smul, hX.norm_smul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hx_pos)]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, b.restrictedTruncation_empty,
          b.restrictedTruncation_empty, hX.norm_zero, mul_zero]
    have hle : ‖b.restrictedTruncation u A‖ ≤ b.restrictedTruncationNorm :=
      le_csSup hbdd ⟨u, A, hu_norm, hu_greedy, rfl⟩
    rwa [hu_trunc, inv_mul_le_iff₀ hx_pos, mul_comm] at hle

/-- Upper bound on the full truncation operator norm `Υ` under `C_q`-quasi-greediness
in a `p`-subadditive quasi-normed space: `Υ ≤ (C_q ^ p + Γ ^ p) ^ (1 / p)`. -/
theorem IsQuasiGreedyWith.truncationNorm_le
    {b : MarkushevichBasis 𝕜 X} {K p C_q : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (h : b.IsQuasiGreedyWith C_q) :
    b.truncationNorm ≤ (C_q ^ p + b.restrictedTruncationNorm ^ p) ^ (1 / p) := by
  have hCpos : 0 < C_q := ((b.isQuasiGreedyWith_iff C_q).mp h).1
  have hbdd := h.bddAbove_restrictedTruncation_set_of_isPSubadditiveNorm hX hp
  rw [truncationNorm_def]
  refine csSup_le ⟨0, 0, ∅, by rw [hX.norm_zero]; exact zero_le_one, b.isGreedySet_empty 0,
    by simp [hX.norm_zero]⟩ fun _ ⟨x, A, hx, hA, hr⟩ ↦ ?_
  rw [hr, truncation_def]
  have hpow : ‖b.restrictedTruncation x A + (x - b.proj A x)‖ ^ p ≤
      C_q ^ p + b.restrictedTruncationNorm ^ p :=
    (hp.norm_add_rpow_le _ _).trans <| by
      rw [add_comm (C_q ^ p)]
      exact add_le_add
        (Real.rpow_le_rpow (hX.norm_nonneg _) (le_csSup hbdd ⟨x, A, hx, hA, rfl⟩) hp.pos.le)
        (Real.rpow_le_rpow (hX.norm_nonneg _)
          ((h.norm_sub_proj_le hX x hA).trans (by nlinarith)) hp.pos.le)
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (hX.norm_nonneg _) p) hpow
    (one_div_pos.mpr hp.pos).le
  rwa [← Real.rpow_mul (hX.norm_nonneg _), mul_one_div_cancel hp.pos.ne', Real.rpow_one] at hroot

/-- Upper bound on the full truncation operator norm `Υ` under strong `C_q`-quasi-greediness
in a `p`-subadditive quasi-normed space: `Υ ≤ (C_q ^ p + Γ ^ p) ^ (1 / p)`. -/
theorem IsStrongQuasiGreedyWith.truncationNorm_le
    {b : MarkushevichBasis 𝕜 X} {K p C_q : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (h : b.IsStrongQuasiGreedyWith C_q) :
    b.truncationNorm ≤ (C_q ^ p + b.restrictedTruncationNorm ^ p) ^ (1 / p) :=
  (h.isQuasiGreedyWith hX).truncationNorm_le hX hp

/-- **Level truncation bound**: for `0 ≤ α` and a greedy set `A` of `x` with `α ≤ ‖coord n x‖` on
`A`, `‖T_α(x, A)‖ ≤ (C_q ^ p + Γ ^ p) ^ (1 / p) * ‖x‖` under `C_q`-quasi-greediness. -/
theorem IsQuasiGreedyWith.norm_levelTruncation_le
    {b : MarkushevichBasis 𝕜 X} {K p C_q α : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (h : b.IsQuasiGreedyWith C_q) (hα : 0 ≤ α)
    (x : X) {A : Finset ℕ} (hA : b.IsGreedySet x A) (hαA : ∀ n ∈ A, α ≤ ‖b.coord n x‖) :
    ‖b.levelTruncation α x A‖ ≤ (C_q ^ p + b.restrictedTruncationNorm ^ p) ^ (1 / p) * ‖x‖ := by
  have hCpos : 0 < C_q := ((b.isQuasiGreedyWith_iff C_q).mp h).1
  have hbdd := h.bddAbove_restrictedTruncation_set_of_isPSubadditiveNorm hX hp
  have hΓ0 := b.restrictedTruncationNorm_nonneg hX
  have hpart1 : ‖(α : 𝕜) • b.indicatorSum (fun n ↦ unitSign (b.coord n x)) A‖ ≤
      b.restrictedTruncationNorm * ‖x‖ := by
    by_cases hAne : A.Nonempty
    · set m : ℝ := A.inf' hAne (fun n ↦ ‖b.coord n x‖)
      have hα_le_m : α ≤ m := (Finset.le_inf'_iff hAne _).mpr hαA
      by_cases hm0 : m = 0
      · rw [le_antisymm (hm0 ▸ hα_le_m) hα, RCLike.ofReal_zero, zero_smul, hX.norm_zero]
        exact mul_nonneg hΓ0 (hX.norm_nonneg x)
      · have hm_pos : 0 < m := lt_of_le_of_ne (hα.trans hα_le_m) (Ne.symm hm0)
        have hrew : (α : 𝕜) • b.indicatorSum (fun n ↦ unitSign (b.coord n x)) A =
            ((α / m : ℝ) : 𝕜) • b.restrictedTruncation x A := by
          rw [b.restrictedTruncation_of_nonempty x hAne, smul_smul, ← RCLike.ofReal_mul]
          congr 2; exact (div_mul_cancel₀ α hm_pos.ne').symm
        rw [hrew, hX.norm_smul, RCLike.norm_ofReal, abs_of_nonneg (div_nonneg hα hm_pos.le)]
        have hle1 : α / m ≤ 1 := (div_le_one hm_pos).mpr hα_le_m
        have hUle := b.norm_restrictedTruncation_le_restrictedTruncationNorm hX hbdd x hA
        exact (mul_le_mul_of_nonneg_right hle1 (hX.norm_nonneg _)).trans ((one_mul _).le.trans hUle)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, b.indicatorSum_empty, smul_zero, hX.norm_zero]
      exact mul_nonneg hΓ0 (hX.norm_nonneg x)
  have hpow : ‖b.levelTruncation α x A‖ ^ p ≤
      (C_q ^ p + b.restrictedTruncationNorm ^ p) * ‖x‖ ^ p := by
    rw [levelTruncation_def]
    exact ((hp.norm_add_rpow_le _ _).trans (add_le_add
      (Real.rpow_le_rpow (hX.norm_nonneg _) hpart1 hp.pos.le)
      (Real.rpow_le_rpow (hX.norm_nonneg _) (h.norm_sub_proj_le hX x hA) hp.pos.le))).trans_eq (by
        rw [Real.mul_rpow hΓ0 (hX.norm_nonneg x), Real.mul_rpow hCpos.le (hX.norm_nonneg x)]; ring)
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (hX.norm_nonneg _) p) hpow
    (one_div_pos.mpr hp.pos).le
  rwa [← Real.rpow_mul (hX.norm_nonneg _), mul_one_div_cancel hp.pos.ne', Real.rpow_one,
    Real.mul_rpow (add_nonneg (Real.rpow_nonneg hCpos.le p) (Real.rpow_nonneg hΓ0 p))
      (Real.rpow_nonneg (hX.norm_nonneg x) p),
    ← Real.rpow_mul (hX.norm_nonneg x), mul_one_div_cancel hp.pos.ne', Real.rpow_one] at hroot

/-- **Level truncation bound**: for `0 ≤ α` and a greedy set `A` of `x` with `α ≤ ‖coord n x‖` on
`A`, `‖T_α(x, A)‖ ≤ (C_q ^ p + Γ ^ p) ^ (1 / p) * ‖x‖` under strong `C_q`-quasi-greediness. -/
theorem IsStrongQuasiGreedyWith.norm_levelTruncation_le
    {b : MarkushevichBasis 𝕜 X} {K p C_q α : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (h : b.IsStrongQuasiGreedyWith C_q) (hα : 0 ≤ α)
    (x : X) {A : Finset ℕ} (hA : b.IsGreedySet x A) (hαA : ∀ n ∈ A, α ≤ ‖b.coord n x‖) :
    ‖b.levelTruncation α x A‖ ≤ (C_q ^ p + b.restrictedTruncationNorm ^ p) ^ (1 / p) * ‖x‖ :=
  (h.isQuasiGreedyWith hX).norm_levelTruncation_le hX hp hα x hA hαA

/-- Level truncation bound in the form `2 ^ (1 / p) * C_q ^ 2 * etaP p C_q * ‖x‖`. -/
theorem IsStrongQuasiGreedyWith.norm_levelTruncation_le_two_rpow
    {b : MarkushevichBasis 𝕜 X} {K p C_q α : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (h : b.IsStrongQuasiGreedyWith C_q) (hα : 0 ≤ α)
    (x : X) {A : Finset ℕ} (hA : b.IsGreedySet x A) (hαA : ∀ n ∈ A, α ≤ ‖b.coord n x‖) :
    ‖b.levelTruncation α x A‖ ≤ (2 : ℝ) ^ (1 / p) * C_q ^ 2 * etaP p C_q * ‖x‖ := by
  have hΓ0 := b.restrictedTruncationNorm_nonneg hX
  have hM0 : 0 ≤ C_q ^ 2 * etaP p C_q := mul_nonneg (sq_nonneg C_q) (etaP_pos hp.pos h.1).le
  have hCle : C_q ≤ C_q ^ 2 * etaP p C_q := by nlinarith [h.one_le, one_le_etaP hp.pos h.1]
  have hsum : C_q ^ p + b.restrictedTruncationNorm ^ p ≤ 2 * (C_q ^ 2 * etaP p C_q) ^ p := by
    have := Real.rpow_le_rpow h.1.le hCle hp.pos.le
    have := Real.rpow_le_rpow hΓ0 (h.restrictedTruncationNorm_le hX hp) hp.pos.le; linarith
  have hroot := Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg h.1.le p) (Real.rpow_nonneg hΓ0 p))
    hsum (one_div_pos.mpr hp.pos).le
  rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hM0 p),
    ← Real.rpow_mul hM0, mul_one_div_cancel hp.pos.ne', Real.rpow_one] at hroot
  exact (h.norm_levelTruncation_le hX hp hα x hA hαA).trans
    ((mul_le_mul_of_nonneg_right hroot (hX.norm_nonneg x)).trans_eq (by ring))

end TruncationOps

/-! ### Section 5: `WithRenorm` and qualitative boundedness in arbitrary quasi-Banach spaces -/

/-- Type synonym equipping `X` with an equivalent norm function `N : X → ℝ`. -/
@[expose] def WithRenorm (X : Type*) (_N : X → ℝ) : Type _ := X

namespace WithRenorm

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [UniformSpace X] [Bornology X] (N : X → ℝ)

instance : AddCommGroup (WithRenorm X N) := inferInstanceAs (AddCommGroup X)

instance : Module 𝕜 (WithRenorm X N) := inferInstanceAs (Module 𝕜 X)

instance : UniformSpace (WithRenorm X N) := inferInstanceAs (UniformSpace X)

instance : Bornology (WithRenorm X N) := inferInstanceAs (Bornology X)

instance : Norm (WithRenorm X N) := ⟨N⟩

omit [AddCommGroup X] [UniformSpace X] [Bornology X] in
@[simp, grind =] theorem norm_eq (x : WithRenorm X N) : ‖x‖ = N x := (rfl)

theorem isQuasiNormedSpace [Norm X] {K K' c₁ c₂ : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hN : NormedSpace.IsQuasiNormFun 𝕜 K' N)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlo : ∀ x : X, c₁ * ‖x‖ ≤ N x) (hhi : ∀ x : X, N x ≤ c₂ * ‖x‖) :
    NormedSpace.IsQuasiNormedSpace 𝕜 (WithRenorm X N) K' := by
  rw [NormedSpace.isQuasiNormedSpace_iff]
  refine ⟨hN.one_le, hN.nonneg, hN.eq_zero_iff, hN.smul, hN.add_le, ?_, ?_⟩
  · refine Filter.hasBasis_iff.mpr fun (U : Set (X × X)) ↦ ?_
    change U ∈ 𝓤 X ↔ ∃ i : ℝ, 0 < i ∧ {p : X × X | N (p.1 - p.2) < i} ⊆ U
    rw [hX.uniformity_hasBasis.mem_iff]
    refine ⟨fun ⟨ε, hε, hU⟩ ↦ ⟨c₁ * ε, mul_pos hc₁ hε, fun p hp ↦ hU ?_⟩,
      fun ⟨δ, hδ, hU⟩ ↦ ⟨δ / c₂, div_pos hδ hc₂, fun p hp ↦ hU ?_⟩⟩
    · exact lt_of_mul_lt_mul_left ((hlo _).trans_lt (hp : N (p.1 - p.2) < c₁ * ε)) hc₁.le
    · exact (hhi _).trans_lt ((mul_lt_mul_iff_right₀ hc₂).mpr (hp : ‖p.1 - p.2‖ < δ / c₂)
        |>.trans_eq (mul_div_cancel₀ δ hc₂.ne'))
  · intro (s : Set X)
    change Bornology.IsBounded (α := X) s ↔ ∃ R : ℝ, ∀ x ∈ s, N x ≤ R
    rw [hX.isBounded_iff]
    exact ⟨fun ⟨R, hR⟩ ↦ ⟨c₂ * max R 0, fun x hx ↦
        (hhi x).trans (mul_le_mul_of_nonneg_left ((hR x hx).trans (le_max_left _ _)) hc₂.le)⟩,
      fun ⟨R, hR⟩ ↦ ⟨max R 0 / c₁, fun x hx ↦
        (le_div_iff₀' hc₁).mpr ((hlo x).trans ((hR x hx).trans (le_max_left _ _)))⟩⟩

/-- Transfer a semi-normalized Markushevich basis from `X` to `WithRenorm X N`. -/
@[expose] def transferBasis [Norm X] {K c₁ c₂ : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (b : MarkushevichBasis 𝕜 X) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlo : ∀ x : X, c₁ * ‖x‖ ≤ N x) (hhi : ∀ x : X, N x ≤ c₂ * ‖x‖) :
    MarkushevichBasis 𝕜 (WithRenorm X N) where
  basis := b.basis
  coord := b.coord
  biorthogonal := b.biorthogonal
  dense_span := b.dense_span
  total := b.total
  seminormalized := by
    obtain ⟨d₁, d₂, hd₁, hbn, hcn⟩ := b.seminormalized
    refine ⟨c₁ * d₁, max (c₂ * d₂) (d₂ / c₁), mul_pos hc₁ hd₁, fun n ↦
      ⟨(mul_le_mul_of_nonneg_left (hbn n).1 hc₁.le).trans (hlo (b n)),
       (hhi (b n)).trans ((mul_le_mul_of_nonneg_left (hbn n).2 hc₂.le).trans (le_max_left _ _))⟩,
      fun n (x : X) ↦ ?_⟩
    have hd₂ : 0 ≤ d₂ := (hd₁.trans_le ((hbn 0).1.trans (hbn 0).2)).le
    have h1 : ‖b.coord n x‖ ≤ (d₂ / c₁) * N x :=
      (hcn n x).trans ((mul_le_mul_of_nonneg_left ((le_div_iff₀' hc₁).mpr (hlo x)) hd₂).trans_eq
        (by ring))
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      ((mul_nonneg hc₁.le (hX.norm_nonneg x)).trans (hlo x)))

/-- The canonical Aoki–Rolewicz `p`-subadditive renorming on a `K`-quasi-normed space `X`. -/
noncomputable abbrev aokiRolewiczNorm [Norm X] (K : ℝ) : X → ℝ :=
  NormedSpace.pNormRenorm (norm : X → ℝ) (NormedSpace.aokiRolewiczExponent K)

theorem isPSubadditiveNorm_aokiRolewicz [Norm X] {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) :
    NormedSpace.IsPSubadditiveNorm (WithRenorm X (aokiRolewiczNorm K))
      (NormedSpace.aokiRolewiczExponent K) :=
  (NormedSpace.isPSubadditiveNorm_iff _ _).mpr ⟨NormedSpace.aokiRolewiczExponent_pos hX.one_le,
    NormedSpace.aokiRolewiczExponent_le_one hX.one_le,
    fun x ↦ hX.isQuasiNorm.isQuasiNormFun_pNormRenorm.nonneg x,
    fun x y ↦ hX.isQuasiNorm.pNormRenorm_add_rpow_le x y⟩

theorem isQuasiNormedSpace_aokiRolewicz [Norm X] {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) :
    NormedSpace.IsQuasiNormedSpace 𝕜 (WithRenorm X (aokiRolewiczNorm K))
      ((2 : ℝ) ^ (1 / NormedSpace.aokiRolewiczExponent K - 1)) :=
  isQuasiNormedSpace (aokiRolewiczNorm K) hX hX.isQuasiNorm.isQuasiNormFun_pNormRenorm
    (Real.rpow_pos_of_pos (by norm_num) _) one_pos
    (fun x ↦ hX.isQuasiNorm.le_pNormRenorm x)
    (fun x ↦ by simpa only [one_mul] using hX.isQuasiNorm.pNormRenorm_le x)

end WithRenorm

section QualitativeBound

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
  [UniformSpace X] [Bornology X]

/-- **Uniform boundedness of truncation operators in any quasi-Banach space**:
for every quasi-greedy basis `b` of an arbitrary `K`-quasi-normed space `X`, there exists `C > 0`
with `‖U(x, A)‖ ≤ C * ‖x‖` and `‖T(x, A)‖ ≤ C * ‖x‖` for every `x` and greedy set `A` of `x`. -/
theorem IsQuasiGreedy.exists_truncation_bound {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hq : b.IsQuasiGreedy) :
    ∃ C > (0 : ℝ), ∀ (x : X) (A : Finset ℕ), b.IsGreedySet x A →
      ‖b.restrictedTruncation x A‖ ≤ C * ‖x‖ ∧ ‖b.truncation x A‖ ≤ C * ‖x‖ := by
  obtain ⟨C_q, hCq⟩ := b.isQuasiGreedy_iff.mp hq
  have hCq0 : 0 < C_q := ((b.isQuasiGreedyWith_iff C_q).mp hCq).1
  set p := NormedSpace.aokiRolewiczExponent K
  set N := WithRenorm.aokiRolewiczNorm (X := X) K
  have hp0 : 0 < p := NormedSpace.aokiRolewiczExponent_pos hX.one_le
  have hc₁ : 0 < (4 : ℝ) ^ (-(1 / p)) := Real.rpow_pos_of_pos (by norm_num) _
  have hlo : ∀ x : X, (4 : ℝ) ^ (-(1 / p)) * ‖x‖ ≤ N x := fun x ↦ hX.isQuasiNorm.le_pNormRenorm x
  have hhi : ∀ x : X, N x ≤ 1 * ‖x‖ := fun x ↦ by
    simpa only [one_mul] using hX.isQuasiNorm.pNormRenorm_le x
  let hX' := WithRenorm.isQuasiNormedSpace_aokiRolewicz (𝕜 := 𝕜) hX
  let hp' := WithRenorm.isPSubadditiveNorm_aokiRolewicz (𝕜 := 𝕜) hX
  let b' := WithRenorm.transferBasis N hX b hc₁ one_pos hlo hhi
  set C_q' : ℝ := C_q / (4 : ℝ) ^ (-(1 / p))
  have hCq' : b'.IsQuasiGreedyWith C_q' := by
    rw [b'.isQuasiGreedyWith_iff]; refine ⟨div_pos hCq0 hc₁, fun m (x : WithRenorm X N) ↦ ?_⟩
    obtain ⟨A₀, hA₀c, hA₀g⟩ := b'.exists_isGreedySet_card hX' m x
    rw [b'.gammaError_def]
    refine csSup_le ⟨‖x - b'.proj A₀ x‖, A₀, hA₀c, hA₀g, rfl⟩ fun _ ⟨A, _, hAg, hr⟩ ↦ ?_
    rw [hr]; let x₀ : X := x
    have hAg' : b.IsGreedySet x₀ A := (b.isGreedySet_iff _ _).mpr ((b'.isGreedySet_iff _ _).mp hAg)
    have hpeq : b'.proj A x = b.proj A x₀ := by rw [b'.proj_def, b.proj_def]; rfl
    have h2 : N (x₀ - b.proj A x₀) ≤ ‖x₀ - b.proj A x₀‖ := hX.isQuasiNorm.pNormRenorm_le _
    rw [WithRenorm.norm_eq, WithRenorm.norm_eq, hpeq]
    exact (h2.trans (hCq.norm_sub_proj_le hX x₀ hAg')).trans ((mul_le_mul_of_nonneg_left
      ((le_div_iff₀' hc₁).mpr (hlo x₀)) hCq0.le).trans_eq (by dsimp only [C_q']; ring))
  set Γ' : ℝ := (1 + C_q' ^ p) ^ (1 / p) * C_q' * etaP p C_q'
  have hCq'0 : 0 < C_q' := div_pos hCq0 hc₁
  have hΓ'_pos : 0 < Γ' := mul_pos (mul_pos
    (Real.rpow_pos_of_pos (add_pos zero_lt_one (Real.rpow_pos_of_pos hCq'0 p)) _) hCq'0)
    (etaP_pos hp0 hCq'0)
  set C₁ : ℝ := Γ' / (4 : ℝ) ^ (-(1 / p))
  refine ⟨max C₁ (K * (C₁ + C_q)), lt_of_lt_of_le (div_pos hΓ'_pos hc₁) (le_max_left _ _),
    fun x A hA ↦ ?_⟩
  have hA' : b'.IsGreedySet (x : WithRenorm X N) A :=
    (b'.isGreedySet_iff _ _).mpr ((b.isGreedySet_iff _ _).mp hA)
  have hU' : N (b.restrictedTruncation x A) ≤ Γ' * N x :=
    hCq'.norm_restrictedTruncation_le_of_isPSubadditiveNorm hX' hp' (x : WithRenorm X N) hA'
  have hU : ‖b.restrictedTruncation x A‖ ≤ C₁ * ‖x‖ := by
    have hle := (le_div_iff₀' hc₁).mpr ((hlo _).trans (hU'.trans (mul_le_mul_of_nonneg_left
      (hX.isQuasiNorm.pNormRenorm_le x) hΓ'_pos.le)))
    linarith [show Γ' * ‖x‖ / (4 : ℝ) ^ (-(1 / p)) = C₁ * ‖x‖ by dsimp only [C₁]; ring]
  have hT : ‖b.truncation x A‖ ≤ K * (C₁ + C_q) * ‖x‖ := by
    rw [truncation_def]
    exact (hX.norm_add_le _ _).trans ((mul_le_mul_of_nonneg_left
      (add_le_add hU (hCq.norm_sub_proj_le hX x hA)) (zero_le_one.trans hX.one_le)).trans_eq
      (by ring))
  exact ⟨hU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hX.norm_nonneg x)),
    hT.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hX.norm_nonneg x))⟩

theorem IsQuasiGreedy.bddAbove_restrictedTruncation_set {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hq : b.IsQuasiGreedy) :
    BddAbove {r : ℝ | ∃ (x : X) (A : Finset ℕ), ‖x‖ ≤ 1 ∧ b.IsGreedySet x A ∧
      r = ‖b.restrictedTruncation x A‖} :=
  let ⟨C, hC, hb⟩ := hq.exists_truncation_bound hX
  ⟨C, fun _ ⟨x, A, hx, hA, hr⟩ ↦ hr ▸ (hb x A hA).1.trans (by nlinarith)⟩

theorem IsQuasiGreedy.bddAbove_truncation_set {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hq : b.IsQuasiGreedy) :
    BddAbove {r : ℝ | ∃ (x : X) (A : Finset ℕ), ‖x‖ ≤ 1 ∧ b.IsGreedySet x A ∧
      r = ‖b.truncation x A‖} :=
  let ⟨C, hC, hb⟩ := hq.exists_truncation_bound hX
  ⟨C, fun _ ⟨x, A, hx, hA, hr⟩ ↦ hr ▸ (hb x A hA).2.trans (by nlinarith)⟩

end QualitativeBound

end MarkushevichBasis

end GreedyBasis

/-! ### Section 6: Concrete witnesses on `C₀(ℕ, ℝ)` -/

namespace ZeroAtInftyContinuousMap

/-- Concrete witness: the canonical basis of `C₀(ℕ, ℝ)` is strongly `1`-quasi-greedy. -/
theorem markushevichBasis_isStrongQuasiGreedyWith_one :
    markushevichBasis.IsStrongQuasiGreedyWith 1 :=
  let hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℝ C₀(ℕ, ℝ)
  ⟨one_pos, fun x A hA ↦ ⟨((markushevichBasis.isUnconditionalWith_iff 1).mp
    markushevichBasis_isUnconditionalWith_one).2 A x,
    (markushevichBasis_isGreedyWith_one.isQuasiGreedyWith hX).norm_sub_proj_le hX x hA⟩⟩

/-- Concrete witness: on `C₀(ℕ, ℝ)`, the restricted truncation operator norm equals `1`. -/
theorem markushevichBasis_restrictedTruncationNorm_eq_one :
    markushevichBasis.restrictedTruncationNorm = 1 := by
  have h1 : ∀ (x : C₀(ℕ, ℝ)) (A : Finset ℕ),
      ‖markushevichBasis.restrictedTruncation x A‖ ≤ ‖x‖ := fun x A ↦ by
    by_cases hAne : A.Nonempty
    · rw [markushevichBasis.restrictedTruncation_of_nonempty x hAne]
      set α : ℝ := A.inf' hAne (fun n ↦ ‖markushevichBasis.coord n x‖)
      have hα_nn : 0 ≤ α := (Finset.le_inf'_iff hAne _).mpr fun _ _ ↦ norm_nonneg _
      obtain ⟨a, ha⟩ := hAne
      have hα_le : α ≤ ‖x‖ := (Finset.inf'_le (fun n ↦ ‖markushevichBasis.coord n x‖) ha).trans
        (by simpa using norm_coe_le_norm x a)
      rw [norm_smul, Real.norm_eq_abs, RCLike.ofReal_real_eq_id, id_eq, abs_of_nonneg hα_nn]
      have hind : ‖markushevichBasis.indicatorSum
          (fun n ↦ GreedyBasis.unitSign (markushevichBasis.coord n x)) A‖ ≤ 1 := by
        refine (norm_le zero_le_one).2 fun i ↦ ?_
        rw [GreedyBasis.MarkushevichBasis.indicatorSum_def, FunLike.coe_sum, Finset.sum_apply]
        have hterm : ∀ n ∈ A, (GreedyBasis.unitSign (markushevichBasis.coord n x) •
            markushevichBasis n) i =
            if n = i then GreedyBasis.unitSign (markushevichBasis.coord n x) else 0 := fun n _ ↦ by
          rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, markushevichBasis_apply, single_apply]
          by_cases h : n = i
          · subst h; simp
          · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; split_ifs
        · exact (GreedyBasis.norm_unitSign _).le
        · simp
      exact (mul_le_mul_of_nonneg_left hind hα_nn).trans ((mul_one α).le.trans hα_le)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne,
        GreedyBasis.MarkushevichBasis.restrictedTruncation_empty, norm_zero]
      exact norm_nonneg x
  refine le_antisymm ?_ ?_
  · rw [GreedyBasis.MarkushevichBasis.restrictedTruncationNorm_def]
    exact csSup_le ⟨0, 0, ∅, by simp, markushevichBasis.isGreedySet_empty 0, by simp⟩
      fun _ ⟨x, A, hx, _, hr⟩ ↦ hr ▸ (h1 x A).trans hx
  · have hg : markushevichBasis.IsGreedySet (markushevichBasis 0) {0} :=
      (markushevichBasis.isGreedySet_iff _ _).mpr fun n hn k hk ↦ by
        rw [Finset.mem_singleton.mp hn]
        simp [show k ≠ 0 from fun h ↦ hk (Finset.mem_singleton.mpr h)]
    have hval : ‖markushevichBasis.restrictedTruncation (markushevichBasis 0) {0}‖ = 1 := by
      rw [markushevichBasis.restrictedTruncation_of_nonempty _ (Finset.singleton_nonempty 0)]
      simp [GreedyBasis.MarkushevichBasis.indicatorSum_def, norm_single]
    exact hval ▸ le_csSup ⟨1, fun _ ⟨x, A, hx, _, hr⟩ ↦ hr ▸ (h1 x A).trans hx⟩
      ⟨markushevichBasis 0, {0}, by simp [norm_single], hg, rfl⟩

end ZeroAtInftyContinuousMap
