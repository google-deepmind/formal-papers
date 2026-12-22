/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Retarded Time, Subsonic Contraction, and Regularity off the Worldline

For wave speed $c > 0$, trajectory $b : \mathbb{R} \to E$, observation point $x \in E$, and time
$t \in \mathbb{R}$, the *retarded time* $r = t_{\mathrm{ret}}(x, t)$ solves
$r + \|x - b(r)\| / c = t$, equivalently $r = t - \|x - b(r)\| / c$. When $b$ is $K$-Lipschitz with
$K < c$, the fixed-point map $s \mapsto t - \|x - b(s)\| / c$ contracts on $\mathbb{R}$ with factor
$K / c < 1$, giving unique retarded times, global order homeomorphism invertibility with
$s \mapsto s + \|x - b(s)\| / c$, global space-time Lipschitz and perturbation bounds, and $C^1$
regularity off the worldline $x = b(t_{\mathrm{ret}}(x, t))$ governed by the Doppler factor
$\kappa(x, r) = 1 - \langle b'(r), x - b(r) \rangle / (c \|x - b(r)\|)$. We also provide interval
clamping `LienardWiechert.clampIcc` for compact-interval $C^1$ curves and a supersonic
non-uniqueness witness when $K > c$.

## Main declarations

* `LienardWiechert.arrivalTimeMap`, `LienardWiechert.retardedFixedPointMap`,
  `LienardWiechert.retardedTime`: arrival time, retarded fixed-point operator, and
  proof-argument-free retarded time.
* `LienardWiechert.contractingWith_retardedFixedPointMap`,
  `LienardWiechert.existsUnique_retardedFixedPoint`, `LienardWiechert.retardedTime_eq_self_iff`,
  `LienardWiechert.eq_worldline_retardedTime_iff`, `LienardWiechert.arrivalTimeMap_sub_bounds`,
  `LienardWiechert.retardedTimeHomeomorph`: Banach contraction, worldline coincidence, two-sided
  arrival bounds, uniqueness, and homeomorphism `ℝ ≃ₜ ℝ`.
* `LienardWiechert.abs_retardedTime_sub_le`, `LienardWiechert.abs_retardedTime_sub_le_time`,
  `LienardWiechert.abs_retardedTime_sub_le_space`,
  `LienardWiechert.continuous_retardedTime_uncurry`, `LienardWiechert.setOf_ne_worldline_eq`,
  `LienardWiechert.abs_retardedTime_sub_le_of_eq_sub_norm_div`,
  `LienardWiechert.abs_retardedTime_sub_retardedTime_le`:
  global Lipschitz regularity, joint continuity, worldline complement identity, and general
  trajectory-perturbation bounds.
* `LienardWiechert.dopplerFactor`, `LienardWiechert.dopplerFactorWithin`,
  `LienardWiechert.hasDerivAt_arrivalTimeMap`, `LienardWiechert.hasDerivAt_retardedTime`,
  `LienardWiechert.hasFDerivAt_retardedTime_uncurry`,
  `LienardWiechert.contDiffOn_retardedTime_uncurry`:
  Doppler bounds and $C^1$ calculus off the worldline.
* `LienardWiechert.clampIcc`, `LienardWiechert.lipschitzWith_clampIcc`,
  `LienardWiechert.retardedTime_clampIcc_mem_Icc_iff`,
  `LienardWiechert.retardedTime_clampIcc_mem_Icc`,
  `LienardWiechert.contDiffOn_retardedTime_clampIcc`,
  `LienardWiechert.contDiffOn_dopplerFactorWithin`:
  closed-interval clamping and $C^1$ retarded-time calculus on compact emission intervals.
* `LienardWiechert.exists_ne_fixedPoint_of_supersonic`: supersonic non-uniqueness sharpness witness.

## References

* Hanin Al Jebawy, Abdellatif El Badia, Faouzi Triki, *Inverse moving point source problem for
  the wave equation*, arXiv:2203.07164 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped NNReal Topology RealInnerProductSpace ContDiff

namespace LienardWiechert

/-! ### Arrival time, fixed-point operator, and subsonic contraction -/

section Normed

variable {E : Type*} [NormedAddCommGroup E]

/-- Forward light-cone arrival time $s + \|x - b(s)\| / c$. -/
def arrivalTimeMap (c : ℝ) (b : ℝ → E) (x : E) (s : ℝ) : ℝ := s + ‖x - b s‖ / c

theorem arrivalTimeMap_def (c : ℝ) (b : ℝ → E) (x : E) :
    arrivalTimeMap c b x = fun s ↦ s + ‖x - b s‖ / c := by rfl

@[grind =]
theorem arrivalTimeMap_apply (c : ℝ) (b : ℝ → E) (x : E) (s : ℝ) :
    arrivalTimeMap c b x s = s + ‖x - b s‖ / c := by rfl

@[simp, grind =]
theorem arrivalTimeMap_zero (c : ℝ) (b : ℝ → E) (x : E) :
    arrivalTimeMap c b x 0 = ‖x - b 0‖ / c := zero_add _

/-- Retarded fixed-point operator $s \mapsto t - \|x - b(s)\| / c$. -/
def retardedFixedPointMap (c : ℝ) (b : ℝ → E) (x : E) (t s : ℝ) : ℝ := t - ‖x - b s‖ / c

theorem retardedFixedPointMap_def (c : ℝ) (b : ℝ → E) (x : E) (t : ℝ) :
    retardedFixedPointMap c b x t = fun s ↦ t - ‖x - b s‖ / c := by rfl

@[simp, grind =]
theorem retardedFixedPointMap_apply (c : ℝ) (b : ℝ → E) (x : E) (t s : ℝ) :
    retardedFixedPointMap c b x t s = t - ‖x - b s‖ / c := by rfl

/-- Proof-argument-free retarded time: the unique `r` solving `r = t - ‖x - b r‖ / c` if it exists,
and `0` otherwise. -/
def retardedTime (c : ℝ) (b : ℝ → E) (x : E) (t : ℝ) : ℝ := by
  classical exact if h : ∃! r : ℝ, r = t - ‖x - b r‖ / c then h.exists.choose else 0

theorem retardedTime_def (c : ℝ) (b : ℝ → E) (x : E) (t : ℝ) :
    retardedTime c b x t =
      @dite ℝ (∃! r : ℝ, r = t - ‖x - b r‖ / c) (Classical.propDecidable _)
        (fun h ↦ h.exists.choose) (fun _ ↦ 0) := by rfl

/-- Characterization of `LienardWiechert.retardedTime` when a unique fixed point exists. -/
theorem retardedTime_eq_of_existsUnique {c : ℝ} {b : ℝ → E} {x : E} {t r : ℝ}
    (h : ∃! s : ℝ, s = t - ‖x - b s‖ / c) (hr : r = t - ‖x - b r‖ / c) :
    retardedTime c b x t = r := by
  classical rw [retardedTime]; split_ifs; exact h.unique h.exists.choose_spec hr

/-- Fallback value of `LienardWiechert.retardedTime` when uniqueness fails. -/
theorem retardedTime_of_not_existsUnique {c : ℝ} {b : ℝ → E} {x : E} {t : ℝ}
    (h : ¬∃! s : ℝ, s = t - ‖x - b s‖ / c) : retardedTime c b x t = 0 := by
  classical rw [retardedTime]; split_ifs; rfl

private lemma abs_norm_sub_norm_le_lipschitz {K : ℝ≥0} {b : ℝ → E}
    (hb : LipschitzWith K b) (x : E) (s₁ s₂ : ℝ) :
    |‖x - b s₁‖ - ‖x - b s₂‖| ≤ (K : ℝ) * |s₁ - s₂| := by
  calc
    |‖x - b s₁‖ - ‖x - b s₂‖| ≤ ‖(x - b s₁) - (x - b s₂)‖ := abs_norm_sub_norm_le _ _
    _ = dist (b s₂) (b s₁) := by rw [sub_sub_sub_cancel_left, dist_eq_norm]
    _ ≤ (K : ℝ) * dist s₂ s₁ := hb.dist_le_mul s₂ s₁
    _ = (K : ℝ) * |s₁ - s₂| := by rw [Real.dist_eq, abs_sub_comm]

/-- Continuity of `LienardWiechert.arrivalTimeMap` for any continuous trajectory `b`. -/
theorem continuous_arrivalTimeMap (c : ℝ) {b : ℝ → E} (hb : Continuous b) (x : E) :
    Continuous (arrivalTimeMap c b x) := by
  rw [arrivalTimeMap_def]; exact continuous_id.add (((continuous_const.sub hb).norm).div_const c)

section Subsonic

variable {c : ℝ} {K : ℝ≥0} {b : ℝ → E}

/-- For `0 < c` and `K`-Lipschitz `b` with `(K : ℝ) < c`, `retardedFixedPointMap c b x t` contracts
on `ℝ` with factor `(K : ℝ) / c`. -/
theorem contractingWith_retardedFixedPointMap (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (x : E) (t : ℝ) :
    ContractingWith ⟨(K : ℝ) / c, div_nonneg K.coe_nonneg hc.le⟩
      (retardedFixedPointMap c b x t) := by
  refine ⟨NNReal.coe_lt_coe.mp ((div_lt_one hc).mpr hKc),
    LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_⟩
  simp only [retardedFixedPointMap_apply, Real.dist_eq]
  change |t - ‖x - b s₁‖ / c - (t - ‖x - b s₂‖ / c)| ≤ ((K : ℝ) / c) * |s₁ - s₂|
  have hsub : t - ‖x - b s₁‖ / c - (t - ‖x - b s₂‖ / c) = (‖x - b s₂‖ - ‖x - b s₁‖) / c := by ring
  rw [hsub, abs_div, abs_of_pos hc, div_mul_eq_mul_div, abs_sub_comm ‖x - b s₂‖]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le_lipschitz hb x s₁ s₂) hc.le

/-- Existence and uniqueness of the retarded time solving `r = t - ‖x - b r‖ / c` for any subsonic
Lipschitz trajectory. -/
theorem existsUnique_retardedFixedPoint (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (x : E) (t : ℝ) : ∃! r : ℝ, r = t - ‖x - b r‖ / c := by
  have hcontr := contractingWith_retardedFixedPointMap hc hb hKc x t
  obtain ⟨r, hr, -, -⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨r, hr.eq.symm, fun s hs ↦ ?_⟩
  have hs_fp : Function.IsFixedPt (retardedFixedPointMap c b x t) s := hs.symm
  exact (hcontr.eq_or_edist_eq_top_of_fixedPoints hs_fp hr).resolve_right (edist_ne_top _ _)

/-- Implicit light-cone fixed-point identity for `LienardWiechert.retardedTime`. -/
theorem retardedTime_eq_sub_norm_div (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (x : E) (t : ℝ) : retardedTime c b x t = t - ‖x - b (retardedTime c b x t)‖ / c := by
  have hex := existsUnique_retardedFixedPoint hc hb hKc x t
  obtain ⟨r, hr⟩ := hex.exists
  rwa [retardedTime_eq_of_existsUnique hex hr]

/-- Light-cone distance identity for `LienardWiechert.retardedTime`. -/
theorem norm_sub_eq_mul_sub_retardedTime (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (x : E) (t : ℝ) : ‖x - b (retardedTime c b x t)‖ = c * (t - retardedTime c b x t) := by
  have h := retardedTime_eq_sub_norm_div hc hb hKc x t
  have hc0 : c ≠ 0 := hc.ne'
  calc
    ‖x - b (retardedTime c b x t)‖ = c * (‖x - b (retardedTime c b x t)‖ / c) := by
      field_simp [hc0]
    _ = c * (t - retardedTime c b x t) := by congr 1; linarith

/-- Uniqueness characterization of `LienardWiechert.retardedTime` via the fixed-point equation. -/
theorem eq_retardedTime_iff (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    {x : E} {t r : ℝ} : r = retardedTime c b x t ↔ r = t - ‖x - b r‖ / c :=
  ⟨fun h ↦ h ▸ retardedTime_eq_sub_norm_div hc hb hKc x t, fun hr ↦
    (retardedTime_eq_of_existsUnique (existsUnique_retardedFixedPoint hc hb hKc x t) hr).symm⟩

/-- Right-inverse identity: evaluating `arrivalTimeMap` at `retardedTime` recovers `t`. -/
theorem arrivalTimeMap_retardedTime (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (x : E) (t : ℝ) : arrivalTimeMap c b x (retardedTime c b x t) = t := by
  rw [arrivalTimeMap_apply]; linarith [retardedTime_eq_sub_norm_div hc hb hKc x t]

/-- Left-inverse identity: evaluating `retardedTime` at `arrivalTimeMap` recovers `s`. -/
theorem retardedTime_arrivalTimeMap (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (x : E) (s : ℝ) : retardedTime c b x (arrivalTimeMap c b x s) = s := by
  symm; rw [eq_retardedTime_iff hc hb hKc, arrivalTimeMap_apply]; ring

/-- Two-sided bi-Lipschitz increment bounds for the forward arrival-time map `arrivalTimeMap`. -/
theorem arrivalTimeMap_sub_bounds (hc : 0 < c) (hb : LipschitzWith K b) (x : E) {s₁ s₂ : ℝ}
    (hs : s₁ ≤ s₂) :
    (1 - (K : ℝ) / c) * (s₂ - s₁) ≤ arrivalTimeMap c b x s₂ - arrivalTimeMap c b x s₁ ∧
      arrivalTimeMap c b x s₂ - arrivalTimeMap c b x s₁ ≤ (1 + (K : ℝ) / c) * (s₂ - s₁) := by
  have hnorm : |‖x - b s₂‖ - ‖x - b s₁‖| / c ≤ ((K : ℝ) / c) * (s₂ - s₁) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hc.le
    simpa only [abs_of_nonneg (sub_nonneg.mpr hs)] using abs_norm_sub_norm_le_lipschitz hb x s₂ s₁
  have hdiff : arrivalTimeMap c b x s₂ - arrivalTimeMap c b x s₁ =
      (s₂ - s₁) + (‖x - b s₂‖ - ‖x - b s₁‖) / c := by
    rw [arrivalTimeMap_apply, arrivalTimeMap_apply, sub_div]; ring
  have habs : |(‖x - b s₂‖ - ‖x - b s₁‖) / c| ≤ ((K : ℝ) / c) * (s₂ - s₁) := by
    rwa [abs_div, abs_of_pos hc]
  have hle := abs_le.mp habs
  constructor <;> linarith

/-- Strict monotonicity of the forward arrival-time map for subsonic trajectories. -/
theorem strictMono_arrivalTimeMap (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (x : E) : StrictMono (arrivalTimeMap c b x) := by
  intro s₁ s₂ hs
  rw [arrivalTimeMap_apply, arrivalTimeMap_apply]
  have hdiff_pos : 0 < s₂ - s₁ := sub_pos.mpr hs
  have hnorm : ‖x - b s₁‖ - ‖x - b s₂‖ < (s₂ - s₁) * c := by
    calc
      ‖x - b s₁‖ - ‖x - b s₂‖ ≤ |‖x - b s₁‖ - ‖x - b s₂‖| := le_abs_self _
      _ ≤ (K : ℝ) * |s₁ - s₂| := abs_norm_sub_norm_le_lipschitz hb x s₁ s₂
      _ = (s₂ - s₁) * (K : ℝ) := by rw [abs_sub_comm, abs_of_pos hdiff_pos, mul_comm]
      _ < (s₂ - s₁) * c := mul_lt_mul_of_pos_left hKc hdiff_pos
  have hdiv : (‖x - b s₁‖ - ‖x - b s₂‖) / c < s₂ - s₁ := (div_lt_iff₀ hc).mpr hnorm
  rw [sub_div] at hdiv; linarith

/-- Strict monotonicity of `LienardWiechert.retardedTime` in the observation time `t`. -/
theorem strictMono_retardedTime (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (x : E) : StrictMono (retardedTime c b x) := by
  intro t₁ t₂ ht
  by_contra! hle
  have harr := (strictMono_arrivalTimeMap hc hb hKc x).monotone hle
  rw [arrivalTimeMap_retardedTime hc hb hKc, arrivalTimeMap_retardedTime hc hb hKc] at harr
  linarith

/-- Worldline coincidence with observation time:
`retardedTime c b x t = t ↔ x = b (retardedTime c b x t)`. -/
theorem retardedTime_eq_self_iff (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    {x : E} {t : ℝ} : retardedTime c b x t = t ↔ x = b (retardedTime c b x t) := by
  set r := retardedTime c b x t
  have hnorm : ‖x - b r‖ = c * (t - r) := norm_sub_eq_mul_sub_retardedTime hc hb hKc x t
  constructor <;> intro h
  · have h0 : ‖x - b r‖ = 0 := by rw [hnorm, h, sub_self, mul_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · have h0 : c * (t - r) = 0 := by rw [← hnorm, ← h, sub_self, norm_zero]
    linarith [(mul_eq_zero.mp h0).resolve_left hc.ne']

/-- Worldline coincidence equivalence: `x = b (retardedTime c b x t) ↔ x = b t`. -/
theorem eq_worldline_retardedTime_iff (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    {x : E} {t : ℝ} : x = b (retardedTime c b x t) ↔ x = b t := by
  constructor <;> intro h
  · have hrt := (retardedTime_eq_self_iff hc hb hKc).mpr h
    rwa [hrt] at h
  · have hrt : t = retardedTime c b x t := by
      rw [eq_retardedTime_iff hc hb hKc, h, sub_self, norm_zero, zero_div, sub_zero]
    rwa [← hrt]

/-! ### Global Lipschitz, continuity, homeomorphism, and perturbation bounds -/

/-- Global temporal Lipschitz estimate for `LienardWiechert.retardedTime`. -/
theorem abs_retardedTime_sub_le_time (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (x : E) (t₁ t₂ : ℝ) :
    |retardedTime c b x t₁ - retardedTime c b x t₂| ≤ (1 - (K : ℝ) / c)⁻¹ * |t₁ - t₂| := by
  set r₁ := retardedTime c b x t₁; set r₂ := retardedTime c b x t₂
  have hr₁ := retardedTime_eq_sub_norm_div hc hb hKc x t₁
  have hr₂ := retardedTime_eq_sub_norm_div hc hb hKc x t₂
  have hsub : r₁ - r₂ = (t₁ - t₂) + (‖x - b r₂‖ - ‖x - b r₁‖) / c := by rw [sub_div]; linarith
  have hnorm : |‖x - b r₂‖ - ‖x - b r₁‖| / c ≤ ((K : ℝ) / c) * |r₁ - r₂| := by
    rw [div_mul_eq_mul_div, abs_sub_comm ‖x - b r₂‖]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le_lipschitz hb x r₁ r₂) hc.le
  have habs : |r₁ - r₂| ≤ |t₁ - t₂| + ((K : ℝ) / c) * |r₁ - r₂| := by
    calc
      |r₁ - r₂| = |(t₁ - t₂) + (‖x - b r₂‖ - ‖x - b r₁‖) / c| := by rw [hsub]
      _ ≤ |t₁ - t₂| + |(‖x - b r₂‖ - ‖x - b r₁‖) / c| := abs_add_le _ _
      _ = |t₁ - t₂| + |‖x - b r₂‖ - ‖x - b r₁‖| / c := by rw [abs_div, abs_of_pos hc]
      _ ≤ |t₁ - t₂| + ((K : ℝ) / c) * |r₁ - r₂| := by gcongr
  exact (le_inv_mul_iff₀ (sub_pos.mpr ((div_lt_one hc).mpr hKc))).mpr (by linarith)

/-- Global spatial Lipschitz estimate for `LienardWiechert.retardedTime` with constant
`(c - K)⁻¹`. -/
theorem abs_retardedTime_sub_le_space (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (x₁ x₂ : E) (t : ℝ) :
    |retardedTime c b x₁ t - retardedTime c b x₂ t| ≤ (c - (K : ℝ))⁻¹ * ‖x₁ - x₂‖ := by
  set r₁ := retardedTime c b x₁ t; set r₂ := retardedTime c b x₂ t
  have hr₁ := norm_sub_eq_mul_sub_retardedTime hc hb hKc x₁ t
  have hr₂ := norm_sub_eq_mul_sub_retardedTime hc hb hKc x₂ t
  have hcdiff : c * (r₁ - r₂) = ‖x₂ - b r₂‖ - ‖x₁ - b r₁‖ := by linarith
  have hcabs : c * |r₁ - r₂| ≤ ‖x₁ - x₂‖ + (K : ℝ) * |r₁ - r₂| := by
    calc
      c * |r₁ - r₂| = |‖x₂ - b r₂‖ - ‖x₁ - b r₁‖| := by rw [← hcdiff, abs_mul, abs_of_pos hc]
      _ ≤ ‖(x₂ - x₁) + (b r₁ - b r₂)‖ := (abs_norm_sub_norm_le _ _).trans_eq (by congr 1; abel)
      _ ≤ ‖x₁ - x₂‖ + dist (b r₁) (b r₂) := by
        simpa only [norm_sub_rev x₂ x₁, dist_eq_norm] using norm_add_le (x₂ - x₁) (b r₁ - b r₂)
      _ ≤ ‖x₁ - x₂‖ + (K : ℝ) * |r₁ - r₂| := by
        rw [← Real.dist_eq]; gcongr; exact hb.dist_le_mul r₁ r₂
  exact (le_inv_mul_iff₀ (sub_pos.mpr hKc)).mpr (by linarith)

/-- Joint global space-time Lipschitz estimate for `LienardWiechert.retardedTime`. -/
theorem abs_retardedTime_sub_le (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (x₁ x₂ : E) (t₁ t₂ : ℝ) :
    |retardedTime c b x₁ t₁ - retardedTime c b x₂ t₂| ≤
      (1 - (K : ℝ) / c)⁻¹ * |t₁ - t₂| + (c - (K : ℝ))⁻¹ * ‖x₁ - x₂‖ :=
  (abs_sub_le _ (retardedTime c b x₁ t₂) _).trans <|
    add_le_add (abs_retardedTime_sub_le_time hc hb hKc x₁ t₁ t₂)
      (abs_retardedTime_sub_le_space hc hb hKc x₁ x₂ t₂)

/-- Continuity of `LienardWiechert.retardedTime` in the observation time `t`. -/
theorem continuous_retardedTime (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (x : E) : Continuous (retardedTime c b x) := by
  have hpos : 0 ≤ (1 - (K : ℝ) / c)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr ((div_lt_one hc).mpr hKc).le)
  refine (LipschitzWith.of_dist_le_mul (K := ⟨(1 - (K : ℝ) / c)⁻¹, hpos⟩) fun t₁ t₂ ↦ ?_).continuous
  simp only [Real.dist_eq]; exact abs_retardedTime_sub_le_time hc hb hKc x t₁ t₂

/-- Joint space-time continuity of `(x, t) ↦ retardedTime c b x t` on `E × ℝ`. -/
theorem continuous_retardedTime_uncurry (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c) :
    Continuous (fun p : E × ℝ ↦ retardedTime c b p.1 p.2) := by
  have h₁ : 0 ≤ (c - (K : ℝ))⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hKc.le)
  have h₂ : 0 ≤ (1 - (K : ℝ) / c)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr ((div_lt_one hc).mpr hKc).le)
  refine (LipschitzWith.of_dist_le_mul
    (K := ⟨(c - (K : ℝ))⁻¹ + (1 - (K : ℝ) / c)⁻¹, add_nonneg h₁ h₂⟩) fun p q ↦ ?_).continuous
  rw [Real.dist_eq, Prod.dist_eq]
  change |retardedTime c b p.1 p.2 - retardedTime c b q.1 q.2| ≤
    ((c - (K : ℝ))⁻¹ + (1 - (K : ℝ) / c)⁻¹) * max (dist p.1 q.1) (dist p.2 q.2)
  calc
    |retardedTime c b p.1 p.2 - retardedTime c b q.1 q.2|
      ≤ |retardedTime c b p.1 p.2 - retardedTime c b q.1 p.2| +
          |retardedTime c b q.1 p.2 - retardedTime c b q.1 q.2| := abs_sub_le _ _ _
    _ ≤ (c - (K : ℝ))⁻¹ * dist p.1 q.1 + (1 - (K : ℝ) / c)⁻¹ * dist p.2 q.2 := by
        rw [dist_eq_norm, Real.dist_eq]
        exact add_le_add (abs_retardedTime_sub_le_space hc hb hKc p.1 q.1 p.2)
          (abs_retardedTime_sub_le_time hc hb hKc q.1 p.2 q.2)
    _ ≤ ((c - (K : ℝ))⁻¹ + (1 - (K : ℝ) / c)⁻¹) * max (dist p.1 q.1) (dist p.2 q.2) := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h₁)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) h₂)

/-- Identification of the retarded-time worldline complement with `{p : E × ℝ | p.1 ≠ b p.2}`. -/
theorem setOf_ne_worldline_eq (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c) :
    {p : E × ℝ | p.1 ≠ b (retardedTime c b p.1 p.2)} = {p : E × ℝ | p.1 ≠ b p.2} := by
  ext p
  exact not_congr (eq_worldline_retardedTime_iff hc hb hKc)

/-- Openness of `{p : E × ℝ | p.1 ≠ b (retardedTime c b p.1 p.2)}`. -/
theorem isOpen_ne_worldline (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c) :
    IsOpen {p : E × ℝ | p.1 ≠ b (retardedTime c b p.1 p.2)} :=
  isOpen_ne_fun continuous_fst (hb.continuous.comp (continuous_retardedTime_uncurry hc hb hKc))

/-- Global homeomorphism `ℝ ≃ₜ ℝ` given by `retardedTime c b x` and `arrivalTimeMap c b x`. -/
def retardedTimeHomeomorph (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c) (x : E) :
    ℝ ≃ₜ ℝ where
  toFun := retardedTime c b x
  invFun := arrivalTimeMap c b x
  left_inv := arrivalTimeMap_retardedTime hc hb hKc x
  right_inv := retardedTime_arrivalTimeMap hc hb hKc x
  continuous_toFun := continuous_retardedTime hc hb hKc x
  continuous_invFun := continuous_arrivalTimeMap c hb.continuous x

@[simp, grind =]
theorem retardedTimeHomeomorph_apply (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (x : E) (t : ℝ) : retardedTimeHomeomorph hc hb hKc x t = retardedTime c b x t := by rfl

@[simp, grind =]
theorem retardedTimeHomeomorph_symm_apply (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (x : E) (s : ℝ) : (retardedTimeHomeomorph hc hb hKc x).symm s = arrivalTimeMap c b x s := by rfl

/-! ### Order, causality, and wavefront threshold characterizations -/

/-- Causality inequality: `retardedTime c b x t ≤ t`. -/
theorem retardedTime_le_self (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (x : E) (t : ℝ) : retardedTime c b x t ≤ t := by
  linarith [retardedTime_eq_sub_norm_div hc hb hKc x t,
    div_nonneg (norm_nonneg (x - b (retardedTime c b x t))) hc.le]

/-- Upper bound equivalence between `retardedTime` and `arrivalTimeMap`. -/
theorem retardedTime_le_iff (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    {x : E} {t s : ℝ} : retardedTime c b x t ≤ s ↔ t ≤ arrivalTimeMap c b x s := by
  rw [← (strictMono_arrivalTimeMap hc hb hKc x).le_iff_le, arrivalTimeMap_retardedTime hc hb hKc]

/-- Lower bound equivalence between `retardedTime` and `arrivalTimeMap`. -/
theorem le_retardedTime_iff (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    {x : E} {t s : ℝ} : s ≤ retardedTime c b x t ↔ arrivalTimeMap c b x s ≤ t := by
  rw [← (strictMono_arrivalTimeMap hc hb hKc x).le_iff_le, arrivalTimeMap_retardedTime hc hb hKc]

/-- Strict upper bound equivalence between `retardedTime` and `arrivalTimeMap`. -/
theorem retardedTime_lt_iff (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    {x : E} {t s : ℝ} : retardedTime c b x t < s ↔ t < arrivalTimeMap c b x s := by
  rw [← (strictMono_arrivalTimeMap hc hb hKc x).lt_iff_lt, arrivalTimeMap_retardedTime hc hb hKc]

/-- Strict lower bound equivalence between `retardedTime` and `arrivalTimeMap`. -/
theorem lt_retardedTime_iff (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    {x : E} {t s : ℝ} : s < retardedTime c b x t ↔ arrivalTimeMap c b x s < t := by
  rw [← (strictMono_arrivalTimeMap hc hb hKc x).lt_iff_lt, arrivalTimeMap_retardedTime hc hb hKc]

/-- At the initial wavefront arrival time `‖x - b 0‖ / c`, the retarded time is `0`. -/
theorem retardedTime_zero_arrival (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (x : E) : retardedTime c b x (‖x - b 0‖ / c) = 0 := by
  rw [← arrivalTimeMap_zero c b x]; exact retardedTime_arrivalTimeMap hc hb hKc x 0

/-- Wavefront threshold for nonnegative retarded time. -/
theorem retardedTime_nonneg_iff (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    {x : E} {t : ℝ} : 0 ≤ retardedTime c b x t ↔ ‖x - b 0‖ / c ≤ t := by
  rw [le_retardedTime_iff hc hb hKc, arrivalTimeMap_zero]

/-- Wavefront threshold for strictly positive retarded time. -/
theorem retardedTime_pos_iff (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    {x : E} {t : ℝ} : 0 < retardedTime c b x t ↔ ‖x - b 0‖ / c < t := by
  rw [lt_retardedTime_iff hc hb hKc, arrivalTimeMap_zero]

/-- Pre-wavefront characterization `retardedTime c b x t < 0 ↔ t < ‖x - b 0‖ / c`. -/
theorem retardedTime_neg_iff (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    {x : E} {t : ℝ} : retardedTime c b x t < 0 ↔ t < ‖x - b 0‖ / c := by
  rw [retardedTime_lt_iff hc hb hKc, arrivalTimeMap_zero]

end Subsonic

/-- General trajectory-perturbation stability bound comparing `retardedTime c b₁ x t` against any
solution `r₂` of `r₂ = t - ‖x - b₂ r₂‖ / c` for an arbitrary trajectory `b₂ : ℝ → E`. -/
theorem abs_retardedTime_sub_le_of_eq_sub_norm_div {c : ℝ} {K : ℝ≥0} {b₁ b₂ : ℝ → E}
    (hc : 0 < c) (hb₁ : LipschitzWith K b₁) (hKc : (K : ℝ) < c)
    {x : E} {t r₂ : ℝ} (hr₂ : r₂ = t - ‖x - b₂ r₂‖ / c) :
    |retardedTime c b₁ x t - r₂| ≤ (c - (K : ℝ))⁻¹ * ‖b₁ r₂ - b₂ r₂‖ := by
  set r₁ := retardedTime c b₁ x t
  have hr₁ := norm_sub_eq_mul_sub_retardedTime hc hb₁ hKc x t
  have hr₂' : ‖x - b₂ r₂‖ = c * (t - r₂) := by
    have hdiv : ‖x - b₂ r₂‖ / c = t - r₂ := by linarith
    calc
      ‖x - b₂ r₂‖ = c * (‖x - b₂ r₂‖ / c) := (mul_div_cancel₀ _ hc.ne').symm
      _ = c * (t - r₂) := by rw [hdiv]
  have hcdiff : c * (r₁ - r₂) = ‖x - b₂ r₂‖ - ‖x - b₁ r₁‖ := by linarith
  have hcabs : c * |r₁ - r₂| ≤ (K : ℝ) * |r₁ - r₂| + ‖b₁ r₂ - b₂ r₂‖ := by
    calc
      c * |r₁ - r₂| = |‖x - b₂ r₂‖ - ‖x - b₁ r₁‖| := by rw [← hcdiff, abs_mul, abs_of_pos hc]
      _ ≤ ‖(b₁ r₁ - b₁ r₂) + (b₁ r₂ - b₂ r₂)‖ :=
        (abs_norm_sub_norm_le _ _).trans_eq (by congr 1; abel)
      _ ≤ dist (b₁ r₁) (b₁ r₂) + ‖b₁ r₂ - b₂ r₂‖ := by
        simpa only [dist_eq_norm] using norm_add_le (b₁ r₁ - b₁ r₂) (b₁ r₂ - b₂ r₂)
      _ ≤ (K : ℝ) * |r₁ - r₂| + ‖b₁ r₂ - b₂ r₂‖ := by
        rw [← Real.dist_eq]; gcongr; exact hb₁.dist_le_mul r₁ r₂
  exact (le_inv_mul_iff₀ (sub_pos.mpr hKc)).mpr (by linarith)

/-- Trajectory perturbation bound between two subsonic curves `b₁` and `b₂`. -/
theorem abs_retardedTime_sub_retardedTime_le {c : ℝ} {K K₂ : ℝ≥0} {b₁ b₂ : ℝ → E}
    (hc : 0 < c) (hb₁ : LipschitzWith K b₁) (hKc : (K : ℝ) < c)
    (hb₂ : LipschitzWith K₂ b₂) (hK₂c : (K₂ : ℝ) < c) (x : E) (t : ℝ) :
    |retardedTime c b₁ x t - retardedTime c b₂ x t| ≤
      (c - (K : ℝ))⁻¹ * ‖b₁ (retardedTime c b₂ x t) - b₂ (retardedTime c b₂ x t)‖ :=
  abs_retardedTime_sub_le_of_eq_sub_norm_div hc hb₁ hKc
    (retardedTime_eq_sub_norm_div hc hb₂ hK₂c x t)

/-- Local congruence of retarded time on a set `S` where two subsonic trajectories agree. -/
theorem retardedTime_congr_on {c : ℝ} {K₁ K₂ : ℝ≥0} {b₁ b₂ : ℝ → E} {S : Set ℝ}
    (hc : 0 < c) (hb₁ : LipschitzWith K₁ b₁) (hK₁c : (K₁ : ℝ) < c)
    (hb₂ : LipschitzWith K₂ b₂) (hK₂c : (K₂ : ℝ) < c)
    (hEq : Set.EqOn b₁ b₂ S) {x : E} {t : ℝ} (hmem : retardedTime c b₁ x t ∈ S) :
    retardedTime c b₂ x t = retardedTime c b₁ x t := by
  symm; rw [eq_retardedTime_iff hc hb₂ hK₂c, ← hEq hmem]
  exact retardedTime_eq_sub_norm_div hc hb₁ hK₁c x t

end Normed

/-! ### Relativistic Doppler factors and $C^1$ calculus off the worldline -/

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Relativistic Doppler factor $1 - \langle b'(r), x - b(r) \rangle / (c \|x - b(r)\|)$. -/
def dopplerFactor (c : ℝ) (b : ℝ → E) (x : E) (r : ℝ) : ℝ :=
  1 - ⟪deriv b r, x - b r⟫ / (c * ‖x - b r‖)

theorem dopplerFactor_def (c : ℝ) (b : ℝ → E) (x : E) :
    dopplerFactor c b x = fun r ↦ 1 - ⟪deriv b r, x - b r⟫ / (c * ‖x - b r‖) := by rfl

@[grind =]
theorem dopplerFactor_apply (c : ℝ) (b : ℝ → E) (x : E) (r : ℝ) :
    dopplerFactor c b x r = 1 - ⟪deriv b r, x - b r⟫ / (c * ‖x - b r‖) := by rfl

/-- Relativistic Doppler factor relative to a subset `S : Set ℝ`, using `derivWithin b S r`. -/
def dopplerFactorWithin (c : ℝ) (b : ℝ → E) (S : Set ℝ) (x : E) (r : ℝ) : ℝ :=
  1 - ⟪derivWithin b S r, x - b r⟫ / (c * ‖x - b r‖)

theorem dopplerFactorWithin_def (c : ℝ) (b : ℝ → E) (S : Set ℝ) (x : E) :
    dopplerFactorWithin c b S x = fun r ↦ 1 - ⟪derivWithin b S r, x - b r⟫ / (c * ‖x - b r‖) := by
  rfl

@[grind =]
theorem dopplerFactorWithin_apply (c : ℝ) (b : ℝ → E) (S : Set ℝ) (x : E) (r : ℝ) :
    dopplerFactorWithin c b S x r = 1 - ⟪derivWithin b S r, x - b r⟫ / (c * ‖x - b r‖) := by rfl

private lemma abs_inner_div_mul_norm_le {c c₀ : ℝ} {v z : E} (hc : 0 < c) (hv : ‖v‖ ≤ c₀) :
    |⟪v, z⟫ / (c * ‖z‖)| ≤ c₀ / c := by
  have hc₀ : 0 ≤ c₀ := (norm_nonneg v).trans hv
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [inner_zero_right, zero_div, abs_zero]; exact div_nonneg hc₀ hc.le
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [abs_div, abs_of_pos (mul_pos hc hzn)]
    calc
      |⟪v, z⟫| / (c * ‖z‖) ≤ (‖v‖ * ‖z‖) / (c * ‖z‖) :=
        div_le_div_of_nonneg_right (abs_real_inner_le_norm v z) (mul_pos hc hzn).le
      _ ≤ (c₀ * ‖z‖) / (c * ‖z‖) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv hzn.le) (mul_pos hc hzn).le
      _ = c₀ / c := mul_div_mul_right c₀ c hzn.ne'

/-- Lower Doppler bound `1 - c₀ / c ≤ dopplerFactor c b x r` when `0 < c` and `‖deriv b r‖ ≤ c₀`. -/
theorem dopplerFactor_ge_of_norm_deriv_le {c c₀ : ℝ} {b : ℝ → E} {x : E} {r : ℝ}
    (hc : 0 < c) (hb : ‖deriv b r‖ ≤ c₀) : 1 - c₀ / c ≤ dopplerFactor c b x r := by
  rw [dopplerFactor_apply]
  linarith [(abs_le.mp (abs_inner_div_mul_norm_le (z := x - b r) hc hb)).2]

/-- Upper Doppler bound `dopplerFactor c b x r ≤ 1 + c₀ / c` when `0 < c` and `‖deriv b r‖ ≤ c₀`. -/
theorem dopplerFactor_le_of_norm_deriv_le {c c₀ : ℝ} {b : ℝ → E} {x : E} {r : ℝ}
    (hc : 0 < c) (hb : ‖deriv b r‖ ≤ c₀) : dopplerFactor c b x r ≤ 1 + c₀ / c := by
  rw [dopplerFactor_apply]
  linarith [(abs_le.mp (abs_inner_div_mul_norm_le (z := x - b r) hc hb)).1]

/-- Strict positivity of `LienardWiechert.dopplerFactor` under `‖deriv b r‖ < c`. -/
theorem dopplerFactor_pos_of_norm_deriv_lt {c : ℝ} {b : ℝ → E} {x : E} {r : ℝ}
    (hc : 0 < c) (hb : ‖deriv b r‖ < c) : 0 < dopplerFactor c b x r := by
  have hge := dopplerFactor_ge_of_norm_deriv_le (x := x) hc (le_refl ‖deriv b r‖)
  linarith [(div_lt_one hc).mpr hb]

/-- Strict upper bound `dopplerFactor c b x r < 2` under `‖deriv b r‖ < c`. -/
theorem dopplerFactor_lt_two_of_norm_deriv_lt {c : ℝ} {b : ℝ → E} {x : E} {r : ℝ}
    (hc : 0 < c) (hb : ‖deriv b r‖ < c) : dopplerFactor c b x r < 2 := by
  have hle := dopplerFactor_le_of_norm_deriv_le (x := x) hc (le_refl ‖deriv b r‖)
  linarith [(div_lt_one hc).mpr hb]

/-- Lower bound for `LienardWiechert.dopplerFactorWithin` under `‖derivWithin b S r‖ ≤ c₀`. -/
theorem dopplerFactorWithin_ge_of_norm_derivWithin_le {c c₀ : ℝ} {b : ℝ → E} {S : Set ℝ}
    {x : E} {r : ℝ} (hc : 0 < c) (hb : ‖derivWithin b S r‖ ≤ c₀) :
    1 - c₀ / c ≤ dopplerFactorWithin c b S x r := by
  rw [dopplerFactorWithin_apply]
  linarith [(abs_le.mp (abs_inner_div_mul_norm_le (z := x - b r) hc hb)).2]

/-- Upper bound for `LienardWiechert.dopplerFactorWithin` under `‖derivWithin b S r‖ ≤ c₀`. -/
theorem dopplerFactorWithin_le_of_norm_derivWithin_le {c c₀ : ℝ} {b : ℝ → E} {S : Set ℝ}
    {x : E} {r : ℝ} (hc : 0 < c) (hb : ‖derivWithin b S r‖ ≤ c₀) :
    dopplerFactorWithin c b S x r ≤ 1 + c₀ / c := by
  rw [dopplerFactorWithin_apply]
  linarith [(abs_le.mp (abs_inner_div_mul_norm_le (z := x - b r) hc hb)).1]

/-- Strict positivity of `LienardWiechert.dopplerFactorWithin` under `‖derivWithin b S r‖ < c`. -/
theorem dopplerFactorWithin_pos_of_norm_derivWithin_lt {c : ℝ} {b : ℝ → E} {S : Set ℝ}
    {x : E} {r : ℝ} (hc : 0 < c) (hb : ‖derivWithin b S r‖ < c) :
    0 < dopplerFactorWithin c b S x r := by
  have hge := dopplerFactorWithin_ge_of_norm_derivWithin_le (x := x) hc
    (le_refl ‖derivWithin b S r‖)
  linarith [(div_lt_one hc).mpr hb]

/-- Strict upper bound `dopplerFactorWithin c b S x r < 2` under `‖derivWithin b S r‖ < c`. -/
theorem dopplerFactorWithin_lt_two_of_norm_derivWithin_lt {c : ℝ} {b : ℝ → E} {S : Set ℝ}
    {x : E} {r : ℝ} (hc : 0 < c) (hb : ‖derivWithin b S r‖ < c) :
    dopplerFactorWithin c b S x r < 2 := by
  have hle := dopplerFactorWithin_le_of_norm_derivWithin_le (x := x) hc
    (le_refl ‖derivWithin b S r‖)
  linarith [(div_lt_one hc).mpr hb]

private lemma hasStrictFDerivAt_norm_of_ne_zero {z : E} (hz : z ≠ 0) :
    HasStrictFDerivAt (fun y : E ↦ ‖y‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have h := (hasStrictFDerivAt_norm_sq z).sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have hfun : (fun y : E ↦ √(‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ := funext fun y ↦
    Real.sqrt_sq (norm_nonneg y)
  have hlin : (1 / (2 * √(‖z‖ ^ 2))) • (2 • innerSL ℝ z) = ‖z‖⁻¹ • innerSL ℝ z := by
    rw [Real.sqrt_sq (norm_nonneg z)]; ext w; simp only [smul_apply, smul_eq_mul]; ring
  rwa [hfun, hlin] at h

/-- Within-set derivative of `LienardWiechert.arrivalTimeMap` away from `x = b r`. -/
theorem hasDerivWithinAt_arrivalTimeMap (c : ℝ) {b : ℝ → E} {v x : E} {S : Set ℝ} {r : ℝ}
    (hb : HasDerivWithinAt b v S r) (hx : x ≠ b r) :
    HasDerivWithinAt (arrivalTimeMap c b x) (1 - ⟪v, x - b r⟫ / (c * ‖x - b r‖)) S r := by
  have hsub : HasDerivWithinAt (fun s ↦ x - b s) (-v) S r := by
    simpa only [Pi.sub_def, zero_sub] using (hasDerivWithinAt_const r S x).sub hb
  have hnorm : HasDerivWithinAt (fun s ↦ ‖x - b s‖) (-⟪v, x - b r⟫ / ‖x - b r‖) S r := by
    have hcomp := (hasStrictFDerivAt_norm_of_ne_zero (sub_ne_zero.mpr hx)).hasFDerivAt
      |>.comp_hasDerivWithinAt r hsub
    have hd : (‖x - b r‖⁻¹ • innerSL ℝ (x - b r)) (-v) = -⟪v, x - b r⟫ / ‖x - b r‖ := by
      simp only [smul_apply, innerSL_apply_apply, inner_neg_right,
        real_inner_comm (x - b r) v, smul_eq_mul]; ring
    rwa [hd] at hcomp
  have hd_arr : (1 : ℝ) + (-⟪v, x - b r⟫ / ‖x - b r‖) / c = 1 - ⟪v, x - b r⟫ / (c * ‖x - b r‖) := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [arrivalTimeMap_def, ← hd_arr]; exact (hasDerivWithinAt_id r S).add (hnorm.div_const c)

/-- Time derivative of `LienardWiechert.arrivalTimeMap` away from `x = b r`. -/
theorem hasDerivAt_arrivalTimeMap (c : ℝ) {b : ℝ → E} {v x : E} {r : ℝ}
    (hb : HasDerivAt b v r) (hx : x ≠ b r) :
    HasDerivAt (arrivalTimeMap c b x) (1 - ⟪v, x - b r⟫ / (c * ‖x - b r‖)) r :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_arrivalTimeMap c hb.hasDerivWithinAt hx)

/-- Evaluation of `deriv (arrivalTimeMap c b x)` as `dopplerFactor c b x r` away from `x = b r`. -/
theorem deriv_arrivalTimeMap (c : ℝ) {b : ℝ → E} {x : E} {r : ℝ}
    (hb : DifferentiableAt ℝ b r) (hx : x ≠ b r) :
    deriv (arrivalTimeMap c b x) r = dopplerFactor c b x r :=
  (hasDerivAt_arrivalTimeMap c hb.hasDerivAt hx).deriv

/-- Time derivative of `LienardWiechert.retardedTime` away from the worldline. -/
theorem hasDerivAt_retardedTime {c : ℝ} {K : ℝ≥0} {b : ℝ → E} {x : E} {t : ℝ}
    (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (hb_diff : DifferentiableAt ℝ b (retardedTime c b x t))
    (hx : x ≠ b (retardedTime c b x t)) :
    HasDerivAt (retardedTime c b x) (dopplerFactor c b x (retardedTime c b x t))⁻¹ t := by
  have hκ_ne : dopplerFactor c b x (retardedTime c b x t) ≠ 0 :=
    (dopplerFactor_pos_of_norm_deriv_lt hc ((norm_deriv_le_of_lipschitz hb).trans_lt hKc)).ne'
  exact HasDerivAt.of_local_left_inverse (continuous_retardedTime hc hb hKc x).continuousAt
    (hasDerivAt_arrivalTimeMap c hb_diff.hasDerivAt hx) hκ_ne
    (Filter.Eventually.of_forall (arrivalTimeMap_retardedTime hc hb hKc x))

/-- Explicit continuous linear map for the joint space-time Fréchet derivative of `retardedTime`. -/
def retardedTimeFDerivCLM (c : ℝ) (b : ℝ → E) (x : E) (t : ℝ) : (E × ℝ) →L[ℝ] ℝ :=
  let r := retardedTime c b x t
  (dopplerFactor c b x r)⁻¹ •
    (ContinuousLinearMap.snd ℝ E ℝ -
      (c * ‖x - b r‖)⁻¹ • (innerSL ℝ (x - b r)).comp (ContinuousLinearMap.fst ℝ E ℝ))

@[simp, grind =]
theorem retardedTimeFDerivCLM_apply (c : ℝ) (b : ℝ → E) (x : E) (t : ℝ) (p : E × ℝ) :
    retardedTimeFDerivCLM c b x t p =
      (dopplerFactor c b x (retardedTime c b x t))⁻¹ *
        (p.2 - ⟪x - b (retardedTime c b x t), p.1⟫ / (c * ‖x - b (retardedTime c b x t)‖)) := by
  simp only [retardedTimeFDerivCLM, smul_apply, sub_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', innerSL_apply_apply,
    smul_eq_mul, div_eq_inv_mul]

private def arrivalShearCLE {κ : ℝ} (hκ : κ ≠ 0) (α : E →L[ℝ] ℝ) : (E × ℝ) ≃L[ℝ] (E × ℝ) where
  toLinearEquiv :=
    { toFun := fun p ↦ (p.1, κ * p.2 + α p.1)
      invFun := fun q ↦ (q.1, κ⁻¹ * (q.2 - α q.1))
      map_add' := fun p₁ p₂ ↦ Prod.ext rfl
        (by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
      map_smul' := fun m p ↦ Prod.ext rfl
        (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]; ring)
      left_inv := fun p ↦ Prod.ext rfl (by dsimp only; field_simp [hκ]; ring)
      right_inv := fun q ↦ Prod.ext rfl (by dsimp only; field_simp [hκ]; ring) }
  continuous_toFun := continuous_fst.prodMk
    ((continuous_const.mul continuous_snd).add (α.continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_const.mul (continuous_snd.sub (α.continuous.comp continuous_fst)))

@[simp]
private lemma arrivalShearCLE_apply {κ : ℝ} (hκ : κ ≠ 0) (α : E →L[ℝ] ℝ) (p : E × ℝ) :
    arrivalShearCLE hκ α p = (p.1, κ * p.2 + α p.1) := rfl

/-- Joint space-time Fréchet derivative of `(x, t) ↦ retardedTime c b x t` off the worldline. -/
theorem hasFDerivAt_retardedTime_uncurry {c : ℝ} {K : ℝ≥0} {b : ℝ → E} {x : E} {t : ℝ}
    (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (hb_diff : DifferentiableAt ℝ b (retardedTime c b x t))
    (hx : x ≠ b (retardedTime c b x t)) :
    HasFDerivAt (fun p : E × ℝ ↦ retardedTime c b p.1 p.2) (retardedTimeFDerivCLM c b x t)
      (x, t) := by
  set r := retardedTime c b x t; set κ := dopplerFactor c b x r
  set α : E →L[ℝ] ℝ := (c * ‖x - b r‖)⁻¹ • innerSL ℝ (x - b r)
  have hκ : κ ≠ 0 := (dopplerFactor_pos_of_norm_deriv_lt hc
    ((norm_deriv_le_of_lipschitz hb).trans_lt hKc)).ne'
  set e := arrivalShearCLE hκ α
  have hb_fd := hb_diff.hasDerivAt.hasFDerivAt.comp (x, r)
    (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt
  have hdiff_norm := (hasStrictFDerivAt_norm_of_ne_zero (sub_ne_zero.mpr hx)).hasFDerivAt.comp
    (x, r) ((ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.sub hb_fd)
  have hdiff_div := ((hasDerivAt_id ‖x - b r‖).div_const c).comp_hasFDerivAt (x, r) hdiff_norm
  have hdiff_arr : HasFDerivAt (fun q : E × ℝ ↦ arrivalTimeMap c b q.1 q.2)
      (κ • ContinuousLinearMap.snd ℝ E ℝ + α.comp (ContinuousLinearMap.fst ℝ E ℝ)) (x, r) := by
    have hraw : HasFDerivAt (fun q : E × ℝ ↦ arrivalTimeMap c b q.1 q.2) _ (x, r) :=
      (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.add hdiff_div
    have hL : ContinuousLinearMap.snd ℝ E ℝ +
        (1 / c) • ((‖x - b r‖⁻¹ • innerSL ℝ (x - b r)).comp
          (ContinuousLinearMap.fst ℝ E ℝ -
            (ContinuousLinearMap.toSpanSingleton ℝ (deriv b r)).comp
              (ContinuousLinearMap.snd ℝ E ℝ))) =
        κ • ContinuousLinearMap.snd ℝ E ℝ + α.comp (ContinuousLinearMap.fst ℝ E ℝ) :=
      ContinuousLinearMap.ext fun p ↦ by
        simp only [κ, α, dopplerFactor_apply, add_apply, smul_apply, sub_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.toSpanSingleton_apply,
          innerSL_apply_apply, inner_sub_right, inner_smul_right,
          real_inner_comm (x - b r) (deriv b r), smul_eq_mul]
        have hzn : ‖x - b r‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
        have hc0 : c ≠ 0 := hc.ne'
        field_simp [hc0, hzn]; ring
    exact hL ▸ hraw
  have hΨ : HasFDerivAt (fun q : E × ℝ ↦ (q.1, arrivalTimeMap c b q.1 q.2))
      (e : (E × ℝ) →L[ℝ] (E × ℝ)) (x, r) := by
    have he : (ContinuousLinearMap.fst ℝ E ℝ).prod
        (κ • ContinuousLinearMap.snd ℝ E ℝ + α.comp (ContinuousLinearMap.fst ℝ E ℝ)) =
        (e : (E × ℝ) →L[ℝ] (E × ℝ)) :=
      ContinuousLinearMap.ext fun ⟨dx, dr⟩ ↦ Prod.ext rfl (by simp [e, smul_eq_mul])
    exact he ▸ (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.prodMk hdiff_arr
  have hΦ_cont : ContinuousAt (fun p : E × ℝ ↦ (p.1, retardedTime c b p.1 p.2)) (x, t) :=
    (continuous_fst.prodMk (continuous_retardedTime_uncurry hc hb hKc)).continuousAt
  have hinv : ∀ᶠ p : E × ℝ in 𝓝 (x, t),
      (p.1, arrivalTimeMap c b p.1 (retardedTime c b p.1 p.2)) = p :=
    Filter.Eventually.of_forall fun p ↦ Prod.ext rfl (arrivalTimeMap_retardedTime hc hb hKc p.1 p.2)
  have he_symm : (ContinuousLinearMap.snd ℝ E ℝ).comp (e.symm : (E × ℝ) →L[ℝ] (E × ℝ)) =
      retardedTimeFDerivCLM c b x t :=
    ContinuousLinearMap.ext fun q ↦ by rw [retardedTimeFDerivCLM_apply, div_eq_inv_mul]; rfl
  exact he_symm ▸ (HasFDerivAt.of_local_left_inverse hΦ_cont hΨ hinv).snd

/-- Explicit evaluation formula for the joint space-time Fréchet derivative of `retardedTime`. -/
theorem fderiv_retardedTime_uncurry_apply {c : ℝ} {K : ℝ≥0} {b : ℝ → E} {x dx : E} {t dt : ℝ}
    (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (hb_diff : DifferentiableAt ℝ b (retardedTime c b x t))
    (hx : x ≠ b (retardedTime c b x t)) :
    fderiv ℝ (fun p : E × ℝ ↦ retardedTime c b p.1 p.2) (x, t) (dx, dt) =
      (dopplerFactor c b x (retardedTime c b x t))⁻¹ *
        (dt - ⟪x - b (retardedTime c b x t), dx⟫ / (c * ‖x - b (retardedTime c b x t)‖)) := by
  rw [(hasFDerivAt_retardedTime_uncurry hc hb hKc hb_diff hx).fderiv, retardedTimeFDerivCLM_apply]

/-- Spatial Fréchet derivative of `y ↦ retardedTime c b y t` away from the worldline. -/
theorem hasFDerivAt_retardedTime_space {c : ℝ} {K : ℝ≥0} {b : ℝ → E} {x : E} {t : ℝ}
    (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (hb_diff : DifferentiableAt ℝ b (retardedTime c b x t))
    (hx : x ≠ b (retardedTime c b x t)) :
    HasFDerivAt (fun y : E ↦ retardedTime c b y t)
      (-(dopplerFactor c b x (retardedTime c b x t) *
          (c * ‖x - b (retardedTime c b x t)‖))⁻¹ •
        innerSL ℝ (x - b (retardedTime c b x t))) x := by
  have hslice : HasFDerivAt (fun y : E ↦ (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hcomp := HasFDerivAt.comp x (hasFDerivAt_retardedTime_uncurry hc hb hKc hb_diff hx) hslice
  have hL : (retardedTimeFDerivCLM c b x t).comp (ContinuousLinearMap.inl ℝ E ℝ) =
      -(dopplerFactor c b x (retardedTime c b x t) *
          (c * ‖x - b (retardedTime c b x t)‖))⁻¹ •
        innerSL ℝ (x - b (retardedTime c b x t)) :=
    ContinuousLinearMap.ext fun dx ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        retardedTimeFDerivCLM_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, zero_sub,
        mul_inv_rev]; ring
  exact hL ▸ hcomp

/-- Spatial directional derivative formula for `y ↦ retardedTime c b y t` off the worldline. -/
theorem fderiv_retardedTime_space_apply {c : ℝ} {K : ℝ≥0} {b : ℝ → E} {x dx : E} {t : ℝ}
    (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (hb_diff : DifferentiableAt ℝ b (retardedTime c b x t))
    (hx : x ≠ b (retardedTime c b x t)) :
    fderiv ℝ (fun y : E ↦ retardedTime c b y t) x dx =
      -⟪x - b (retardedTime c b x t), dx⟫ /
        (c * ‖x - b (retardedTime c b x t)‖ * dopplerFactor c b x (retardedTime c b x t)) := by
  rw [(hasFDerivAt_retardedTime_space hc hb hKc hb_diff hx).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

/-- Joint $C^1$ regularity of `(x, t) ↦ retardedTime c b x t` on
`{p : E × ℝ | p.1 ≠ b (retardedTime c b p.1 p.2)}` for any $C^1$ subsonic trajectory. -/
theorem contDiffOn_retardedTime_uncurry {c : ℝ} {K : ℝ≥0} {b : ℝ → E}
    (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c) (hb_c1 : ContDiff ℝ 1 b) :
    ContDiffOn ℝ 1 (fun p : E × ℝ ↦ retardedTime c b p.1 p.2)
      {p : E × ℝ | p.1 ≠ b (retardedTime c b p.1 p.2)} := by
  set U := {p : E × ℝ | p.1 ≠ b (retardedTime c b p.1 p.2)}
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_ne_worldline hc hb hKc)]
  have hdiff_b : Differentiable ℝ b := hb_c1.differentiable one_ne_zero
  refine ⟨fun p hp ↦ (hasFDerivAt_retardedTime_uncurry hc hb hKc
    (hdiff_b _) hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  refine ContinuousOn.congr ?_
    (fun p hp ↦ (hasFDerivAt_retardedTime_uncurry hc hb hKc (hdiff_b _) hp).fderiv)
  have hr_cont := continuous_retardedTime_uncurry hc hb hKc
  have hdisp_cont : Continuous (fun p : E × ℝ ↦ p.1 - b (retardedTime c b p.1 p.2)) :=
    continuous_fst.sub (hb.continuous.comp hr_cont)
  have hdenom_ne : ∀ p ∈ U, c * ‖p.1 - b (retardedTime c b p.1 p.2)‖ ≠ 0 :=
    fun p hp ↦ mul_ne_zero hc.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp))
  have hκ_cont : ContinuousOn (fun p : E × ℝ ↦ dopplerFactor c b p.1 (retardedTime c b p.1 p.2))
      U := continuousOn_const.sub ((((hb_c1.continuous_deriv_one.comp hr_cont).inner
        hdisp_cont).continuousOn).div (continuous_const.mul hdisp_cont.norm).continuousOn hdenom_ne)
  have hκ_ne : ∀ p ∈ U, dopplerFactor c b p.1 (retardedTime c b p.1 p.2) ≠ 0 := fun p _ ↦
    (dopplerFactor_pos_of_norm_deriv_lt hc ((norm_deriv_le_of_lipschitz hb).trans_lt hKc)).ne'
  let compFst : (E →L[ℝ] ℝ) →L[ℝ] ((E × ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip (ContinuousLinearMap.fst ℝ E ℝ)
  have hlin_cont : Continuous
      (fun p : E × ℝ ↦ (innerSL ℝ (p.1 - b (retardedTime c b p.1 p.2))).comp
        (ContinuousLinearMap.fst ℝ E ℝ)) :=
    compFst.continuous.comp ((innerSL ℝ).continuous.comp hdisp_cont)
  exact (hκ_cont.inv₀ hκ_ne).smul (continuousOn_const.sub
    (((continuous_const.mul hdisp_cont.norm).continuousOn.inv₀ hdenom_ne).smul
      hlin_cont.continuousOn))

end InnerProduct

/-! ### Interval clamping (`clampIcc`) and closed-interval $C^1$ retarded-time API -/

section ClampBasic

variable {E : Type*}

/-- Closed-interval clamping `s ↦ γ (max a (min b_hi s))` of a curve `γ : ℝ → E`. -/
def clampIcc (a b_hi : ℝ) (γ : ℝ → E) (s : ℝ) : E := γ (max a (min b_hi s))

theorem clampIcc_def (a b_hi : ℝ) (γ : ℝ → E) :
    clampIcc a b_hi γ = fun s ↦ γ (max a (min b_hi s)) := by rfl

@[simp, grind =]
theorem clampIcc_apply (a b_hi : ℝ) (γ : ℝ → E) (s : ℝ) :
    clampIcc a b_hi γ s = γ (max a (min b_hi s)) := by rfl

/-- `clampIcc a b_hi γ` agrees identically with `γ` on `Set.Icc a b_hi`. -/
theorem eqOn_clampIcc (a b_hi : ℝ) (γ : ℝ → E) :
    Set.EqOn (clampIcc a b_hi γ) γ (Set.Icc a b_hi) := fun s hs ↦ by
  rw [clampIcc_apply, min_eq_right hs.2, max_eq_right hs.1]

/-- If `a ≤ b_hi` and `γ` maps `Set.Icc a b_hi` into `D`, then `clampIcc a b_hi γ s ∈ D`. -/
theorem clampIcc_mem {a b_hi : ℝ} {γ : ℝ → E} {D : Set E}
    (hab : a ≤ b_hi) (hγ : Set.MapsTo γ (Set.Icc a b_hi) D) (s : ℝ) :
    clampIcc a b_hi γ s ∈ D :=
  hγ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

end ClampBasic

section ClampNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Clamping a `LipschitzOnWith K` curve on `Set.Icc a b_hi` yields a globally `K`-Lipschitz map. -/
theorem lipschitzWith_clampIcc_of_lipschitzOnWith {a b_hi : ℝ} {K : ℝ≥0} {γ : ℝ → E}
    (hab : a ≤ b_hi) (hγ : LipschitzOnWith K γ (Set.Icc a b_hi)) :
    LipschitzWith K (clampIcc a b_hi γ) := by
  have hproj : ∀ s₁ s₂ : ℝ, dist (max a (min b_hi s₁)) (max a (min b_hi s₂)) ≤ dist s₁ s₂ := by
    intro s₁ s₂; rw [Real.dist_eq, Real.dist_eq, abs_le]; simp only [max_def, min_def]
    split_ifs <;> constructor <;> linarith [le_abs_self (s₁ - s₂), neg_le_abs (s₁ - s₂)]
  have hmem : ∀ s : ℝ, max a (min b_hi s) ∈ Set.Icc a b_hi :=
    fun s ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  exact LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦
    (hγ.dist_le_mul _ (hmem s₁) _ (hmem s₂)).trans
      (mul_le_mul_of_nonneg_left (hproj s₁ s₂) K.coe_nonneg)

/-- On `Set.Icc a b_hi`, `arrivalTimeMap` for `clampIcc a b_hi γ` equals that for `γ`. -/
theorem arrivalTimeMap_clampIcc_eq_of_mem {a b_hi : ℝ} (c : ℝ) (γ : ℝ → E) (x : E)
    {s : ℝ} (hs : s ∈ Set.Icc a b_hi) :
    arrivalTimeMap c (clampIcc a b_hi γ) x s = arrivalTimeMap c γ x s := by
  rw [arrivalTimeMap_apply, arrivalTimeMap_apply, eqOn_clampIcc a b_hi γ hs]

/-- Equivalence characterizing when `retardedTime c (clampIcc a b_hi γ) x t` lies in
`Set.Icc a b_hi`: it holds if and only if `t` lies in the arrival-time image
`Set.Icc (arrivalTimeMap c γ x a) (arrivalTimeMap c γ x b_hi)`. -/
theorem retardedTime_clampIcc_mem_Icc_iff {a b_hi c : ℝ} {K : ℝ≥0} {γ : ℝ → E} {x : E} {t : ℝ}
    (hab : a ≤ b_hi) (hc : 0 < c) (hb : LipschitzWith K (clampIcc a b_hi γ)) (hKc : (K : ℝ) < c) :
    retardedTime c (clampIcc a b_hi γ) x t ∈ Set.Icc a b_hi ↔
      t ∈ Set.Icc (arrivalTimeMap c γ x a) (arrivalTimeMap c γ x b_hi) := by
  rw [Set.mem_Icc, Set.mem_Icc, le_retardedTime_iff hc hb hKc, retardedTime_le_iff hc hb hKc,
    arrivalTimeMap_clampIcc_eq_of_mem c γ x ⟨le_rfl, hab⟩,
    arrivalTimeMap_clampIcc_eq_of_mem c γ x ⟨hab, le_rfl⟩]

/-- For `t` in the arrival-time image of `Set.Icc a b_hi`, `retardedTime c (clampIcc a b_hi γ) x t`
lies in `Set.Icc a b_hi`. -/
theorem retardedTime_clampIcc_mem_Icc {a b_hi c : ℝ} {K : ℝ≥0} {γ : ℝ → E} {x : E} {t : ℝ}
    (hab : a ≤ b_hi) (hc : 0 < c) (hb : LipschitzWith K (clampIcc a b_hi γ)) (hKc : (K : ℝ) < c)
    (ht : t ∈ Set.Icc (arrivalTimeMap c γ x a) (arrivalTimeMap c γ x b_hi)) :
    retardedTime c (clampIcc a b_hi γ) x t ∈ Set.Icc a b_hi :=
  (retardedTime_clampIcc_mem_Icc_iff hab hc hb hKc).mpr ht

private lemma arrivalTimeMap_lt_of_clampIcc {a b_hi c : ℝ} {K : ℝ≥0} {γ : ℝ → E} {x : E}
    (hab : a < b_hi) (hc : 0 < c) (hb : LipschitzWith K (clampIcc a b_hi γ)) (hKc : (K : ℝ) < c) :
    arrivalTimeMap c γ x a < arrivalTimeMap c γ x b_hi := by
  rw [← arrivalTimeMap_clampIcc_eq_of_mem c γ x ⟨le_rfl, hab.le⟩,
    ← arrivalTimeMap_clampIcc_eq_of_mem c γ x ⟨hab.le, le_rfl⟩]
  exact strictMono_arrivalTimeMap hc hb hKc x hab

end ClampNormed

section ClampNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global `c₀`-Lipschitz continuity of `clampIcc a b_hi γ` from a `ContDiffOn ℝ 1` derivative
bound `‖derivWithin γ (Set.Icc a b_hi) s‖ ≤ c₀` on `[a, b_hi]`. -/
theorem lipschitzWith_clampIcc {a b_hi c₀ : ℝ} {γ : ℝ → E}
    (hab : a ≤ b_hi) (hc₀ : 0 ≤ c₀) (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b_hi))
    (hderiv : ∀ s ∈ Set.Icc a b_hi, ‖derivWithin γ (Set.Icc a b_hi) s‖ ≤ c₀) :
    LipschitzWith ⟨c₀, hc₀⟩ (clampIcc a b_hi γ) :=
  lipschitzWith_clampIcc_of_lipschitzOnWith hab
    ((convex_Icc a b_hi).lipschitzOnWith_of_nnNorm_derivWithin_le
      (hγ.differentiableOn one_ne_zero) fun s hs ↦
        NNReal.coe_le_coe.mp (by rw [coe_nnNorm]; exact hderiv s hs))

end ClampNormedSpace

section ClampInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Within-interval derivative of `retardedTime c (clampIcc a b_hi γ) x` on the arrival-time image
interval `Set.Icc (arrivalTimeMap c γ x a) (arrivalTimeMap c γ x b_hi)`. -/
theorem hasDerivWithinAt_retardedTime_clampIcc {a b_hi c c₀ : ℝ} {γ : ℝ → E} {x : E} {t : ℝ}
    (hab : a ≤ b_hi) (hc : 0 < c) (hc₀ : 0 ≤ c₀) (hc₀c : c₀ < c)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b_hi))
    (hderiv : ∀ s ∈ Set.Icc a b_hi, ‖derivWithin γ (Set.Icc a b_hi) s‖ ≤ c₀)
    (hx : ∀ s ∈ Set.Icc a b_hi, x ≠ γ s)
    (ht : t ∈ Set.Icc (arrivalTimeMap c γ x a) (arrivalTimeMap c γ x b_hi)) :
    HasDerivWithinAt (retardedTime c (clampIcc a b_hi γ) x)
      (dopplerFactorWithin c γ (Set.Icc a b_hi) x (retardedTime c (clampIcc a b_hi γ) x t))⁻¹
      (Set.Icc (arrivalTimeMap c γ x a) (arrivalTimeMap c γ x b_hi)) t := by
  set I := Set.Icc a b_hi; set J := Set.Icc (arrivalTimeMap c γ x a) (arrivalTimeMap c γ x b_hi)
  set b := clampIcc a b_hi γ
  have hb : LipschitzWith ⟨c₀, hc₀⟩ b := lipschitzWith_clampIcc hab hc₀ hγ hderiv
  have hKc : ((⟨c₀, hc₀⟩ : ℝ≥0) : ℝ) < c := hc₀c
  set r := retardedTime c b x t
  have hr : r ∈ I := retardedTime_clampIcc_mem_Icc hab hc hb hKc ht
  set κ := dopplerFactorWithin c γ I x r
  have hκ_ne : κ ≠ 0 :=
    (dopplerFactorWithin_pos_of_norm_derivWithin_lt hc ((hderiv r hr).trans_lt hc₀c)).ne'
  have hg_tendsto : Filter.Tendsto (retardedTime c b x) (𝓝[J] t) (𝓝[I] r) :=
    (continuous_retardedTime hc hb hKc x).continuousWithinAt.tendsto_nhdsWithin
      fun y hy ↦ retardedTime_clampIcc_mem_Icc hab hc hb hKc hy
  have hf_deriv : HasDerivWithinAt (arrivalTimeMap c b x) κ I r :=
    (hasDerivWithinAt_arrivalTimeMap c (hγ.differentiableOn one_ne_zero r hr).hasDerivWithinAt
      (hx r hr)).congr (fun s hs ↦ arrivalTimeMap_clampIcc_eq_of_mem c γ x hs)
      (arrivalTimeMap_clampIcc_eq_of_mem c γ x hr)
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 κ hκ_ne)
  have hf_fderiv : HasFDerivWithinAt (arrivalTimeMap c b x) (e : ℝ →L[ℝ] ℝ) I r := hf_deriv
  have hinv : ∀ᶠ y in 𝓝[J] t, arrivalTimeMap c b x (retardedTime c b x y) = y :=
    Filter.Eventually.of_forall (arrivalTimeMap_retardedTime hc hb hKc x)
  simpa [e] using
    (HasFDerivWithinAt.of_local_left_inverse hg_tendsto hf_fderiv ht hinv).hasDerivWithinAt

/-- Closed-interval `derivWithin` formula for `retardedTime c (clampIcc a b_hi γ) x` on
`Set.Icc (arrivalTimeMap c γ x a) (arrivalTimeMap c γ x b_hi)` when `a < b_hi`. -/
theorem derivWithin_retardedTime_clampIcc {a b_hi c c₀ : ℝ} {γ : ℝ → E} {x : E}
    (hab : a < b_hi) (hc : 0 < c) (hc₀ : 0 ≤ c₀) (hc₀c : c₀ < c)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b_hi))
    (hderiv : ∀ s ∈ Set.Icc a b_hi, ‖derivWithin γ (Set.Icc a b_hi) s‖ ≤ c₀)
    (hx : ∀ s ∈ Set.Icc a b_hi, x ≠ γ s) :
    ∀ t ∈ Set.Icc (arrivalTimeMap c γ x a) (arrivalTimeMap c γ x b_hi),
      derivWithin (retardedTime c (clampIcc a b_hi γ) x)
          (Set.Icc (arrivalTimeMap c γ x a) (arrivalTimeMap c γ x b_hi)) t =
        (dopplerFactorWithin c γ (Set.Icc a b_hi) x
          (retardedTime c (clampIcc a b_hi γ) x t))⁻¹ := by
  have hb := lipschitzWith_clampIcc hab.le hc₀ hγ hderiv
  have hJ := uniqueDiffOn_Icc (arrivalTimeMap_lt_of_clampIcc hab hc hb hc₀c (x := x))
  exact fun t ht ↦ (hasDerivWithinAt_retardedTime_clampIcc hab.le hc hc₀ hc₀c hγ hderiv hx
    ht).derivWithin (hJ t ht)

/-- Closed-interval $C^1$ regularity of `retardedTime c (clampIcc a b_hi γ) x` on
`Set.Icc (arrivalTimeMap c γ x a) (arrivalTimeMap c γ x b_hi)`. -/
theorem contDiffOn_retardedTime_clampIcc {a b_hi c c₀ : ℝ} {γ : ℝ → E} {x : E}
    (hab : a < b_hi) (hc : 0 < c) (hc₀ : 0 ≤ c₀) (hc₀c : c₀ < c)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b_hi))
    (hderiv : ∀ s ∈ Set.Icc a b_hi, ‖derivWithin γ (Set.Icc a b_hi) s‖ ≤ c₀)
    (hx : ∀ s ∈ Set.Icc a b_hi, x ≠ γ s) :
    ContDiffOn ℝ 1 (retardedTime c (clampIcc a b_hi γ) x)
      (Set.Icc (arrivalTimeMap c γ x a) (arrivalTimeMap c γ x b_hi)) := by
  set I := Set.Icc a b_hi; set J := Set.Icc (arrivalTimeMap c γ x a) (arrivalTimeMap c γ x b_hi)
  have hb := lipschitzWith_clampIcc hab.le hc₀ hγ hderiv
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hJ : UniqueDiffOn ℝ J :=
    uniqueDiffOn_Icc (arrivalTimeMap_lt_of_clampIcc hab hc hb hc₀c (x := x))
  rw [contDiffOn_one_iff_derivWithin hJ]
  refine ⟨fun t ht ↦ (hasDerivWithinAt_retardedTime_clampIcc hab.le hc hc₀ hc₀c hγ hderiv hx
    ht).differentiableWithinAt, ?_⟩
  refine ContinuousOn.congr ?_ (derivWithin_retardedTime_clampIcc hab hc hc₀ hc₀c hγ hderiv hx)
  have hdisp_I : ContinuousOn (fun r ↦ x - γ r) I := continuousOn_const.sub hγ.continuousOn
  have hden_ne : ∀ r ∈ I, c * ‖x - γ r‖ ≠ 0 :=
    fun r hr ↦ mul_ne_zero hc.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx r hr)))
  have hκ_cont : ContinuousOn (dopplerFactorWithin c γ I x) I :=
    continuousOn_const.sub (((hγ.continuousOn_derivWithin hI le_rfl).inner hdisp_I).div
      (continuousOn_const.mul hdisp_I.norm) hden_ne)
  have hκ_ne : ∀ r ∈ I, dopplerFactorWithin c γ I x r ≠ 0 := fun r hr ↦
    (dopplerFactorWithin_pos_of_norm_derivWithin_lt hc ((hderiv r hr).trans_lt hc₀c)).ne'
  exact (hκ_cont.inv₀ hκ_ne).comp (continuous_retardedTime hc hb hc₀c x).continuousOn
    fun t ht ↦ retardedTime_clampIcc_mem_Icc hab.le hc hb hc₀c ht

/-- Closed-interval $C^1$ regularity of `r ↦ dopplerFactorWithin c γ (Set.Icc a b_hi) x r` on
`Set.Icc a b_hi` for a $C^2$ trajectory `γ` avoiding `x`. -/
theorem contDiffOn_dopplerFactorWithin {a b_hi c : ℝ} {γ : ℝ → E} {x : E}
    (hab : a < b_hi) (hc : 0 < c) (hγ : ContDiffOn ℝ 2 γ (Set.Icc a b_hi))
    (hx : ∀ s ∈ Set.Icc a b_hi, x ≠ γ s) :
    ContDiffOn ℝ 1 (fun r ↦ dopplerFactorWithin c γ (Set.Icc a b_hi) x r) (Set.Icc a b_hi) := by
  set I := Set.Icc a b_hi
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hdγ : ContDiffOn ℝ 1 (derivWithin γ I) I := hγ.derivWithin hI (by norm_num)
  have hdisp : ContDiffOn ℝ 1 (fun r ↦ x - γ r) I := contDiffOn_const.sub (hγ.of_le (by norm_num))
  have hdisp_ne : ∀ r ∈ I, x - γ r ≠ 0 := fun r hr ↦ sub_ne_zero.mpr (hx r hr)
  have hden : ContDiffOn ℝ 1 (fun r ↦ c * ‖x - γ r‖) I :=
    contDiffOn_const.mul (hdisp.norm ℝ hdisp_ne)
  have hden_ne : ∀ r ∈ I, c * ‖x - γ r‖ ≠ 0 :=
    fun r hr ↦ mul_ne_zero hc.ne' (norm_ne_zero_iff.mpr (hdisp_ne r hr))
  exact contDiffOn_const.sub ((hdγ.inner ℝ hdisp).div hden hden_ne)

end ClampInnerProduct

/-! ### Supersonic sharpness witness under standard Lean axioms -/

section Supersonic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Supersonic sharpness witness: in any nontrivial real normed space `E`, for wave speed `c = 1`
there exists a unit vector `u` (`‖u‖ = 1`) such that the explicit supersonic trajectory
`b s = (2 * s) • u` (globally `2`-Lipschitz) admits two distinct light-cone fixed points `r = 1`
and `r = -3` (`1 ≠ -3`) at observation point `x = 0` and observation time `t = 3`. -/
theorem exists_ne_fixedPoint_of_supersonic [Nontrivial E] :
    ∃ u : E, ‖u‖ = 1 ∧ LipschitzWith 2 (fun s : ℝ ↦ (2 * s) • u) ∧
      (1 : ℝ) = 3 - ‖(0 : E) - (2 * (1 : ℝ)) • u‖ / 1 ∧
      (-3 : ℝ) = 3 - ‖(0 : E) - (2 * (-3 : ℝ)) • u‖ / 1 ∧ (1 : ℝ) ≠ -3 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  refine ⟨u, hu, LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_, ?_, ?_, by norm_num⟩
  · rw [dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, Real.dist_eq]
    have hlin : 2 * s₁ - 2 * s₂ = 2 * (s₁ - s₂) := by ring
    rw [hlin, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; rfl
  · simp only [zero_sub, norm_neg, norm_smul, hu, mul_one, Real.norm_eq_abs, div_one]; norm_num
  · simp only [zero_sub, norm_neg, norm_smul, hu, mul_one, Real.norm_eq_abs, div_one]; norm_num

end Supersonic

end LienardWiechert
