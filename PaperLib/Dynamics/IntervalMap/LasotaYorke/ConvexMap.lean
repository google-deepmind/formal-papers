module

public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import PaperLib.Dynamics.IntervalMap.LasotaYorke.ConvexBranch

import PaperLib.Analysis.BoundedVariation.Helly.Selection
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Lasota–Yorke (1982) Theorem 4 for Piecewise Convex Expanding Interval Maps

This module completes the proof of Lasota and Yorke's theorem (1982, Theorem 4) for piecewise
convex expanding maps on `[0, 1)`:

1. **Weighted positive variation contraction (`Dynamics.weightedPosVar`)**: choosing an exponent
   `s ∈ (0, 1)` so that `γ := max (d₀^(s - 1)) ((1 - a₁)^s * m^(s - 1)) < 1`, the concavity
   estimate from `ConvexBranch` yields `t^s * w_k(t) ≤ γ * ψ_k(t)^s` on every branch, hence
   `weightedPosVar s (P f) ≤ ENNReal.ofReal γ * weightedPosVar s f` for nonnegative `f`.
2. **Uniform eventual upper and lower bounds**: any nonnegative bounded probability density `f`
   with finite `weightedPosVar s f` satisfies `f(x) ≤ x⁻¹ + x^(-s) / (1 - s) * V_s(f)` on `(0, 1)`,
   yielding a map-dependent uniform eventual bound `P^[n] f ≤ M` and a nontrivial integrable lower
   bound function `h` on `[δ / 2, δ]` with `∫ max (h - P^[n] f) 0 → 0`.
3. **Dense approximation in $L^1$ probability densities**: smooth compactly supported (hence
   Lipschitz and bounded with finite `weightedPosVar`) probability densities are $L^1$-dense among
   all probability densities on `[0, 1)`.
4. **Existence of a bounded antitone invariant density via Helly selection** and **Lasota–Yorke
   Theorem 4 (`IsLasotaYorkeMap.exists_fixed_density_and_asymptotic_stability`,
   `IsLasotaYorkeMap.existsUnique_invariant_ac_probMeasure`)**: unique absolutely continuous
   invariant probability measure on `Set.Ico (0 : ℝ) 1`, bounded decreasing density, $L^1$
   asymptotic stability of `lyPerronFrobeniusOp`, and Rokhlin exactness (`MeasureTheory.IsExact`).
5. **Non-vacuity and separation witnesses**: `isLasotaYorkeMap_betaMap_two` and
   `not_isLasotaYorkeMap_id`.

## Main declarations

* `Dynamics.weightedPosVar`, `Dynamics.weightedPosVar_def`,
  `Dynamics.IsLasotaYorkeMap.exists_weighted_contraction_exponent`,
  `Dynamics.IsLasotaYorkeMap.weightedPosVar_lyPerronFrobeniusOp_le`,
  `Dynamics.IsLasotaYorkeMap.exists_lowerBound_lyPerronFrobeniusOp`.
* `Dynamics.IsLasotaYorkeMap.exists_antitone_fixed_density`,
  `Dynamics.IsLasotaYorkeMap.exists_fixed_density_and_asymptotic_stability`,
  `Dynamics.IsLasotaYorkeMap.existsUnique_invariant_ac_probMeasure`.
* `Dynamics.isLasotaYorkeMap_betaMap_two`, `Dynamics.not_isLasotaYorkeMap_id`.

## References

* Émilie Charlier, Célia Cisternino, Karma Dajani, *Dynamical behavior of alternate base
  expansions*, arXiv:2102.08627 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Dynamics

/-! ### 1. Weighted positive variation -/

section WeightedPosVar

/-- The $s$-weighted positive variation of `f : ℝ → ℝ` on `(0, 1)`, defined as the supremum over
all finite strictly increasing tuples `0 < t 0 < ... < t r < 1` of
`∑ j : Fin r, ENNReal.ofReal ((t j.castSucc) ^ s * max (f (t j.succ) - f (t j.castSucc)) 0)`. -/
noncomputable def weightedPosVar (s : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℕ) (t : Fin (r + 1) → ℝ) (_ : StrictMono t) (_ : ∀ i, t i ∈ Set.Ioo (0 : ℝ) 1),
    ∑ j : Fin r, ENNReal.ofReal ((t j.castSucc) ^ s * max (f (t j.succ) - f (t j.castSucc)) 0)

lemma weightedPosVar_def (s : ℝ) (f : ℝ → ℝ) :
    weightedPosVar s f =
      ⨆ (r : ℕ) (t : Fin (r + 1) → ℝ) (_ : StrictMono t) (_ : ∀ i, t i ∈ Set.Ioo (0 : ℝ) 1),
        ∑ j : Fin r,
          ENNReal.ofReal ((t j.castSucc) ^ s * max (f (t j.succ) - f (t j.castSucc)) 0) := rfl

lemma sum_le_weightedPosVar {s : ℝ} {f : ℝ → ℝ} {r : ℕ} {t : Fin (r + 1) → ℝ}
    (ht_mono : StrictMono t) (ht_mem : ∀ i, t i ∈ Ioo (0 : ℝ) 1) :
    (∑ j : Fin r, ENNReal.ofReal ((t j.castSucc) ^ s * max (f (t j.succ) - f (t j.castSucc)) 0)) ≤
      weightedPosVar s f := by
  rw [weightedPosVar_def]
  exact le_iSup_of_le r (le_iSup_of_le t (le_iSup_of_le ht_mono (le_iSup_of_le ht_mem le_rfl)))

lemma weightedPosVar_le_iff {s : ℝ} {f : ℝ → ℝ} {c : ℝ≥0∞} :
    weightedPosVar s f ≤ c ↔
      ∀ (r : ℕ) (t : Fin (r + 1) → ℝ), StrictMono t → (∀ i, t i ∈ Ioo (0 : ℝ) 1) →
        (∑ j : Fin r,
          ENNReal.ofReal ((t j.castSucc) ^ s * max (f (t j.succ) - f (t j.castSucc)) 0)) ≤ c := by
  simp only [weightedPosVar_def, iSup_le_iff]

private lemma fin_sum_sub_telescope {r : ℕ} (t : Fin (r + 1) → ℝ) :
    ∑ j : Fin r, (t j.succ - t j.castSucc) = t (Fin.last r) - t 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ i : Fin r, (t i.castSucc.succ - t i.castSucc.castSucc) =
        ∑ i : Fin r, (t i.succ.castSucc - t i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, ih (fun i ↦ t i.castSucc)]
    simp only [Fin.succ_last, Fin.castSucc_zero]; ring

private lemma two_point_weightedPosVar_le {s : ℝ} {f : ℝ → ℝ} (hV : weightedPosVar s f < ⊤)
    {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x < y) :
    x ^ s * max (f y - f x) 0 ≤ (weightedPosVar s f).toReal := by
  let p : Fin 2 → ℝ := ![x, y]
  have hp_mono : StrictMono p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · simpa [p] using hxy
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  have hp_mem : ∀ i, p i ∈ Ioo (0 : ℝ) 1 := fun i ↦ by fin_cases i <;> simp [p, hx, hy]
  have hle := sum_le_weightedPosVar (s := s) (f := f) (r := 1) hp_mono hp_mem
  simp only [Fin.sum_univ_one, Fin.castSucc_zero, Fin.succ_zero_eq_one, p,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  have := ENNReal.toReal_mono hV.ne hle
  rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hx.1.le s) (le_max_right _ _))] at this

lemma weightedPosVar_lt_top_of_lipschitzOn {s : ℝ} (hs : 0 ≤ s) {f : ℝ → ℝ} {C : NNReal}
    (hf : LipschitzOnWith C f (Ioo (0 : ℝ) 1)) : weightedPosVar s f < ⊤ := by
  refine lt_of_le_of_lt (weightedPosVar_le_iff.mpr fun r t ht_mono ht_mem ↦ ?_)
    (ENNReal.ofReal_lt_top (r := (C : ℝ)))
  have hterm : ∀ j : Fin r, (t j.castSucc) ^ s * max (f (t j.succ) - f (t j.castSucc)) 0 ≤
      (C : ℝ) * (t j.succ - t j.castSucc) := fun j ↦ by
    have hlt : t j.castSucc < t j.succ := ht_mono (Fin.castSucc_lt_succ (i := j))
    have ht1 : (t j.castSucc) ^ s ≤ 1 :=
      Real.rpow_le_one (ht_mem j.castSucc).1.le (ht_mem j.castSucc).2.le hs
    have hdist := hf.dist_le_mul (t j.succ) (ht_mem j.succ) (t j.castSucc) (ht_mem j.castSucc)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlt.le)] at hdist
    exact (mul_le_of_le_one_left (le_max_right _ _) ht1).trans
      (max_le ((le_abs_self _).trans hdist) (mul_nonneg C.coe_nonneg (sub_nonneg.mpr hlt.le)))
  calc ∑ j : Fin r, ENNReal.ofReal ((t j.castSucc) ^ s * max (f (t j.succ) - f (t j.castSucc)) 0)
      ≤ ∑ j : Fin r, ENNReal.ofReal ((C : ℝ) * (t j.succ - t j.castSucc)) :=
        Finset.sum_le_sum fun j _ ↦ ENNReal.ofReal_le_ofReal (hterm j)
    _ = ENNReal.ofReal (∑ j : Fin r, (C : ℝ) * (t j.succ - t j.castSucc)) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg C.coe_nonneg
          (sub_nonneg.mpr (ht_mono (Fin.castSucc_lt_succ (i := j))).le)).symm
    _ = ENNReal.ofReal ((C : ℝ) * (t (Fin.last r) - t 0)) := by
        rw [← Finset.mul_sum, fin_sum_sub_telescope]
    _ ≤ ENNReal.ofReal (C : ℝ) := ENNReal.ofReal_le_ofReal (by
        have : t (Fin.last r) - t 0 ≤ 1 := by linarith [(ht_mem (Fin.last r)).2, (ht_mem 0).1]
        nlinarith [C.coe_nonneg])

/-- Pointwise upper bound on `(0, 1)` from `∫_{Ico 0 1} f = 1` and `weightedPosVar s f < ⊤`. -/
lemma le_inv_add_weightedPosVar {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ f x) (hf_int : IntegrableOn f (Ico (0 : ℝ) 1) volume)
    (hf_one : ∫ x in Ico (0 : ℝ) 1, f x = 1) (hV : weightedPosVar s f < ⊤)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    f x ≤ x⁻¹ + x ^ (-s) / (1 - s) * (weightedPosVar s f).toReal := by
  have hpt : ∀ t ∈ Ioo (0 : ℝ) x, f x - t ^ (-s) * (weightedPosVar s f).toReal ≤ f t := by
    intro t ht
    have hleR := two_point_weightedPosVar_le hV ⟨ht.1, ht.2.trans hx.2⟩ hx ht.2
    have hmul := mul_le_mul_of_nonneg_left hleR (Real.rpow_nonneg ht.1.le (-s))
    rw [← mul_assoc, ← Real.rpow_add ht.1, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
    linarith [le_max_left (f x - f t) 0]
  have hint_rpow : IntegrableOn (fun t : ℝ ↦ t ^ (-s)) (Ioo (0 : ℝ) x) volume :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x) (by linarith [hs.2])).1).mono_set
      Ioo_subset_Ioc_self
  have hmono : ∫ t in Ioo (0 : ℝ) x, (f x - t ^ (-s) * (weightedPosVar s f).toReal) ≤
      ∫ t in Ioo (0 : ℝ) x, f t :=
    setIntegral_mono_on
      ((integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).sub
        (hint_rpow.mul_const _))
      (hf_int.mono_set fun t ht ↦ ⟨ht.1.le, ht.2.trans hx.2⟩) measurableSet_Ioo hpt
  have hfx_le : ∫ t in Ioo (0 : ℝ) x, f t ≤ 1 := by
    rw [← hf_one]
    exact setIntegral_mono_set hf_int (ae_restrict_of_forall_mem measurableSet_Ico hf_nn)
      (Eventually.of_forall fun t ht ↦ ⟨ht.1.le, ht.2.trans hx.2⟩)
  have hIoo_rpow : ∫ t in Ioo (0 : ℝ) x, t ^ (-s) = x ^ (1 - s) / (1 - s) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.1.le,
      integral_rpow (Or.inl (by linarith [hs.2])),
      show (-s + 1 : ℝ) = 1 - s by ring, Real.zero_rpow (by linarith [hs.2]), sub_zero]
  have hcalc : ∫ t in Ioo (0 : ℝ) x, (f x - t ^ (-s) * (weightedPosVar s f).toReal) =
      x * f x - x ^ (1 - s) / (1 - s) * (weightedPosVar s f).toReal := by
    rw [integral_sub
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        (hint_rpow.mul_const _),
      setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hx.1.le, integral_mul_const, hIoo_rpow]
  have hfin := mul_le_mul_of_nonneg_left
    (show x * f x ≤ 1 + x ^ (1 - s) / (1 - s) * (weightedPosVar s f).toReal by linarith)
    (inv_pos.mpr hx.1).le
  rw [← mul_assoc, inv_mul_cancel₀ hx.1.ne', one_mul, mul_add, mul_one] at hfin
  have hpow_eq : x⁻¹ * (x ^ (1 - s) / (1 - s) * (weightedPosVar s f).toReal) =
      x ^ (-s) / (1 - s) * (weightedPosVar s f).toReal := by
    have hrpow : x⁻¹ * x ^ (1 - s) = x ^ (-s) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx.1]; ring_nf
    calc x⁻¹ * (x ^ (1 - s) / (1 - s) * (weightedPosVar s f).toReal)
        = (x⁻¹ * x ^ (1 - s)) / (1 - s) * (weightedPosVar s f).toReal := by ring
      _ = x ^ (-s) / (1 - s) * (weightedPosVar s f).toReal := by rw [hrpow]
  rwa [hpow_eq] at hfin

end WeightedPosVar

/-! ### 2. Contraction of weighted positive variation and uniform lower bound -/

namespace IsLasotaYorkeMap

variable {T : ℝ → ℝ} {K : ℕ} {a : Fin (K + 1) → ℝ}

/-- Existence of a contraction exponent `s ∈ (0, 1)` and factor `γ ∈ (0, 1)` such that
`t ^ s * w_k(t) ≤ γ * (ψ_k(t)) ^ s` on every branch `k : Fin K` and `t ∈ (0, b_k)`. -/
theorem exists_weighted_contraction_exponent (h : IsLasotaYorkeMap T a) :
    ∃ (s γ : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧ γ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ (k : Fin K) {t : ℝ}, t ∈ Ioo (0 : ℝ) (lyBranchTop T a k) →
        t ^ s * lyBranchWeight T a k t ≤ γ * (lyBranchInv T a k t) ^ s := by
  let k0 : Fin K := ⟨0, h.K_pos⟩
  let d : Fin K → ℝ := fun k ↦ derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc)
  have hd0 : 1 < d k0 := h.derivWithin_zero_gt_one rfl
  let a1 : ℝ := a ⟨1, Nat.lt_succ_of_le (le_trans (by decide : 1 ≤ 2) h.two_le_K)⟩
  have ha1_pos : 0 < a1 := h.a_one_mem_Ioo.1
  have h1a1_pos : 0 < 1 - a1 := sub_pos.mpr h.a_one_mem_Ioo.2
  have h1a1_lt : 1 - a1 < 1 := by linarith
  let S : Finset (Fin K) := Finset.univ.erase k0
  have hS_ne : S.Nonempty := ⟨⟨1, h.two_le_K⟩, Finset.mem_erase.mpr
    ⟨fun heq ↦ by have := congrArg Fin.val heq; simp [k0] at this, Finset.mem_univ _⟩⟩
  let m : ℝ := S.inf' hS_ne d
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hS_ne).mpr fun k _ ↦ h.derivWithin_pos k
  have hm_le : ∀ k ∈ S, m ≤ d k := fun k hk ↦ Finset.inf'_le d hk
  have hlim : Tendsto (fun s : ℝ ↦ (1 - a1) ^ s * m ^ (s - 1)) (𝓝[<] 1) (𝓝 (1 - a1)) := by
    have h1 : Tendsto (fun s : ℝ ↦ (1 - a1) ^ s) (𝓝[<] 1) (𝓝 ((1 - a1) ^ (1 : ℝ))) :=
      (ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl h1a1_pos.ne')).tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ ↦ m ^ (s - 1)) (𝓝[<] 1) (𝓝 (m ^ ((1 : ℝ) - 1))) :=
      (ContinuousAt.rpow continuousAt_const (continuousAt_id.sub continuousAt_const)
        (Or.inl hm_pos.ne')).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] using h1.mul h2
  obtain ⟨s, hs_lt, hs_Ioo⟩ := (((tendsto_order.mp hlim).2 1 h1a1_lt).and
    (Ioo_mem_nhdsLT zero_lt_one)).exists
  let γ : ℝ := max ((d k0) ^ (s - 1)) ((1 - a1) ^ s * m ^ (s - 1))
  have hγ_pos : 0 < γ :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (zero_lt_one.trans hd0) _) (le_max_left _ _)
  have hγ_lt : γ < 1 := max_lt
    (by have hlt0 : s - 1 < 0 := by linarith [hs_Ioo.2]
        simpa only [Real.rpow_zero] using (Real.rpow_lt_rpow_left_iff hd0).mpr hlt0) hs_lt
  refine ⟨s, γ, hs_Ioo, ⟨hγ_pos, hγ_lt⟩, fun k t ht ↦ ?_⟩
  have htb : t ∈ Ico (0 : ℝ) (lyBranchTop T a k) := ⟨ht.1.le, ht.2⟩
  have hw_pos : 0 < lyBranchWeight T a k t := h.lyBranchWeight_pos k htb
  have hsplit : t ^ s * lyBranchWeight T a k t =
      (t * lyBranchWeight T a k t) ^ s * (lyBranchWeight T a k t) ^ (1 - s) := by
    rw [Real.mul_rpow ht.1.le hw_pos.le, mul_assoc, ← Real.rpow_add hw_pos, add_sub_cancel,
      Real.rpow_one]
  have hstep1 : t ^ s * lyBranchWeight T a k t ≤
      (lyBranchInv T a k t - a k.castSucc) ^ s * (d k) ^ (s - 1) := by
    rw [hsplit]
    have h1 : (t * lyBranchWeight T a k t) ^ s ≤ (lyBranchInv T a k t - a k.castSucc) ^ s :=
      Real.rpow_le_rpow (mul_nonneg ht.1.le hw_pos.le) (h.mul_lyBranchWeight_le k htb) hs_Ioo.1.le
    have h2 : (lyBranchWeight T a k t) ^ (1 - s) ≤ (d k) ^ (s - 1) := by
      calc (lyBranchWeight T a k t) ^ (1 - s)
          ≤ ((d k)⁻¹) ^ (1 - s) :=
            Real.rpow_le_rpow hw_pos.le (h.lyBranchWeight_le k htb) (by linarith [hs_Ioo.2])
        _ = (d k) ^ (s - 1) := by
            rw [Real.inv_rpow (h.derivWithin_pos k).le, ← Real.rpow_neg (h.derivWithin_pos k).le,
              show -(1 - s) = s - 1 by ring]
    exact mul_le_mul h1 h2 (Real.rpow_nonneg hw_pos.le _)
      (Real.rpow_nonneg (sub_nonneg.mpr (h.lyBranchInv_mem_branch k htb).1) _)
  by_cases hk0 : k = k0
  · subst hk0
    have h1 : t ^ s * lyBranchWeight T a k0 t ≤ (d k0) ^ (s - 1) * (lyBranchInv T a k0 t) ^ s := by
      rw [show a k0.castSucc = 0 from h.a_zero, sub_zero] at hstep1
      rwa [mul_comm ((lyBranchInv T a k0 t) ^ s)] at hstep1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (h.lyBranchInv_mem_Ico k0 htb).1 s))
  · have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩
    have ha1_le : a1 ≤ a k.castSucc := h.strictMono_a.monotone
      (Fin.le_iff_val_le_val.mpr (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hk0 (Fin.ext h0)))
    have hψ_lt : lyBranchInv T a k t < 1 := (h.lyBranchInv_mem_Ico k htb).2
    have hψ_pos : 0 < lyBranchInv T a k t :=
      ha1_pos.trans_le (ha1_le.trans (h.lyBranchInv_mem_branch k htb).1)
    have h1 : (lyBranchInv T a k t - a k.castSucc) ^ s ≤
        (1 - a1) ^ s * (lyBranchInv T a k t) ^ s := by
      rw [← Real.mul_rpow h1a1_pos.le hψ_pos.le]
      exact Real.rpow_le_rpow (sub_nonneg.mpr (h.lyBranchInv_mem_branch k htb).1)
        (by nlinarith) hs_Ioo.1.le
    have h2 : (d k) ^ (s - 1) ≤ m ^ (s - 1) := by
      rw [show s - 1 = -(1 - s) by ring, Real.rpow_neg (h.derivWithin_pos k).le,
        Real.rpow_neg hm_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos _)
        (Real.rpow_le_rpow hm_pos.le (hm_le k hkS) (by linarith [hs_Ioo.2]))
    calc t ^ s * lyBranchWeight T a k t
        ≤ (lyBranchInv T a k t - a k.castSucc) ^ s * (d k) ^ (s - 1) := hstep1
      _ ≤ ((1 - a1) ^ s * (lyBranchInv T a k t) ^ s) * m ^ (s - 1) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg (h.derivWithin_pos k).le _)
            (mul_nonneg (Real.rpow_nonneg h1a1_pos.le _) (Real.rpow_nonneg hψ_pos.le _))
      _ = ((1 - a1) ^ s * m ^ (s - 1)) * (lyBranchInv T a k t) ^ s := by ring
      _ ≤ γ * (lyBranchInv T a k t) ^ s :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hψ_pos.le _)

/-- **Weighted positive variation contraction**: under the branch inequality
`t ^ s * w_k(t) ≤ γ * ψ_k(t) ^ s` (`0 ≤ γ`), `P` contracts `weightedPosVar s` by factor `γ` on
every nonnegative function on `[0, 1)`. -/
theorem weightedPosVar_lyPerronFrobeniusOp_le (h : IsLasotaYorkeMap T a) {s γ : ℝ} (hγ : 0 ≤ γ)
    (hbranch : ∀ (k : Fin K) {t : ℝ}, t ∈ Ioo (0 : ℝ) (lyBranchTop T a k) →
      t ^ s * lyBranchWeight T a k t ≤ γ * (lyBranchInv T a k t) ^ s)
    {f : ℝ → ℝ} (hf_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ f x) :
    weightedPosVar s (lyPerronFrobeniusOp T a f) ≤ ENNReal.ofReal γ * weightedPosVar s f := by
  classical
  refine weightedPosVar_le_iff.mpr fun r t ht_mono ht_mem ↦ ?_
  let term : Fin K → ℝ → ℝ := fun k x ↦ (Ico (0 : ℝ) (lyBranchTop T a k)).indicator
    (fun u ↦ f (lyBranchInv T a k u) * lyBranchWeight T a k u) x
  let A : Fin K → Finset (Fin r) := fun k ↦ Finset.univ.filter fun j ↦ t j.succ < lyBranchTop T a k
  have hmax_sum : ∀ j : Fin r,
      max (lyPerronFrobeniusOp T a f (t j.succ) - lyPerronFrobeniusOp T a f (t j.castSucc)) 0 ≤
        ∑ k : Fin K, max (term k (t j.succ) - term k (t j.castSucc)) 0 := fun j ↦
    max_le (by
      simp only [lyPerronFrobeniusOp_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun k _ ↦ le_max_left _ _)
      (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
  have hstep :
      (∑ j : Fin r, ENNReal.ofReal ((t j.castSucc) ^ s *
        max (lyPerronFrobeniusOp T a f (t j.succ) - lyPerronFrobeniusOp T a f (t j.castSucc)) 0)) ≤
      ∑ k : Fin K, ∑ j : Fin r, ENNReal.ofReal
        ((t j.castSucc) ^ s * max (term k (t j.succ) - term k (t j.castSucc)) 0) := by
    calc ∑ j : Fin r, ENNReal.ofReal ((t j.castSucc) ^ s *
            max (lyPerronFrobeniusOp T a f (t j.succ) -
              lyPerronFrobeniusOp T a f (t j.castSucc)) 0)
        ≤ ∑ j : Fin r, ENNReal.ofReal ((t j.castSucc) ^ s *
            ∑ k : Fin K, max (term k (t j.succ) - term k (t j.castSucc)) 0) :=
          Finset.sum_le_sum fun j _ ↦ ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (hmax_sum j) (Real.rpow_nonneg (ht_mem j.castSucc).1.le s))
      _ = ∑ j : Fin r, ∑ k : Fin K, ENNReal.ofReal
            ((t j.castSucc) ^ s * max (term k (t j.succ) - term k (t j.castSucc)) 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
            mul_nonneg (Real.rpow_nonneg (ht_mem j.castSucc).1.le s) (le_max_right _ _)]
      _ = ∑ k : Fin K, ∑ j : Fin r, ENNReal.ofReal
            ((t j.castSucc) ^ s * max (term k (t j.succ) - term k (t j.castSucc)) 0) :=
          Finset.sum_comm
  refine hstep.trans ?_
  have hterm_zero : ∀ (k : Fin K) (j : Fin r), j ∉ A k →
      max (term k (t j.succ) - term k (t j.castSucc)) 0 = 0 := fun k j hj ↦ by
    have hge : lyBranchTop T a k ≤ t j.succ := not_lt.mp (by simpa [A] using hj)
    have h1 : term k (t j.succ) = 0 :=
      indicator_of_notMem
        (fun (hm : t j.succ ∈ Ico 0 (lyBranchTop T a k)) ↦ not_lt_of_ge hge hm.2) _
    have h2 : 0 ≤ term k (t j.castSucc) := by
      by_cases hm : t j.castSucc ∈ Ico (0 : ℝ) (lyBranchTop T a k)
      · simp only [term, indicator_of_mem hm]
        exact mul_nonneg (hf_nn _ (h.lyBranchInv_mem_Ico k hm)) (h.lyBranchWeight_pos k hm).le
      · simp [term, hm]
    rw [h1, zero_sub, max_eq_right (neg_nonpos.mpr h2)]
  have hterm_le : ∀ (k : Fin K) (j : Fin r), j ∈ A k →
      (t j.castSucc) ^ s * max (term k (t j.succ) - term k (t j.castSucc)) 0 ≤
        γ * ((lyBranchInv T a k (t j.castSucc)) ^ s *
          max (f (lyBranchInv T a k (t j.succ)) - f (lyBranchInv T a k (t j.castSucc))) 0) := by
    intro k j hj
    have hj_lt : t j.succ < lyBranchTop T a k := (Finset.mem_filter.mp hj).2
    have hlt : t j.castSucc < t j.succ := ht_mono (Fin.castSucc_lt_succ (i := j))
    have h1 : t j.castSucc ∈ Ioo (0 : ℝ) (lyBranchTop T a k) :=
      ⟨(ht_mem j.castSucc).1, hlt.trans hj_lt⟩
    have h2 : t j.succ ∈ Ico (0 : ℝ) (lyBranchTop T a k) := ⟨(ht_mem j.succ).1.le, hj_lt⟩
    have h1c : t j.castSucc ∈ Ico (0 : ℝ) (lyBranchTop T a k) := ⟨h1.1.le, h1.2⟩
    have hdiff : term k (t j.succ) - term k (t j.castSucc) ≤
        lyBranchWeight T a k (t j.castSucc) *
          (f (lyBranchInv T a k (t j.succ)) - f (lyBranchInv T a k (t j.castSucc))) := by
      simp only [term, indicator_of_mem h1c, indicator_of_mem h2]
      have hw := h.antitoneOn_lyBranchWeight k h1c h2 hlt.le
      have hf2 := hf_nn _ (h.lyBranchInv_mem_Ico k h2)
      nlinarith
    have hmax : max (term k (t j.succ) - term k (t j.castSucc)) 0 ≤
        lyBranchWeight T a k (t j.castSucc) *
          max (f (lyBranchInv T a k (t j.succ)) - f (lyBranchInv T a k (t j.castSucc))) 0 :=
      max_le (hdiff.trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
        (h.lyBranchWeight_pos k h1c).le))
        (mul_nonneg (h.lyBranchWeight_pos k h1c).le (le_max_right _ _))
    calc (t j.castSucc) ^ s * max (term k (t j.succ) - term k (t j.castSucc)) 0
        ≤ ((t j.castSucc) ^ s * lyBranchWeight T a k (t j.castSucc)) *
            max (f (lyBranchInv T a k (t j.succ)) - f (lyBranchInv T a k (t j.castSucc))) 0 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg h1.1.le s)
      _ ≤ (γ * (lyBranchInv T a k (t j.castSucc)) ^ s) *
            max (f (lyBranchInv T a k (t j.succ)) - f (lyBranchInv T a k (t j.castSucc))) 0 :=
          mul_le_mul_of_nonneg_right (hbranch k h1) (le_max_right _ _)
      _ = γ * ((lyBranchInv T a k (t j.castSucc)) ^ s *
            max (f (lyBranchInv T a k (t j.succ)) - f (lyBranchInv T a k (t j.castSucc))) 0) := by
          ring
  let P : Finset ℝ := Finset.univ.biUnion fun k : Fin K ↦
    (A k).biUnion fun j : Fin r ↦ {lyBranchInv T a k (t j.castSucc), lyBranchInv T a k (t j.succ)}
  have hP_Ioo : ∀ x ∈ P, x ∈ Ioo (0 : ℝ) 1 := by
    intro x hx
    simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with ⟨k, j, hj, rfl | rfl⟩
    · have hm := h.lyBranchInv_mem_Ioo k
        ⟨(ht_mem j.castSucc).1,
          (ht_mono (Fin.castSucc_lt_succ (i := j))).trans (Finset.mem_filter.mp hj).2⟩
      exact ⟨(h.a_mem_Icc k.castSucc).1.trans_lt hm.1, hm.2.trans_le (h.a_mem_Icc k.succ).2⟩
    · have hm := h.lyBranchInv_mem_Ioo k ⟨(ht_mem j.succ).1, (Finset.mem_filter.mp hj).2⟩
      exact ⟨(h.a_mem_Icc k.castSucc).1.trans_lt hm.1, hm.2.trans_le (h.a_mem_Icc k.succ).2⟩
  rcases P.eq_empty_or_nonempty with hP_emp | hP_ne
  · have hzero : (∑ k : Fin K, ∑ j : Fin r, ENNReal.ofReal
        ((t j.castSucc) ^ s * max (term k (t j.succ) - term k (t j.castSucc)) 0)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        have hnot : j ∉ A k := fun hj ↦ by
          have hmem : lyBranchInv T a k (t j.castSucc) ∈ P := by
            simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
            exact ⟨k, j, hj, Or.inl rfl⟩
          rw [hP_emp] at hmem; exact Finset.notMem_empty _ hmem
        rw [hterm_zero k j hnot, mul_zero, ENNReal.ofReal_zero]
    rw [hzero]; exact zero_le
  · let n : ℕ := P.card - 1
    have hn : P.card = n + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hP_ne)).symm
    let e : Fin (n + 1) ≃o P := P.orderIsoOfFin hn
    let u : Fin (n + 1) → ℝ := fun i ↦ (e i).val
    have hu_mono : StrictMono u := fun i j hij ↦ e.strictMono hij
    have hu_mem : ∀ i, u i ∈ Ioo (0 : ℝ) 1 := fun i ↦ hP_Ioo (e i).val (e i).property
    have hno_btwn_pt : ∀ (k k' : Fin K) (j : Fin r) (i' : Fin (r + 1)),
        t j.succ < lyBranchTop T a k → t i' < lyBranchTop T a k' →
        ¬ (lyBranchInv T a k (t j.castSucc) < lyBranchInv T a k' (t i') ∧
          lyBranchInv T a k' (t i') < lyBranchInv T a k (t j.succ)) := by
      intro k k' j i' hj_lt hi'_lt ⟨hz1, hz2⟩
      have h1 : t j.castSucc ∈ Ico (0 : ℝ) (lyBranchTop T a k) :=
        ⟨(ht_mem j.castSucc).1.le, (ht_mono (Fin.castSucc_lt_succ (i := j))).trans hj_lt⟩
      have h2 : t j.succ ∈ Ico (0 : ℝ) (lyBranchTop T a k) := ⟨(ht_mem j.succ).1.le, hj_lt⟩
      have hi' : t i' ∈ Ico (0 : ℝ) (lyBranchTop T a k') := ⟨(ht_mem i').1.le, hi'_lt⟩
      have hk_eq : k' = k := by
        by_contra hne
        exact disjoint_left.mp (h.pairwise_disjoint_branch hne) (h.lyBranchInv_mem_branch k' hi')
          ⟨(h.lyBranchInv_mem_branch k h1).1.trans hz1.le,
            hz2.trans (h.lyBranchInv_mem_branch k h2).2⟩
      subst hk_eq
      have ht1 : t j.castSucc < t i' := by
        by_contra hge; push Not at hge
        exact not_le_of_gt hz1 ((h.strictMonoOn_lyBranchInv k').monotoneOn hi' h1 hge)
      have ht2 : t i' < t j.succ := by
        by_contra hge; push Not at hge
        exact not_le_of_gt hz2 ((h.strictMonoOn_lyBranchInv k').monotoneOn h2 hi' hge)
      have hlt1 : j.castSucc.val < i'.val := ht_mono.lt_iff_lt.mp ht1
      have hlt2 : i'.val < j.succ.val := ht_mono.lt_iff_lt.mp ht2
      simp only [Fin.val_castSucc, Fin.val_succ] at hlt1 hlt2; omega
    have hadj : ∀ (k : Fin K) (j : Fin r) (hj : j ∈ A k),
        ∃ m : Fin n, u m.castSucc = lyBranchInv T a k (t j.castSucc) ∧
          u m.succ = lyBranchInv T a k (t j.succ) := by
      intro k j hj
      have hj_lt : t j.succ < lyBranchTop T a k := (Finset.mem_filter.mp hj).2
      have hlt : t j.castSucc < t j.succ := ht_mono (Fin.castSucc_lt_succ (i := j))
      have hx1P : lyBranchInv T a k (t j.castSucc) ∈ P := by
        simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨k, j, hj, Or.inl rfl⟩
      have hx2P : lyBranchInv T a k (t j.succ) ∈ P := by
        simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨k, j, hj, Or.inr rfl⟩
      let i1 : Fin (n + 1) := e.symm ⟨lyBranchInv T a k (t j.castSucc), hx1P⟩
      let i2 : Fin (n + 1) := e.symm ⟨lyBranchInv T a k (t j.succ), hx2P⟩
      have hi12 : i1 < i2 := e.symm.strictMono (h.strictMonoOn_lyBranchInv k
        ⟨(ht_mem j.castSucc).1.le, hlt.trans hj_lt⟩ ⟨(ht_mem j.succ).1.le, hj_lt⟩ hlt)
      have hi_succ : i2.val = i1.val + 1 := by
        by_contra hne
        have hlt_mid : i1.val + 1 < i2.val := by have : i1.val < i2.val := hi12; omega
        let mid : Fin (n + 1) := ⟨i1.val + 1, hlt_mid.trans i2.isLt⟩
        have hmid_mem := (e mid).property
        simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hmid_mem
        have hu1 : u i1 = lyBranchInv T a k (t j.castSucc) := by
          dsimp only [u, i1]; rw [OrderIso.apply_symm_apply]
        have hu2 : u i2 = lyBranchInv T a k (t j.succ) := by
          dsimp only [u, i2]; rw [OrderIso.apply_symm_apply]
        have h1m : lyBranchInv T a k (t j.castSucc) < u mid :=
          hu1 ▸ hu_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i1.val) : i1 < mid)
        have hm2 : u mid < lyBranchInv T a k (t j.succ) :=
          hu2 ▸ hu_mono (Fin.mk_lt_mk.mpr hlt_mid : mid < i2)
        rcases hmid_mem with ⟨k', j', hj', hEq | hEq⟩
        · exact hno_btwn_pt k k' j j'.castSucc hj_lt
            ((ht_mono (Fin.castSucc_lt_succ (i := j'))).trans (Finset.mem_filter.mp hj').2)
            ⟨hEq ▸ h1m, hEq ▸ hm2⟩
        · exact hno_btwn_pt k k' j j'.succ hj_lt (Finset.mem_filter.mp hj').2
            ⟨hEq ▸ h1m, hEq ▸ hm2⟩
      have hi1_lt : i1.val < n := by have := i2.isLt; omega
      refine ⟨⟨i1.val, hi1_lt⟩, ?_, ?_⟩
      · have hcast : (⟨i1.val, hi1_lt⟩ : Fin n).castSucc = i1 := Fin.ext rfl
        rw [hcast]; simp [u, i1]
      · have hsucc : (⟨i1.val, hi1_lt⟩ : Fin n).succ = i2 := Fin.ext hi_succ.symm
        rw [hsucc]; simp [u, i2]
    let g : (k : Fin K) → (j : Fin r) → j ∈ A k → Fin n := fun k j hj ↦ (hadj k j hj).choose
    have hg_spec : ∀ k j hj, u (g k j hj).castSucc = lyBranchInv T a k (t j.castSucc) ∧
        u (g k j hj).succ = lyBranchInv T a k (t j.succ) := fun k j hj ↦ (hadj k j hj).choose_spec
    let idxSet : Finset (Σ k : Fin K, Fin r) := Finset.univ.sigma A
    let φ : (p : Σ k : Fin K, Fin r) → p ∈ idxSet → Fin n :=
      fun p hp ↦ g p.1 p.2 (Finset.mem_sigma.mp hp).2
    have hφ_inj : ∀ p₁ hp₁ p₂ hp₂, φ p₁ hp₁ = φ p₂ hp₂ → p₁ = p₂ := by
      intro ⟨k₁, j₁⟩ hp₁ ⟨k₂, j₂⟩ hp₂ heq
      have hj₁ : j₁ ∈ A k₁ := (Finset.mem_sigma.mp hp₁).2
      have hj₂ : j₂ ∈ A k₂ := (Finset.mem_sigma.mp hp₂).2
      have hψ_eq : lyBranchInv T a k₁ (t j₁.castSucc) = lyBranchInv T a k₂ (t j₂.castSucc) := by
        rw [← (hg_spec k₁ j₁ hj₁).1, ← (hg_spec k₂ j₂ hj₂).1]
        exact congrArg (fun m ↦ u m.castSucc) heq
      have h1₁ : t j₁.castSucc ∈ Ico (0 : ℝ) (lyBranchTop T a k₁) :=
        ⟨(ht_mem j₁.castSucc).1.le,
          (ht_mono (Fin.castSucc_lt_succ (i := j₁))).trans (Finset.mem_filter.mp hj₁).2⟩
      have h1₂ : t j₂.castSucc ∈ Ico (0 : ℝ) (lyBranchTop T a k₂) :=
        ⟨(ht_mem j₂.castSucc).1.le,
          (ht_mono (Fin.castSucc_lt_succ (i := j₂))).trans (Finset.mem_filter.mp hj₂).2⟩
      have hk_eq : k₁ = k₂ := by
        by_contra hne
        exact disjoint_left.mp (h.pairwise_disjoint_branch hne)
          (h.lyBranchInv_mem_branch k₁ h1₁) (hψ_eq ▸ h.lyBranchInv_mem_branch k₂ h1₂)
      subst hk_eq
      have ht_eq : t j₁.castSucc = t j₂.castSucc := by
        rw [← h.apply_lyBranchInv k₁ h1₁, ← h.apply_lyBranchInv k₁ h1₂, hψ_eq]
      have hj_eq : j₁ = j₂ := Fin.ext (by
        have hc := congrArg Fin.val (ht_mono.injective ht_eq)
        simpa only [Fin.val_castSucc] using hc)
      subst hj_eq; rfl
    calc ∑ k : Fin K, ∑ j : Fin r, ENNReal.ofReal
            ((t j.castSucc) ^ s * max (term k (t j.succ) - term k (t j.castSucc)) 0)
        = ∑ k : Fin K, ∑ j ∈ A k, ENNReal.ofReal
            ((t j.castSucc) ^ s * max (term k (t j.succ) - term k (t j.castSucc)) 0) :=
          Finset.sum_congr rfl fun k _ ↦ (Finset.sum_subset (Finset.subset_univ _)
            fun j _ hj ↦ by rw [hterm_zero k j hj, mul_zero, ENNReal.ofReal_zero]).symm
      _ ≤ ∑ k : Fin K, ∑ j ∈ A k, ENNReal.ofReal γ *
            ENNReal.ofReal ((lyBranchInv T a k (t j.castSucc)) ^ s *
              max (f (lyBranchInv T a k (t j.succ)) - f (lyBranchInv T a k (t j.castSucc))) 0) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j hj ↦ by
            rw [← ENNReal.ofReal_mul hγ]; exact ENNReal.ofReal_le_ofReal (hterm_le k j hj)
      _ = ENNReal.ofReal γ * ∑ p ∈ idxSet,
            ENNReal.ofReal ((lyBranchInv T a p.1 (t p.2.castSucc)) ^ s *
              max (f (lyBranchInv T a p.1 (t p.2.succ)) -
                f (lyBranchInv T a p.1 (t p.2.castSucc))) 0) := by
          rw [Finset.sum_sigma, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal γ * ∑ m : Fin n,
            ENNReal.ofReal ((u m.castSucc) ^ s * max (f (u m.succ) - f (u m.castSucc)) 0) := by
          gcongr
          have hpos_n : 0 < n := by
            obtain ⟨x, hx⟩ := hP_ne
            simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton] at hx
            rcases hx with ⟨k, j, hj, _⟩
            exact Nat.pos_of_ne_zero fun hn0 ↦ by have hlt := (g k j hj).isLt; omega
          let ψIdx : (Σ k : Fin K, Fin r) → Fin n := fun p ↦
            if hp : p ∈ idxSet then φ p hp else ⟨0, hpos_n⟩
          have hψ_inj : Set.InjOn ψIdx idxSet := fun p₁ hp₁ p₂ hp₂ heq ↦ by
            have h1 : ψIdx p₁ = φ p₁ hp₁ := dite_eq_left hp₁
            have h2 : ψIdx p₂ = φ p₂ hp₂ := dite_eq_left hp₂
            exact hφ_inj p₁ hp₁ p₂ hp₂ (h1.symm.trans (heq.trans h2))
          have hsum_eq :
              (∑ p ∈ idxSet, ENNReal.ofReal ((lyBranchInv T a p.1 (t p.2.castSucc)) ^ s *
                max (f (lyBranchInv T a p.1 (t p.2.succ)) -
                  f (lyBranchInv T a p.1 (t p.2.castSucc))) 0)) =
              ∑ m ∈ idxSet.image ψIdx,
                ENNReal.ofReal ((u m.castSucc) ^ s * max (f (u m.succ) - f (u m.castSucc)) 0) := by
            rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ heq ↦ hψ_inj hp₁ hp₂ heq)]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hψp : ψIdx p = φ p hp := dite_eq_left hp
            rw [hψp]
            have hsp := hg_spec p.1 p.2 (Finset.mem_sigma.mp hp).2
            rw [hsp.1, hsp.2]
          exact hsum_eq.le.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
      _ ≤ ENNReal.ofReal γ * weightedPosVar s f := by
          gcongr; exact sum_le_weightedPosVar hu_mono hu_mem

private lemma exists_lipschitz_density_approx {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ico (0 : ℝ) 1) volume)
    (hf_nn : ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)), 0 ≤ f x)
    (hf_one : ∫ x in Ico (0 : ℝ) 1, f x = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ico (0 : ℝ) 1) volume ∧
      (∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ g x) ∧ (∃ C, ∀ x ∈ Ico (0 : ℝ) 1, g x ≤ C) ∧
      (∃ C : NNReal, LipschitzOnWith C g (Ioo (0 : ℝ) 1)) ∧
      ∫ x in Ico (0 : ℝ) 1, g x = 1 ∧ ∫ x in Ico (0 : ℝ) 1, |f x - g x| < ε := by
  let f0 : ℝ → ℝ := (Ico (0 : ℝ) 1).indicator f
  have hf0_int : Integrable f0 volume := hf_int.integrable_indicator measurableSet_Ico
  have hη : 0 < min (ε / 4) (1 / 4) := lt_min (by linarith) (by norm_num)
  obtain ⟨u, hu_supp, hu_smooth, hu_dist⟩ :=
    (memLp_one_iff_integrable.mpr hf0_int).exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl hη
  have hu_int : Integrable u volume :=
    hu_smooth.continuous.integrable_of_hasCompactSupport hu_supp
  have hu_L1 : ∫ x, |f0 x - u x| ≤ min (ε / 4) (1 / 4) := by
    have heq : eLpNorm (f0 - u) 1 volume = ENNReal.ofReal (∫ x, ‖(f0 - u) x‖) := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hf0_int.sub hu_int).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hf0_int.sub hu_int)]
    rw [heq, ENNReal.ofReal_le_ofReal_iff hη.le] at hu_dist
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using hu_dist
  let v : ℝ → ℝ := fun x ↦ max (u x) 0
  have hv_int : IntegrableOn v (Ico (0 : ℝ) 1) volume := hu_int.pos_part.integrableOn
  have hv_dist : ∫ x in Ico (0 : ℝ) 1, |f x - v x| ≤ min (ε / 4) (1 / 4) := by
    have hle1 : ∫ x in Ico (0 : ℝ) 1, |f x - v x| ≤ ∫ x in Ico (0 : ℝ) 1, |f0 x - u x| := by
      refine setIntegral_mono_ae_restrict (hf_int.sub hv_int).abs
        (hf0_int.sub hu_int).abs.integrableOn ?_
      filter_upwards [ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ hx, hf_nn] with
          x hx hfx
      dsimp only [f0, v]; rw [indicator_of_mem hx]
      rcases le_total (u x) 0 with hu0 | hu0
      · rw [max_eq_right hu0, sub_zero, abs_of_nonneg hfx, abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left hu0]
    have hle2 : ∫ x in Ico (0 : ℝ) 1, |f0 x - u x| ≤ ∫ x, |f0 x - u x| :=
      setIntegral_le_integral (hf0_int.sub hu_int).abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
    exact (hle1.trans hle2).trans hu_L1
  let Z : ℝ := ∫ x in Ico (0 : ℝ) 1, v x
  have hZ_diff : |1 - Z| ≤ min (ε / 4) (1 / 4) := by
    have h1 : |∫ x in Ico (0 : ℝ) 1, (f x - v x)| ≤ ∫ x in Ico (0 : ℝ) 1, |f x - v x| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x ↦ f x - v x) (μ := volume.restrict (Ico (0 : ℝ) 1))
    rw [integral_sub hf_int hv_int, hf_one] at h1
    exact h1.trans hv_dist
  have hZ_pos : 0 < Z := by
    have := (abs_le.mp hZ_diff).2; have : min (ε / 4) (1 / 4) ≤ 1 / 4 := min_le_right _ _; linarith
  let g : ℝ → ℝ := fun x ↦ Z⁻¹ * v x
  have hg_int : IntegrableOn g (Ico (0 : ℝ) 1) volume := hv_int.const_mul Z⁻¹
  have hg_one : ∫ x in Ico (0 : ℝ) 1, g x = 1 := by
    rw [integral_const_mul, inv_mul_cancel₀ hZ_pos.ne']
  have hg_dist : ∫ x in Ico (0 : ℝ) 1, |f x - g x| < ε := by
    have hvg : ∫ x in Ico (0 : ℝ) 1, |v x - g x| = |1 - Z| := by
      have hpt : ∀ x, |v x - g x| = |1 - Z⁻¹| * v x := fun x ↦ by
        dsimp only [g]
        rw [show v x - Z⁻¹ * v x = (1 - Z⁻¹) * v x by ring, abs_mul,
          abs_of_nonneg (le_max_right (u x) 0)]
      rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul]
      calc |1 - Z⁻¹| * Z = |1 - Z⁻¹| * |Z| := by rw [abs_of_pos hZ_pos]
        _ = |(1 - Z⁻¹) * Z| := (abs_mul _ _).symm
        _ = |Z - 1| := by rw [sub_mul, one_mul, inv_mul_cancel₀ hZ_pos.ne']
        _ = |1 - Z| := abs_sub_comm _ _
    have htri : ∫ x in Ico (0 : ℝ) 1, |f x - g x| ≤
        (∫ x in Ico (0 : ℝ) 1, |f x - v x|) + ∫ x in Ico (0 : ℝ) 1, |v x - g x| := by
      have hi1 : IntegrableOn (fun x ↦ |f x - v x|) (Ico (0 : ℝ) 1) volume :=
        (hf_int.sub hv_int).abs
      have hi2 : IntegrableOn (fun x ↦ |v x - g x|) (Ico (0 : ℝ) 1) volume :=
        (hv_int.sub hg_int).abs
      rw [← integral_add hi1 hi2]
      refine integral_mono (hf_int.sub hg_int).abs (hi1.add hi2) fun x ↦ ?_
      change |f x - g x| ≤ |f x - v x| + |v x - g x|
      rw [show f x - g x = (f x - v x) + (v x - g x) by ring]; exact abs_add_le _ _
    have hmin : min (ε / 4) (1 / 4) ≤ ε / 4 := min_le_left _ _
    linarith
  have hg_bdd : ∃ C, ∀ x ∈ Ico (0 : ℝ) 1, g x ≤ C := by
    obtain ⟨Cu, hCu⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hu_smooth.continuous.continuousOn
    refine ⟨Z⁻¹ * max Cu 0, fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZ_pos.le)⟩
    exact max_le_max_right 0 ((le_abs_self (u x)).trans (by
      simpa only [Real.norm_eq_abs] using hCu x (Ico_subset_Icc_self hx)))
  have hg_lip : ∃ C : NNReal, LipschitzOnWith C g (Ioo (0 : ℝ) 1) := by
    obtain ⟨Cu, hCu⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hu_smooth.continuous_deriv (by simp)).continuousOn
    let Lu : NNReal := ⟨max Cu 0, le_max_right _ _⟩
    have hu_lip : LipschitzOnWith Lu u (Icc (0 : ℝ) 1) :=
      Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ (hu_smooth.differentiable (by simp)) x)
        (fun x hx ↦ by change ‖deriv u x‖ ≤ max Cu 0; exact (hCu x hx).trans (le_max_left _ _))
        (convex_Icc 0 1)
    refine ⟨⟨Z⁻¹, inv_nonneg.mpr hZ_pos.le⟩ * Lu, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    have h1 := hu_lip.dist_le_mul x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy)
    have hmax_dist : |max (u x) 0 - max (u y) 0| ≤ |u x - u y| := by
      rcases le_total (u x) 0 with hx0 | hx0 <;> rcases le_total (u y) 0 with hy0 | hy0
      · simp [max_eq_right hx0, max_eq_right hy0]
      · rw [max_eq_right hx0, max_eq_left hy0, zero_sub, abs_neg, abs_of_nonneg hy0,
          abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left hx0, max_eq_right hy0, sub_zero, abs_of_nonneg hx0,
          abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left hx0, max_eq_left hy0]
    rw [Real.dist_eq, show g x - g y = Z⁻¹ * (v x - v y) by dsimp [g]; ring,
      abs_mul, abs_of_pos (inv_pos.mpr hZ_pos)]
    change Z⁻¹ * |max (u x) 0 - max (u y) 0| ≤ (Z⁻¹ * (Lu : ℝ)) * dist x y
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hmax_dist.trans (by rwa [← Real.dist_eq]))
      (inv_nonneg.mpr hZ_pos.le)
  exact ⟨g, hg_int, fun x _ ↦ mul_nonneg (inv_nonneg.mpr hZ_pos.le) (le_max_right (u x) 0),
    hg_bdd, hg_lip, hg_one, hg_dist⟩

/-- **Uniform eventual upper bound and Lasota–Mackey lower bound** for `lyPerronFrobeniusOp T a`:
there exists an integrable `hLower` with `0 < ∫ x in Ico 0 1, hLower x` such that every
probability density `f` on `[0, 1)` can be approximated arbitrarily closely in $L^1$ by a
probability density `g` with `∫ x in Ico 0 1, max (hLower x - (P^[n] g) x) 0 → 0`. -/
theorem exists_lowerBound_lyPerronFrobeniusOp (h : IsLasotaYorkeMap T a) :
    ∃ hLower : ℝ → ℝ,
      IntegrableOn hLower (Ico (0 : ℝ) 1) volume ∧
      0 < ∫ x in Ico (0 : ℝ) 1, hLower x ∧
      ∀ f : ℝ → ℝ, IntegrableOn f (Ico (0 : ℝ) 1) volume →
        (∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)), 0 ≤ f x) →
        ∫ x in Ico (0 : ℝ) 1, f x = 1 →
        ∀ ε > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Ico (0 : ℝ) 1) volume ∧
          ∫ x in Ico (0 : ℝ) 1, g x = 1 ∧
          ∫ x in Ico (0 : ℝ) 1, |f x - g x| < ε ∧
          Tendsto (fun n : ℕ ↦
            ∫ x in Ico (0 : ℝ) 1, max (hLower x - ((lyPerronFrobeniusOp T a)^[n] g) x) 0)
            atTop (𝓝 0) := by
  obtain ⟨s, γ, hs, hγ, hbranch⟩ := h.exists_weighted_contraction_exponent
  let k0 : Fin K := ⟨0, h.K_pos⟩
  let d : Fin K → ℝ := fun k ↦ derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc)
  let a1 : ℝ := a ⟨1, Nat.lt_succ_of_le (le_trans (by decide : 1 ≤ 2) h.two_le_K)⟩
  have ha1_pos : 0 < a1 := h.a_one_mem_Ioo.1
  have hd0 : 1 < d k0 := h.derivWithin_zero_gt_one rfl
  let α : ℝ := (d k0)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (zero_lt_one.trans hd0)
  have hα_lt : α < 1 := inv_lt_one_of_one_lt₀ hd0
  let Ck : ℝ := ∑ k ∈ Finset.univ.erase k0, (d k)⁻¹
  have hCk_nn : 0 ≤ Ck := Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (h.derivWithin_pos k).le
  let B : ℝ := a1⁻¹ * Ck
  have hB_nn : 0 ≤ B := mul_nonneg (inv_nonneg.mpr ha1_pos.le) hCk_nn
  let M : ℝ := (B + 1) / (1 - α) + 1
  have hM_gt_one : 1 < M := by
    have : 0 < (B + 1) / (1 - α) := div_pos (by linarith) (sub_pos.mpr hα_lt); linarith
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt_one
  let δ : ℝ := 1 / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 2 := by
    dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let hLower : ℝ → ℝ := (Icc (δ / 2) δ).indicator (fun _ ↦ (1 : ℝ) / 4)
  have hh_int : IntegrableOn hLower (Ico (0 : ℝ) 1) volume :=
    (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).indicator
      measurableSet_Icc
  have hh_pos : 0 < ∫ x in Ico (0 : ℝ) 1, hLower x := by
    have hsub : Icc (δ / 2) δ ⊆ Ico (0 : ℝ) 1 := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub, setIntegral_const,
      smul_eq_mul, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    nlinarith
  have hP := h.isMarkovOp_lyPerronFrobeniusOp
  refine ⟨hLower, hh_int, hh_pos, fun f hf_int hf_nn hf_one ε hε ↦ ?_⟩
  obtain ⟨g, hg_int, hg_nn, ⟨Cg, hg_bdd⟩, ⟨Cg_lip, hCg_lip⟩, hg_one, hg_dist⟩ :=
    exists_lipschitz_density_approx hf_int hf_nn hf_one hε
  refine ⟨g, hg_int, hg_one, hg_dist, ?_⟩
  have hVg : weightedPosVar s g < ⊤ := weightedPosVar_lt_top_of_lipschitzOn hs.1.le hCg_lip
  let P := lyPerronFrobeniusOp T a
  have hPn_nn : ∀ n, ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ (P^[n] g) x := fun n ↦ by
    induction n with
    | zero => exact hg_nn
    | succ n ih =>
      intro x _; rw [Function.iterate_succ_apply']; exact h.lyPerronFrobeniusOp_nonneg ih x
  have hPn_int : ∀ n, IntegrableOn (P^[n] g) (Ico (0 : ℝ) 1) volume :=
    fun n ↦ (hP.iterate n).integrable hg_int
  have hPn_one : ∀ n, ∫ x in Ico (0 : ℝ) 1, (P^[n] g) x = 1 :=
    fun n ↦ ((hP.iterate n).integral_eq hg_int).trans hg_one
  have hPn_var : ∀ n, weightedPosVar s (P^[n] g) ≤ ENNReal.ofReal (γ ^ n) * weightedPosVar s g := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', ENNReal.ofReal_mul hγ.1.le, mul_assoc]
      exact (h.weightedPosVar_lyPerronFrobeniusOp_le hγ.1.le hbranch (hPn_nn n)).trans
        (by gcongr)
  have hPn_var_lt : ∀ n, weightedPosVar s (P^[n] g) < ⊤ := fun n ↦
    lt_of_le_of_lt (hPn_var n) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hVg)
  let V : ℕ → ℝ := fun n ↦ (weightedPosVar s (P^[n] g)).toReal
  have hV_lim : Tendsto V atTop (𝓝 0) := by
    have hle : ∀ n, V n ≤ γ ^ n * (weightedPosVar s g).toReal := fun n ↦ by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVg.ne) (hPn_var n)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hγ.1.le n)] at this
    exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hle (by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).mul_const _)
  let ε₀ : ℝ := min ((1 - s) * a1 ^ s / (Ck + 1)) ((δ / 2) ^ s / 4)
  have hε₀_pos : 0 < ε₀ := lt_min
    (div_pos (mul_pos (sub_pos.mpr hs.2) (Real.rpow_pos_of_pos ha1_pos s)) (by linarith))
    (div_pos (Real.rpow_pos_of_pos (half_pos hδ_pos) s) (by norm_num))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hV_lim).2 ε₀ hε₀_pos)
  have hbdd_iter : ∀ n, ∃ C, ∀ x ∈ Ico (0 : ℝ) 1, (P^[n] g) x ≤ C := fun n ↦ by
    induction n with
    | zero => exact ⟨Cg, hg_bdd⟩
    | succ n ih =>
      obtain ⟨Cn, hCn⟩ := ih
      refine ⟨max Cn 0 * ∑ k : Fin K, (d k)⁻¹, fun x _ ↦ ?_⟩
      rw [Function.iterate_succ_apply']
      dsimp only [P]
      rw [lyPerronFrobeniusOp_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hx : x ∈ Ico (0 : ℝ) (lyBranchTop T a k)
      · rw [indicator_of_mem hx]
        exact mul_le_mul ((hCn _ (h.lyBranchInv_mem_Ico k hx)).trans (le_max_left _ _))
          (h.lyBranchWeight_le k hx) (h.lyBranchWeight_pos k hx).le (le_max_right _ _)
      · rw [indicator_of_notMem hx]
        exact mul_nonneg (le_max_right _ _) (inv_nonneg.mpr (h.derivWithin_pos k).le)
  obtain ⟨C0, hC0⟩ := hbdd_iter N₀
  have hstep_all : ∀ n ≥ N₀, ∀ C, (∀ x ∈ Ico (0 : ℝ) 1, (P^[n] g) x ≤ C) →
      ∀ x ∈ Ico (0 : ℝ) 1, (P^[n + 1] g) x ≤ α * max C 0 + (B + 1) := by
    intro n hn C hC x _
    rw [Function.iterate_succ_apply']
    dsimp only [P]
    rw [lyPerronFrobeniusOp_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
    refine add_le_add ?_ ?_
    · by_cases hxb : x ∈ Ico (0 : ℝ) (lyBranchTop T a k0)
      · rw [indicator_of_mem hxb, mul_comm]
        exact mul_le_mul (h.lyBranchWeight_le k0 hxb)
          ((hC _ (h.lyBranchInv_mem_Ico k0 hxb)).trans (le_max_left _ _))
          (hPn_nn n _ (h.lyBranchInv_mem_Ico k0 hxb)) hα_pos.le
      · rw [indicator_of_notMem hxb]; exact mul_nonneg hα_pos.le (le_max_right _ _)
    · have hsum_le : ∑ k ∈ Finset.univ.erase k0,
          (Ico (0 : ℝ) (lyBranchTop T a k)).indicator
            (fun t ↦ (P^[n] g) (lyBranchInv T a k t) * lyBranchWeight T a k t) x ≤
          (a1⁻¹ + a1 ^ (-s) / (1 - s) * V n) * Ck := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hpos_f : 0 ≤ a1⁻¹ + a1 ^ (-s) / (1 - s) * V n :=
          add_nonneg (inv_nonneg.mpr ha1_pos.le)
            (mul_nonneg (div_nonneg (Real.rpow_nonneg ha1_pos.le _) (sub_pos.mpr hs.2).le)
              ENNReal.toReal_nonneg)
        by_cases hxb : x ∈ Ico (0 : ℝ) (lyBranchTop T a k)
        · rw [indicator_of_mem hxb]
          have ha1_le : a1 ≤ lyBranchInv T a k x :=
            (h.strictMono_a.monotone (Fin.le_iff_val_le_val.mpr
              (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h0)))).trans
              (h.lyBranchInv_mem_branch k hxb).1
          have hψ_Ioo : lyBranchInv T a k x ∈ Ioo (0 : ℝ) 1 :=
            ⟨ha1_pos.trans_le ha1_le, (h.lyBranchInv_mem_Ico k hxb).2⟩
          have hbd := le_inv_add_weightedPosVar hs (hPn_nn n) (hPn_int n) (hPn_one n)
            (hPn_var_lt n) hψ_Ioo
          have hinv : (lyBranchInv T a k x)⁻¹ ≤ a1⁻¹ := inv_anti₀ ha1_pos ha1_le
          have hrpow : (lyBranchInv T a k x) ^ (-s) ≤ a1 ^ (-s) := by
            rw [Real.rpow_neg hψ_Ioo.1.le, Real.rpow_neg ha1_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos ha1_pos s)
              (Real.rpow_le_rpow ha1_pos.le ha1_le hs.1.le)
          have hdiv : (lyBranchInv T a k x) ^ (-s) / (1 - s) * V n ≤ a1 ^ (-s) / (1 - s) * V n :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrpow (sub_pos.mpr hs.2).le)
              (ENNReal.toReal_nonneg (a := weightedPosVar s (P^[n] g)))
          have hbd' : (P^[n] g) (lyBranchInv T a k x) ≤ a1⁻¹ + a1 ^ (-s) / (1 - s) * V n := by
            dsimp only [V] at hdiv ⊢; linarith
          exact mul_le_mul hbd' (h.lyBranchWeight_le k hxb)
            (h.lyBranchWeight_pos k hxb).le hpos_f
        · rw [indicator_of_notMem hxb]
          exact mul_nonneg hpos_f (inv_nonneg.mpr (h.derivWithin_pos k).le)
      have hterm2 : a1 ^ (-s) / (1 - s) * V n * Ck ≤ 1 := by
        have hVn : V n ≤ (1 - s) * a1 ^ s / (Ck + 1) := (hN₀ n hn).le.trans (min_le_left _ _)
        have h1 : a1 ^ (-s) / (1 - s) * V n ≤ 1 / (Ck + 1) := by
          have hmul : a1 ^ (-s) / (1 - s) * V n ≤
              a1 ^ (-s) / (1 - s) * ((1 - s) * a1 ^ s / (Ck + 1)) :=
            mul_le_mul_of_nonneg_left hVn
              (div_nonneg (Real.rpow_nonneg ha1_pos.le (-s)) (sub_pos.mpr hs.2).le)
          have hcancel : a1 ^ (-s) / (1 - s) * ((1 - s) * a1 ^ s / (Ck + 1)) = 1 / (Ck + 1) := by
            have ha : a1 ^ (-s) * a1 ^ s = 1 := by
              rw [← Real.rpow_add ha1_pos, neg_add_cancel, Real.rpow_zero]
            field_simp [(sub_pos.mpr hs.2).ne', (by linarith : Ck + 1 ≠ 0)]; linarith
          rwa [hcancel] at hmul
        calc a1 ^ (-s) / (1 - s) * V n * Ck ≤ 1 / (Ck + 1) * Ck :=
              mul_le_mul_of_nonneg_right h1 hCk_nn
          _ ≤ 1 := by rw [one_div, inv_mul_le_iff₀ (by linarith)]; linarith
      dsimp only [B] at hterm2 ⊢; linarith
  have hgeom_all : ∀ k : ℕ, ∀ x ∈ Ico (0 : ℝ) 1,
      (P^[N₀ + k] g) x ≤ α ^ k * max C0 0 + (B + 1) / (1 - α) := fun k ↦ by
    induction k with
    | zero =>
      intro x hx; simp only [add_zero, pow_zero, one_mul]
      exact (hC0 x hx).trans ((le_max_left C0 0).trans (le_add_of_nonneg_right
        (div_nonneg (by linarith) (sub_pos.mpr hα_lt).le)))
    | succ k ih =>
      have hstep := hstep_all (N₀ + k) (Nat.le_add_right N₀ k)
        (α ^ k * max C0 0 + (B + 1) / (1 - α)) ih
      intro x hx
      have h1 := hstep x hx
      have hnn : 0 ≤ α ^ k * max C0 0 + (B + 1) / (1 - α) :=
        add_nonneg (mul_nonneg (pow_nonneg hα_pos.le k) (le_max_right _ _))
          (div_nonneg (by linarith) (sub_pos.mpr hα_lt).le)
      rw [max_eq_left hnn] at h1
      have halg : α * ((B + 1) / (1 - α)) + (B + 1) = (B + 1) / (1 - α) := by
        field_simp [(sub_pos.mpr hα_lt).ne']; ring
      have hpow : α * (α ^ k * max C0 0) = α ^ (k + 1) * max C0 0 := by rw [pow_succ']; ring
      rw [show N₀ + (k + 1) = N₀ + k + 1 by omega]; linarith
  have hlimC : Tendsto (fun k : ℕ ↦ α ^ k * max C0 0) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hα_pos.le hα_lt).mul_const _
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp ((tendsto_order.mp hlimC).2 1 zero_lt_one)
  have hlower_ev : ∀ n ≥ N₀ + K₂, ∀ x ∈ Ico (0 : ℝ) 1, hLower x ≤ (P^[n] g) x := by
    intro n hn x hx
    dsimp only [hLower]
    by_cases hxI : x ∈ Icc (δ / 2) δ
    · rw [indicator_of_mem hxI]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hbddM : ∀ y ∈ Ico (0 : ℝ) 1, (P^[N₀ + K₂ + k] g) y ≤ M := fun y hy ↦ by
        have h1 := hgeom_all (K₂ + k) y hy
        rw [show N₀ + (K₂ + k) = N₀ + K₂ + k by omega] at h1
        have hlt := hK₂ (K₂ + k) (Nat.le_add_right K₂ k)
        dsimp only [M]; linarith
      have hmass_left : ∫ y in Ico (0 : ℝ) δ, (P^[N₀ + K₂ + k] g) y ≤ 1 / 2 := by
        have hle : ∫ y in Ico (0 : ℝ) δ, (P^[N₀ + K₂ + k] g) y ≤ ∫ _ in Ico (0 : ℝ) δ, M :=
          setIntegral_mono_on ((hPn_int _).mono_set (Ico_subset_Ico_right (by linarith)))
            (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ico fun y hy ↦ hbddM y ⟨hy.1, by linarith [hy.2]⟩
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico, sub_zero,
          ENNReal.toReal_ofReal hδ_pos.le] at hle
        have hδM : δ * M = 1 / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
        linarith
      have hmass_right : 1 / 2 ≤ ∫ y in Ico δ 1, (P^[N₀ + K₂ + k] g) y := by
        have hdisj : Disjoint (Ico (0 : ℝ) δ) (Ico δ 1) :=
          disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge hz2.1 hz1.2
        have hsplit := setIntegral_union hdisj measurableSet_Ico
          ((hPn_int (N₀ + K₂ + k)).mono_set (Ico_subset_Ico_right (by linarith)))
          ((hPn_int (N₀ + K₂ + k)).mono_set (Ico_subset_Ico_left hδ_pos.le))
        rw [Ico_union_Ico_eq_Ico hδ_pos.le (by linarith : δ ≤ 1),
          hPn_one (N₀ + K₂ + k)] at hsplit; linarith
      have hpt_y : ∀ y ∈ Ioo δ 1, (P^[N₀ + K₂ + k] g) y ≤ (P^[N₀ + K₂ + k] g) x + 1 / 4 := by
        intro y hy
        have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
        have hleR := two_point_weightedPosVar_le (hPn_var_lt (N₀ + K₂ + k)) hx_Ioo
          ⟨hδ_pos.trans hy.1, hy.2⟩ (hxI.2.trans_lt hy.1)
        have hV_le : V (N₀ + K₂ + k) ≤ (δ / 2) ^ s / 4 :=
          (hN₀ _ (by omega)).le.trans (min_le_right _ _)
        have hx_ge : (δ / 2) ^ s ≤ x ^ s := Real.rpow_le_rpow (half_pos hδ_pos).le hxI.1 hs.1.le
        have h1 : (δ / 2) ^ s * ((P^[N₀ + K₂ + k] g) y - (P^[N₀ + K₂ + k] g) x) ≤
            (δ / 2) ^ s * (1 / 4) := by
          have h2 := mul_le_mul_of_nonneg_left
            (le_max_left ((P^[N₀ + K₂ + k] g) y - (P^[N₀ + K₂ + k] g) x) 0)
            (Real.rpow_nonneg (half_pos hδ_pos).le s)
          have h3 := mul_le_mul_of_nonneg_right hx_ge
            (le_max_right ((P^[N₀ + K₂ + k] g) y - (P^[N₀ + K₂ + k] g) x) 0)
          dsimp only [V] at hV_le; linarith
        linarith [le_of_mul_le_mul_left h1 (Real.rpow_pos_of_pos (half_pos hδ_pos) s)]
      have hint_le : ∫ y in Ioo δ 1, (P^[N₀ + K₂ + k] g) y ≤
          ∫ _ in Ioo δ 1, ((P^[N₀ + K₂ + k] g) x + 1 / 4) :=
        setIntegral_mono_on
          ((hPn_int _).mono_set fun y hy ↦ ⟨hδ_pos.le.trans hy.1.le, hy.2⟩)
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioo hpt_y
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ico, setIntegral_const, smul_eq_mul, measureReal_def,
        Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)] at hint_le
      have hnn_rhs : 0 ≤ (P^[N₀ + K₂ + k] g) x + 1 / 4 := by linarith [hPn_nn (N₀ + K₂ + k) x hx]
      nlinarith
    · rw [indicator_of_notMem hxI]; exact hPn_nn n x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (N₀ + K₂)] with n hn
  symm
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
    max_eq_right (sub_nonpos.mpr (hlower_ev n hn x hx))

/-! ### 3. Bounded antitone fixed density via Helly selection -/

/-- **Existence of a bounded antitone invariant density** via Cesàro averaging and Helly's
selection theorem (`AntitoneOn.exists_subseq_tendsto_Icc_of_mapsTo`). -/
theorem exists_antitone_fixed_density (h : IsLasotaYorkeMap T a) :
    ∃ fStar : ℝ → ℝ,
      Measurable fStar ∧
      (∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ fStar x) ∧
      (∃ M, ∀ x ∈ Ico (0 : ℝ) 1, fStar x ≤ M) ∧
      AntitoneOn fStar (Ico (0 : ℝ) 1) ∧
      ∫ x in Ico (0 : ℝ) 1, fStar x = 1 ∧
      lyPerronFrobeniusOp T a fStar =ᵐ[volume.restrict (Ico (0 : ℝ) 1)] fStar := by
  let P := lyPerronFrobeniusOp T a
  have hP := h.isMarkovOp_lyPerronFrobeniusOp
  let one : ℝ → ℝ := fun _ ↦ 1
  have hone_int : IntegrableOn one (Ico (0 : ℝ) 1) volume :=
    integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hone_one : ∫ x in Ico (0 : ℝ) 1, one x = 1 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, mul_one]
  have hPn_nn : ∀ n, ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ (P^[n] one) x := fun n ↦ by
    induction n with
    | zero => intro _ _; exact zero_le_one
    | succ n ih =>
      intro x _; rw [Function.iterate_succ_apply']; exact h.lyPerronFrobeniusOp_nonneg ih x
  have hPn_anti : ∀ n, AntitoneOn (P^[n] one) (Ico (0 : ℝ) 1) := fun n ↦ by
    induction n with
    | zero => exact antitoneOn_const
    | succ n ih => rw [Function.iterate_succ']; exact h.antitoneOn_lyPerronFrobeniusOp (hPn_nn n) ih
  have hPn_int : ∀ n, IntegrableOn (P^[n] one) (Ico (0 : ℝ) 1) volume :=
    fun n ↦ (hP.iterate n).integrable hone_int
  have hPn_one : ∀ n, ∫ x in Ico (0 : ℝ) 1, (P^[n] one) x = 1 :=
    fun n ↦ ((hP.iterate n).integral_eq hone_int).trans hone_one
  let k0 : Fin K := ⟨0, h.K_pos⟩
  let d : Fin K → ℝ := fun k ↦ derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc)
  let a1 : ℝ := a ⟨1, Nat.lt_succ_of_le (le_trans (by decide : 1 ≤ 2) h.two_le_K)⟩
  let α : ℝ := (d k0)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (zero_lt_one.trans (h.derivWithin_zero_gt_one rfl))
  have hα_lt : α < 1 := inv_lt_one_of_one_lt₀ (h.derivWithin_zero_gt_one rfl)
  let B : ℝ := a1⁻¹ * ∑ k ∈ Finset.univ.erase k0, (d k)⁻¹
  let M₀ : ℝ := max 1 (B / (1 - α))
  have hM₀_ge : 1 ≤ M₀ := le_max_left _ _
  have hPn_zero_le : ∀ n, (P^[n] one) 0 ≤ M₀ := fun n ↦ by
    induction n with
    | zero => exact hM₀_ge
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hbd := h.lyPerronFrobeniusOp_zero_le_of_antitone (hPn_nn n) (hPn_anti n)
        (hPn_int n) (hPn_one n)
      have hB_le : B ≤ (1 - α) * M₀ := (div_le_iff₀' (sub_pos.mpr hα_lt)).mp (le_max_right 1 _)
      nlinarith
  have hPn_bdd : ∀ n, ∀ x ∈ Ico (0 : ℝ) 1, (P^[n] one) x ≤ M₀ := fun n x hx ↦
    (hPn_anti n (left_mem_Ico.mpr zero_lt_one) hx hx.1).trans (hPn_zero_le n)
  let g : ℕ → ℝ → ℝ := fun n x ↦
    if x < 1 then ((n : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (n + 1), (P^[j] one) x else 0
  have hg_maps : ∀ n, MapsTo (g n) (Icc (0 : ℝ) 1) (Icc 0 M₀) := fun n x hx ↦ by
    dsimp only [g]; split_ifs with hlt
    · have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (n + 1), (P^[j] one) x :=
        Finset.sum_nonneg fun j _ ↦ hPn_nn j x ⟨hx.1, hlt⟩
      have hsum_le : ∑ j ∈ Finset.range (n + 1), (P^[j] one) x ≤ ((n : ℝ) + 1) * M₀ := by
        calc ∑ j ∈ Finset.range (n + 1), (P^[j] one) x
            ≤ ∑ _j ∈ Finset.range (n + 1), M₀ := Finset.sum_le_sum fun j _ ↦ hPn_bdd j x ⟨hx.1, hlt⟩
          _ = ((n : ℝ) + 1) * M₀ := by simp [Nat.cast_add]
      refine ⟨mul_nonneg (by positivity) hsum_nn, ?_⟩
      calc ((n : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (n + 1), (P^[j] one) x
          ≤ ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) * M₀) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = M₀ := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    · exact ⟨le_rfl, zero_le_one.trans hM₀_ge⟩
  have hg_anti : ∀ n, AntitoneOn (g n) (Icc (0 : ℝ) 1) := fun n x hx y hy hxy ↦ by
    dsimp only [g]
    by_cases hx1 : x < 1 <;> by_cases hy1 : y < 1
    · simp only [hx1, hy1, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ hPn_anti j ⟨hx.1, hx1⟩ ⟨hy.1, hy1⟩ hxy) (by positivity)
    · simp only [hx1, hy1, ↓reduceIte]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hPn_nn j x ⟨hx.1, hx1⟩)
    · exfalso; linarith
    · simp only [hx1, hy1, ↓reduceIte, le_rfl]
  obtain ⟨φ, gLim, hφ_mono, hgLim_anti, hgLim_maps, hconv⟩ :=
    AntitoneOn.exists_subseq_tendsto_Icc_of_mapsTo hg_anti hg_maps
  let fStar : ℝ → ℝ := (Ico (0 : ℝ) 1).indicator gLim
  have hfStar_anti : AntitoneOn fStar (Ico (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    simp only [fStar, indicator_of_mem hx, indicator_of_mem hy]
    exact hgLim_anti (Ico_subset_Icc_self hx) (Ico_subset_Icc_self hy) hxy
  have hfStar_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ fStar x := fun x hx ↦ by
    dsimp only [fStar]; rw [indicator_of_mem hx]; exact (hgLim_maps (Ico_subset_Icc_self hx)).1
  have hfStar_bdd : ∀ x ∈ Ico (0 : ℝ) 1, fStar x ≤ M₀ := fun x hx ↦ by
    dsimp only [fStar]; rw [indicator_of_mem hx]; exact (hgLim_maps (Ico_subset_Icc_self hx)).2
  have hfStar_meas : Measurable fStar := by
    let hM : ℝ → ℝ := fun x ↦ if x < 0 then M₀ else if x < 1 then gLim x else 0
    have hM_anti : Antitone hM := fun x y hxy ↦ by
      dsimp only [hM]
      by_cases hx0 : x < 0 <;> by_cases hy0 : y < 0
      · simp [hx0, hy0]
      · by_cases hy1 : y < 1
        · simp [hx0, hy0, hy1, (hgLim_maps ⟨not_lt.mp hy0, hy1.le⟩).2]
        · simp [hx0, hy0, hy1, zero_le_one.trans hM₀_ge]
      · exfalso; linarith
      · by_cases hx1 : x < 1 <;> by_cases hy1 : y < 1
        · simp [hx0, hy0, hx1, hy1, hgLim_anti ⟨not_lt.mp hx0, hx1.le⟩ ⟨not_lt.mp hy0, hy1.le⟩ hxy]
        · simp [hx0, hy0, hx1, hy1, (hgLim_maps ⟨not_lt.mp hx0, hx1.le⟩).1]
        · exfalso; linarith
        · simp [hx0, hy0, hx1, hy1]
    have heq : fStar = (Ico (0 : ℝ) 1).indicator hM := by
      ext x; by_cases hx : x ∈ Ico (0 : ℝ) 1
      · simp [fStar, hM, hx, not_lt.mpr hx.1, hx.2]
      · simp [fStar, hx]
    rw [heq]; exact hM_anti.measurable.indicator measurableSet_Ico
  have hfStar_int : IntegrableOn fStar (Ico (0 : ℝ) 1) volume :=
    Integrable.mono'
      (integrableOn_const (C := M₀) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
      hfStar_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfStar_nn x hx)]; exact hfStar_bdd x hx)
  have hg_int : ∀ n, IntegrableOn (g n) (Ico (0 : ℝ) 1) volume := fun n ↦
    ((integrable_finsetSum (Finset.range (n + 1)) fun j _ ↦ hPn_int j).const_mul
      (((n : ℝ) + 1)⁻¹)).congr
      (ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ by simp [g, hx.2])
  have hg_one : ∀ n, ∫ x in Ico (0 : ℝ) 1, g n x = 1 := fun n ↦ by
    have heq : ∫ x in Ico (0 : ℝ) 1, g n x =
        ((n : ℝ) + 1)⁻¹ * ∫ x in Ico (0 : ℝ) 1, ∑ j ∈ Finset.range (n + 1), (P^[j] one) x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ico fun x hx ↦ by simp [g, hx.2]
    rw [heq, integral_finsetSum (Finset.range (n + 1)) fun j _ ↦ hPn_int j]
    simp only [hPn_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
      Nat.cast_one]
    exact inv_mul_cancel₀ (by positivity)
  have hL1_conv : Tendsto (fun m ↦ ∫ x in Ico (0 : ℝ) 1, |g (φ m) x - fStar x|) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * M₀ : ℝ))
      (fun m ↦ ((hg_int (φ m)).sub hfStar_int).abs.aestronglyMeasurable)
      (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
      (fun m ↦ ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        have h1 := hg_maps (φ m) (Ico_subset_Icc_self hx)
        have h2 := hfStar_nn x hx; have h3 := hfStar_bdd x hx
        change -(2 * M₀) ≤ g (φ m) x - fStar x ∧ g (φ m) x - fStar x ≤ 2 * M₀
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      (ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ by
        change Tendsto (fun m ↦ |g (φ m) x - fStar x|) atTop (𝓝 0)
        dsimp only [fStar]; rw [indicator_of_mem hx]
        simpa only [sub_self, abs_zero] using
          ((hconv x (Ico_subset_Icc_self hx)).sub_const (gLim x)).abs)
    simpa only [Pi.sub_apply, integral_zero] using hdom
  have hfStar_one : ∫ x in Ico (0 : ℝ) 1, fStar x = 1 := by
    have hdiff_le : ∀ m, |(∫ x in Ico (0 : ℝ) 1, g (φ m) x) - ∫ x in Ico (0 : ℝ) 1, fStar x| ≤
        ∫ x in Ico (0 : ℝ) 1, |g (φ m) x - fStar x| := fun m ↦ by
      rw [← integral_sub (hg_int (φ m)) hfStar_int]
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x ↦ g (φ m) x - fStar x) (μ := volume.restrict (Ico (0 : ℝ) 1))
    have hlim_int : Tendsto (fun m ↦ ∫ x in Ico (0 : ℝ) 1, g (φ m) x) atTop
        (𝓝 (∫ x in Ico (0 : ℝ) 1, fStar x)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun m ↦ (∫ x in Ico (0 : ℝ) 1, fStar x) - ∫ x in Ico (0 : ℝ) 1, |g (φ m) x - fStar x|)
        (h := fun m ↦ (∫ x in Ico (0 : ℝ) 1, fStar x) + ∫ x in Ico (0 : ℝ) 1, |g (φ m) x - fStar x|)
        (by simpa only [sub_zero] using tendsto_const_nhds.sub hL1_conv)
        (by simpa only [add_zero] using tendsto_const_nhds.add hL1_conv)
        (Eventually.of_forall fun m ↦ by linarith [(abs_le.mp (hdiff_le m)).1])
        (Eventually.of_forall fun m ↦ by linarith [(abs_le.mp (hdiff_le m)).2])
    exact tendsto_nhds_unique hlim_int (tendsto_const_nhds.congr fun m ↦ (hg_one (φ m)).symm)
  have hPgn_sub : ∀ n, ∫ x in Ico (0 : ℝ) 1, |P (g n) x - g n x| ≤ 2 / ((n : ℝ) + 1) := fun n ↦ by
    have hPgn_eq : ∀ x ∈ Ico (0 : ℝ) 1, P (g n) x - g n x =
        ((n : ℝ) + 1)⁻¹ * ((P^[n + 1] one) x - one x) := fun x hx ↦ by
      have hPsum : P (g n) x = ((n : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (n + 1), (P^[j + 1] one) x := by
        dsimp only [P]
        rw [h.lyPerronFrobeniusOp_congr_Ico (g := ((n : ℝ) + 1)⁻¹ • fun y ↦
          ∑ j ∈ Finset.range (n + 1), (P^[j] one) y)
          (fun y hy ↦ by simp only [g, hy.2, ↓reduceIte, Pi.smul_apply, smul_eq_mul]) x,
          lyPerronFrobeniusOp_smul]
        congr 1
        have hlin : ∀ m : ℕ,
            lyPerronFrobeniusOp T a (fun y ↦ ∑ j ∈ Finset.range m, (P^[j] one) y) x =
            ∑ j ∈ Finset.range m, (P^[j + 1] one) x := fun m ↦ by
          induction m with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty]
            exact Finset.sum_eq_zero fun k _ ↦ by
              by_cases hxb : x ∈ Ico (0 : ℝ) (lyBranchTop T a k) <;> simp [hxb]
          | succ m ihm =>
            simp_rw [Finset.sum_range_succ]
            have hadd := lyPerronFrobeniusOp_add T a
              (fun y ↦ ∑ j ∈ Finset.range m, (P^[j] one) y) (P^[m] one) x
            change lyPerronFrobeniusOp T a
              ((fun y ↦ ∑ j ∈ Finset.range m, (P^[j] one) y) + P^[m] one) x = _
            rw [hadd, ihm, Function.iterate_succ_apply']
        exact hlin (n + 1)
      have hgn : g n x = ((n : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (n + 1), (P^[j] one) x := by
        simp [g, hx.2]
      rw [hPsum, hgn, ← mul_sub]
      congr 1
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Function.iterate_zero, id_eq]; ring
    have hle : ∫ x in Ico (0 : ℝ) 1, |P (g n) x - g n x| ≤
        ∫ x in Ico (0 : ℝ) 1, ((n : ℝ) + 1)⁻¹ * ((P^[n + 1] one) x + one x) := by
      refine setIntegral_mono_on ((hP.integrable (hg_int n)).sub (hg_int n)).abs
        (((hPn_int (n + 1)).add hone_int).const_mul _) measurableSet_Ico fun x hx ↦ ?_
      rw [hPgn_eq x hx, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : 0 ≤ (P^[n + 1] one) x := hPn_nn (n + 1) x hx
      have h2 : 0 ≤ one x := zero_le_one
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    rw [integral_const_mul, integral_add (hPn_int (n + 1)) hone_int,
      hPn_one (n + 1), hone_one] at hle
    simpa only [div_eq_inv_mul, one_add_one_eq_two] using hle
  have hfix_int : ∫ x in Ico (0 : ℝ) 1, |P fStar x - fStar x| = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ abs_nonneg _)
    have hbound : ∀ m, ∫ x in Ico (0 : ℝ) 1, |P fStar x - fStar x| ≤
        (2 * ∫ x in Ico (0 : ℝ) 1, |g (φ m) x - fStar x|) + 2 / ((φ m : ℝ) + 1) := fun m ↦ by
      have ht1 : IntegrableOn (fun x ↦ |P (fStar - g (φ m)) x|) (Ico (0 : ℝ) 1) volume :=
        (hP.integrable (hfStar_int.sub (hg_int (φ m)))).abs
      have ht2 : IntegrableOn (fun x ↦ |P (g (φ m)) x - g (φ m) x|) (Ico (0 : ℝ) 1) volume :=
        ((hP.integrable (hg_int (φ m))).sub (hg_int (φ m))).abs
      have ht12 : IntegrableOn (fun x ↦ |P (fStar - g (φ m)) x| + |P (g (φ m)) x - g (φ m) x|)
          (Ico (0 : ℝ) 1) volume := ht1.add ht2
      have ht3 : IntegrableOn (fun x ↦ |g (φ m) x - fStar x|) (Ico (0 : ℝ) 1) volume :=
        ((hg_int (φ m)).sub hfStar_int).abs
      have htri : ∫ x in Ico (0 : ℝ) 1, |P fStar x - fStar x| ≤
          ((∫ x in Ico (0 : ℝ) 1, |P (fStar - g (φ m)) x|) +
            ∫ x in Ico (0 : ℝ) 1, |P (g (φ m)) x - g (φ m) x|) +
          ∫ x in Ico (0 : ℝ) 1, |g (φ m) x - fStar x| := by
        rw [← integral_add ht1 ht2, ← integral_add ht12 ht3]
        refine integral_mono_ae ((hP.integrable hfStar_int).sub hfStar_int).abs
          (ht12.add ht3) ?_
        filter_upwards [hP.sub hfStar_int (hg_int (φ m))] with x hx
        change |P fStar x - fStar x| ≤
          |P (fStar - g (φ m)) x| + |P (g (φ m)) x - g (φ m) x| + |g (φ m) x - fStar x|
        dsimp only [P]
        rw [hx, Pi.sub_apply, show lyPerronFrobeniusOp T a fStar x - fStar x =
          (lyPerronFrobeniusOp T a fStar x - lyPerronFrobeniusOp T a (g (φ m)) x) +
            (lyPerronFrobeniusOp T a (g (φ m)) x - g (φ m) x) + (g (φ m) x - fStar x) by ring]
        linarith [abs_add_le
          ((lyPerronFrobeniusOp T a fStar x - lyPerronFrobeniusOp T a (g (φ m)) x) +
            (lyPerronFrobeniusOp T a (g (φ m)) x - g (φ m) x)) (g (φ m) x - fStar x),
          abs_add_le (lyPerronFrobeniusOp T a fStar x - lyPerronFrobeniusOp T a (g (φ m)) x)
            (lyPerronFrobeniusOp T a (g (φ m)) x - g (φ m) x)]
      have h1 : ∫ x in Ico (0 : ℝ) 1, |P (fStar - g (φ m)) x| ≤
          ∫ x in Ico (0 : ℝ) 1, |g (φ m) x - fStar x| :=
        (hP.integral_abs_le (hfStar_int.sub (hg_int (φ m)))).trans_eq
          (integral_congr_ae (Eventually.of_forall fun x ↦ abs_sub_comm _ _))
      linarith [hPgn_sub (φ m)]
    have h0_rhs : Tendsto (fun m ↦ (2 * ∫ x in Ico (0 : ℝ) 1, |g (φ m) x - fStar x|) +
        2 / ((φ m : ℝ) + 1)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun m ↦ 2 / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      simpa only [mul_zero, add_zero] using (hL1_conv.const_mul 2).add h2
    exact ge_of_tendsto' h0_rhs hbound
  have hfix : P fStar =ᵐ[volume.restrict (Ico (0 : ℝ) 1)] fStar := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
      ((hP.integrable hfStar_int).sub hfStar_int).abs).mp hfix_int] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  exact ⟨fStar, hfStar_meas, hfStar_nn, ⟨M₀, hfStar_bdd⟩, hfStar_anti, hfStar_one, hfix⟩

/-! ### 4. Main Theorems: Lasota–Yorke (1982) Theorem 4 -/

/-- **Lasota–Yorke (1982) Theorem 4 (density form)**: every piecewise convex expanding interval map
`(T, a)` admits a measurable, nonnegative, bounded, antitone invariant probability density `fStar`
on `[0, 1)` toward which `lyPerronFrobeniusOp T a` is $L^1$-asymptotically stable, and every
integrable fixed point of `lyPerronFrobeniusOp T a` is a scalar multiple of `fStar` a.e. -/
theorem exists_fixed_density_and_asymptotic_stability (h : IsLasotaYorkeMap T a) :
    ∃ fStar : ℝ → ℝ,
      Measurable fStar ∧
      (∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ fStar x) ∧
      (∃ M, ∀ x ∈ Ico (0 : ℝ) 1, fStar x ≤ M) ∧
      AntitoneOn fStar (Ico (0 : ℝ) 1) ∧
      ∫ x in Ico (0 : ℝ) 1, fStar x = 1 ∧
      lyPerronFrobeniusOp T a fStar =ᵐ[volume.restrict (Ico (0 : ℝ) 1)] fStar ∧
      (∀ f : ℝ → ℝ, IntegrableOn f (Ico (0 : ℝ) 1) volume →
        Tendsto (fun n : ℕ ↦
          ∫ x in Ico (0 : ℝ) 1,
            |((lyPerronFrobeniusOp T a)^[n] f) x - (∫ y in Ico (0 : ℝ) 1, f y) * fStar x|)
          atTop (𝓝 0)) ∧
      (∀ g : ℝ → ℝ, IntegrableOn g (Ico (0 : ℝ) 1) volume →
        lyPerronFrobeniusOp T a g =ᵐ[volume.restrict (Ico (0 : ℝ) 1)] g →
        g =ᵐ[volume.restrict (Ico (0 : ℝ) 1)] fun x ↦ (∫ y in Ico (0 : ℝ) 1, g y) * fStar x) := by
  obtain ⟨fStar, hfStar_meas, hfStar_nn, ⟨M₀, hfStar_bdd⟩, hfStar_anti, hfStar_one, hfix⟩ :=
    h.exists_antitone_fixed_density
  obtain ⟨hLower, hh_int, hh_pos, hlb⟩ := h.exists_lowerBound_lyPerronFrobeniusOp
  have hP := h.isMarkovOp_lyPerronFrobeniusOp
  have hfStar_int : IntegrableOn fStar (Ico (0 : ℝ) 1) volume :=
    Integrable.mono'
      (integrableOn_const (C := M₀) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
      hfStar_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfStar_nn x hx)]; exact hfStar_bdd x hx)
  exact ⟨fStar, hfStar_meas, hfStar_nn, ⟨M₀, hfStar_bdd⟩, hfStar_anti, hfStar_one, hfix,
    fun f hf ↦ hP.tendsto_integral_abs_iterate_sub_of_fixed hh_int hh_pos hlb
      hfStar_int hfStar_one hfix hf,
    fun g hg hg_fix ↦ hP.ae_eq_mul_of_fixed hh_int hh_pos hlb
      hfStar_int hfStar_one hfix hg hg_fix⟩

/-- **Lasota–Yorke (1982) Theorem 4**: every piecewise convex expanding interval map `(T, a)` on
`[0, 1)` admits a unique `restrictIcoMap T`-invariant absolutely continuous probability measure `μ`
on `Set.Ico (0 : ℝ) 1` (with respect to `restrictIcoMeasure volume`). Moreover,
`(restrictIcoMap T, μ)` is Rokhlin exact and `μ` has a measurable, nonnegative, bounded, antitone
density on `[0, 1)`. -/
theorem existsUnique_invariant_ac_probMeasure (h : IsLasotaYorkeMap T a) :
    ∃ μ : Measure (Ico (0 : ℝ) 1),
      (IsProbabilityMeasure μ ∧
        μ ≪ restrictIcoMeasure (volume : Measure ℝ) ∧
        MeasurePreserving (restrictIcoMap T) μ μ) ∧
      (∀ ρ : Measure (Ico (0 : ℝ) 1),
        IsProbabilityMeasure ρ →
        ρ ≪ restrictIcoMeasure (volume : Measure ℝ) →
        MeasurePreserving (restrictIcoMap T) ρ ρ → ρ = μ) ∧
      IsExact (restrictIcoMap T) μ ∧
      ∃ f : ℝ → ℝ, Measurable f ∧ (∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ f x) ∧
        (∃ M, ∀ x ∈ Ico (0 : ℝ) 1, f x ≤ M) ∧ AntitoneOn f (Ico (0 : ℝ) 1) ∧
        μ = (restrictIcoMeasure (volume : Measure ℝ)).withDensity
          (fun x ↦ ENNReal.ofReal (f x.val)) := by
  obtain ⟨fStar, hfStar_meas, hfStar_nn, ⟨M₀, hfStar_bdd⟩, hfStar_anti, hfStar_one, hfix, hstab,
      -⟩ :=
    h.exists_fixed_density_and_asymptotic_stability
  let leb : Measure (Ico (0 : ℝ) 1) := restrictIcoMeasure (volume : Measure ℝ)
  let emb : MeasurableEmbedding (Subtype.val : Ico (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Ico
  have hlift : liftIcoMeasure leb = volume.restrict (Ico (0 : ℝ) 1) := by
    ext A hA
    rw [liftIcoMeasure_apply _ hA,
      restrictIcoMeasure_apply _ (hA.preimage measurable_subtypeVal),
      Subtype.image_preimage_coe, Measure.restrict_apply hA, inter_comm]
  have : IsFiniteMeasure leb :=
    ⟨by rw [restrictIcoMeasure_apply _ MeasurableSet.univ, Subtype.coe_image_univ,
          Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
        exact ENNReal.one_lt_top⟩
  let fIco : Ico (0 : ℝ) 1 → ℝ := fun x ↦ fStar x.val
  have hfIco_int : Integrable fIco leb := by
    have hfStar_int : Integrable fStar (liftIcoMeasure leb) := by
      rw [hlift]
      exact Integrable.mono'
        (integrableOn_const (C := M₀) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
        hfStar_meas.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hfStar_nn x hx)]; exact hfStar_bdd x hx)
    rw [liftIcoMeasure_def, emb.integrable_map_iff] at hfStar_int; exact hfStar_int
  have hfIco_nn : ∀ᵐ x ∂leb, 0 ≤ fIco x := Eventually.of_forall fun x ↦ hfStar_nn x.val x.property
  have hfIco_one : ∫ x, fIco x ∂leb = 1 := by
    have h1 : ∫ x, fStar x ∂(liftIcoMeasure leb) = ∫ x, fIco x ∂leb := by
      rw [liftIcoMeasure_def, emb.integral_map]
    rw [← h1, hlift, hfStar_one]
  have hPIco := h.isMarkovOp_lyPerronFrobeniusIco
  have hPF_Ico : ∀ f, Integrable f leb → ∀ ⦃B : Set (Ico (0 : ℝ) 1)⦄, MeasurableSet B →
      ∫ x in B, lyPerronFrobeniusIco T a f x ∂leb = ∫ x in (restrictIcoMap T) ⁻¹' B, f x ∂leb :=
    fun _ hf _ hB ↦ h.setIntegral_lyPerronFrobeniusIco hf hB
  let extF : (Ico (0 : ℝ) 1 → ℝ) → (ℝ → ℝ) :=
    fun f y ↦ if hy : y ∈ Ico (0 : ℝ) 1 then f ⟨y, hy⟩ else 0
  have hint_eq : ∀ g : Ico (0 : ℝ) 1 → ℝ, ∫ x, g x ∂leb = ∫ y in Ico (0 : ℝ) 1, extF g y :=
    fun g ↦ by
      rw [← hlift, liftIcoMeasure_def, emb.integral_map]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [extF, dite_eq_left x.property])
  have hint_ext : ∀ g : Ico (0 : ℝ) 1 → ℝ, Integrable g leb →
      IntegrableOn (extF g) (Ico (0 : ℝ) 1) volume := fun g hg ↦ by
    rw [IntegrableOn, ← hlift, liftIcoMeasure_def, emb.integrable_map_iff]
    exact hg.congr (Eventually.of_forall fun x ↦ by
      simp only [Function.comp_apply, extF, dite_eq_left x.property])
  have hfix_Ico : lyPerronFrobeniusIco T a fIco =ᵐ[leb] fIco := by
    have hzero : ∫ x, |lyPerronFrobeniusIco T a fIco x - fIco x| ∂leb = 0 := by
      rw [hint_eq]
      have heq : ∫ y in Ico (0 : ℝ) 1, extF (fun x ↦ |lyPerronFrobeniusIco T a fIco x - fIco x|) y =
          ∫ y in Ico (0 : ℝ) 1, |lyPerronFrobeniusOp T a fStar y - fStar y| := by
        refine setIntegral_congr_fun measurableSet_Ico fun y hy ↦ ?_
        simp only [extF, dite_eq_left hy, lyPerronFrobeniusIco_apply, fIco]
        rw [h.lyPerronFrobeniusOp_congr_Ico (g := fStar)
          (fun z hz ↦ by simp only [dite_eq_left hz]) y]
      rw [heq]
      exact integral_eq_zero_of_ae (hfix.mono fun y hy ↦ by
        change |lyPerronFrobeniusOp T a fStar y - fStar y| = 0
        rw [hy, sub_self, abs_zero])
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
      ((hPIco.integrable hfIco_int).sub hfIco_int).abs).mp hzero] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  have hstab_Ico : ∀ g : Ico (0 : ℝ) 1 → ℝ, Integrable g leb →
      Tendsto (fun n : ℕ ↦
        ∫ x, |((lyPerronFrobeniusIco T a)^[n] g) x - (∫ y, g y ∂leb) * fIco x| ∂leb)
        atTop (𝓝 0) := fun g hg ↦
    (hstab (extF g) (hint_ext g hg)).congr fun n ↦ by
      rw [hint_eq]
      refine setIntegral_congr_fun measurableSet_Ico fun y hy ↦ ?_
      simp only [extF, dite_eq_left hy, fIco]
      rw [h.iterate_lyPerronFrobeniusIco_apply n g ⟨y, hy⟩, hint_eq g]
  let μ : Measure (Ico (0 : ℝ) 1) := leb.withDensity fun x ↦ ENNReal.ofReal (fIco x)
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_withDensity_of_nonneg_integral_eq_one hfIco_int hfIco_nn hfIco_one
  have hμ_ac : μ ≪ leb := withDensity_absolutelyContinuous leb _
  have hμ_mp : MeasurePreserving (restrictIcoMap T) μ μ :=
    measurePreserving_withDensity_of_perronFrobenius_fixed h.measurable_restrictIcoMap hPF_Ico
      hfIco_int hfIco_nn hfix_Ico
  have hμ_exact : IsExact (restrictIcoMap T) μ :=
    isExact_withDensity_of_perronFrobenius hPIco h.measurable_restrictIcoMap hPF_Ico
      hfIco_int hfIco_nn hfIco_one hfix_Ico hstab_Ico
  refine ⟨μ, ⟨hμ_prob, hμ_ac, hμ_mp⟩, fun ρ hρ_prob hρ_ac hρ_mp ↦ ?_, hμ_exact,
    ⟨fStar, hfStar_meas, hfStar_nn, ⟨M₀, hfStar_bdd⟩, hfStar_anti, rfl⟩⟩
  have := hρ_prob
  exact eq_withDensity_of_measurePreserving_of_perronFrobenius hPIco hPF_Ico hfIco_int hfIco_nn
    hstab_Ico hρ_ac hρ_mp

end IsLasotaYorkeMap

/-! ### 5. Non-vacuity and separation witnesses -/

section Witnesses

/-- **Positive witness**: the doubling map `betaMap 2` with partition `![0, 1 / 2, 1]` is a
Lasota–Yorke piecewise convex expanding map. -/
theorem isLasotaYorkeMap_betaMap_two :
    IsLasotaYorkeMap (betaMap 2) (![0, 1 / 2, 1] : Fin 3 → ℝ) := by
  let a : Fin 3 → ℝ := ![0, 1 / 2, 1]
  have hbranch0 : Ico (a (0 : Fin 2).castSucc) (a (0 : Fin 2).succ) = betaBranch 2 0 := by
    rw [betaBranch_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [a, Fin.castSucc_zero, Matrix.cons_val_zero, Fin.succ_zero_eq_one,
      Matrix.cons_val_one, Nat.cast_zero, zero_div, zero_add]
    rw [min_eq_left (by norm_num)]
  have hbranch1 : Ico (a (1 : Fin 2).castSucc) (a (1 : Fin 2).succ) = betaBranch 2 1 := by
    rw [betaBranch_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp [a]
  have hderiv : ∀ k : Fin 2,
      derivWithin (betaMap 2) (Ico (a k.castSucc) (a k.succ)) (a k.castSucc) = 2 := by
    intro k
    have hlt : a k.castSucc < a k.succ := by
      fin_cases k
      · dsimp only [a]; norm_num
      · dsimp only [a]; norm_num
    have hhd : HasDerivWithinAt (betaMap 2) 2 (Ico (a k.castSucc) (a k.succ)) (a k.castSucc) := by
      have haff : HasDerivWithinAt (fun x : ℝ ↦ 2 * x - (k.val : ℝ)) 2
          (Ico (a k.castSucc) (a k.succ)) (a k.castSucc) := by
        simpa using (((hasDerivAt_id (a k.castSucc)).const_mul (2 : ℝ)).sub_const
          (k.val : ℝ)).hasDerivWithinAt
      refine haff.congr (fun x hx ↦ ?_) ?_
      · fin_cases k
        · exact betaMap_eq_on_betaBranch 2 0 (hbranch0 ▸ hx)
        · exact betaMap_eq_on_betaBranch 2 1 (hbranch1 ▸ hx)
      · fin_cases k
        · exact betaMap_eq_on_betaBranch 2 0 (hbranch0 ▸ left_mem_Ico.mpr hlt)
        · exact betaMap_eq_on_betaBranch 2 1 (hbranch1 ▸ left_mem_Ico.mpr hlt)
    exact hhd.derivWithin
      (uniqueDiffOn_Ico (a k.castSucc) (a k.succ) _ (left_mem_Ico.mpr hlt))
  refine ⟨by decide, rfl, rfl, ?_, mapsTo_betaMap_Ico 2, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a]
    norm_num
  · intro k
    have haff : ConvexOn ℝ (Ico (a k.castSucc) (a k.succ)) (fun x : ℝ ↦ 2 * x - (k.val : ℝ)) :=
      ((convexOn_id (convex_Ico _ _)).smul (by norm_num : (0 : ℝ) ≤ 2)).sub
        (concaveOn_const (k.val : ℝ) (convex_Ico _ _))
    refine haff.congr fun x hx ↦ ?_
    fin_cases k
    · exact (betaMap_eq_on_betaBranch 2 0 (hbranch0 ▸ hx)).symm
    · exact (betaMap_eq_on_betaBranch 2 1 (hbranch1 ▸ hx)).symm
  · intro k; fin_cases k <;> simp [betaMap_apply]
  · intro k; rw [hderiv k]; norm_num
  · intro k _; rw [hderiv k]; norm_num

/-- **Negative witness**: the identity map `id : ℝ → ℝ` fails to be a Lasota–Yorke piecewise convex
expanding map for every partition `a` (since its right derivative at `0` equals `1`, failing
`1 < T'(0)`). -/
theorem not_isLasotaYorkeMap_id {K : ℕ} (a : Fin (K + 1) → ℝ) :
    ¬ IsLasotaYorkeMap (id : ℝ → ℝ) a := by
  intro h
  let k0 : Fin K := ⟨0, h.K_pos⟩
  have hhd : HasDerivWithinAt (id : ℝ → ℝ) 1 (Ico (a k0.castSucc) (a k0.succ)) (a k0.castSucc) :=
    (hasDerivAt_id (a k0.castSucc)).hasDerivWithinAt
  have heq : derivWithin (id : ℝ → ℝ) (Ico (a k0.castSucc) (a k0.succ)) (a k0.castSucc) = 1 :=
    hhd.derivWithin
      (uniqueDiffOn_Ico (a k0.castSucc) (a k0.succ) _ (left_mem_Ico.mpr (h.a_lt_succ k0)))
  have hgt : 1 < derivWithin (id : ℝ → ℝ) (Ico (a k0.castSucc) (a k0.succ)) (a k0.castSucc) :=
    h.derivWithin_zero_gt_one rfl
  linarith

end Witnesses

end Dynamics
