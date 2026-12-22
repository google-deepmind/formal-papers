module

public import PaperLib.Probability.SingularSPDE.RoughControlPatch

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Smooth Signature $p$-Variation Continuity and Multiplicative Coarsening

Under standard Lean axioms, continuity of smooth-signature $p$-variation controls and
multiplicative coarsening
bounds in $T^{(N)}(\mathbb{R}^d)$ for arbitrary truncation level $N \ge 1$:

- Smooth signature $p$-variation bounds and continuity (`continuousOn_pVarOn_smoothSignature`,
  `continuousOn_pVarOn_smoothSignature_sub`).
- Single-path (`multiplicative_coarsening_single`) and two-path difference
  (`multiplicative_coarsening_diff`) multiplicative coarsening bounds.

## Main declarations

- `ProbabilityTheory.norm_smoothSignature_le_of_deriv_le`,
  `ProbabilityTheory.pVarOn_smoothSignature_le_of_deriv_le`,
  `ProbabilityTheory.ePVarOn_smoothSignature_ne_top`,
  `ProbabilityTheory.continuousOn_pVarOn_smoothSignature`,
  `ProbabilityTheory.continuousOn_pVarOn_smoothSignature_sub`.
- `ProbabilityTheory.pSeries_two_div_bound`,
  `ProbabilityTheory.multiplicative_coarsening_single`,
  `ProbabilityTheory.multiplicative_coarsening_diff`.
-/

@[expose] public section

open Filter Finset Real
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Smooth signature $p$-variation continuity -/

section SmoothSignaturePVar

variable {d N : ℕ}

/-- Smooth signature level-$k$ norm bound on $[a, b]$. -/
theorem norm_smoothSignature_le_of_deriv_le {z : ℝ → Fin d → ℝ} (hz : ContDiff ℝ 1 z)
    {a b C : ℝ} (hC : 0 ≤ C) (hbound : ∀ r ∈ Set.Icc a b, ‖deriv z r‖ ≤ C) :
    ∀ (k : ℕ) {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b →
      ‖smoothSignatureLevel z k s t‖ ≤ C ^ k * (t - s) ^ k
  | 0, s, t, _, _, _ => by
      simp only [pow_zero, mul_one]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ ?_
      simp [smoothSignatureLevel_zero]
  | k + 1, s, t, hs, hst, ht => by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_
      rw [smoothSignatureLevel_succ]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C ^ (k + 1) * (t - s) ^ k)
        fun u hu ↦ ?_).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hst), pow_succ]; ring)
      rw [Set.uIoc_of_le hst] at hu
      have h1 := (norm_le_pi_norm (smoothSignatureLevel z k s u) (fun i ↦ w i.castSucc)).trans
        ((norm_smoothSignature_le_of_deriv_le hz hC hbound k hs hu.1.le (hu.2.trans ht)).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (sub_nonneg.mpr hu.1.le) (by linarith [hu.2] : u - s ≤ t - s) k)
            (pow_nonneg hC k)))
      have h2 := (norm_le_pi_norm (deriv z u) (w (Fin.last k))).trans
        (hbound u ⟨hs.trans hu.1.le, hu.2.trans ht⟩)
      rw [norm_mul, pow_succ]
      exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Smooth signature $(p/k)$-variation bound by $C^k (t - s)^k$ on $[s, t] \subseteq [a, b]$. -/
theorem pVarOn_smoothSignature_le_of_deriv_le {p : ℝ} (hp : 1 ≤ p) {z : ℝ → Fin d → ℝ}
    (hz : ContDiff ℝ 1 z) {a b C : ℝ} (hC : 0 ≤ C) (hbound : ∀ r ∈ Set.Icc a b, ‖deriv z r‖ ≤ C)
    {k : Fin (N + 1)} (hk : 1 ≤ k.val) (_hkp : (k.val : ℝ) ≤ p) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    pVarOn (p / (k.val : ℝ)) (fun u v ↦ smoothSignature N z u v k) s t ≤
        C ^ k.val * (t - s) ^ k.val := by
  have hk_pos : (0 : ℝ) < (k.val : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < p / (k.val : ℝ) := div_pos (zero_lt_one.trans_le hp) hk_pos
  let ω : ℝ → ℝ → ℝ := fun u v ↦ (v - u) ^ p
  have hω : IsControlOn ω a b := by
    refine ⟨fun r _ _ ↦ by simp [ω, Real.zero_rpow (zero_lt_one.trans_le hp).ne'],
      fun u v _ huv _ ↦ Real.rpow_nonneg (sub_nonneg.mpr huv) p,
      fun u r v _ hur hrv _ ↦ ?_⟩
    dsimp only [ω]
    have h1 : (r - u) ^ p + (v - r) ^ p ≤ ((r - u) + (v - r)) ^ p := by
      have ha : 0 ≤ r - u := sub_nonneg.mpr hur
      have hb : 0 ≤ v - r := sub_nonneg.mpr hrv
      rcases (add_nonneg ha hb).eq_or_lt with h0 | hpos
      · have ha0 : r - u = 0 := by linarith
        have hb0 : v - r = 0 := by linarith
        simp [ha0, hb0, Real.zero_rpow (zero_lt_one.trans_le hp).ne']
      · have hle1 : (r - u) ^ p ≤ (r - u) * (r - u + (v - r)) ^ (p - 1) := by
          rcases ha.eq_or_lt with ha0 | hap
          · rw [← ha0, Real.zero_rpow (zero_lt_one.trans_le hp).ne', zero_mul]
          · calc (r - u) ^ p = (r - u) * (r - u) ^ (p - 1) := by
                    rw [← Real.rpow_one_add' hap.le (by linarith)]; congr 1; ring
              _ ≤ (r - u) * (r - u + (v - r)) ^ (p - 1) := mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow hap.le (by linarith) (by linarith)) hap.le
        have hle2 : (v - r) ^ p ≤ (v - r) * (r - u + (v - r)) ^ (p - 1) := by
          rcases hb.eq_or_lt with hb0 | hbp
          · rw [← hb0, Real.zero_rpow (zero_lt_one.trans_le hp).ne', zero_mul]
          · calc (v - r) ^ p = (v - r) * (v - r) ^ (p - 1) := by
                    rw [← Real.rpow_one_add' hbp.le (by linarith)]; congr 1; ring
              _ ≤ (v - r) * (r - u + (v - r)) ^ (p - 1) := mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow hbp.le (by linarith) (by linarith)) hbp.le
        calc (r - u) ^ p + (v - r) ^ p
            ≤ (r - u + (v - r)) * (r - u + (v - r)) ^ (p - 1) := by linarith
          _ = (r - u + (v - r)) ^ p := by
              rw [← Real.rpow_one_add' hpos.le (by linarith)]; congr 1; ring
    simpa only [sub_add_sub_cancel'] using h1
  have hbound' : ∀ u v, s ≤ u → u ≤ v → v ≤ t →
      ‖smoothSignature N z u v k‖ ≤ C ^ k.val * (ω u v) ^ (p / (k.val : ℝ))⁻¹ :=
    fun u v hsu huv hvt ↦ by
      have hpow : (ω u v) ^ (p / (k.val : ℝ))⁻¹ = (v - u) ^ k.val := by
        dsimp only [ω]
        rw [← Real.rpow_mul (sub_nonneg.mpr huv), inv_div,
          mul_div_cancel₀ _ (zero_lt_one.trans_le hp).ne', Real.rpow_natCast]
      rw [hpow]
      exact norm_smoothSignature_le_of_deriv_le hz hC hbound k.val (has.trans hsu) huv
          (hvt.trans htb)
  have hres := pVarOn_le_of_control hq_pos (pow_nonneg hC k.val) hω has hst htb hbound'
  have hpow : (ω s t) ^ (p / (k.val : ℝ))⁻¹ = (t - s) ^ k.val := by
    dsimp only [ω]
    rw [← Real.rpow_mul (sub_nonneg.mpr hst), inv_div,
      mul_div_cancel₀ _ (zero_lt_one.trans_le hp).ne', Real.rpow_natCast]
  rwa [hpow] at hres

theorem ePVarOn_smoothSignature_ne_top {p : ℝ} (hp : 1 ≤ p) {z : ℝ → Fin d → ℝ}
    (hz : ContDiff ℝ 1 z) {a b : ℝ} {k : Fin (N + 1)} (hk : 1 ≤ k.val) (_hkp : (k.val : ℝ) ≤ p) :
    ePVarOn (p / (k.val : ℝ)) (fun u v ↦ smoothSignature N z u v k) a b ≠ ⊤ := by
  by_cases hab : a ≤ b
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hz.continuous_deriv le_rfl).continuousOn (s := Set.Icc a b)
    set C := max M 0
    have hC : 0 ≤ C := le_max_right M 0
    have hbound : ∀ r ∈ Set.Icc a b, ‖deriv z r‖ ≤ C := fun r hr ↦ (hM r hr).trans (le_max_left M 0)
    have hq_pos : 0 < p / (k.val : ℝ) := div_pos (zero_lt_one.trans_le hp)
      (Nat.cast_pos.mpr (by omega))
    let ω : ℝ → ℝ → ℝ := fun u v ↦ (v - u) ^ p
    have hω : IsControlOn ω a b := by
      refine ⟨fun r _ _ ↦ by simp [ω, Real.zero_rpow (zero_lt_one.trans_le hp).ne'],
        fun u v _ huv _ ↦ Real.rpow_nonneg (sub_nonneg.mpr huv) p,
        fun u r v _ hur hrv _ ↦ ?_⟩
      dsimp only [ω]
      have ha : 0 ≤ r - u := sub_nonneg.mpr hur
      have hb : 0 ≤ v - r := sub_nonneg.mpr hrv
      have h1 : (r - u) ^ p + (v - r) ^ p ≤ ((r - u) + (v - r)) ^ p := by
        rcases (add_nonneg ha hb).eq_or_lt with h0 | hpos
        · have ha0 : r - u = 0 := by linarith
          have hb0 : v - r = 0 := by linarith
          simp [ha0, hb0, Real.zero_rpow (zero_lt_one.trans_le hp).ne']
        · have hle1 : (r - u) ^ p ≤ (r - u) * (r - u + (v - r)) ^ (p - 1) := by
            rcases ha.eq_or_lt with ha0 | hap
            · rw [← ha0, Real.zero_rpow (zero_lt_one.trans_le hp).ne', zero_mul]
            · calc (r - u) ^ p = (r - u) * (r - u) ^ (p - 1) := by
                      rw [← Real.rpow_one_add' hap.le (by linarith)]; congr 1; ring
                _ ≤ (r - u) * (r - u + (v - r)) ^ (p - 1) := mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow hap.le (by linarith) (by linarith)) hap.le
          have hle2 : (v - r) ^ p ≤ (v - r) * (r - u + (v - r)) ^ (p - 1) := by
            rcases hb.eq_or_lt with hb0 | hbp
            · rw [← hb0, Real.zero_rpow (zero_lt_one.trans_le hp).ne', zero_mul]
            · calc (v - r) ^ p = (v - r) * (v - r) ^ (p - 1) := by
                      rw [← Real.rpow_one_add' hbp.le (by linarith)]; congr 1; ring
                _ ≤ (v - r) * (r - u + (v - r)) ^ (p - 1) := mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow hbp.le (by linarith) (by linarith)) hbp.le
          calc (r - u) ^ p + (v - r) ^ p
              ≤ (r - u + (v - r)) * (r - u + (v - r)) ^ (p - 1) := by linarith
            _ = (r - u + (v - r)) ^ p := by
                rw [← Real.rpow_one_add' hpos.le (by linarith)]; congr 1; ring
      simpa only [sub_add_sub_cancel'] using h1
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (ePVarOn_le_of_control hq_pos
          (pow_nonneg hC k.val) hω le_rfl hab le_rfl fun u v hu huv hv ↦ ?_)
    have hpow : (ω u v) ^ (p / (k.val : ℝ))⁻¹ = (v - u) ^ k.val := by
      dsimp only [ω]
      rw [← Real.rpow_mul (sub_nonneg.mpr huv), inv_div,
        mul_div_cancel₀ _ (zero_lt_one.trans_le hp).ne', Real.rpow_natCast]
    rw [hpow]
    exact norm_smoothSignature_le_of_deriv_le hz hC hbound k.val hu huv hv
  · have hsup : (⨆ (m : ℕ) (u : Fin (m + 1) → ℝ) (_ : Monotone u) (_ : ∀ i, u i ∈ Set.Icc a b),
        ∑ i : Fin m,
          (‖smoothSignature N z (u i.castSucc) (u i.succ) k‖ₑ) ^ (p / (k.val : ℝ))) = 0 := by
      refine le_antisymm (iSup_le fun m ↦ iSup_le fun u ↦ iSup_le fun _ ↦ iSup_le fun hm ↦ ?_)
        bot_le
      exact absurd ((hm 0).1.trans (hm 0).2) hab
    have hq_pos : 0 < p / (k.val : ℝ) := div_pos (zero_lt_one.trans_le hp)
      (Nat.cast_pos.mpr (by omega))
    rw [ePVarOn_def, hsup, ENNReal.zero_rpow_of_pos (inv_pos.mpr hq_pos)]
    exact ENNReal.zero_ne_top

private lemma continuousOn_of_lip_nonneg {f : ℝ → ℝ} {s b L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ t₁ ∈ Set.Icc s b, ∀ t₂ ∈ Set.Icc s b, t₁ ≤ t₂ →
      0 ≤ f t₂ - f t₁ ∧ f t₂ - f t₁ ≤ L * (t₂ - t₁)) :
    ContinuousOn f (Set.Icc s b) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  rcases le_total x y with hle | hle
  · obtain ⟨h0, h1⟩ := hlip x hx y hy hle
    have : |f y - f x| ≤ L * |y - x| := by
      rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hle)]; exact h1
    calc |f y - f x| ≤ L * |y - x| := this
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hxy.le hL
      _ < (L + 1) * (ε / (L + 1)) := by nlinarith [div_pos hε (show 0 < L + 1 by linarith)]
      _ = ε := mul_div_cancel₀ ε (by linarith)
  · obtain ⟨h0, h1⟩ := hlip y hy x hx hle
    have : |f y - f x| ≤ L * |y - x| := by
      rw [abs_sub_comm (f y), abs_sub_comm y, abs_of_nonneg h0,
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h1
    calc |f y - f x| ≤ L * |y - x| := this
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hxy.le hL
      _ < (L + 1) * (ε / (L + 1)) := by nlinarith [div_pos hε (show 0 < L + 1 by linarith)]
      _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Right-continuity of $t \mapsto \|S^{(k)}(z)\|_{(p/k)\text{-var}; [s, t]}$ on $[s, b]$ for $C^1$
paths $z$. -/
theorem continuousOn_pVarOn_smoothSignature {p : ℝ} (hp : 1 ≤ p) {z : ℝ → Fin d → ℝ}
    (hz : ContDiff ℝ 1 z) {a b s : ℝ} (has : a ≤ s) (_hsb : s ≤ b)
    {k : Fin (N + 1)} (hk : 1 ≤ k.val) (hkp : (k.val : ℝ) ≤ p)
    (hNp : (N : ℝ) ≤ p) :
    ContinuousOn (fun t ↦ pVarOn (p / (k.val : ℝ)) (fun u v ↦ smoothSignature N z u v k) s t)
      (Set.Icc s b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hz.continuous_deriv le_rfl).continuousOn (s := Set.Icc a b)
  set C := max M 0
  have hC : 0 ≤ C := le_max_right M 0
  have hbound : ∀ r ∈ Set.Icc a b, ‖deriv z r‖ ≤ C := fun r hr ↦ (hM r hr).trans (le_max_left M 0)
  set D := max (b - a) 1
  have hD : 1 ≤ D := le_max_right _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  set L : ℝ := (N + 1 : ℕ) * ((C + 1) * D) ^ N * (C + 1) ^ N * D ^ N
  have hL : 0 ≤ L := by positivity
  refine continuousOn_of_lip_nonneg hL fun t₁ ht₁ t₂ ht₂ h12 ↦ ?_
  have hq_pos : 0 < p / (k.val : ℝ) := div_pos (zero_lt_one.trans_le hp)
    (Nat.cast_pos.mpr (by omega))
  have hfin_all : ∀ j : Fin (N + 1), 1 ≤ j.val →
      ePVarOn (p / (j.val : ℝ)) (fun u v ↦ smoothSignature N z u v j) a b ≠ ⊤ := fun j hj ↦
    ePVarOn_smoothSignature_ne_top hp hz hj ((Nat.cast_le.mpr
        (Nat.lt_succ_iff.mp j.isLt)).trans hNp)
  have hfin_t₂ : ePVarOn (p / (k.val : ℝ)) (fun u v ↦ smoothSignature N z u v k) s t₂ ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin_all k hk) (ePVarOn_mono_Icc hq_pos _ has ht₂.2)
  refine ⟨sub_nonneg.mpr (pVarOn_mono_Icc hq_pos hfin_t₂ le_rfl h12), ?_⟩
  have hchen : ∀ u v w, a ≤ u → u ≤ b → a ≤ v → v ≤ b → a ≤ w → w ≤ b →
      tensorMul (smoothSignature N z u v) (smoothSignature N z v w) = smoothSignature N z u w :=
    fun u v w hu1 hu2 hv1 hv2 hw1 hw2 ↦
      (isTensorChenMultiplicative_smoothSignature (N := N) (a := a) (b := b) hz).2
        ⟨u, hu1, hu2⟩ ⟨v, hv1, hv2⟩ ⟨w, hw1, hw2⟩
  have hpatch := pVarOn_chen_patch hp (fun _ _ _ _ _ _ ↦ funext fun _ ↦ rfl) hchen hfin_all
    has ht₁.1 h12 ht₂.2 hk hkp
  have hdt_le_D : t₂ - t₁ ≤ D := (by linarith [has, ht₁.1, ht₂.2] : t₂ - t₁ ≤ b - a).trans
    (le_max_left _ _)
  have hsmall_pow : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      C ^ m * (t₂ - t₁) ^ m ≤ ((C + 1) ^ N * D ^ N) * (t₂ - t₁) := fun m hm1 hmN ↦ by
    have h1 : C ^ m ≤ (C + 1) ^ N :=
      (pow_le_pow_left₀ hC (by linarith) m).trans (pow_le_pow_right₀ (by linarith) hmN)
    have h2 : (t₂ - t₁) ^ m = (t₂ - t₁) ^ (m - 1) * (t₂ - t₁) := by
      rw [← pow_succ, Nat.sub_add_cancel hm1]
    have h3 : (t₂ - t₁) ^ (m - 1) ≤ D ^ N :=
      (pow_le_pow_left₀ (sub_nonneg.mpr h12) hdt_le_D (m - 1)).trans
        (pow_le_pow_right₀ hD (by omega))
    rw [h2]
    calc C ^ m * ((t₂ - t₁) ^ (m - 1) * (t₂ - t₁))
        = (C ^ m * (t₂ - t₁) ^ (m - 1)) * (t₂ - t₁) := by ring
      _ ≤ ((C + 1) ^ N * D ^ N) * (t₂ - t₁) := mul_le_mul_of_nonneg_right
          (mul_le_mul h1 h3 (by positivity) (by positivity)) (sub_nonneg.mpr h12)
  have hterm_b : pVarOn (p / (k.val : ℝ)) (fun u v ↦ smoothSignature N z u v k) t₁ t₂ ≤
      ((C + 1) ^ N * D ^ N) * (t₂ - t₁) :=
    (pVarOn_smoothSignature_le_of_deriv_le hp hz hC hbound hk hkp (has.trans ht₁.1) h12 ht₂.2).trans
      (hsmall_pow k.val hk (Nat.lt_succ_iff.mp k.isLt))
  have hterm_c : ∑ j ∈ Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val),
      pVarOn (p / (j.val : ℝ))
        (fun u v ↦ smoothSignature N z u v ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩) s t₁ *
      pVarOn (p / ((k.val - j.val : ℕ) : ℝ))
        (fun u v ↦ smoothSignature N z u v ⟨k.val -
            j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
        t₁ t₂ ≤
      (k.val : ℝ) * (((C + 1) * D) ^ N * (((C + 1) ^ N * D ^ N) * (t₂ - t₁))) := by
    have hcard : (Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧
        j.val < k.val)).card ≤ k.val := by
      have hsub : Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val) ⊆
          Finset.univ.erase (0 : Fin (k.val + 1)) := fun j hj ↦
        Finset.mem_erase.mpr ⟨fun h0 ↦ by
          have := (Finset.mem_filter.mp hj).2.1; rw [h0] at this; simp at this, Finset.mem_univ j⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val),
          (((C + 1) * D) ^ N * (((C + 1) ^ N * D ^ N) * (t₂ - t₁))) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj' := (Finset.mem_filter.mp hj).2
          have h1 := pVarOn_smoothSignature_le_of_deriv_le (N := N) hp hz hC hbound
            (k := ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩)
            hj'.1 ((Nat.cast_le.mpr hj'.2.le).trans hkp) has ht₁.1 (h12.trans ht₂.2)
          have h1' : C ^ j.val * (t₁ - s) ^ j.val ≤ ((C + 1) * D) ^ N := by
            rw [← mul_pow]
            have hle : C * (t₁ - s) ≤ (C + 1) * D :=
              mul_le_mul (by linarith) ((by linarith [has, ht₁.2] : t₁ - s ≤ b - a).trans
                (le_max_left _ _)) (sub_nonneg.mpr ht₁.1) (by linarith)
            exact (pow_le_pow_left₀ (mul_nonneg hC (sub_nonneg.mpr ht₁.1)) hle j.val).trans
              (pow_le_pow_right₀ (by nlinarith) (by omega))
          have h2 := (pVarOn_smoothSignature_le_of_deriv_le (N := N) hp hz hC hbound
            (k := ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
            (Nat.sub_pos_of_lt hj'.2)
            ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hkp) (has.trans ht₁.1) h12 ht₂.2).trans
            (hsmall_pow (k.val - j.val) (Nat.sub_pos_of_lt hj'.2) (by omega))
          exact mul_le_mul (h1.trans h1') h2 (pVarOn_nonneg ..) (by positivity)
      _ = ((Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val)).card : ℝ) *
          (((C + 1) * D) ^ N * (((C + 1) ^ N * D ^ N) * (t₂ - t₁))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k.val : ℝ) * (((C + 1) * D) ^ N * (((C + 1) ^ N * D ^ N) * (t₂ - t₁))) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
  have h1le : (1 : ℝ) ≤ ((C + 1) * D) ^ N := one_le_pow₀ (by nlinarith)
  have hk_le : (k.val : ℝ) + 1 ≤ (N + 1 : ℕ) := by
    have : k.val ≤ N := Nat.lt_succ_iff.mp k.isLt
    push_cast; exact_mod_cast Nat.add_le_add_right this 1
  have hdt : 0 ≤ t₂ - t₁ := sub_nonneg.mpr h12
  have hbase : 0 ≤ ((C + 1) ^ N * D ^ N) * (t₂ - t₁) := by positivity
  calc pVarOn (p / (k.val : ℝ)) (fun u v ↦ smoothSignature N z u v k) s t₂ -
        pVarOn (p / (k.val : ℝ)) (fun u v ↦ smoothSignature N z u v k) s t₁
      ≤ ((C + 1) ^ N * D ^ N) * (t₂ - t₁) +
        (k.val : ℝ) * (((C + 1) * D) ^ N * (((C + 1) ^ N * D ^ N) * (t₂ - t₁))) := by linarith
    _ ≤ ((C + 1) * D) ^ N * (((C + 1) ^ N * D ^ N) * (t₂ - t₁)) +
        (k.val : ℝ) * (((C + 1) * D) ^ N * (((C + 1) ^ N * D ^ N) * (t₂ - t₁))) := by
        nlinarith
    _ = ((k.val : ℝ) + 1) * (((C + 1) * D) ^ N * (((C + 1) ^ N * D ^ N) * (t₂ - t₁))) := by ring
    _ ≤ ((N + 1 : ℕ) : ℝ) * (((C + 1) * D) ^ N * (((C + 1) ^ N * D ^ N) * (t₂ - t₁))) :=
        mul_le_mul_of_nonneg_right hk_le (by positivity)
    _ = L * (t₂ - t₁) := by simp only [L]; ring

/-- Right-continuity of $t \mapsto \|S^{(k)}(z_1) - S^{(k)}(z_2)\|_{(p/k)\text{-var}; [s, t]}$ on
$[s, b]$ for $C^1$ paths $z_1, z_2$. -/
theorem continuousOn_pVarOn_smoothSignature_sub {p : ℝ} (hp : 1 ≤ p)
    {z₁ z₂ : ℝ → Fin d → ℝ} (hz₁ : ContDiff ℝ 1 z₁) (hz₂ : ContDiff ℝ 1 z₂)
    {a b s : ℝ} (has : a ≤ s) (_hsb : s ≤ b)
    {k : Fin (N + 1)} (hk : 1 ≤ k.val) (hkp : (k.val : ℝ) ≤ p) (hNp : (N : ℝ) ≤ p) :
    ContinuousOn
      (fun t ↦ pVarOn (p / (k.val : ℝ))
        (fun u v ↦ smoothSignature N z₁ u v k - smoothSignature N z₂ u v k) s t)
      (Set.Icc s b) := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hz₁.continuous_deriv le_rfl).continuousOn (s := Set.Icc a b)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hz₂.continuous_deriv le_rfl).continuousOn (s := Set.Icc a b)
  set C := max (max M₁ M₂) 0
  have hC : 0 ≤ C := le_max_right _ _
  have hb₁ : ∀ r ∈ Set.Icc a b, ‖deriv z₁ r‖ ≤ C := fun r hr ↦
    (hM₁ r hr).trans ((le_max_left M₁ M₂).trans (le_max_left _ _))
  have hb₂ : ∀ r ∈ Set.Icc a b, ‖deriv z₂ r‖ ≤ C := fun r hr ↦
    (hM₂ r hr).trans ((le_max_right M₁ M₂).trans (le_max_left _ _))
  set D := max (b - a) 1
  have hD : 1 ≤ D := le_max_right _ _
  set L : ℝ := 4 * (N + 1 : ℕ) * ((C + 1) * D) ^ N * (C + 1) ^ N * D ^ N
  have hL : 0 ≤ L := by positivity
  refine continuousOn_of_lip_nonneg hL fun t₁ ht₁ t₂ ht₂ h12 ↦ ?_
  have hq_pos : 0 < p / (k.val : ℝ) := div_pos (zero_lt_one.trans_le hp)
    (Nat.cast_pos.mpr (by omega))
  have hfin1 : ∀ j : Fin (N + 1), 1 ≤ j.val →
      ePVarOn (p / (j.val : ℝ)) (fun u v ↦ smoothSignature N z₁ u v j) a b ≠ ⊤ := fun j hj ↦
    ePVarOn_smoothSignature_ne_top hp hz₁ hj ((Nat.cast_le.mpr
        (Nat.lt_succ_iff.mp j.isLt)).trans hNp)
  have hfin2 : ∀ j : Fin (N + 1), 1 ≤ j.val →
      ePVarOn (p / (j.val : ℝ)) (fun u v ↦ smoothSignature N z₂ u v j) a b ≠ ⊤ := fun j hj ↦
    ePVarOn_smoothSignature_ne_top hp hz₂ hj ((Nat.cast_le.mpr
        (Nat.lt_succ_iff.mp j.isLt)).trans hNp)
  have hfinD : ∀ (j : Fin (N + 1)) (hj : 1 ≤ j.val) {u v : ℝ}, a ≤ u → v ≤ b →
      ePVarOn (p / (j.val : ℝ))
        (fun x y ↦ smoothSignature N z₁ x y j - smoothSignature N z₂ x y j) u v ≠ ⊤ :=
    fun j hj {u v} hu hv ↦ by
      have hqj : 1 ≤ p / (j.val : ℝ) := (one_le_div (Nat.cast_pos.mpr (by omega))).mpr
        ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)).trans hNp)
      have hle : ePVarOn (p / (j.val : ℝ))
            (fun x y ↦ smoothSignature N z₁ x y j - smoothSignature N z₂ x y j) u v ≤
          ePVarOn (p / (j.val : ℝ)) (fun x y ↦ smoothSignature N z₁ x y j) a b +
          ePVarOn (p / (j.val : ℝ)) (fun x y ↦ smoothSignature N z₂ x y j) a b := by
        rw [show (fun x y ↦ smoothSignature N z₁ x y j - smoothSignature N z₂ x y j) =
            fun x y ↦ smoothSignature N z₁ x y j + -smoothSignature N z₂ x y j from
          funext fun _ ↦ funext fun _ ↦ sub_eq_add_neg _ _]
        refine (ePVarOn_add_le hqj _ _ u v).trans ?_
        rw [ePVarOn_neg]
        exact add_le_add (ePVarOn_mono_Icc (zero_lt_one.trans_le hqj) _ hu hv)
          (ePVarOn_mono_Icc (zero_lt_one.trans_le hqj) _ hu hv)
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin1 j hj, hfin2 j hj⟩) hle
  refine ⟨sub_nonneg.mpr (pVarOn_mono_Icc hq_pos (hfinD k hk has ht₂.2) le_rfl h12), ?_⟩
  have hchen1 : ∀ u v w, a ≤ u → u ≤ b → a ≤ v → v ≤ b → a ≤ w → w ≤ b →
      tensorMul (smoothSignature N z₁ u v) (smoothSignature N z₁ v w) = smoothSignature N z₁ u w :=
    fun u v w hu1 hu2 hv1 hv2 hw1 hw2 ↦
      (isTensorChenMultiplicative_smoothSignature (N := N) (a := a) (b := b) hz₁).2
        ⟨u, hu1, hu2⟩ ⟨v, hv1, hv2⟩ ⟨w, hw1, hw2⟩
  have hchen2 : ∀ u v w, a ≤ u → u ≤ b → a ≤ v → v ≤ b → a ≤ w → w ≤ b →
      tensorMul (smoothSignature N z₂ u v) (smoothSignature N z₂ v w) = smoothSignature N z₂ u w :=
    fun u v w hu1 hu2 hv1 hv2 hw1 hw2 ↦
      (isTensorChenMultiplicative_smoothSignature (N := N) (a := a) (b := b) hz₂).2
        ⟨u, hu1, hu2⟩ ⟨v, hv1, hv2⟩ ⟨w, hw1, hw2⟩
  have hpatch := pVarOn_sub_chen_patch hp (fun _ _ _ _ _ _ ↦ funext fun _ ↦ rfl)
    (fun _ _ _ _ _ _ ↦ funext fun _ ↦ rfl) hchen1 hchen2 hfin1 hfin2 has ht₁.1 h12 ht₂.2 hk hkp
  have hdt_le_D : t₂ - t₁ ≤ D := (by linarith [has, ht₁.1, ht₂.2] : t₂ - t₁ ≤ b - a).trans
    (le_max_left _ _)
  have hsmall_pow : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      C ^ m * (t₂ - t₁) ^ m ≤ ((C + 1) ^ N * D ^ N) * (t₂ - t₁) := fun m hm1 hmN ↦ by
    have h1 : C ^ m ≤ (C + 1) ^ N :=
      (pow_le_pow_left₀ hC (by linarith) m).trans (pow_le_pow_right₀ (by linarith) hmN)
    have h2 : (t₂ - t₁) ^ m = (t₂ - t₁) ^ (m - 1) * (t₂ - t₁) := by
      rw [← pow_succ, Nat.sub_add_cancel hm1]
    have h3 : (t₂ - t₁) ^ (m - 1) ≤ D ^ N :=
      (pow_le_pow_left₀ (sub_nonneg.mpr h12) hdt_le_D (m - 1)).trans
        (pow_le_pow_right₀ hD (by omega))
    rw [h2]
    calc C ^ m * ((t₂ - t₁) ^ (m - 1) * (t₂ - t₁))
        = (C ^ m * (t₂ - t₁) ^ (m - 1)) * (t₂ - t₁) := by ring
      _ ≤ ((C + 1) ^ N * D ^ N) * (t₂ - t₁) := mul_le_mul_of_nonneg_right
          (mul_le_mul h1 h3 (by positivity) (by positivity)) (sub_nonneg.mpr h12)
  have hdiff_le : ∀ (j : Fin (N + 1)) (hj : 1 ≤ j.val) {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      pVarOn (p / (j.val : ℝ))
        (fun x y ↦ smoothSignature N z₁ x y j - smoothSignature N z₂ x y j) u v ≤
      2 * (C ^ j.val * (v - u) ^ j.val) := fun j hj {u v} hu huv hv ↦ by
    have hqj : 1 ≤ p / (j.val : ℝ) := (one_le_div (Nat.cast_pos.mpr (by omega))).mpr
      ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)).trans hNp)
    have hqjp : 0 < p / (j.val : ℝ) := zero_lt_one.trans_le hqj
    rw [show (fun x y ↦ smoothSignature N z₁ x y j - smoothSignature N z₂ x y j) =
        fun x y ↦ smoothSignature N z₁ x y j + -smoothSignature N z₂ x y j from
      funext fun _ ↦ funext fun _ ↦ sub_eq_add_neg _ _]
    have h1 := pVarOn_add_le hqj
      (ne_top_of_le_ne_top (hfin1 j hj) (ePVarOn_mono_Icc hqjp _ hu hv))
      (by rw [ePVarOn_neg]; exact ne_top_of_le_ne_top (hfin2 j hj) (ePVarOn_mono_Icc hqjp _ hu hv))
    rw [pVarOn_neg] at h1
    have h2 := pVarOn_smoothSignature_le_of_deriv_le (N := N) hp hz₁ hC hb₁ hj
      ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)).trans hNp) hu huv hv
    have h3 := pVarOn_smoothSignature_le_of_deriv_le (N := N) hp hz₂ hC hb₂ hj
      ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)).trans hNp) hu huv hv
    linarith
  have hterm_b : pVarOn (p / (k.val : ℝ))
      (fun u v ↦ smoothSignature N z₁ u v k - smoothSignature N z₂ u v k) t₁ t₂ ≤
      2 * (((C + 1) ^ N * D ^ N) * (t₂ - t₁)) :=
    (hdiff_le k hk (has.trans ht₁.1) h12 ht₂.2).trans
      (mul_le_mul_of_nonneg_left (hsmall_pow k.val hk (Nat.lt_succ_iff.mp k.isLt)) zero_le_two)
  have hterm_c : ∑ j ∈ Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val),
      (pVarOn (p / (j.val : ℝ))
        (fun u v ↦ smoothSignature N z₁ u v ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩ -
          smoothSignature N z₂ u v ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩) s t₁ *
       pVarOn (p / ((k.val - j.val : ℕ) : ℝ))
        (fun u v ↦ smoothSignature N z₁ u v ⟨k.val -
            j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
        t₁ t₂ +
       pVarOn (p / (j.val : ℝ))
        (fun u v ↦ smoothSignature N z₂ u v ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩) s t₁ *
       pVarOn (p / ((k.val - j.val : ℕ) : ℝ))
        (fun u v ↦ smoothSignature N z₁ u v ⟨k.val -
            j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ -
          smoothSignature N z₂ u v ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
        t₁ t₂) ≤
      (k.val : ℝ) * (4 * ((C + 1) * D) ^ N * (((C + 1) ^ N * D ^ N) * (t₂ - t₁))) := by
    have hcard : (Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧
        j.val < k.val)).card ≤ k.val := by
      have hsub : Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val) ⊆
          Finset.univ.erase (0 : Fin (k.val + 1)) := fun j hj ↦
        Finset.mem_erase.mpr ⟨fun h0 ↦ by
          have := (Finset.mem_filter.mp hj).2.1; rw [h0] at this; simp at this, Finset.mem_univ j⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val),
          (4 * ((C + 1) * D) ^ N * (((C + 1) ^ N * D ^ N) * (t₂ - t₁))) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj' := (Finset.mem_filter.mp hj).2
          have hbig : C ^ j.val * (t₁ - s) ^ j.val ≤ ((C + 1) * D) ^ N := by
            rw [← mul_pow]
            have hle : C * (t₁ - s) ≤ (C + 1) * D :=
              mul_le_mul (by linarith) ((by linarith [has, ht₁.2] : t₁ - s ≤ b - a).trans
                (le_max_left _ _)) (sub_nonneg.mpr ht₁.1) (by linarith)
            exact (pow_le_pow_left₀ (mul_nonneg hC (sub_nonneg.mpr ht₁.1)) hle j.val).trans
              (pow_le_pow_right₀ (by nlinarith) (by omega))
          have h1 := (hdiff_le ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩ hj'.1 has ht₁.1
            (h12.trans ht₂.2)).trans (mul_le_mul_of_nonneg_left hbig zero_le_two)
          have h2 := (pVarOn_smoothSignature_le_of_deriv_le (N := N) hp hz₁ hC hb₁
            (k := ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
            (Nat.sub_pos_of_lt hj'.2)
            ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hkp) (has.trans ht₁.1) h12 ht₂.2).trans
            (hsmall_pow (k.val - j.val) (Nat.sub_pos_of_lt hj'.2) (by omega))
          have h3 := (pVarOn_smoothSignature_le_of_deriv_le (N := N) hp hz₂ hC hb₂
            (k := ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩)
            hj'.1 ((Nat.cast_le.mpr hj'.2.le).trans hkp) has ht₁.1 (h12.trans ht₂.2)).trans hbig
          have h4 := (hdiff_le ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
            (Nat.sub_pos_of_lt hj'.2) (has.trans ht₁.1) h12 ht₂.2).trans
            (mul_le_mul_of_nonneg_left
              (hsmall_pow (k.val - j.val) (Nat.sub_pos_of_lt hj'.2) (by omega)) zero_le_two)
          have hm1 := mul_le_mul h1 h2 (pVarOn_nonneg ..) (by positivity)
          have hm2 := mul_le_mul h3 h4 (pVarOn_nonneg ..) (by positivity)
          linarith
      _ = ((Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val)).card : ℝ) *
          (4 * ((C + 1) * D) ^ N * (((C + 1) ^ N * D ^ N) * (t₂ - t₁))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k.val : ℝ) * (4 * ((C + 1) * D) ^ N * (((C + 1) ^ N * D ^ N) * (t₂ - t₁))) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
  have h1le : (1 : ℝ) ≤ ((C + 1) * D) ^ N := one_le_pow₀ (by nlinarith)
  have hk_le : (k.val : ℝ) + 1 ≤ (N + 1 : ℕ) := by
    have : k.val ≤ N := Nat.lt_succ_iff.mp k.isLt
    push_cast; exact_mod_cast Nat.add_le_add_right this 1
  have hdt : 0 ≤ t₂ - t₁ := sub_nonneg.mpr h12
  have hbase : 0 ≤ ((C + 1) ^ N * D ^ N) * (t₂ - t₁) := by positivity
  calc pVarOn (p / (k.val : ℝ))
        (fun u v ↦ smoothSignature N z₁ u v k - smoothSignature N z₂ u v k) s t₂ -
      pVarOn (p / (k.val : ℝ))
        (fun u v ↦ smoothSignature N z₁ u v k - smoothSignature N z₂ u v k) s t₁
      ≤ 2 * (((C + 1) ^ N * D ^ N) * (t₂ - t₁)) +
        (k.val : ℝ) * (4 * ((C + 1) * D) ^ N * (((C + 1) ^ N * D ^ N) * (t₂ - t₁))) := by linarith
    _ ≤ 4 * ((C + 1) * D) ^ N * (((C + 1) ^ N * D ^ N) * (t₂ - t₁)) +
        (k.val : ℝ) * (4 * ((C + 1) * D) ^ N * (((C + 1) ^ N * D ^ N) * (t₂ - t₁))) := by
        nlinarith
    _ = ((k.val : ℝ) + 1) * (4 * ((C + 1) * D) ^ N * (((C + 1) ^ N * D ^ N) * (t₂ - t₁))) := by ring
    _ ≤ ((N + 1 : ℕ) : ℝ) * (4 * ((C + 1) * D) ^ N * (((C + 1) ^ N * D ^ N) * (t₂ - t₁))) :=
        mul_le_mul_of_nonneg_right hk_le (by positivity)
    _ = L * (t₂ - t₁) := by simp only [L]; ring

end SmoothSignaturePVar

/-! ### Multiplicative coarsening (single-path and two-path difference) -/

section MultiplicativeCoarsening

/-- Uniform bound on the partial sums $\sum_{r=1}^m (2/r)^\theta$ for any $\theta > 1$. -/
theorem pSeries_two_div_bound {θ : ℝ} (hθ : 1 < θ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ m : ℕ, ∑ r ∈ Finset.Icc 1 m, (2 / (r : ℝ)) ^ θ ≤ S := by
  have hsum : Summable (fun r : ℕ ↦ 1 / (r : ℝ) ^ θ) :=
    Real.summable_one_div_nat_rpow.mpr hθ
  refine ⟨2 ^ θ * ∑' r : ℕ, 1 / (r : ℝ) ^ θ,
    mul_nonneg (Real.rpow_nonneg zero_le_two _) (tsum_nonneg fun _ ↦ by positivity), fun m ↦ ?_⟩
  have hrewrite : ∑ r ∈ Finset.Icc 1 m, (2 / (r : ℝ)) ^ θ =
      2 ^ θ * ∑ r ∈ Finset.Icc 1 m, 1 / (r : ℝ) ^ θ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.div_rpow zero_le_two (Nat.cast_nonneg r) θ]; ring
  rw [hrewrite]
  exact mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum (Finset.Icc 1 m) fun _ _ ↦ by positivity)
    (Real.rpow_nonneg zero_le_two _)

private lemma norm_triple_tensorMul_le {d N : ℕ} {U E V : TruncatedTensor d N}
    {BU BE BV : ℝ} (hBU : 0 ≤ BU) (hBE : 0 ≤ BE) (hBV : 0 ≤ BV)
    (hU : ∀ j : Fin (N + 1), ‖U j‖ ≤ BU)
    (hE0 : E 0 = 0) (hE : ∀ j : Fin (N + 1), 1 ≤ j.val → ‖E j‖ ≤ BE)
    (hV : ∀ j : Fin (N + 1), ‖V j‖ ≤ BV)
    (k : Fin (N + 1)) :
    ‖tensorMul (tensorMul U E) V k‖ ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * BU * BE * BV := by
  have hUE : ∀ j : Fin (N + 1), ‖tensorMul U E j‖ ≤ ((N + 1 : ℕ) : ℝ) * BU * BE := fun j ↦ by
    refine (norm_tensorMul_apply_le U E j).trans ?_
    have hcard : (j.val + 1 : ℕ) ≤ N + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp j.isLt)
    calc ∑ i : Fin (j.val + 1), ‖U ⟨i.val, by omega⟩‖ * ‖E ⟨j.val - i.val, by omega⟩‖
        ≤ ∑ _i : Fin (j.val + 1), BU * BE := Finset.sum_le_sum fun i _ ↦ by
          by_cases h0 : j.val - i.val = 0
          · have hfin : (⟨j.val - i.val, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext h0
            rw [hfin, hE0, norm_zero, mul_zero]; positivity
          · exact mul_le_mul (hU _) (hE ⟨j.val - i.val, by omega⟩ (Nat.pos_of_ne_zero h0))
              (norm_nonneg _) hBU
      _ = ((j.val + 1 : ℕ) : ℝ) * (BU * BE) := by simp
      _ ≤ ((N + 1 : ℕ) : ℝ) * (BU * BE) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (mul_nonneg hBU hBE)
      _ = ((N + 1 : ℕ) : ℝ) * BU * BE := by ring
  refine (norm_tensorMul_apply_le (tensorMul U E) V k).trans ?_
  have hcard : (k.val + 1 : ℕ) ≤ N + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp k.isLt)
  calc ∑ i : Fin (k.val + 1), ‖tensorMul U E ⟨i.val, by omega⟩‖ * ‖V ⟨k.val - i.val, by omega⟩‖
      ≤ ∑ _i : Fin (k.val + 1), (((N + 1 : ℕ) : ℝ) * BU * BE) * BV :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul (hUE _) (hV _) (norm_nonneg _) (by positivity)
    _ = ((k.val + 1 : ℕ) : ℝ) * ((((N + 1 : ℕ) : ℝ) * BU * BE) * BV) := by simp
    _ ≤ ((N + 1 : ℕ) : ℝ) * ((((N + 1 : ℕ) : ℝ) * BU * BE) * BV) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ = ((N + 1 : ℕ) : ℝ) ^ 2 * BU * BE * BV := by ring

/-- **Single-path multiplicative coarsening**: for an almost-multiplicative functional $A$
controlled by $\omega$ on $[a, b]$ with $\omega(a, b) \le 1$, any finite partition product
$\Pi_m(A; y)$ approximates $A_{y_0, y_m}$ up to $O(K\,\omega(y_0, y_m)^\theta)$ uniformly
in $m$. -/
theorem multiplicative_coarsening_single {d N : ℕ} {p θ C₀ K S : ℝ}
    {a b : ℝ} {ω : ℝ → ℝ → ℝ} {A : ℝ → ℝ → TruncatedTensor d N}
    (hp : 1 ≤ p) (hNp : (N : ℝ) ≤ p) (hθ : 1 < θ)
    (hC₀ : 1 ≤ C₀) (hK : 0 ≤ K) (_hS : 0 ≤ S)
    (hS_bound : ∀ m : ℕ, ∑ r ∈ Finset.Icc 1 m, (2 / (r : ℝ)) ^ θ ≤ S)
    (hω : IsControlOn ω a b) (hω_le1 : ω a b ≤ 1)
    (hA0 : ∀ s t, A s t 0 = fun _ ↦ 1)
    (hA_bound : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ∀ k : Fin (N + 1), 1 ≤ k.val →
      ‖A s t k‖ ≤ C₀ * (ω s t) ^ ((k.val : ℝ) / p))
    (hA_defect : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b → ∀ k : Fin (N + 1), 1 ≤ k.val →
      ‖(tensorMul (A s u) (A u t) - A s t) k‖ ≤ K * (ω s t) ^ θ)
    (hsmall : ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * C₀) ^ 2 * K * S * (ω a b) ^ (θ - 1) ≤ C₀) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (y : ℕ → ℝ), MonotoneOn y (Set.Iic m) →
      (∀ i ≤ m, y i ∈ Set.Icc a b) →
      ∀ k : Fin (N + 1), 1 ≤ k.val →
        ‖(tensorRangeProd A y m - A (y 0) (y m)) k‖ ≤
          ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * C₀) ^ 2 * K * (ω (y 0) (y m)) ^ θ *
            ∑ r ∈ Finset.Icc 1 (m - 1), (2 / (r : ℝ)) ^ θ := by
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set M_c := ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * C₀) ^ 2 * K
  have hMc_nn : 0 ≤ M_c := by positivity
  have hprod_bound : ∀ (m : ℕ) (y : ℕ → ℝ), MonotoneOn y (Set.Iic m) →
      (∀ i ≤ m, y i ∈ Set.Icc a b) →
      (∀ k : Fin (N + 1), 1 ≤ k.val →
        ‖(tensorRangeProd A y m - A (y 0) (y m)) k‖ ≤
          M_c * (ω (y 0) (y m)) ^ θ * ∑ r ∈ Finset.Icc 1 (m - 1), (2 / (r : ℝ)) ^ θ) →
      ∀ k : Fin (N + 1), ‖tensorRangeProd A y m k‖ ≤ 2 * C₀ := by
    intro m y hy hmem hdiff k
    by_cases hk : 1 ≤ k.val
    · have h0m : y 0 ≤ y m :=
        hy (Set.mem_Iic.mpr (Nat.zero_le m)) (Set.mem_Iic.mpr le_rfl) (Nat.zero_le m)
      have hω0m_nn := hω.nonneg (hmem 0 (Nat.zero_le m)).1 h0m (hmem m le_rfl).2
      have hω0m_le := hω.mono_Icc le_rfl (hmem 0 (Nat.zero_le m)).1 h0m (hmem m le_rfl).2 le_rfl
      have hω0m_le1 : ω (y 0) (y m) ≤ 1 := hω0m_le.trans hω_le1
      have hkp : (k.val : ℝ) / p ≤ 1 := (div_le_one hp_pos).mpr
        ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt)).trans hNp)
      have h1 : ‖A (y 0) (y m) k‖ ≤ C₀ :=
        (hA_bound _ _ (hmem 0 (Nat.zero_le m)).1 h0m (hmem m le_rfl).2 k hk).trans <|
          mul_le_of_le_one_right (by linarith)
            (Real.rpow_le_one hω0m_nn hω0m_le1 (by positivity))
      have h2 : ‖(tensorRangeProd A y m - A (y 0) (y m)) k‖ ≤ C₀ := by
        refine (hdiff k hk).trans ?_
        have hpow : (ω (y 0) (y m)) ^ θ ≤ (ω a b) ^ (θ - 1) := by
          have hstep1 : (ω (y 0) (y m)) ^ θ ≤ (ω (y 0) (y m)) ^ (θ - 1) := by
            rcases hω0m_nn.eq_or_lt with h0 | hpos
            · rw [← h0, Real.zero_rpow hθ_pos.ne', Real.zero_rpow (by linarith)]
            · exact Real.rpow_le_rpow_of_exponent_ge hpos hω0m_le1 (by linarith)
          exact hstep1.trans (Real.rpow_le_rpow hω0m_nn hω0m_le (by linarith))
        have hωab_nn : 0 ≤ ω a b := hω0m_nn.trans hω0m_le
        calc M_c * (ω (y 0) (y m)) ^ θ * ∑ r ∈ Finset.Icc 1 (m - 1), (2 / (r : ℝ)) ^ θ
            ≤ M_c * (ω a b) ^ (θ - 1) * S :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow hMc_nn) (hS_bound (m - 1))
                (Finset.sum_nonneg fun _ _ ↦ by positivity)
                (mul_nonneg hMc_nn (Real.rpow_nonneg hωab_nn _))
          _ = ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * C₀) ^ 2 * K * S * (ω a b) ^ (θ - 1) := by
              simp only [M_c]; ring
          _ ≤ C₀ := hsmall
      have htri := norm_add_le ((tensorRangeProd A y m - A (y 0) (y m)) k) (A (y 0) (y m) k)
      have hsub : (tensorRangeProd A y m - A (y 0) (y m)) k + A (y 0) (y m) k =
          tensorRangeProd A y m k := by
        change tensorRangeProd A y m k - A (y 0) (y m) k + A (y 0) (y m) k = _; abel
      rw [hsub] at htri
      linarith
    · have hk0 : k = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      subst hk0
      rw [tensorRangeProd_zero_level hA0 y m]
      exact ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp).trans (by linarith)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 y hy hmem k hk
    match m with
    | 0 => omega
    | 1 => simp
    | n + 2 =>
      obtain ⟨j, hj, hj_span⟩ := exists_interior_small_control hω y hy hmem
      let y' : ℕ → ℝ := fun i ↦ y (skipIdx (j + 1) i)
      have hskip_le : ∀ i ≤ n + 1, skipIdx (j + 1) i ≤ n + 2 := fun i hi ↦
        (skipIdx_le_succ (j + 1) i).trans (by omega)
      have hy' : MonotoneOn y' (Set.Iic (n + 1)) := fun i hi l hl hil ↦
        hy (Set.mem_Iic.mpr (hskip_le i (Set.mem_Iic.mp hi)))
          (Set.mem_Iic.mpr (hskip_le l (Set.mem_Iic.mp hl))) (skipIdx_mono (j + 1) hil)
      have hmem' : ∀ i ≤ n + 1, y' i ∈ Set.Icc a b := fun i hi ↦ hmem _ (hskip_le i hi)
      have hih_main := ih (n + 1) (by omega) (by omega) y' hy' hmem' k hk
      have hy'0 : y' 0 = y 0 := by
        change y (skipIdx (j + 1) 0) = y 0
        rw [skipIdx_zero (j + 1) (Nat.succ_pos j)]
      have hy'last : y' (n + 1) = y (n + 2) := by
        change y (skipIdx (j + 1) (n + 1)) = y (n + 2)
        rw [skipIdx_of_ge (by omega : j + 1 ≤ n + 1)]
      rw [hy'0, hy'last] at hih_main
      have hU_bound : ∀ l : Fin (N + 1), ‖tensorRangeProd A y j l‖ ≤ 2 * C₀ := by
        by_cases hj0 : j = 0
        · subst hj0; intro l
          rw [tensorRangeProd_zero]
          refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun w ↦ ?_
          simp only [tensorOne_apply]; split_ifs <;> simp <;> linarith
        · refine hprod_bound j y
            (fun r hr s hs hrs ↦ hy (Set.mem_Iic.mpr (by have := Set.mem_Iic.mp hr; omega))
              (Set.mem_Iic.mpr (by have := Set.mem_Iic.mp hs; omega)) hrs)
            (fun r hr ↦ hmem r (by omega)) (ih j (by omega) (by omega) y
              (fun r hr s hs hrs ↦ hy (Set.mem_Iic.mpr (by have := Set.mem_Iic.mp hr; omega))
                (Set.mem_Iic.mpr (by have := Set.mem_Iic.mp hs; omega)) hrs)
              (fun r hr ↦ hmem r (by omega)))
      have hV_bound : ∀ l : Fin (N + 1),
          ‖tensorRangeProd A (fun i ↦ y (j + 2 + i)) (n - j) l‖ ≤ 2 * C₀ := by
        by_cases hnj : n - j = 0
        · rw [hnj]; intro l
          rw [tensorRangeProd_zero]
          refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun w ↦ ?_
          simp only [tensorOne_apply]; split_ifs <;> simp <;> linarith
        · let yR : ℕ → ℝ := fun i ↦ y (j + 2 + i)
          have hyR : MonotoneOn yR (Set.Iic (n - j)) := fun r hr s hs hrs ↦
            hy (Set.mem_Iic.mpr (by have := Set.mem_Iic.mp hr; omega))
              (Set.mem_Iic.mpr (by have := Set.mem_Iic.mp hs; omega)) (by omega)
          have hmemR : ∀ r ≤ n - j, yR r ∈ Set.Icc a b := fun r hr ↦ hmem _ (by omega)
          exact hprod_bound (n - j) yR hyR hmemR
            (ih (n - j) (by omega) (by omega) yR hyR hmemR)
      let E : TruncatedTensor d N :=
        tensorMul (A (y j) (y (j + 1))) (A (y (j + 1)) (y (j + 2))) - A (y j) (y (j + 2))
      have hE0 : E 0 = 0 := funext fun w ↦ by
        change tensorMul (A (y j) (y (j + 1))) (A (y (j + 1)) (y (j + 2))) 0 w -
            A (y j) (y (j + 2)) 0 w = 0
        rw [tensorMul_zero_apply, hA0, hA0, hA0, one_mul, sub_self]
      have hy0n : y 0 ≤ y (n + 2) :=
        hy (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr le_rfl) (Nat.zero_le _)
      have hyj1 : y j ≤ y (j + 1) :=
        hy (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (Nat.le_succ j)
      have hyj2 : y (j + 1) ≤ y (j + 2) :=
        hy (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (Nat.le_succ (j + 1))
      have hω0n_nn := hω.nonneg (hmem 0 (Nat.zero_le _)).1 hy0n (hmem (n + 2) le_rfl).2
      have hωj_nn := hω.nonneg (hmem j (by omega)).1 (hyj1.trans hyj2) (hmem (j + 2) (by omega)).2
      have hE_bound : ∀ l : Fin (N + 1), 1 ≤ l.val →
          ‖E l‖ ≤ K * (2 / ((n + 1 : ℕ) : ℝ)) ^ θ * (ω (y 0) (y (n + 2))) ^ θ := fun l hl ↦ by
        have h1 := hA_defect (y j) (y (j + 1)) (y (j + 2)) (hmem j (by omega)).1
          hyj1 hyj2 (hmem (j + 2) (by omega)).2 l hl
        have h2 := Real.rpow_le_rpow hωj_nn hj_span hθ_pos.le
        rw [Real.mul_rpow (by positivity) hω0n_nn] at h2
        calc ‖E l‖ ≤ K * (ω (y j) (y (j + 2))) ^ θ := h1
          _ ≤ K * ((2 / ((n + 1 : ℕ) : ℝ)) ^ θ * (ω (y 0) (y (n + 2))) ^ θ) :=
              mul_le_mul_of_nonneg_left h2 hK
          _ = K * (2 / ((n + 1 : ℕ) : ℝ)) ^ θ * (ω (y 0) (y (n + 2))) ^ θ := by ring
      have hstep : ‖(tensorRangeProd A y (n + 2) - tensorRangeProd A y' (n + 1)) k‖ ≤
          M_c * (ω (y 0) (y (n + 2))) ^ θ * (2 / ((n + 1 : ℕ) : ℝ)) ^ θ := by
        rw [tensorRangeProd_sub_erase A y hj]
        refine (norm_triple_tensorMul_le (by linarith) (by positivity) (by linarith)
          hU_bound hE0 hE_bound hV_bound k).trans_eq ?_
        simp only [M_c]; ring
      have hdecomp : (tensorRangeProd A y (n + 2) - A (y 0) (y (n + 2))) k =
          (tensorRangeProd A y' (n + 1) - A (y 0) (y (n + 2))) k +
          (tensorRangeProd A y (n + 2) - tensorRangeProd A y' (n + 1)) k := by
        change tensorRangeProd A y (n + 2) k - A (y 0) (y (n + 2)) k =
          (tensorRangeProd A y' (n + 1) k - A (y 0) (y (n + 2)) k) +
          (tensorRangeProd A y (n + 2) k - tensorRangeProd A y' (n + 1) k); abel
      rw [hdecomp]
      calc ‖(tensorRangeProd A y' (n + 1) - A (y 0) (y (n + 2))) k +
              (tensorRangeProd A y (n + 2) - tensorRangeProd A y' (n + 1)) k‖
          ≤ ‖(tensorRangeProd A y' (n + 1) - A (y 0) (y (n + 2))) k‖ +
            ‖(tensorRangeProd A y (n + 2) - tensorRangeProd A y' (n + 1)) k‖ := norm_add_le _ _
        _ ≤ M_c * (ω (y 0) (y (n + 2))) ^ θ * (∑ r ∈ Finset.Icc 1 n, (2 / (r : ℝ)) ^ θ) +
            M_c * (ω (y 0) (y (n + 2))) ^ θ * (2 / ((n + 1 : ℕ) : ℝ)) ^ θ :=
            add_le_add hih_main hstep
        _ = M_c * (ω (y 0) (y (n + 2))) ^ θ * ∑ r ∈ Finset.Icc 1 (n + 1), (2 / (r : ℝ)) ^ θ := by
            rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n) (fun r ↦ (2 / (r : ℝ)) ^ θ)]; ring

/-- **Two-path difference multiplicative coarsening**: compares the coarsening remainders
$\Pi_m(A_1; y) - A_{1; y_0, y_m}$ and $\Pi_m(A_2; y) - A_{2; y_0, y_m}$ linearly in the
increment difference $C_\Delta$ and defect difference $K_\Delta$. -/
theorem multiplicative_coarsening_diff {d N : ℕ} {θ B₀ K₀ CΔ KΔ S : ℝ}
    {a b : ℝ} {ω : ℝ → ℝ → ℝ} {A₁ A₂ : ℝ → ℝ → TruncatedTensor d N}
    (hθ : 1 < θ) (hB₀ : 0 ≤ B₀) (hK₀ : 0 ≤ K₀) (hCΔ : 0 ≤ CΔ) (hKΔ : 0 ≤ KΔ) (_hS : 0 ≤ S)
    (hS_bound : ∀ m : ℕ, ∑ r ∈ Finset.Icc 1 m, (2 / (r : ℝ)) ^ θ ≤ S)
    (hω : IsControlOn ω a b)
    (hA₁0 : ∀ s t, A₁ s t 0 = fun _ ↦ 1) (hA₂0 : ∀ s t, A₂ s t 0 = fun _ ↦ 1)
    (hP₁ : ∀ (m : ℕ) (y : ℕ → ℝ), MonotoneOn y (Set.Iic m) → (∀ i ≤ m, y i ∈ Set.Icc a b) →
      ∀ k : Fin (N + 1), ‖tensorRangeProd A₁ y m k‖ ≤ B₀)
    (hP₂ : ∀ (m : ℕ) (y : ℕ → ℝ), MonotoneOn y (Set.Iic m) → (∀ i ≤ m, y i ∈ Set.Icc a b) →
      ∀ k : Fin (N + 1), ‖tensorRangeProd A₂ y m k‖ ≤ B₀)
    (hA_diff : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ∀ k : Fin (N + 1), 1 ≤ k.val →
      ‖(A₁ s t - A₂ s t) k‖ ≤ CΔ)
    (hE₁ : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b → ∀ k : Fin (N + 1), 1 ≤ k.val →
      ‖(tensorMul (A₁ s u) (A₁ u t) - A₁ s t) k‖ ≤ K₀ * (ω s t) ^ θ)
    (hE₂ : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b → ∀ k : Fin (N + 1), 1 ≤ k.val →
      ‖(tensorMul (A₂ s u) (A₂ u t) - A₂ s t) k‖ ≤ K₀ * (ω s t) ^ θ)
    (hE_diff : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b → ∀ k : Fin (N + 1), 1 ≤ k.val →
      ‖((tensorMul (A₁ s u) (A₁ u t) - A₁ s t) -
        (tensorMul (A₂ s u) (A₂ u t) - A₂ s t)) k‖ ≤ KΔ * (ω s t) ^ θ)
    (hsmall : ((N + 1 : ℕ) : ℝ) ^ 2 * (B₀ ^ 2 * KΔ + 4 * B₀ * CΔ * K₀) * S * (ω a b) ^ θ ≤ CΔ) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (y : ℕ → ℝ), MonotoneOn y (Set.Iic m) →
      (∀ i ≤ m, y i ∈ Set.Icc a b) →
      ∀ k : Fin (N + 1), 1 ≤ k.val →
        ‖((tensorRangeProd A₁ y m - A₁ (y 0) (y m)) -
          (tensorRangeProd A₂ y m - A₂ (y 0) (y m))) k‖ ≤
          ((N + 1 : ℕ) : ℝ) ^ 2 * (B₀ ^ 2 * KΔ + 4 * B₀ * CΔ * K₀) * (ω (y 0) (y m)) ^ θ *
            ∑ r ∈ Finset.Icc 1 (m - 1), (2 / (r : ℝ)) ^ θ := by
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  set M_Δ := ((N + 1 : ℕ) : ℝ) ^ 2 * (B₀ ^ 2 * KΔ + 4 * B₀ * CΔ * K₀)
  have hMΔ_nn : 0 ≤ M_Δ := by positivity
  have hD_bound : ∀ (m : ℕ) (y : ℕ → ℝ), MonotoneOn y (Set.Iic m) →
      (∀ i ≤ m, y i ∈ Set.Icc a b) →
      (1 ≤ m → ∀ k : Fin (N + 1), 1 ≤ k.val →
        ‖((tensorRangeProd A₁ y m - A₁ (y 0) (y m)) -
          (tensorRangeProd A₂ y m - A₂ (y 0) (y m))) k‖ ≤
          M_Δ * (ω (y 0) (y m)) ^ θ * ∑ r ∈ Finset.Icc 1 (m - 1), (2 / (r : ℝ)) ^ θ) →
      ∀ k : Fin (N + 1), ‖(tensorRangeProd A₁ y m - tensorRangeProd A₂ y m) k‖ ≤ 2 * CΔ := by
    intro m y hy hmem hdiff k
    by_cases hm0 : m = 0
    · subst hm0; simp [hCΔ]
    by_cases hk : 1 ≤ k.val
    · have h0m : y 0 ≤ y m :=
        hy (Set.mem_Iic.mpr (Nat.zero_le m)) (Set.mem_Iic.mpr le_rfl) (Nat.zero_le m)
      have hω0m_nn := hω.nonneg (hmem 0 (Nat.zero_le m)).1 h0m (hmem m le_rfl).2
      have hω0m_le := hω.mono_Icc le_rfl (hmem 0 (Nat.zero_le m)).1 h0m (hmem m le_rfl).2 le_rfl
      have h1 := hA_diff _ _ (hmem 0 (Nat.zero_le m)).1 h0m (hmem m le_rfl).2 k hk
      have h2 : ‖((tensorRangeProd A₁ y m - A₁ (y 0) (y m)) -
          (tensorRangeProd A₂ y m - A₂ (y 0) (y m))) k‖ ≤ CΔ := by
        refine (hdiff (by omega) k hk).trans ?_
        have hωab_nn : 0 ≤ ω a b := hω0m_nn.trans hω0m_le
        calc M_Δ * (ω (y 0) (y m)) ^ θ * ∑ r ∈ Finset.Icc 1 (m - 1), (2 / (r : ℝ)) ^ θ
            ≤ M_Δ * (ω a b) ^ θ * S :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hω0m_nn hω0m_le hθ_pos.le) hMΔ_nn)
                (hS_bound (m - 1)) (Finset.sum_nonneg fun _ _ ↦ by positivity)
                (mul_nonneg hMΔ_nn (Real.rpow_nonneg hωab_nn _))
          _ = ((N + 1 : ℕ) : ℝ) ^ 2 * (B₀ ^ 2 * KΔ + 4 * B₀ * CΔ * K₀) * S * (ω a b) ^ θ := by
              simp only [M_Δ]; ring
          _ ≤ CΔ := hsmall
      have hdecomp : (tensorRangeProd A₁ y m - tensorRangeProd A₂ y m) k =
          (A₁ (y 0) (y m) - A₂ (y 0) (y m)) k +
          ((tensorRangeProd A₁ y m - A₁ (y 0) (y m)) -
            (tensorRangeProd A₂ y m - A₂ (y 0) (y m))) k := by
        change tensorRangeProd A₁ y m k - tensorRangeProd A₂ y m k =
          (A₁ (y 0) (y m) k - A₂ (y 0) (y m) k) +
          ((tensorRangeProd A₁ y m k - A₁ (y 0) (y m) k) -
            (tensorRangeProd A₂ y m k - A₂ (y 0) (y m) k)); abel
      rw [hdecomp]
      exact (norm_add_le _ _).trans (by linarith)
    · have hk0 : k = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      subst hk0
      change ‖tensorRangeProd A₁ y m 0 - tensorRangeProd A₂ y m 0‖ ≤ 2 * CΔ
      rw [tensorRangeProd_zero_level hA₁0 y m, tensorRangeProd_zero_level hA₂0 y m, sub_self,
        norm_zero]
      linarith
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 y hy hmem k hk
    match m with
    | 0 => omega
    | 1 => simp
    | n + 2 =>
      obtain ⟨j, hj, hj_span⟩ := exists_interior_small_control hω y hy hmem
      let y' : ℕ → ℝ := fun i ↦ y (skipIdx (j + 1) i)
      have hskip_le : ∀ i ≤ n + 1, skipIdx (j + 1) i ≤ n + 2 := fun i hi ↦
        (skipIdx_le_succ (j + 1) i).trans (by omega)
      have hy' : MonotoneOn y' (Set.Iic (n + 1)) := fun i hi l hl hil ↦
        hy (Set.mem_Iic.mpr (hskip_le i (Set.mem_Iic.mp hi)))
          (Set.mem_Iic.mpr (hskip_le l (Set.mem_Iic.mp hl))) (skipIdx_mono (j + 1) hil)
      have hmem' : ∀ i ≤ n + 1, y' i ∈ Set.Icc a b := fun i hi ↦ hmem _ (hskip_le i hi)
      have hih_main := ih (n + 1) (by omega) (by omega) y' hy' hmem' k hk
      have hy'0 : y' 0 = y 0 := by
        change y (skipIdx (j + 1) 0) = y 0
        rw [skipIdx_zero (j + 1) (Nat.succ_pos j)]
      have hy'last : y' (n + 1) = y (n + 2) := by
        change y (skipIdx (j + 1) (n + 1)) = y (n + 2)
        rw [skipIdx_of_ge (by omega : j + 1 ≤ n + 1)]
      rw [hy'0, hy'last] at hih_main
      have hyL : MonotoneOn y (Set.Iic j) := fun r hr s hs hrs ↦
        hy (Set.mem_Iic.mpr (by have := Set.mem_Iic.mp hr; omega))
          (Set.mem_Iic.mpr (by have := Set.mem_Iic.mp hs; omega)) hrs
      have hmemL : ∀ r ≤ j, y r ∈ Set.Icc a b := fun r hr ↦ hmem r (by omega)
      let yR : ℕ → ℝ := fun i ↦ y (j + 2 + i)
      have hyR : MonotoneOn yR (Set.Iic (n - j)) := fun r hr s hs hrs ↦
        hy (Set.mem_Iic.mpr (by have := Set.mem_Iic.mp hr; omega))
          (Set.mem_Iic.mpr (by have := Set.mem_Iic.mp hs; omega)) (by omega)
      have hmemR : ∀ r ≤ n - j, yR r ∈ Set.Icc a b := fun r hr ↦ hmem _ (by omega)
      have hDL : ∀ l : Fin (N + 1),
          ‖(tensorRangeProd A₁ y j - tensorRangeProd A₂ y j) l‖ ≤ 2 * CΔ :=
        hD_bound j y hyL hmemL fun hj1 ↦ ih j (by omega) hj1 y hyL hmemL
      have hDR : ∀ l : Fin (N + 1),
          ‖(tensorRangeProd A₁ yR (n - j) - tensorRangeProd A₂ yR (n - j)) l‖ ≤ 2 * CΔ :=
        hD_bound (n - j) yR hyR hmemR fun hnj1 ↦ ih (n - j) (by omega) hnj1 yR hyR hmemR
      let E₁ : TruncatedTensor d N :=
        tensorMul (A₁ (y j) (y (j + 1))) (A₁ (y (j + 1)) (y (j + 2))) - A₁ (y j) (y (j + 2))
      let E₂ : TruncatedTensor d N :=
        tensorMul (A₂ (y j) (y (j + 1))) (A₂ (y (j + 1)) (y (j + 2))) - A₂ (y j) (y (j + 2))
      have hE₁0 : E₁ 0 = 0 := funext fun w ↦ by
        change tensorMul (A₁ (y j) (y (j + 1))) (A₁ (y (j + 1)) (y (j + 2))) 0 w -
            A₁ (y j) (y (j + 2)) 0 w = 0
        rw [tensorMul_zero_apply, hA₁0, hA₁0, hA₁0, one_mul, sub_self]
      have hE₂0 : E₂ 0 = 0 := funext fun w ↦ by
        change tensorMul (A₂ (y j) (y (j + 1))) (A₂ (y (j + 1)) (y (j + 2))) 0 w -
            A₂ (y j) (y (j + 2)) 0 w = 0
        rw [tensorMul_zero_apply, hA₂0, hA₂0, hA₂0, one_mul, sub_self]
      have hEd0 : (E₁ - E₂) 0 = 0 := by
        change E₁ 0 - E₂ 0 = 0; rw [hE₁0, hE₂0, sub_self]
      have hy0n : y 0 ≤ y (n + 2) :=
        hy (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr le_rfl) (Nat.zero_le _)
      have hyj1 : y j ≤ y (j + 1) :=
        hy (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (Nat.le_succ j)
      have hyj2 : y (j + 1) ≤ y (j + 2) :=
        hy (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (Nat.le_succ (j + 1))
      have hω0n_nn := hω.nonneg (hmem 0 (Nat.zero_le _)).1 hy0n (hmem (n + 2) le_rfl).2
      have hωj_nn := hω.nonneg (hmem j (by omega)).1 (hyj1.trans hyj2) (hmem (j + 2) (by omega)).2
      have hpow_le : (ω (y j) (y (j + 2))) ^ θ ≤
          (2 / ((n + 1 : ℕ) : ℝ)) ^ θ * (ω (y 0) (y (n + 2))) ^ θ := by
        rw [← Real.mul_rpow (by positivity) hω0n_nn]
        exact Real.rpow_le_rpow hωj_nn hj_span hθ_pos.le
      have hE₁_b : ∀ l : Fin (N + 1), 1 ≤ l.val →
          ‖E₁ l‖ ≤ K₀ * ((2 / ((n + 1 : ℕ) : ℝ)) ^ θ * (ω (y 0) (y (n + 2))) ^ θ) := fun l hl ↦
        (hE₁ (y j) (y (j + 1)) (y (j + 2)) (hmem j (by omega)).1
          hyj1 hyj2 (hmem (j + 2) (by omega)).2 l hl).trans (mul_le_mul_of_nonneg_left hpow_le hK₀)
      have hE₂_b : ∀ l : Fin (N + 1), 1 ≤ l.val →
          ‖E₂ l‖ ≤ K₀ * ((2 / ((n + 1 : ℕ) : ℝ)) ^ θ * (ω (y 0) (y (n + 2))) ^ θ) := fun l hl ↦
        (hE₂ (y j) (y (j + 1)) (y (j + 2)) (hmem j (by omega)).1
          hyj1 hyj2 (hmem (j + 2) (by omega)).2 l hl).trans (mul_le_mul_of_nonneg_left hpow_le hK₀)
      have hEd_b : ∀ l : Fin (N + 1), 1 ≤ l.val →
          ‖(E₁ - E₂) l‖ ≤ KΔ * ((2 / ((n + 1 : ℕ) : ℝ)) ^ θ * (ω (y 0) (y (n + 2))) ^ θ) :=
        fun l hl ↦
          (hE_diff (y j) (y (j + 1)) (y (j + 2)) (hmem j (by omega)).1
            hyj1 hyj2 (hmem (j + 2) (by omega)).2 l hl).trans
            (mul_le_mul_of_nonneg_left hpow_le hKΔ)
      have herase : (tensorRangeProd A₁ y (n + 2) - tensorRangeProd A₁ y' (n + 1)) -
            (tensorRangeProd A₂ y (n + 2) - tensorRangeProd A₂ y' (n + 1)) =
          tensorMul (tensorMul (tensorRangeProd A₁ y j - tensorRangeProd A₂ y j) E₁)
            (tensorRangeProd A₁ yR (n - j)) +
          tensorMul (tensorMul (tensorRangeProd A₂ y j) (E₁ - E₂))
            (tensorRangeProd A₁ yR (n - j)) +
          tensorMul (tensorMul (tensorRangeProd A₂ y j) E₂)
            (tensorRangeProd A₁ yR (n - j) - tensorRangeProd A₂ yR (n - j)) := by
        have h1 : tensorRangeProd A₁ y (n + 2) - tensorRangeProd A₁ y' (n + 1) =
            tensorMul (tensorMul (tensorRangeProd A₁ y j) E₁) (tensorRangeProd A₁ yR (n - j)) :=
          tensorRangeProd_sub_erase A₁ y hj
        have h2 : tensorRangeProd A₂ y (n + 2) - tensorRangeProd A₂ y' (n + 1) =
            tensorMul (tensorMul (tensorRangeProd A₂ y j) E₂) (tensorRangeProd A₂ yR (n - j)) :=
          tensorRangeProd_sub_erase A₂ y hj
        rw [h1, h2,
          tensorMul_sub_left (tensorRangeProd A₁ y j) (tensorRangeProd A₂ y j) E₁,
          tensorMul_sub_left _ _ (tensorRangeProd A₁ yR (n - j)),
          tensorMul_sub_right (tensorRangeProd A₂ y j) E₁ E₂,
          tensorMul_sub_left _ _ (tensorRangeProd A₁ yR (n - j)),
          tensorMul_sub_right (tensorMul (tensorRangeProd A₂ y j) E₂)
            (tensorRangeProd A₁ yR (n - j)) (tensorRangeProd A₂ yR (n - j))]
        abel
      have hstep : ‖((tensorRangeProd A₁ y (n + 2) - tensorRangeProd A₁ y' (n + 1)) -
            (tensorRangeProd A₂ y (n + 2) - tensorRangeProd A₂ y' (n + 1))) k‖ ≤
          M_Δ * (ω (y 0) (y (n + 2))) ^ θ * (2 / ((n + 1 : ℕ) : ℝ)) ^ θ := by
        rw [herase]
        have h1 := norm_triple_tensorMul_le (by linarith) (by positivity) hB₀ hDL hE₁0 hE₁_b
          (hP₁ (n - j) yR hyR hmemR) k
        have h2 := norm_triple_tensorMul_le hB₀ (by positivity) hB₀ (hP₂ j y hyL hmemL) hEd0 hEd_b
          (hP₁ (n - j) yR hyR hmemR) k
        have h3 := norm_triple_tensorMul_le hB₀ (by positivity) (by linarith)
          (hP₂ j y hyL hmemL) hE₂0 hE₂_b hDR k
        change ‖tensorMul (tensorMul (tensorRangeProd A₁ y j - tensorRangeProd A₂ y j) E₁)
              (tensorRangeProd A₁ yR (n - j)) k +
            tensorMul (tensorMul (tensorRangeProd A₂ y j) (E₁ - E₂))
              (tensorRangeProd A₁ yR (n - j)) k +
            tensorMul (tensorMul (tensorRangeProd A₂ y j) E₂)
              (tensorRangeProd A₁ yR (n - j) - tensorRangeProd A₂ yR (n - j)) k‖ ≤ _
        refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
        calc _ ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * CΔ) *
              (K₀ * ((2 / ((n + 1 : ℕ) : ℝ)) ^ θ * (ω (y 0) (y (n + 2))) ^ θ)) * B₀ +
              ((N + 1 : ℕ) : ℝ) ^ 2 * B₀ *
              (KΔ * ((2 / ((n + 1 : ℕ) : ℝ)) ^ θ * (ω (y 0) (y (n + 2))) ^ θ)) * B₀ +
              ((N + 1 : ℕ) : ℝ) ^ 2 * B₀ *
              (K₀ * ((2 / ((n + 1 : ℕ) : ℝ)) ^ θ * (ω (y 0) (y (n + 2))) ^ θ)) * (2 * CΔ) := by
              linarith
          _ = M_Δ * (ω (y 0) (y (n + 2))) ^ θ * (2 / ((n + 1 : ℕ) : ℝ)) ^ θ := by
              simp only [M_Δ]; ring
      have hdecomp : ((tensorRangeProd A₁ y (n + 2) - A₁ (y 0) (y (n + 2))) -
            (tensorRangeProd A₂ y (n + 2) - A₂ (y 0) (y (n + 2)))) k =
          ((tensorRangeProd A₁ y' (n + 1) - A₁ (y 0) (y (n + 2))) -
            (tensorRangeProd A₂ y' (n + 1) - A₂ (y 0) (y (n + 2)))) k +
          ((tensorRangeProd A₁ y (n + 2) - tensorRangeProd A₁ y' (n + 1)) -
            (tensorRangeProd A₂ y (n + 2) - tensorRangeProd A₂ y' (n + 1))) k := by
        change (tensorRangeProd A₁ y (n + 2) k - A₁ (y 0) (y (n + 2)) k) -
            (tensorRangeProd A₂ y (n + 2) k - A₂ (y 0) (y (n + 2)) k) =
          ((tensorRangeProd A₁ y' (n + 1) k - A₁ (y 0) (y (n + 2)) k) -
            (tensorRangeProd A₂ y' (n + 1) k - A₂ (y 0) (y (n + 2)) k)) +
          ((tensorRangeProd A₁ y (n + 2) k - tensorRangeProd A₁ y' (n + 1) k) -
            (tensorRangeProd A₂ y (n + 2) k - tensorRangeProd A₂ y' (n + 1) k)); abel
      rw [hdecomp]
      calc ‖_‖ ≤ ‖((tensorRangeProd A₁ y' (n + 1) - A₁ (y 0) (y (n + 2))) -
              (tensorRangeProd A₂ y' (n + 1) - A₂ (y 0) (y (n + 2)))) k‖ +
            ‖((tensorRangeProd A₁ y (n + 2) - tensorRangeProd A₁ y' (n + 1)) -
              (tensorRangeProd A₂ y (n + 2) - tensorRangeProd A₂ y' (n + 1))) k‖ :=
            norm_add_le _ _
        _ ≤ M_Δ * (ω (y 0) (y (n + 2))) ^ θ * (∑ r ∈ Finset.Icc 1 n, (2 / (r : ℝ)) ^ θ) +
            M_Δ * (ω (y 0) (y (n + 2))) ^ θ * (2 / ((n + 1 : ℕ) : ℝ)) ^ θ :=
            add_le_add hih_main hstep
        _ = M_Δ * (ω (y 0) (y (n + 2))) ^ θ * ∑ r ∈ Finset.Icc 1 (n + 1), (2 / (r : ℝ)) ^ θ := by
            rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n) (fun r ↦ (2 / (r : ℝ)) ^ θ)]; ring

end MultiplicativeCoarsening

end ProbabilityTheory
