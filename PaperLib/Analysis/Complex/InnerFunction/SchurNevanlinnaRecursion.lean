module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Finite-Level Schur–Nevanlinna Recursion and Holomorphic Division in $H^\infty_b(B(0, 1))$

This module develops two foundational tools for bounded holomorphic interpolation on the open unit
disk $B(0, 1) \subset \mathbb{C}$ under standard Lean axioms:

1. **Holomorphic division in $H^\infty_b(B(0, 1))$**: pointwise norm-ratio division
   (`PaperLib.Complex.exists_hInfty_div_of_norm_le_mul`) and boundary-unit-modulus maximum-principle
   division (`PaperLib.Complex.norm_le_of_mul_sphere_one_le`).
2. **Finite-level Schur–Nevanlinna recursion**: given a Blaschke sequence $a : \mathbb{N} \to
   B(0, 1)$, functions $G, w \in H^\infty_b(B(0, 1))$ with $\|G\| + \|w\| \le 1$, and a basepoint
   $z_0 \in B(0, 1)$ with $B_0(z_0) \ne 0$ and $w(z_0) \ne 0$, construction of the
   basepoint-normalized Blaschke factors $b_k$, strict Schur parameters $|w_k| < 1$, finite-level
   transfer matrix entries $(A_p, A_q, A_r, A_s)$, and the finite-$N$ forward Schur parametrization
   (`PaperLib.Complex.exists_schurNevanlinna_finite_recursion`).

## Main declarations

- `PaperLib.Complex.exists_hInfty_div_of_norm_le_mul`: bounded holomorphic division under
  $\|F\| \le M\|B\|$.
- `PaperLib.Complex.norm_le_of_mul_sphere_one_le`: maximum modulus bound when $\|B g\| \le M$ and
  $\|B\| = 1$ on $S(0, 1)$.
- `PaperLib.Complex.exists_schurNevanlinna_finite_recursion`: finite-level Schur–Nevanlinna
  transfer matrices, basepoint-normalized Blaschke factors, and forward parametrization.
-/

public section

noncomputable section

open Filter Function Metric Set Topology Complex
open scoped ComplexConjugate

namespace PaperLib.Complex

/-! ### Minimal $2 \times 2$ $J$-contractive matrix helpers -/

section LocalMat2

private structure SMat2 where
  p : ℂ
  q : ℂ
  r : ℂ
  s : ℂ

private def SMat2.one : SMat2 := ⟨1, 0, 0, 1⟩

private def SMat2.J : SMat2 := ⟨1, 0, 0, -1⟩

private def SMat2.smul (c : ℂ) (a : SMat2) : SMat2 := ⟨c * a.p, c * a.q, c * a.r, c * a.s⟩

private def SMat2.mul (a b : SMat2) : SMat2 :=
  ⟨a.p * b.p + a.q * b.r, a.p * b.q + a.q * b.s,
   a.r * b.p + a.s * b.r, a.r * b.q + a.s * b.s⟩

private def SMat2.det (m : SMat2) : ℂ := m.p * m.s - m.q * m.r

private def SMat2.conjTrans (m : SMat2) : SMat2 := ⟨conj m.p, conj m.r, conj m.q, conj m.s⟩

private def SMat2.mobius (m : SMat2) (ω : ℂ) : ℂ := (m.p * ω + m.q) / (m.r * ω + m.s)

private lemma SMat2.ext_iff {a b : SMat2} :
    a = b ↔ a.p = b.p ∧ a.q = b.q ∧ a.r = b.r ∧ a.s = b.s := by cases a; cases b; simp

private lemma SMat2.mul_assoc_m (a b c : SMat2) : (a.mul b).mul c = a.mul (b.mul c) := by
  rw [SMat2.ext_iff]; simp only [SMat2.mul]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

private lemma SMat2.det_mul (a b : SMat2) : (a.mul b).det = a.det * b.det := by
  simp only [SMat2.det, SMat2.mul]; ring

private lemma SMat2.conjTrans_mul (a b : SMat2) :
    (a.mul b).conjTrans = b.conjTrans.mul a.conjTrans := by
  rw [SMat2.ext_iff]; simp only [SMat2.conjTrans, SMat2.mul, map_add, map_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

private def SMat2.IsJUnitary (m : SMat2) : Prop :=
  m.conjTrans.mul (SMat2.J.mul m) = SMat2.J ∧ m.mul (SMat2.J.mul m.conjTrans) = SMat2.J

private def SMat2.IsJContractive (m : SMat2) : Prop :=
  (∀ v₁ v₂ : ℂ, ‖m.p * v₁ + m.q * v₂‖ ^ 2 - ‖m.r * v₁ + m.s * v₂‖ ^ 2 ≤
    ‖v₁‖ ^ 2 - ‖v₂‖ ^ 2) ∧
  (∀ v₁ v₂ : ℂ, ‖conj m.p * v₁ + conj m.r * v₂‖ ^ 2 - ‖conj m.q * v₁ + conj m.s * v₂‖ ^ 2 ≤
    ‖v₁‖ ^ 2 - ‖v₂‖ ^ 2)

private lemma SMat2.isJUnitary_one : SMat2.one.IsJUnitary := by
  refine ⟨?_, ?_⟩ <;> rw [SMat2.ext_iff] <;> simp [SMat2.one, SMat2.J, SMat2.mul, SMat2.conjTrans]

private lemma SMat2.isJUnitary_mul {a b : SMat2} (ha : a.IsJUnitary) (hb : b.IsJUnitary) :
    (a.mul b).IsJUnitary := by
  refine ⟨?_, ?_⟩
  · calc (a.mul b).conjTrans.mul (SMat2.J.mul (a.mul b))
        = b.conjTrans.mul ((a.conjTrans.mul (SMat2.J.mul a)).mul b) := by
            rw [SMat2.conjTrans_mul]; simp only [SMat2.mul_assoc_m]
      _ = b.conjTrans.mul (SMat2.J.mul b) := by rw [ha.1]
      _ = SMat2.J := hb.1
  · calc (a.mul b).mul (SMat2.J.mul (a.mul b).conjTrans)
        = a.mul ((b.mul (SMat2.J.mul b.conjTrans)).mul a.conjTrans) := by
            rw [SMat2.conjTrans_mul]; simp only [SMat2.mul_assoc_m]
      _ = a.mul (SMat2.J.mul a.conjTrans) := by rw [hb.2]
      _ = SMat2.J := ha.2

private lemma SMat2.isJContractive_one : SMat2.one.IsJContractive := by
  refine ⟨fun v₁ v₂ ↦ ?_, fun v₁ v₂ ↦ ?_⟩ <;> simp [SMat2.one]

private lemma SMat2.isJContractive_mul {a b : SMat2}
    (ha : a.IsJContractive) (hb : b.IsJContractive) : (a.mul b).IsJContractive := by
  refine ⟨fun v₁ v₂ ↦ ?_, fun v₁ v₂ ↦ ?_⟩
  · have h1 := ha.1 (b.p * v₁ + b.q * v₂) (b.r * v₁ + b.s * v₂)
    have h2 := hb.1 v₁ v₂
    have hp : (a.mul b).p * v₁ + (a.mul b).q * v₂ =
        a.p * (b.p * v₁ + b.q * v₂) + a.q * (b.r * v₁ + b.s * v₂) := by simp only [SMat2.mul]; ring
    have hr : (a.mul b).r * v₁ + (a.mul b).s * v₂ =
        a.r * (b.p * v₁ + b.q * v₂) + a.s * (b.r * v₁ + b.s * v₂) := by simp only [SMat2.mul]; ring
    rw [hp, hr]; linarith
  · have h1 := hb.2 (conj a.p * v₁ + conj a.r * v₂) (conj a.q * v₁ + conj a.s * v₂)
    have h2 := ha.2 v₁ v₂
    have hp : conj (a.mul b).p * v₁ + conj (a.mul b).r * v₂ =
        conj b.p * (conj a.p * v₁ + conj a.r * v₂) +
          conj b.r * (conj a.q * v₁ + conj a.s * v₂) := by
      simp only [SMat2.mul, map_add, map_mul]; ring
    have hq : conj (a.mul b).q * v₁ + conj (a.mul b).s * v₂ =
        conj b.q * (conj a.p * v₁ + conj a.r * v₂) +
          conj b.s * (conj a.q * v₁ + conj a.s * v₂) := by
      simp only [SMat2.mul, map_add, map_mul]; ring
    rw [hp, hq]; linarith

private lemma complex_norm_sq_eq_conj_mul (z : ℂ) : (‖z‖ ^ 2 : ℂ) = conj z * z := by
  rw [Complex.conj_mul']

private lemma SMat2.IsJUnitary.quad_eq {m : SMat2} (hm : m.IsJUnitary) (v₁ v₂ : ℂ) :
    ‖m.p * v₁ + m.q * v₂‖ ^ 2 - ‖m.r * v₁ + m.s * v₂‖ ^ 2 = ‖v₁‖ ^ 2 - ‖v₂‖ ^ 2 := by
  rcases SMat2.ext_iff.mp hm.1 with ⟨h11, h12, h21, h22⟩
  simp only [SMat2.conjTrans, SMat2.J, SMat2.mul] at h11 h12 h21 h22
  apply Complex.ofReal_injective; push_cast
  simp only [complex_norm_sq_eq_conj_mul, map_add, map_mul]
  linear_combination (conj v₁ * v₁) * h11 + (conj v₁ * v₂) * h12 +
    (conj v₂ * v₁) * h21 + (conj v₂ * v₂) * h22

private lemma SMat2.IsJUnitary.quad_conj_eq {m : SMat2} (hm : m.IsJUnitary) (v₁ v₂ : ℂ) :
    ‖conj m.p * v₁ + conj m.r * v₂‖ ^ 2 - ‖conj m.q * v₁ + conj m.s * v₂‖ ^ 2 =
      ‖v₁‖ ^ 2 - ‖v₂‖ ^ 2 := by
  rcases SMat2.ext_iff.mp hm.2 with ⟨h11, h12, h21, h22⟩
  simp only [SMat2.conjTrans, SMat2.J, SMat2.mul] at h11 h12 h21 h22
  apply Complex.ofReal_injective; push_cast
  simp only [complex_norm_sq_eq_conj_mul, map_add, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  linear_combination (conj v₁ * v₁) * h11 + (conj v₁ * v₂) * h12 +
    (conj v₂ * v₁) * h21 + (conj v₂ * v₂) * h22

private lemma SMat2.IsJUnitary.isJContractive {m : SMat2} (hm : m.IsJUnitary) :
    m.IsJContractive :=
  ⟨fun v₁ v₂ ↦ (hm.quad_eq v₁ v₂).le, fun v₁ v₂ ↦ (hm.quad_conj_eq v₁ v₂).le⟩

private lemma SMat2.IsJContractive.den_ne_zero {m : SMat2} (hm : m.IsJContractive)
    {ω : ℂ} (hω : ‖ω‖ ≤ 1) : m.r * ω + m.s ≠ 0 := by
  have hsr : 1 ≤ ‖m.s‖ ^ 2 - ‖m.r‖ ^ 2 := by
    have h := hm.2 0 1
    simp only [mul_zero, zero_add, mul_one, norm_conj, norm_zero, norm_one] at h; linarith
  have hlt : ‖m.r‖ < ‖m.s‖ := by nlinarith [norm_nonneg m.r, norm_nonneg m.s]
  intro h0
  have hle : ‖m.s‖ ≤ ‖m.r‖ := by
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg m.r) hω
  linarith

private lemma SMat2.IsJUnitary.norm_mobius_eq_one {m : SMat2} (hm : m.IsJUnitary)
    {ω : ℂ} (hω : ‖ω‖ = 1) : ‖m.mobius ω‖ = 1 := by
  have hden : 0 < ‖m.r * ω + m.s‖ := norm_pos_iff.mpr (hm.isJContractive.den_ne_zero hω.le)
  have hq := hm.quad_eq ω 1
  simp only [mul_one, hω, norm_one, one_pow, sub_self] at hq
  have heq : ‖m.p * ω + m.q‖ = ‖m.r * ω + m.s‖ := by
    nlinarith [norm_nonneg (m.p * ω + m.q), hden]
  rw [SMat2.mobius, norm_div, heq, div_self hden.ne']

private lemma SMat2.mobius_mul {a b : SMat2} {ω : ℂ} (hb : b.r * ω + b.s ≠ 0) :
    (a.mul b).mobius ω = a.mobius (b.mobius ω) := by
  simp only [SMat2.mobius, SMat2.mul]
  by_cases ha : a.r * ((b.p * ω + b.q) / (b.r * ω + b.s)) + a.s = 0
  · have hden0 : (a.r * b.p + a.s * b.r) * ω + (a.r * b.q + a.s * b.s) = 0 := by
      have h1 := congrArg (· * (b.r * ω + b.s)) ha
      simp only [zero_mul] at h1
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hb] at h1
      linear_combination h1
    rw [ha, hden0, div_zero, div_zero]
  · field_simp [hb, ha]; ring

private lemma SMat2.mobius_sub {m : SMat2} {ω₁ ω₂ : ℂ}
    (h₁ : m.r * ω₁ + m.s ≠ 0) (h₂ : m.r * ω₂ + m.s ≠ 0) :
    m.mobius ω₁ - m.mobius ω₂ =
      m.det * (ω₁ - ω₂) / ((m.r * ω₁ + m.s) * (m.r * ω₂ + m.s)) := by
  simp only [SMat2.mobius, SMat2.det]; rw [div_sub_div _ _ h₁ h₂]; congr 1; ring

end LocalMat2

/-! ### Bounded holomorphic division in $H^\infty_b(B(0, 1))$ -/

section Division

/-- If $F, B : \mathbb{C} \to \mathbb{C}$ are holomorphic on $B(0, 1)$, $B$ does not vanish at
some $z_0 \in B(0, 1)$, and $\|F(z)\| \le M \|B(z)\|$ on $B(0, 1)$ with $M \ge 0$, then there
exists $h \in H^\infty_b(B(0, 1))$ with $\|h\| \le M$ and $F = B h$ on $B(0, 1)$. -/
theorem exists_hInfty_div_of_norm_le_mul {F B : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hB : DifferentiableOn ℂ B (ball (0 : ℂ) 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hBz₀ : B z₀ ≠ 0)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ M * ‖B z‖) :
    ∃ h : HInftyBanachAlg (ball (0 : ℂ) 1), ‖h‖ ≤ M ∧
      ∀ z : ball (0 : ℂ) 1, F z.val = B z.val * h.val z := by
  classical
  by_cases hF0 : ∀ z ∈ ball (0 : ℂ) 1, F z = 0
  · exact ⟨0, by simpa using hM, fun z ↦ by simp [hF0 z.val z.property]⟩
  · push Not at hF0; obtain ⟨z₁, hz₁, hFz₁⟩ := hF0
    have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) := hF.analyticOnNhd isOpen_ball
    have hB_an : AnalyticOnNhd ℂ B (ball (0 : ℂ) 1) := hB.analyticOnNhd isOpen_ball
    have hloc : ∀ z ∈ ball (0 : ℂ) 1, ∃ q : ℂ → ℂ, AnalyticAt ℂ q z ∧
        ∀ᶠ w in 𝓝[≠] z, B w ≠ 0 ∧ F w / B w = q w := by
      intro z hz
      have hB_nev : ¬ ∀ᶠ w in 𝓝 z, B w = 0 := fun hev ↦
        hBz₀ (hB_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball (0 : ℂ) 1).isPreconnected hz hev hz₀)
      have hF_nev : ¬ ∀ᶠ w in 𝓝 z, F w = 0 := fun hev ↦
        hFz₁ (hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball (0 : ℂ) 1).isPreconnected hz hev hz₁)
      obtain ⟨m, gB, hgB_an, hgB_ne, hgB_ev⟩ :=
        (hB_an z hz).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hB_nev
      obtain ⟨n, gF, hgF_an, hgF_ne, hgF_ev⟩ :=
        (hF_an z hz).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hF_nev
      have hmn : m ≤ n := by
        by_contra hlt; push Not at hlt
        have hpos : 0 < m - n := Nat.sub_pos_of_lt hlt
        have hev_le : ∀ᶠ w in 𝓝[≠] z, ‖gF w‖ ≤ M * ‖w - z‖ ^ (m - n) * ‖gB w‖ := by
          filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz),
            nhdsWithin_le_nhds hgF_ev, nhdsWithin_le_nhds hgB_ev, self_mem_nhdsWithin]
            with w hw hFw hBw hne
          have hsub : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
          have h1 := hbd w hw
          rw [hFw, hBw, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_pow, norm_pow,
            show ‖w - z‖ ^ m = ‖w - z‖ ^ n * ‖w - z‖ ^ (m - n) by
              rw [← pow_add, Nat.add_sub_cancel' hlt.le]] at h1
          exact le_of_mul_le_mul_left (by linarith) (pow_pos hsub n)
        have hlimR : Tendsto (fun w ↦ M * ‖w - z‖ ^ (m - n) * ‖gB w‖) (𝓝[≠] z) (𝓝 0) := by
          have h1 : Tendsto (fun w : ℂ ↦ ‖w - z‖ ^ (m - n)) (𝓝[≠] z) (𝓝 0) := by
            have hc : Continuous (fun w : ℂ ↦ ‖w - z‖ ^ (m - n)) := by fun_prop
            have h0 := (hc.tendsto z).mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
            simpa [zero_pow hpos.ne'] using h0
          simpa using ((tendsto_const_nhds (x := M)).mul h1).mul
            (hgB_an.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds)
        have hle0 := le_of_tendsto_of_tendsto
          (hgF_an.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds) hlimR hev_le
        exact hgF_ne (norm_le_zero_iff.mp hle0)
      refine ⟨fun w ↦ (w - z) ^ (n - m) * (gF w / gB w),
        ((analyticAt_id.sub analyticAt_const).pow (n - m)).mul (hgF_an.div hgB_an hgB_ne), ?_⟩
      filter_upwards [nhdsWithin_le_nhds hgF_ev, nhdsWithin_le_nhds hgB_ev,
        nhdsWithin_le_nhds (hgB_an.continuousAt.eventually_ne hgB_ne), self_mem_nhdsWithin]
        with w hFw hBw hgBw hne
      have hwz : w - z ≠ 0 := sub_ne_zero.mpr hne
      refine ⟨by rw [hBw, smul_eq_mul]; exact mul_ne_zero (pow_ne_zero m hwz) hgBw, ?_⟩
      rw [hFw, hBw, smul_eq_mul, smul_eq_mul,
        show (w - z) ^ n = (w - z) ^ m * (w - z) ^ (n - m) by
          rw [← pow_add, Nat.add_sub_cancel' hmn]]
      field_simp [pow_ne_zero m hwz, hgBw]
    let H : ℂ → ℂ := fun w ↦
      if B w ≠ 0 then F w / B w
      else if hw : w ∈ ball (0 : ℂ) 1 then (hloc w hw).choose w else 0
    have hH_of_ne : ∀ w, B w ≠ 0 → H w = F w / B w := fun w hBw ↦ by
      dsimp only [H]; exact ite_eq_left_iff.mpr fun h ↦ absurd hBw h
    have hH_loc : ∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1), H =ᶠ[𝓝 z] (hloc z hz).choose := by
      intro z hz
      set q := (hloc z hz).choose
      have hq_an := (hloc z hz).choose_spec.1
      have hq_ev := (hloc z hz).choose_spec.2
      filter_upwards [eventually_nhdsWithin_iff.mp hq_ev] with w hw
      by_cases hwz : w = z
      · subst hwz
        by_cases hBz : B w ≠ 0
        · rw [hH_of_ne w hBz]
          have hlim1 : Tendsto (fun y ↦ F y / B y) (𝓝[≠] w) (𝓝 (F w / B w)) :=
            (((hF_an w hz).continuousAt.div
              (hB_an w hz).continuousAt hBz).tendsto).mono_left nhdsWithin_le_nhds
          have hlim2 : Tendsto q (𝓝[≠] w) (𝓝 (q w)) :=
            hq_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          exact tendsto_nhds_unique hlim1 (hlim2.congr' (hq_ev.mono fun y hy ↦ hy.2.symm))
        · dsimp only [H]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hBz, dite_eq_left hz]
      · have h1 := hw hwz; rw [hH_of_ne w h1.1, h1.2]
    have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) 1) := fun z hz ↦
      ((hloc z hz).choose_spec.1.congr (hH_loc z hz).symm).differentiableAt.differentiableWithinAt
    have hH_mul : ∀ z ∈ ball (0 : ℂ) 1, F z = B z * H z := fun z hz ↦ by
      have hlimL : Tendsto F (𝓝[≠] z) (𝓝 (F z)) :=
        (hF_an z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlimR : Tendsto (fun w ↦ B w * H w) (𝓝[≠] z) (𝓝 (B z * H z)) :=
        ((hB_an z hz).continuousAt.mul
          (((hloc z hz).choose_spec.1.congr (hH_loc z hz).symm).continuousAt)).tendsto.mono_left
            nhdsWithin_le_nhds
      refine tendsto_nhds_unique hlimL (hlimR.congr' ?_)
      filter_upwards [(hloc z hz).choose_spec.2] with w hw
      rw [hH_of_ne w hw.1, mul_div_cancel₀ _ hw.1]
    have hH_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖H z‖ ≤ M := fun z hz ↦ by
      have hlim : Tendsto (fun w ↦ ‖H w‖) (𝓝[≠] z) (𝓝 ‖H z‖) :=
        (((hloc z hz).choose_spec.1.congr
          (hH_loc z hz).symm).continuousAt.norm.tendsto).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [(hloc z hz).choose_spec.2,
        nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)] with w hw hwb
      rw [hH_of_ne w hw.1, norm_div, div_le_iff₀ (norm_pos_iff.mpr hw.1)]; exact hbd w hwb
    let hbh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) H := ⟨hH_diff, M, hM, hH_bd⟩
    exact ⟨toHInftyBanachAlg hbh,
        (BoundedContinuousFunction.norm_le hM).mpr fun z ↦ hH_bd z.val z.property,
      fun z ↦ hH_mul z.val z.property⟩

/-- Maximum-modulus division principle: if $B$ is continuous on $\overline{B}(0, 1)$ with
$\|B(\zeta)\| = 1$ on $S(0, 1)$ and $g$ is holomorphic on $B(0, 1)$ with $\|B(z) g(z)\| \le M$ on
$B(0, 1)$, then $\|g(z)\| \le M$ on $B(0, 1)$. -/
theorem norm_le_of_mul_sphere_one_le {B g : ℂ → ℂ}
    (hB_cont : ContinuousOn B (closedBall (0 : ℂ) 1))
    (hB_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖B ζ‖ = 1)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {M : ℝ} (hmul : ∀ z ∈ ball (0 : ℂ) 1, ‖B z * g z‖ ≤ M) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hunif := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hB_cont)
  suffices hε : ∀ ε ∈ Ioo (0 : ℝ) 1, ‖g z‖ ≤ M / (1 - ε) by
    have hlim : Tendsto (fun ε : ℝ ↦ M / (1 - ε)) (𝓝[>] 0) (𝓝 M) := by
      have h1 : Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝[>] 0) (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
      have h2 : Tendsto (fun ε : ℝ ↦ M / (1 - ε)) (𝓝[>] 0) (𝓝 (M / (1 - 0))) :=
        tendsto_const_nhds.div h1 (by norm_num)
      simpa using h2
    exact ge_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε h; exact hε ε h)
  intro ε ⟨hε0, hε1⟩
  obtain ⟨δ, hδ0, hδ⟩ := hunif ε hε0
  set r : ℝ := max ((‖z‖ + 1) / 2) (1 - δ / 2)
  have hr_gt : ‖z‖ < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr_pos : 0 < r := (norm_nonneg z).trans_lt hr_gt
  have hr_lt : r < 1 := max_lt (by linarith) (by linarith)
  have hdiff : DiffContOnCl ℂ g (ball (0 : ℂ) r) :=
    ⟨hg_diff.mono (ball_subset_ball hr_lt.le),
      hg_diff.continuousOn.mono
        (by rw [closure_ball _ hr_pos.ne']; exact closedBall_subset_ball hr_lt)⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff (fun w hw ↦ ?_)
    (by rw [closure_ball _ hr_pos.ne', mem_closedBall_zero_iff]; exact hr_gt.le)
  rw [frontier_ball (0 : ℂ) hr_pos.ne', mem_sphere_zero_iff_norm] at hw
  have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw; linarith
  let u : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) * w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hdist : dist w u < δ := by
    rw [dist_eq_norm]
    have hwu : w - u = (((r - 1 : ℝ) : ℂ)) * u := by
      dsimp only [u]
      have hrw : (r : ℂ) * ((‖w‖⁻¹ : ℝ) : ℂ) = 1 := by
        rw [hw, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one]
      calc w - ((‖w‖⁻¹ : ℝ) : ℂ) * w = (1 - ((‖w‖⁻¹ : ℝ) : ℂ)) * w := by ring
        _ = (r : ℂ) * ((‖w‖⁻¹ : ℝ) : ℂ) * w - ((‖w‖⁻¹ : ℝ) : ℂ) * w := by rw [hrw, one_mul]; ring
        _ = (((r - 1 : ℝ) : ℂ)) * (((‖w‖⁻¹ : ℝ) : ℂ) * w) := by push_cast; ring
    rw [hwu, norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hr_lt)]
    linarith [le_max_right ((‖z‖ + 1) / 2) (1 - δ / 2)]
  have hB_diff := hδ w (mem_closedBall_zero_iff.mpr (hw.trans_le hr_lt.le))
    u (mem_closedBall_zero_iff.mpr hu_norm.le) hdist
  rw [dist_eq_norm] at hB_diff
  have hB_ge : 1 - ε ≤ ‖B w‖ := by
    have htri := norm_sub_norm_le (B u) (B w)
    rw [hB_sph u (mem_sphere_zero_iff_norm.mpr hu_norm), norm_sub_rev] at htri; linarith
  have hmul_w := hmul w (by rw [mem_ball_zero_iff, hw]; exact hr_lt)
  rw [norm_mul] at hmul_w; rw [le_div_iff₀ (sub_pos.mpr hε1)]
  calc ‖g w‖ * (1 - ε) ≤ ‖g w‖ * ‖B w‖ := mul_le_mul_of_nonneg_left hB_ge (norm_nonneg _)
    _ = ‖B w‖ * ‖g w‖ := mul_comm _ _
    _ ≤ M := hmul_w

end Division

/-! ### Basepoint-normalized Blaschke factors and finite-$N$ Schur–Nevanlinna recursion -/

section FiniteSchurRecursion

private def schurDomain (a : ℕ → ℂ) : Set ℂ :=
  {w : ℂ | ∀ ζ ∈ closure (Set.range a), conj ζ * w ≠ 1}

private lemma isOpen_schurDomain {a : ℕ → ℂ} (ha : IsBlaschkeSeq a) : IsOpen (schurDomain a) := by
  set K := closure (Set.range a)
  have hK_sub : K ⊆ closedBall (0 : ℂ) 1 :=
    closure_minimal (Set.range_subset_iff.mpr fun k ↦ ball_subset_closedBall (ha.1 k))
      isClosed_closedBall
  have hK_comp := IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) isClosed_closure hK_sub
  rw [Metric.isOpen_iff]; intro w₀ hw₀
  have hg_cont : ContinuousOn (fun ζ : ℂ ↦ ‖1 - conj ζ * w₀‖) K :=
    (continuous_const.sub (continuous_conj.mul continuous_const)).norm.continuousOn
  obtain ⟨ζ₀, hζ₀K, hmin⟩ := hK_comp.exists_isMinOn ⟨a 0, subset_closure ⟨0, rfl⟩⟩ hg_cont
  set m : ℝ := ‖1 - conj ζ₀ * w₀‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (sub_ne_zero.mpr (hw₀ ζ₀ hζ₀K).symm)
  refine ⟨m / 2, half_pos hm_pos, fun w hw ζ hζK h_eq ↦ ?_⟩
  have hdiff : ‖(1 - conj ζ * w₀) - (1 - conj ζ * w)‖ < m / 2 := by
    rw [show (1 - conj ζ * w₀) - (1 - conj ζ * w) = conj ζ * (w - w₀) by ring, norm_mul, norm_conj]
    calc ‖ζ‖ * ‖w - w₀‖ ≤ 1 * ‖w - w₀‖ :=
          mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp (hK_sub hζK)) (norm_nonneg _)
      _ = dist w w₀ := by rw [one_mul, dist_eq_norm]
      _ < m / 2 := mem_ball.mp hw
  have hm_le : m ≤ ‖1 - conj ζ * w₀‖ := hmin hζK
  rw [h_eq, sub_self, sub_zero] at hdiff; linarith

private lemma ball_union_sdiff_subset_schurDomain {a : ℕ → ℂ} (ha : IsBlaschkeSeq a) :
    ball (0 : ℂ) 1 ∪ (sphere (0 : ℂ) 1 \ closure (Set.range a)) ⊆ schurDomain a := by
  have hK_sub : closure (Set.range a) ⊆ closedBall (0 : ℂ) 1 :=
    closure_minimal (Set.range_subset_iff.mpr fun k ↦ ball_subset_closedBall (ha.1 k))
      isClosed_closedBall
  refine union_subset (fun w hw ζ hζK h_eq ↦ ?_) (fun w hw ζ hζK h_eq ↦ ?_)
  · have hprod : ‖conj ζ * w‖ < 1 := by
      rw [norm_mul, norm_conj]
      exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp (hK_sub hζK))
        (norm_nonneg w)).trans_lt (by simpa using mem_ball_zero_iff.mp hw)
    rw [h_eq, norm_one] at hprod; exact lt_irrefl 1 hprod
  · have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw.1
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
    have hw1 : conj w * w = 1 := by rw [Complex.conj_mul', hw_norm, Complex.ofReal_one, one_pow]
    exact hw.2 ((starRingEnd ℂ).injective (mul_right_cancel₀ hw_ne (h_eq.trans hw1.symm)) ▸ hζK)

private def baseRho (a : ℕ → ℂ) (z₀ : ℂ) (k : ℕ) : ℝ := TauCeti.pseudoHyperbolicExpr z₀ (a k)

private def basePhase (a : ℕ → ℂ) (z₀ : ℂ) (k : ℕ) : ℂ :=
  (baseRho a z₀ k : ℂ) / normalizedBlaschkeFactor (a k) z₀

private def baseFactor (a : ℕ → ℂ) (z₀ : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  basePhase a z₀ k * normalizedBlaschkeFactor (a k) z

private def baseProd (a : ℕ → ℂ) (z₀ : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.range N, baseFactor a z₀ k z

private lemma baseRho_pos_lt_one {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {z₀ : ball (0 : ℂ) 1} (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0) (k : ℕ) :
    0 < baseRho a z₀.val k ∧ baseRho a z₀.val k < 1 := by
  have hne : z₀.val ≠ a k := fun h ↦
    hB_z₀ ((coe_blaschkeSeqHInfty_eq_zero_iff 1 ha z₀).mpr ⟨k, h⟩)
  refine ⟨?_, TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
    (mem_ball_zero_iff.mp z₀.property) (mem_ball_zero_iff.mp (ha.1 k))⟩
  rw [baseRho, TauCeti.pseudoHyperbolicExpr_def, norm_div]
  exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp z₀.property).le (mem_ball_zero_iff.mp (ha.1 k)))

private lemma norm_basePhase {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {z₀ : ball (0 : ℂ) 1} (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0) (k : ℕ) :
    ‖basePhase a z₀.val k‖ = 1 := by
  have hpos := (baseRho_pos_lt_one ha hB_z₀ k).1
  rw [basePhase, norm_div, Complex.norm_of_nonneg hpos.le,
    norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr]
  exact div_self hpos.ne'

private lemma baseFactor_z₀ {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {z₀ : ball (0 : ℂ) 1} (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0) (k : ℕ) :
    baseFactor a z₀.val k z₀.val = (baseRho a z₀.val k : ℂ) := by
  have hne : normalizedBlaschkeFactor (a k) z₀.val ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr]
    exact (baseRho_pos_lt_one ha hB_z₀ k).1.ne'
  rw [baseFactor, basePhase, div_mul_cancel₀ _ hne]

private lemma norm_baseFactor {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {z₀ : ball (0 : ℂ) 1} (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0) (k : ℕ) (z : ℂ) :
    ‖baseFactor a z₀.val k z‖ = TauCeti.pseudoHyperbolicExpr z (a k) := by
  rw [baseFactor, norm_mul, norm_basePhase ha hB_z₀ k, one_mul,
    norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr]

private lemma baseFactor_self (a : ℕ → ℂ) (z₀ : ℂ) (k : ℕ) : baseFactor a z₀ k (a k) = 0 := by
  rw [baseFactor]; by_cases h0 : a k = 0
  · simp [h0, normalizedBlaschkeFactor_zero]
  · simp [normalizedBlaschkeFactor_def, h0]

private lemma norm_baseFactor_eq_one_of_mem_sphere {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {z₀ : ball (0 : ℂ) 1} (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0) (k : ℕ)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) : ‖baseFactor a z₀.val k ζ‖ = 1 := by
  rw [baseFactor, norm_mul, norm_basePhase ha hB_z₀ k, one_mul,
    norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one (mem_ball_zero_iff.mp (ha.1 k))
      (mem_sphere_zero_iff_norm.mp hζ)]

private lemma norm_baseFactor_le_one_of_mem_closedBall {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {z₀ : ball (0 : ℂ) 1} (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0) (k : ℕ)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ‖baseFactor a z₀.val k z‖ ≤ 1 := by
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
  · rw [norm_baseFactor ha hB_z₀ k]
    exact (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hlt
      (mem_ball_zero_iff.mp (ha.1 k))).le
  · exact (norm_baseFactor_eq_one_of_mem_sphere ha hB_z₀ k (mem_sphere_zero_iff_norm.mpr heq)).le

private lemma differentiableOn_baseFactor (a : ℕ → ℂ) (z₀ : ℂ) (k : ℕ) {U : Set ℂ}
    (hU : ∀ w ∈ U, conj (a k) * w ≠ 1) : DifferentiableOn ℂ (baseFactor a z₀ k) U := by
  refine (differentiableOn_const _).mul ?_
  by_cases ha0 : a k = 0
  · rw [show normalizedBlaschkeFactor (a k) = id from funext fun z ↦ by
      simp [normalizedBlaschkeFactor_def, ha0]]
    exact differentiableOn_id
  · rw [show normalizedBlaschkeFactor (a k) =
        fun z ↦ (conj (a k) / (‖a k‖ : ℂ)) * ((a k - z) / (1 - conj (a k) * z)) from
      funext fun z ↦ by
        rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha0]]
    exact (differentiableOn_const _).mul (((differentiableOn_const _).sub differentiableOn_id).div
      ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
      fun w hw ↦ sub_ne_zero.mpr (hU w hw).symm)

private lemma continuousOn_baseFactor_closedBall {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    (z₀ : ℂ) (k : ℕ) : ContinuousOn (baseFactor a z₀ k) (closedBall (0 : ℂ) 1) :=
  (differentiableOn_baseFactor a z₀ k fun _ hw ↦ (sub_ne_zero.mp
    (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp hw) (mem_ball_zero_iff.mp (ha.1 k)))).symm).continuousOn

private lemma differentiableOn_baseFactor_schurDomain (a : ℕ → ℂ) (z₀ : ℂ) (k : ℕ) :
    DifferentiableOn ℂ (baseFactor a z₀ k) (schurDomain a) :=
  differentiableOn_baseFactor a z₀ k fun _ hw ↦ hw (a k) (subset_closure ⟨k, rfl⟩)

private lemma hInfty_div_baseFactor {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {z₀ : ball (0 : ℂ) 1} (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0) (k : ℕ)
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_le : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ 1) (hφ_zero : φ (a k) = 0) :
    ∃ g : HInftyBanachAlg (ball (0 : ℂ) 1), ‖g‖ ≤ 1 ∧
      ∀ z : ball (0 : ℂ) 1, φ z.val = baseFactor a z₀.val k z.val * g.val z := by
  let c : ℂ → ℂ := fun z ↦
    if a k = 0 then basePhase a z₀.val k
    else -(basePhase a z₀.val k * (conj (a k) / (‖a k‖ : ℂ))) / (1 - conj (a k) * z)
  have hc_ne : ∀ z ∈ ball (0 : ℂ) 1, c z ≠ 0 := fun z hz ↦ by
    dsimp only [c]
    have hph : basePhase a z₀.val k ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_basePhase ha hB_z₀ k]; exact one_ne_zero)
    split_ifs with ha0
    · exact hph
    · exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hph (div_ne_zero (star_ne_zero.mpr ha0)
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)))))
        (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp hz).le (mem_ball_zero_iff.mp (ha.1 k)))
  have hc_diff : DifferentiableOn ℂ c (ball (0 : ℂ) 1) := by
    dsimp only [c]; split_ifs with ha0
    · exact differentiableOn_const _
    · exact (differentiableOn_const _).div
        ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
        fun z hz ↦ TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp hz).le (mem_ball_zero_iff.mp (ha.1 k))
  have hb_eq : ∀ z, baseFactor a z₀.val k z = (z - a k) * c z := fun z ↦ by
    dsimp only [c]; rw [baseFactor, normalizedBlaschkeFactor_def]; split_ifs with ha0
    · simp [ha0]; ring
    · ring
  let gFun : ℂ → ℂ := fun z ↦ dslope φ (a k) z / c z
  have hg_diff : DifferentiableOn ℂ gFun (ball (0 : ℂ) 1) :=
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (ha.1 k))).mpr hφ_diff).div
      hc_diff hc_ne
  have hg_mul : ∀ z ∈ ball (0 : ℂ) 1, baseFactor a z₀.val k z * gFun z = φ z := fun z hz ↦ by
    rw [hb_eq z, show (z - a k) * c z * (dslope φ (a k) z / c z) =
        (z - a k) * dslope φ (a k) z by field_simp [hc_ne z hz]]
    simpa [hφ_zero] using sub_smul_dslope φ (a k) z
  have hg_le : ∀ z ∈ ball (0 : ℂ) 1, ‖gFun z‖ ≤ 1 :=
    norm_le_of_mul_sphere_one_le (continuousOn_baseFactor_closedBall ha z₀.val k)
      (fun ζ hζ ↦ norm_baseFactor_eq_one_of_mem_sphere ha hB_z₀ k hζ)
      hg_diff (fun z hz ↦ by rw [hg_mul z hz]; exact hφ_le z hz)
  exact ⟨toHInftyBanachAlg ⟨hg_diff, 1, zero_le_one, hg_le⟩,
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ hg_le z.val z.property,
    fun z ↦ (hg_mul z.val z.property).symm⟩

private lemma one_sub_norm_le_mul_one_sub_baseRho_sq {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {z₀ : ball (0 : ℂ) 1} (k : ℕ) :
    1 - ‖a k‖ ≤ (4 / (1 - ‖z₀.val‖ ^ 2)) * (1 - baseRho a z₀.val k ^ 2) := by
  have hz₀ : ‖z₀.val‖ < 1 := mem_ball_zero_iff.mp z₀.property
  have hak : ‖a k‖ < 1 := mem_ball_zero_iff.mp (ha.1 k)
  have hpos : 0 < 1 - ‖z₀.val‖ ^ 2 := by nlinarith [norm_nonneg z₀.val]
  have hden_pos : 0 < ‖1 - conj (a k) * z₀.val‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz₀.le hak
  have hid : 1 - baseRho a z₀.val k ^ 2 =
      ((1 - ‖z₀.val‖ ^ 2) * (1 - ‖a k‖ ^ 2)) / ‖1 - conj (a k) * z₀.val‖ ^ 2 := by
    rw [baseRho, TauCeti.pseudoHyperbolicExpr_def, norm_div, div_pow,
      one_sub_div (sq_pos_of_pos hden_pos).ne']
    congr 1; apply Complex.ofReal_injective; push_cast
    simp only [complex_norm_sq_eq_conj_mul, map_sub, map_one, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  rw [hid]
  have hden_le : ‖1 - conj (a k) * z₀.val‖ ≤ 2 := by
    calc ‖1 - conj (a k) * z₀.val‖ ≤ ‖(1 : ℂ)‖ + ‖conj (a k) * z₀.val‖ := norm_sub_le _ _
      _ = 1 + ‖a k‖ * ‖z₀.val‖ := by rw [norm_one, norm_mul, norm_conj]
      _ ≤ 2 := by nlinarith [norm_nonneg (a k), norm_nonneg z₀.val]
  have hden_sq : ‖1 - conj (a k) * z₀.val‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (1 - conj (a k) * z₀.val)]
  rw [show (4 / (1 - ‖z₀.val‖ ^ 2)) * (((1 - ‖z₀.val‖ ^ 2) * (1 - ‖a k‖ ^ 2)) /
      ‖1 - conj (a k) * z₀.val‖ ^ 2) = 4 * (1 - ‖a k‖ ^ 2) / ‖1 - conj (a k) * z₀.val‖ ^ 2 by
    field_simp [hpos.ne'], le_div_iff₀ (sq_pos_of_pos hden_pos)]
  nlinarith [norm_nonneg (a k), sub_nonneg.mpr hak.le]

private lemma norm_normalizedBlaschkeFactor_sub_one_le {a w : ℂ} {R δ : ℝ}
    (ha0 : a ≠ 0) (ha1 : ‖a‖ ≤ 1) (hwR : ‖w‖ ≤ R) (hδ : 0 < δ)
    (hden_ge : δ ≤ ‖1 - conj a * w‖) :
    ‖normalizedBlaschkeFactor a w - 1‖ ≤ ((1 + R) / δ) * (1 - ‖a‖) := by
  have hden_pos : 0 < ‖1 - conj a * w‖ := hδ.trans_le hden_ge
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hunit : ‖conj a / (‖a‖ : ℂ)‖ = 1 := by
    rw [norm_div, norm_conj, Complex.norm_of_nonneg hapos.le, div_self hapos.ne']
  have hnum_le : ‖1 + (conj a / (‖a‖ : ℂ)) * w‖ ≤ 1 + R :=
    (norm_add_le 1 _).trans (by rw [norm_one, norm_mul, hunit, one_mul]; linarith)
  have ha_nn : 0 ≤ 1 - ‖a‖ := sub_nonneg.mpr ha1
  have hR_nn : 0 ≤ R := (norm_nonneg w).trans hwR
  rw [norm_sub_rev, one_sub_normalizedBlaschkeFactor ha0 (norm_ne_zero_iff.mp hden_pos.ne'),
    norm_div, norm_mul, Complex.norm_of_nonneg ha_nn, div_le_iff₀ hden_pos]
  calc (1 - ‖a‖) * ‖1 + (conj a / (‖a‖ : ℂ)) * w‖
      ≤ (1 - ‖a‖) * (1 + R) := mul_le_mul_of_nonneg_left hnum_le ha_nn
    _ = (((1 + R) / δ) * (1 - ‖a‖)) * δ := by field_simp [hδ.ne']
    _ ≤ (((1 + R) / δ) * (1 - ‖a‖)) * ‖1 - conj a * w‖ :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)

private lemma summable_norm_basePhase_sub_one {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {z₀ : ball (0 : ℂ) 1} (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ k in atTop, ‖basePhase a z₀.val k - 1‖ ≤ C₀ * (1 - ‖a k‖) := by
  have hz₀ : ‖z₀.val‖ < 1 := mem_ball_zero_iff.mp z₀.property
  set C1 : ℝ := (1 + ‖z₀.val‖) / (1 - ‖z₀.val‖)
  have hC1_nn : 0 ≤ C1 := by positivity
  refine ⟨4 * C1, by positivity, ?_⟩
  have htend0 : Tendsto (fun k ↦ 1 - ‖a k‖) atTop (𝓝 0) :=
    Nat.cofinite_eq_atTop ▸ ha.2.tendsto_cofinite_zero
  have h_ev1 : ∀ᶠ k in atTop, 1 - ‖a k‖ < 1 / 2 :=
    htend0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have h_ev2 : ∀ᶠ k in atTop, C1 * (1 - ‖a k‖) < 1 / 2 := by
    have h0 : Tendsto (fun k ↦ C1 * (1 - ‖a k‖)) atTop (𝓝 (C1 * 0)) :=
      tendsto_const_nhds.mul htend0
    rw [mul_zero] at h0
    exact h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [h_ev1, h_ev2] with k hk1 hk2
  have ha0 : a k ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, sub_zero] at hk1; linarith
  have hden_ge : 1 - ‖z₀.val‖ ≤ ‖1 - conj (a k) * z₀.val‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (conj (a k) * z₀.val)
    rw [norm_one, norm_mul, norm_conj] at htri
    nlinarith [mem_ball_zero_iff.mp (ha.1 k), norm_nonneg z₀.val]
  have hf_bd : ‖normalizedBlaschkeFactor (a k) z₀.val - 1‖ ≤ C1 * (1 - ‖a k‖) :=
    norm_normalizedBlaschkeFactor_sub_one_le ha0 (mem_ball_zero_iff.mp (ha.1 k)).le le_rfl
      (sub_pos.mpr hz₀) hden_ge
  have hrho_ge : 1 / 2 ≤ baseRho a z₀.val k := by
    have htri := norm_sub_norm_le (1 : ℂ) (normalizedBlaschkeFactor (a k) z₀.val)
    rw [norm_one, norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr, norm_sub_rev] at htri
    rw [baseRho]; linarith
  have hfn_ne : normalizedBlaschkeFactor (a k) z₀.val ≠ 0 :=
    norm_ne_zero_iff.mp (by
      rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr]
      exact (baseRho_pos_lt_one ha hB_z₀ k).1.ne')
  have hnum : ‖(baseRho a z₀.val k : ℂ) - normalizedBlaschkeFactor (a k) z₀.val‖ ≤
      2 * ‖normalizedBlaschkeFactor (a k) z₀.val - 1‖ := by
    have h1 : ‖(baseRho a z₀.val k : ℂ) - 1‖ ≤ ‖normalizedBlaschkeFactor (a k) z₀.val - 1‖ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        baseRho, ← norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr]
      simpa [norm_one] using abs_norm_sub_norm_le (normalizedBlaschkeFactor (a k) z₀.val) (1 : ℂ)
    calc ‖(baseRho a z₀.val k : ℂ) - normalizedBlaschkeFactor (a k) z₀.val‖
        = ‖((baseRho a z₀.val k : ℂ) - 1) - (normalizedBlaschkeFactor (a k) z₀.val - 1)‖ := by
            ring_nf
      _ ≤ ‖(baseRho a z₀.val k : ℂ) - 1‖ + ‖normalizedBlaschkeFactor (a k) z₀.val - 1‖ :=
          norm_sub_le _ _
      _ ≤ 2 * ‖normalizedBlaschkeFactor (a k) z₀.val - 1‖ := by linarith
  rw [basePhase, div_sub_one hfn_ne, norm_div,
    norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr, ← baseRho,
    div_le_iff₀ (baseRho_pos_lt_one ha hB_z₀ k).1]
  have hnn : 0 ≤ C1 * (1 - ‖a k‖) :=
    mul_nonneg hC1_nn (sub_nonneg.mpr (mem_ball_zero_iff.mp (ha.1 k)).le)
  nlinarith

private lemma baseFactor_sub_one_bound_on_compact {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {z₀ : ball (0 : ℂ) 1} (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0)
    {K : Set ℂ} (hKΩ : K ⊆ schurDomain a) (hKc : IsCompact K) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ᶠ k in atTop, ∀ z ∈ K,
      ‖baseFactor a z₀.val k z - 1‖ ≤ C_K * (1 - ‖a k‖) := by
  obtain ⟨C₀, hC₀_nn, hph_ev⟩ := summable_norm_basePhase_sub_one ha hB_z₀
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, Eventually.of_forall fun _ _ hz ↦ False.elim hz⟩
  · set S := closure (Set.range a)
    have hS_comp := IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) isClosed_closure
      (closure_minimal (Set.range_subset_iff.mpr fun k ↦ ball_subset_closedBall (ha.1 k))
        isClosed_closedBall)
    obtain ⟨w_max, _, hmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
    set R : ℝ := ‖w_max‖
    have hSne : S.Nonempty := ⟨a 0, subset_closure ⟨0, rfl⟩⟩
    obtain ⟨p₀, hp₀, hmin⟩ := (hS_comp.prod hKc).exists_isMinOn (hSne.prod hKne)
      (continuous_const.sub ((continuous_conj.comp continuous_fst).mul
        continuous_snd)).norm.continuousOn
    set δ : ℝ := ‖1 - conj p₀.1 * p₀.2‖
    have hδ_pos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr (hKΩ hp₀.2 p₀.1 hp₀.1).symm)
    refine ⟨(1 + R) / δ + C₀, by positivity, ?_⟩
    have h_ev1 : ∀ᶠ k in atTop, 1 - ‖a k‖ < 1 / 2 :=
      (Nat.cofinite_eq_atTop ▸ ha.2.tendsto_cofinite_zero).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h_ev1, hph_ev] with k hk1 hph z hzK
    have ha0 : a k ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, sub_zero] at hk1; linarith
    have hf_bd := norm_normalizedBlaschkeFactor_sub_one_le ha0
      (mem_ball_zero_iff.mp (ha.1 k)).le (hmax hzK) hδ_pos
      (isMinOn_iff.mp hmin (a k, z) ⟨subset_closure ⟨k, rfl⟩, hzK⟩)
    have hsplit : baseFactor a z₀.val k z - 1 =
        basePhase a z₀.val k * (normalizedBlaschkeFactor (a k) z - 1) +
          (basePhase a z₀.val k - 1) := by rw [baseFactor]; ring
    rw [hsplit]
    calc ‖basePhase a z₀.val k * (normalizedBlaschkeFactor (a k) z - 1) +
            (basePhase a z₀.val k - 1)‖
        ≤ ‖basePhase a z₀.val k * (normalizedBlaschkeFactor (a k) z - 1)‖ +
            ‖basePhase a z₀.val k - 1‖ := norm_add_le _ _
      _ = ‖normalizedBlaschkeFactor (a k) z - 1‖ + ‖basePhase a z₀.val k - 1‖ := by
          rw [norm_mul, norm_basePhase ha hB_z₀ k, one_mul]
      _ ≤ ((1 + R) / δ + C₀) * (1 - ‖a k‖) := by linarith

private lemma exists_circle_tendsto_baseProd {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {z₀ : ball (0 : ℂ) 1} (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0) :
    ∃ u₀ : Circle, ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun N ↦ baseProd a z₀.val N z) atTop (𝓝 ((u₀ : ℂ) * blaschkeSeqMap 1 a z)) := by
  obtain ⟨C₀, _, hph_ev⟩ := summable_norm_basePhase_sub_one ha hB_z₀
  have hsum : Summable (fun k ↦ ‖basePhase a z₀.val k - 1‖) :=
    (ha.2.mul_left C₀).of_norm_bounded_eventually (by
      rw [Nat.cofinite_eq_atTop]; filter_upwards [hph_ev] with k hk
      rwa [Real.norm_of_nonneg (norm_nonneg _)])
  have hlim_ph := (by simpa using multipliable_one_add_of_summable hsum :
    Multipliable (fun k ↦ basePhase a z₀.val k)).hasProd.tendsto_prod_nat
  have hu_norm : ‖∏' k, basePhase a z₀.val k‖ = 1 :=
    tendsto_nhds_unique hlim_ph.norm (by
      have h1 : ∀ N, ‖∏ k ∈ Finset.range N, basePhase a z₀.val k‖ = 1 := fun N ↦ by
        rw [norm_prod]; exact Finset.prod_eq_one fun k _ ↦ norm_basePhase ha hB_z₀ k
      simp_rw [h1]; exact tendsto_const_nhds)
  refine ⟨⟨∏' k, basePhase a z₀.val k, mem_sphere_zero_iff_norm.mpr hu_norm⟩, fun z hz ↦ ?_⟩
  have hlim_z : Tendsto (fun N ↦ ∏ k ∈ Finset.range N, normalizedBlaschkeFactor (a k) z) atTop
      (𝓝 (blaschkeSeqMap 1 a z)) := by
    simpa [blaschkeSeqMap_def] using
      (multipliable_normalizedBlaschkeFactor ha hz).hasProd.tendsto_prod_nat
  simpa only [baseProd, baseFactor, Finset.prod_mul_distrib] using hlim_ph.mul hlim_z

private lemma exists_baseProd_mul_tail {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {z₀ : ball (0 : ℂ) 1} (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0) (N : ℕ) :
    ∃ tail : HInftyBanachAlg (ball (0 : ℂ) 1), ∀ z : ball (0 : ℂ) 1,
      (blaschkeSeqHInfty 1 ha).val z = baseProd a z₀.val N z.val * tail.val z := by
  have haN : IsBlaschkeSeq (fun k ↦ a (k + N)) :=
    ⟨fun k ↦ ha.1 (k + N), (summable_nat_add_iff N).mpr ha.2⟩
  let ph : ℂ := (∏ k ∈ Finset.range N, basePhase a z₀.val k)⁻¹
  refine ⟨algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) ph * blaschkeSeqHInfty 1 haN, fun z ↦ ?_⟩
  change blaschkeSeqMap 1 a z.val =
    baseProd a z₀.val N z.val * (ph * blaschkeSeqMap 1 (fun k ↦ a (k + N)) z.val)
  have hph_ne : ∏ k ∈ Finset.range N, basePhase a z₀.val k ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦
      norm_ne_zero_iff.mp (by rw [norm_basePhase ha hB_z₀ k]; exact one_ne_zero)
  simp only [blaschkeSeqMap_def, Circle.coe_one, one_mul, baseProd, baseFactor,
    Finset.prod_mul_distrib, ph]
  rw [← mul_assoc, mul_assoc (∏ k ∈ Finset.range N, basePhase a z₀.val k),
    mul_comm (∏ k ∈ Finset.range N, normalizedBlaschkeFactor (a k) z.val), ← mul_assoc,
    mul_inv_cancel₀ hph_ne, one_mul]
  exact ((multipliable_normalizedBlaschkeFactor haN z.property).prod_mul_tprod_nat_mul').symm

private def schurConst (w : ℂ) : SMat2 :=
  SMat2.smul ((Real.sqrt (1 - ‖w‖ ^ 2) : ℂ)⁻¹) ⟨1, w, conj w, 1⟩

private def diagFactor (b : ℂ) : SMat2 := ⟨b, 0, 0, 1⟩

private def schurStepMat (w b : ℂ) : SMat2 := (schurConst w).mul (diagFactor b)

private lemma schurConst_isJUnitary {w : ℂ} (hw : ‖w‖ < 1) : (schurConst w).IsJUnitary := by
  set c : ℂ := (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ)⁻¹
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hc_conj : conj c = c := by simp [c]
  have hc_sq : c * c * (1 - conj w * w) = 1 := by
    have h1 : (1 - conj w * w : ℂ) = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; ring
    have hne : ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [h1, show c * c = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹ by
      dsimp only [c]; rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]]
    exact inv_mul_cancel₀ hne
  have hsc : schurConst w = SMat2.smul c ⟨1, w, conj w, 1⟩ := rfl
  refine ⟨?_, ?_⟩ <;> rw [hsc, SMat2.ext_iff] <;>
    simp only [SMat2.smul, SMat2.conjTrans, SMat2.J, SMat2.mul, map_mul, map_one,
      hc_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
  · exact ⟨by linear_combination hc_sq, by ring, by ring, by linear_combination -hc_sq⟩
  · exact ⟨by linear_combination hc_sq, by ring, by ring, by linear_combination -hc_sq⟩

private lemma schurConst_det {w : ℂ} (hw : ‖w‖ < 1) : (schurConst w).det = 1 := by
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hrt_ne : (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hsq : (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) ^ 2 = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
  have h1 : (1 - w * conj w : ℂ) = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.conj_mul']; push_cast; ring
  simp only [schurConst, SMat2.smul, SMat2.det]
  field_simp [hrt_ne]; rw [hsq, h1]

private lemma diagFactor_isJContractive {b : ℂ} (hb : ‖b‖ ≤ 1) :
    (diagFactor b).IsJContractive := by
  refine ⟨fun v₁ v₂ ↦ ?_, fun v₁ v₂ ↦ ?_⟩ <;>
    simp only [diagFactor, zero_mul, add_zero, zero_add, one_mul, map_zero, map_one,
      norm_mul, norm_conj]
  · have hmul : ‖b‖ * ‖v₁‖ ≤ ‖v₁‖ := mul_le_of_le_one_left (norm_nonneg v₁) hb
    have hsq : (‖b‖ * ‖v₁‖) ^ 2 ≤ ‖v₁‖ ^ 2 := by
      nlinarith [mul_nonneg (norm_nonneg b) (norm_nonneg v₁), norm_nonneg v₁]
    linarith
  · have hmul : ‖b‖ * ‖v₁‖ ≤ ‖v₁‖ := mul_le_of_le_one_left (norm_nonneg v₁) hb
    have hsq : (‖b‖ * ‖v₁‖) ^ 2 ≤ ‖v₁‖ ^ 2 := by
      nlinarith [mul_nonneg (norm_nonneg b) (norm_nonneg v₁), norm_nonneg v₁]
    linarith

private lemma diagFactor_isJUnitary {b : ℂ} (hb : ‖b‖ = 1) : (diagFactor b).IsJUnitary := by
  have h1 : conj b * b = 1 := by rw [Complex.conj_mul', hb]; norm_num
  have h2 : b * conj b = 1 := by rw [mul_comm, h1]
  refine ⟨?_, ?_⟩ <;> rw [SMat2.ext_iff] <;>
    simp only [diagFactor, SMat2.conjTrans, SMat2.J, SMat2.mul, map_zero, map_one]
  · exact ⟨by linear_combination h1, by ring, by ring, by ring⟩
  · exact ⟨by linear_combination h2, by ring, by ring, by ring⟩

private lemma schurStepMat_det {w : ℂ} (hw : ‖w‖ < 1) (b : ℂ) : (schurStepMat w b).det = b := by
  rw [schurStepMat, SMat2.det_mul, schurConst_det hw, one_mul]; simp [diagFactor, SMat2.det]

private lemma schurStepMat_mobius {w : ℂ} (hw : ‖w‖ < 1) (b ω : ℂ) :
    (schurStepMat w b).mobius ω = (b * ω + w) / (conj w * b * ω + 1) := by
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hc_ne : ((Real.sqrt (1 - ‖w‖ ^ 2) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne')
  simp only [schurStepMat, schurConst, diagFactor, SMat2.smul, SMat2.mul, SMat2.mobius]
  have hnum : (↑√(1 - ‖w‖ ^ 2))⁻¹ * 1 * b + (↑√(1 - ‖w‖ ^ 2))⁻¹ * w * 0 =
      (↑√(1 - ‖w‖ ^ 2))⁻¹ * b := by ring
  have hq : (↑√(1 - ‖w‖ ^ 2))⁻¹ * 1 * 0 + (↑√(1 - ‖w‖ ^ 2))⁻¹ * w * 1 =
      (↑√(1 - ‖w‖ ^ 2))⁻¹ * w := by ring
  have hr : (↑√(1 - ‖w‖ ^ 2))⁻¹ * conj w * b + (↑√(1 - ‖w‖ ^ 2))⁻¹ * 1 * 0 =
      (↑√(1 - ‖w‖ ^ 2))⁻¹ * (conj w * b) := by ring
  have hs : (↑√(1 - ‖w‖ ^ 2))⁻¹ * conj w * 0 + (↑√(1 - ‖w‖ ^ 2))⁻¹ * 1 * 1 =
      (↑√(1 - ‖w‖ ^ 2))⁻¹ * 1 := by ring
  rw [hnum, hq, hr, hs,
    show (↑√(1 - ‖w‖ ^ 2))⁻¹ * b * ω + (↑√(1 - ‖w‖ ^ 2))⁻¹ * w =
      (↑√(1 - ‖w‖ ^ 2))⁻¹ * (b * ω + w) by ring,
    show (↑√(1 - ‖w‖ ^ 2))⁻¹ * (conj w * b) * ω + (↑√(1 - ‖w‖ ^ 2))⁻¹ * 1 =
      (↑√(1 - ‖w‖ ^ 2))⁻¹ * (conj w * b * ω + 1) by ring,
    mul_div_mul_left _ _ hc_ne]

private lemma mobius_disk_contraction {w y : ℂ} (hw : ‖w‖ < 1) (hy : ‖y‖ ≤ 1) :
    1 - conj w * y ≠ 0 ∧ ‖(y - w) / (1 - conj w * y)‖ ≤ 1 := by
  have hden := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hy hw
  refine ⟨norm_ne_zero_iff.mp hden.ne', ?_⟩
  rw [norm_div, div_le_one hden]
  have hsq : ‖1 - conj w * y‖ ^ 2 - ‖y - w‖ ^ 2 = (1 - ‖w‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
    apply Complex.ofReal_injective; push_cast
    simp only [complex_norm_sq_eq_conj_mul, map_sub, map_one, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hnn : 0 ≤ (1 - ‖w‖ ^ 2) * (1 - ‖y‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg y])
  nlinarith [norm_nonneg (y - w), hden]

private lemma eq_schurStepMat_mobius_of_div {w y b ω : ℂ} (hw : ‖w‖ < 1) (hy : ‖y‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) (hω : ‖ω‖ ≤ 1) (heq : (y - w) / (1 - conj w * y) = b * ω) :
    y = (schurStepMat w b).mobius ω := by
  rw [schurStepMat_mobius hw]
  have h1 := (mobius_disk_contraction hw hy).1
  have h2 : conj w * b * ω + 1 ≠ 0 := by
    have hle : ‖conj w * b * ω‖ < 1 := by
      rw [norm_mul, norm_mul, norm_conj]
      calc ‖w‖ * ‖b‖ * ‖ω‖ ≤ ‖w‖ * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hb (norm_nonneg w)) hω (norm_nonneg ω)
              (by linarith [norm_nonneg w])
        _ < 1 := by linarith
    intro h0
    have : ‖conj w * b * ω‖ = 1 := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one]
    linarith
  have h3 := congrArg (· * (1 - conj w * y)) heq
  rw [div_mul_cancel₀ _ h1] at h3
  rw [eq_div_iff h2]; linear_combination h3

private lemma norm_lt_one_of_mobius_eq_G {G w : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hGw : ∀ z : ball (0 : ℂ) 1, ‖G.val z‖ + ‖w.val z‖ ≤ 1) {z₀ : ball (0 : ℂ) 1}
    (hw_z₀ : w.val z₀ ≠ 0) {A : ℂ → SMat2}
    (hA_cont : ContinuousOn (fun z ↦ (A z).p) (closedBall (0 : ℂ) 1) ∧
      ContinuousOn (fun z ↦ (A z).q) (closedBall (0 : ℂ) 1) ∧
      ContinuousOn (fun z ↦ (A z).r) (closedBall (0 : ℂ) 1) ∧
      ContinuousOn (fun z ↦ (A z).s) (closedBall (0 : ℂ) 1))
    (hA_Jc : ∀ z ∈ closedBall (0 : ℂ) 1, (A z).IsJContractive)
    (hA_Ju : ∀ ζ ∈ sphere (0 : ℂ) 1, (A ζ).IsJUnitary)
    {g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hg : ‖g‖ ≤ 1)
    (hG_eq : ∀ z : ball (0 : ℂ) 1, G.val z = (A z.val).mobius (g.val z)) :
    ∀ z : ball (0 : ℂ) 1, ‖g.val z‖ < 1 := by
  intro z₁; by_contra hge; push Not at hge
  have hg_le : ∀ z : ball (0 : ℂ) 1, ‖g.val z‖ ≤ 1 := fun z ↦
    (BoundedContinuousFunction.norm_coe_le_norm g.val z).trans hg
  have hg_eq1 : ‖g.val z₁‖ = 1 := le_antisymm (hg_le z₁) hge
  have hmax : IsMaxOn (norm ∘ bcfZeroExtend g.val) (ball (0 : ℂ) 1) z₁.val := fun z hz ↦ by
    change ‖bcfZeroExtend g.val z‖ ≤ ‖bcfZeroExtend g.val z₁.val‖
    rw [bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ z₁.property, hg_eq1]; exact hg_le ⟨z, hz⟩
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball (isBoundedHolomorphicOn_bcfZeroExtend g).1
    z₁.property hmax
  set c : ℂ := g.val z₁
  have hc1 : ‖c‖ = 1 := hg_eq1
  let F : ℂ → ℂ := fun z ↦ (A z).mobius c
  have hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1) :=
    ((hA_cont.1.mul continuousOn_const).add hA_cont.2.1).div
      ((hA_cont.2.2.1.mul continuousOn_const).add hA_cont.2.2.2)
      fun z hz ↦ (hA_Jc z hz).den_ne_zero hc1.le
  have hF_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖F ζ‖ = 1 := fun ζ hζ ↦
    (hA_Ju ζ hζ).norm_mobius_eq_one hc1
  have hFG : ∀ z : ball (0 : ℂ) 1, G.val z = F z.val := fun z ↦ by
    have hcz : g.val z = c := by
      have h1 := hconst z.property; rwa [bcfZeroExtend_of_mem _ z.property, bcfZeroExtend_of_mem _
          z₁.property] at h1
    rw [hG_eq z, hcz]
  have hunif := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hF_cont)
  have hw0 : ‖w.val z₀‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]; obtain ⟨δ, hδ0, hδ⟩ := hunif ε hε
    set r : ℝ := max ((‖z₀.val‖ + 1) / 2) (1 - δ / 2)
    have hr_gt : ‖z₀.val‖ < r :=
      lt_of_lt_of_le (by linarith [mem_ball_zero_iff.mp z₀.property]) (le_max_left _ _)
    have hr_pos : 0 < r := (norm_nonneg z₀.val).trans_lt hr_gt
    have hr_lt : r < 1 := max_lt (by linarith [mem_ball_zero_iff.mp z₀.property]) (by linarith)
    have hdiff : DiffContOnCl ℂ (bcfZeroExtend w.val) (ball (0 : ℂ) r) :=
      ⟨(isBoundedHolomorphicOn_bcfZeroExtend w).1.mono (ball_subset_ball hr_lt.le),
        (isBoundedHolomorphicOn_bcfZeroExtend w).1.continuousOn.mono
          (by rw [closure_ball _ hr_pos.ne']; exact closedBall_subset_ball hr_lt)⟩
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le (C := ε) isBounded_ball hdiff
      (fun z hz ↦ ?_) (by rw [closure_ball _ hr_pos.ne', mem_closedBall_zero_iff]; exact hr_gt.le)
    · rwa [bcfZeroExtend_of_mem _ z₀.property] at hle
    · rw [frontier_ball (0 : ℂ) hr_pos.ne', mem_sphere_zero_iff_norm] at hz
      have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
      let u : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
      have hdist : dist z u < δ := by
        rw [dist_eq_norm]
        have hzu : z - u = (((r - 1 : ℝ) : ℂ)) * u := by
          dsimp only [u]
          have hrz : (r : ℂ) * ((‖z‖⁻¹ : ℝ) : ℂ) = 1 := by
            rw [hz, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one]
          calc z - ((‖z‖⁻¹ : ℝ) : ℂ) * z = (1 - ((‖z‖⁻¹ : ℝ) : ℂ)) * z := by ring
            _ = (r : ℂ) * ((‖z‖⁻¹ : ℝ) : ℂ) * z - ((‖z‖⁻¹ : ℝ) : ℂ) * z := by
                rw [hrz, one_mul]; ring
            _ = (((r - 1 : ℝ) : ℂ)) * (((‖z‖⁻¹ : ℝ) : ℂ) * z) := by push_cast; ring
        rw [hzu, norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (sub_neg.mpr hr_lt)]
        linarith [le_max_right ((‖z₀.val‖ + 1) / 2) (1 - δ / 2)]
      have hFd := hδ z (mem_closedBall_zero_iff.mpr (hz.trans_le hr_lt.le))
        u (mem_closedBall_zero_iff.mpr hu_norm.le) hdist
      rw [dist_eq_norm] at hFd
      have hF_ge : 1 - ε ≤ ‖F z‖ := by
        have htri := norm_sub_norm_le (F u) (F z)
        rw [hF_sph u (mem_sphere_zero_iff_norm.mpr hu_norm), norm_sub_rev] at htri; linarith
      have hz_b : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz]; exact hr_lt
      rw [bcfZeroExtend_of_mem _ hz_b]
      have hgw := hGw ⟨z, hz_b⟩; rw [hFG ⟨z, hz_b⟩] at hgw; linarith
  exact hw_z₀ (norm_eq_zero.mp hw0)

private structure SchurState (a : ℕ → ℂ) (G : HInftyBanachAlg (ball (0 : ℂ) 1))
    (z₀ : ball (0 : ℂ) 1) (N : ℕ) where
  g : HInftyBanachAlg (ball (0 : ℂ) 1)
  hg : ∀ z : ball (0 : ℂ) 1, ‖g.val z‖ < 1
  A : ℂ → SMat2
  hA_hol : DifferentiableOn ℂ (fun z ↦ (A z).p) (schurDomain a) ∧
    DifferentiableOn ℂ (fun z ↦ (A z).q) (schurDomain a) ∧
    DifferentiableOn ℂ (fun z ↦ (A z).r) (schurDomain a) ∧
    DifferentiableOn ℂ (fun z ↦ (A z).s) (schurDomain a)
  hA_cont : ContinuousOn (fun z ↦ (A z).p) (closedBall (0 : ℂ) 1) ∧
    ContinuousOn (fun z ↦ (A z).q) (closedBall (0 : ℂ) 1) ∧
    ContinuousOn (fun z ↦ (A z).r) (closedBall (0 : ℂ) 1) ∧
    ContinuousOn (fun z ↦ (A z).s) (closedBall (0 : ℂ) 1)
  hA_det : ∀ z, (A z).det = baseProd a z₀.val N z
  hA_Jc : ∀ z ∈ closedBall (0 : ℂ) 1, (A z).IsJContractive
  hA_Ju : ∀ ζ ∈ sphere (0 : ℂ) 1, (A ζ).IsJUnitary
  hG_eq : ∀ z : ball (0 : ℂ) 1, G.val z = (A z.val).mobius (g.val z)

private lemma schurStateStep_exists {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {G w : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hGw : ∀ z : ball (0 : ℂ) 1, ‖G.val z‖ + ‖w.val z‖ ≤ 1)
    {z₀ : ball (0 : ℂ) 1} (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0)
    (hw_z₀ : w.val z₀ ≠ 0) (k : ℕ) (st : SchurState a G z₀ k) :
    let wk : ℂ := st.g.val ⟨a k, ha.1 k⟩
    let ANext : ℂ → SMat2 := fun z ↦ (st.A z).mul (schurStepMat wk (baseFactor a z₀.val k z))
    ∃ gNext : HInftyBanachAlg (ball (0 : ℂ) 1),
      (∀ z : ball (0 : ℂ) 1, ‖gNext.val z‖ < 1) ∧
      (DifferentiableOn ℂ (fun z ↦ (ANext z).p) (schurDomain a) ∧
       DifferentiableOn ℂ (fun z ↦ (ANext z).q) (schurDomain a) ∧
       DifferentiableOn ℂ (fun z ↦ (ANext z).r) (schurDomain a) ∧
       DifferentiableOn ℂ (fun z ↦ (ANext z).s) (schurDomain a)) ∧
      (ContinuousOn (fun z ↦ (ANext z).p) (closedBall (0 : ℂ) 1) ∧
       ContinuousOn (fun z ↦ (ANext z).q) (closedBall (0 : ℂ) 1) ∧
       ContinuousOn (fun z ↦ (ANext z).r) (closedBall (0 : ℂ) 1) ∧
       ContinuousOn (fun z ↦ (ANext z).s) (closedBall (0 : ℂ) 1)) ∧
      (∀ z, (ANext z).det = baseProd a z₀.val (k + 1) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (ANext z).IsJContractive) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1, (ANext ζ).IsJUnitary) ∧
      (∀ z : ball (0 : ℂ) 1, G.val z = (ANext z.val).mobius (gNext.val z)) := by
  intro wk ANext
  have hwk : ‖wk‖ < 1 := st.hg ⟨a k, ha.1 k⟩
  let φ : ℂ → ℂ :=
      fun z ↦ (bcfZeroExtend st.g.val z - wk) / (1 - conj wk * bcfZeroExtend st.g.val z)
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
    ((isBoundedHolomorphicOn_bcfZeroExtend st.g).1.sub (differentiableOn_const wk)).div
      ((differentiableOn_const 1).sub
        ((differentiableOn_const _).mul (isBoundedHolomorphicOn_bcfZeroExtend st.g).1))
      fun z hz ↦ by
        rw [bcfZeroExtend_of_mem _ hz]
        exact (mobius_disk_contraction hwk (st.hg ⟨z, hz⟩).le).1
  have hφ_le : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ 1 := fun z hz ↦ by
    dsimp only [φ]; rw [bcfZeroExtend_of_mem _ hz]
    exact (mobius_disk_contraction hwk (st.hg ⟨z, hz⟩).le).2
  have hφ_zero : φ (a k) = 0 := by
    dsimp only [φ]; rw [bcfZeroExtend_of_mem _ (ha.1 k)]; simp [wk]
  obtain ⟨gNext, hgNext_le, hgNext_mul⟩ := hInfty_div_baseFactor ha hB_z₀ k hφ_diff hφ_le hφ_zero
  let M : ℂ → SMat2 := fun z ↦ schurStepMat wk (baseFactor a z₀.val k z)
  have hM_hol : DifferentiableOn ℂ (fun z ↦ (M z).p) (schurDomain a) ∧
      DifferentiableOn ℂ (fun z ↦ (M z).q) (schurDomain a) ∧
      DifferentiableOn ℂ (fun z ↦ (M z).r) (schurDomain a) ∧
      DifferentiableOn ℂ (fun z ↦ (M z).s) (schurDomain a) := by
    have hb := differentiableOn_baseFactor_schurDomain a z₀.val k
    simp only [M, schurStepMat, schurConst, diagFactor, SMat2.smul, SMat2.mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop (disch := assumption)
  have hM_cont : ContinuousOn (fun z ↦ (M z).p) (closedBall (0 : ℂ) 1) ∧
      ContinuousOn (fun z ↦ (M z).q) (closedBall (0 : ℂ) 1) ∧
      ContinuousOn (fun z ↦ (M z).r) (closedBall (0 : ℂ) 1) ∧
      ContinuousOn (fun z ↦ (M z).s) (closedBall (0 : ℂ) 1) := by
    have hb := continuousOn_baseFactor_closedBall ha z₀.val k
    simp only [M, schurStepMat, schurConst, diagFactor, SMat2.smul, SMat2.mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop (disch := assumption)
  have hANext_hol : DifferentiableOn ℂ (fun z ↦ (ANext z).p) (schurDomain a) ∧
      DifferentiableOn ℂ (fun z ↦ (ANext z).q) (schurDomain a) ∧
      DifferentiableOn ℂ (fun z ↦ (ANext z).r) (schurDomain a) ∧
      DifferentiableOn ℂ (fun z ↦ (ANext z).s) (schurDomain a) := by
    rcases st.hA_hol with ⟨ap, aq, ar, as⟩; rcases hM_hol with ⟨mp, mq, mr, ms⟩
    exact ⟨(ap.mul mp).add (aq.mul mr), (ap.mul mq).add (aq.mul ms),
      (ar.mul mp).add (as.mul mr), (ar.mul mq).add (as.mul ms)⟩
  have hANext_cont : ContinuousOn (fun z ↦ (ANext z).p) (closedBall (0 : ℂ) 1) ∧
      ContinuousOn (fun z ↦ (ANext z).q) (closedBall (0 : ℂ) 1) ∧
      ContinuousOn (fun z ↦ (ANext z).r) (closedBall (0 : ℂ) 1) ∧
      ContinuousOn (fun z ↦ (ANext z).s) (closedBall (0 : ℂ) 1) := by
    rcases st.hA_cont with ⟨ap, aq, ar, as⟩; rcases hM_cont with ⟨mp, mq, mr, ms⟩
    exact ⟨(ap.mul mp).add (aq.mul mr), (ap.mul mq).add (aq.mul ms),
      (ar.mul mp).add (as.mul mr), (ar.mul mq).add (as.mul ms)⟩
  have hANext_Jc : ∀ z ∈ closedBall (0 : ℂ) 1, (ANext z).IsJContractive := fun z hz ↦
    SMat2.isJContractive_mul (st.hA_Jc z hz)
      (SMat2.isJContractive_mul (schurConst_isJUnitary hwk).isJContractive
        (diagFactor_isJContractive (norm_baseFactor_le_one_of_mem_closedBall ha hB_z₀ k hz)))
  have hANext_Ju : ∀ ζ ∈ sphere (0 : ℂ) 1, (ANext ζ).IsJUnitary := fun ζ hζ ↦
    SMat2.isJUnitary_mul (st.hA_Ju ζ hζ)
      (SMat2.isJUnitary_mul (schurConst_isJUnitary hwk)
        (diagFactor_isJUnitary (norm_baseFactor_eq_one_of_mem_sphere ha hB_z₀ k hζ)))
  have hG_eq : ∀ z : ball (0 : ℂ) 1, G.val z = (ANext z.val).mobius (gNext.val z) := fun z ↦ by
    have hgn_le : ‖gNext.val z‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_coe_le_norm gNext.val z).trans hgNext_le
    have hM_Jc : (M z.val).IsJContractive :=
      SMat2.isJContractive_mul (schurConst_isJUnitary hwk).isJContractive
        (diagFactor_isJContractive
          (norm_baseFactor_le_one_of_mem_closedBall ha hB_z₀ k (ball_subset_closedBall z.property)))
    have hstep_eq : st.g.val z = (M z.val).mobius (gNext.val z) := by
      have h1 := hgNext_mul z; dsimp only [φ] at h1; rw [bcfZeroExtend_of_mem _ z.property] at h1
      exact eq_schurStepMat_mobius_of_div hwk (st.hg z).le
        (norm_baseFactor_le_one_of_mem_closedBall ha hB_z₀ k (ball_subset_closedBall z.property))
        hgn_le h1
    rw [st.hG_eq z, hstep_eq, ← SMat2.mobius_mul (hM_Jc.den_ne_zero hgn_le)]
  exact ⟨gNext,
    norm_lt_one_of_mobius_eq_G hGw hw_z₀ hANext_cont hANext_Jc hANext_Ju hgNext_le hG_eq,
    hANext_hol, hANext_cont,
    fun z ↦ by
      simp only [ANext, SMat2.det_mul, st.hA_det, schurStepMat_det hwk, baseProd,
        Finset.prod_range_succ],
    hANext_Jc, hANext_Ju, hG_eq⟩

private def schurStateStep {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {G w : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hGw : ∀ z : ball (0 : ℂ) 1, ‖G.val z‖ + ‖w.val z‖ ≤ 1)
    {z₀ : ball (0 : ℂ) 1} (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0)
    (hw_z₀ : w.val z₀ ≠ 0) (k : ℕ) (st : SchurState a G z₀ k) :
    SchurState a G z₀ (k + 1) :=
  { g := (schurStateStep_exists ha hGw hB_z₀ hw_z₀ k st).choose
    hg := (schurStateStep_exists ha hGw hB_z₀ hw_z₀ k st).choose_spec.1
    A := fun z ↦ (st.A z).mul (schurStepMat (st.g.val ⟨a k, ha.1 k⟩) (baseFactor a z₀.val k z))
    hA_hol := (schurStateStep_exists ha hGw hB_z₀ hw_z₀ k st).choose_spec.2.1
    hA_cont := (schurStateStep_exists ha hGw hB_z₀ hw_z₀ k st).choose_spec.2.2.1
    hA_det := (schurStateStep_exists ha hGw hB_z₀ hw_z₀ k st).choose_spec.2.2.2.1
    hA_Jc := (schurStateStep_exists ha hGw hB_z₀ hw_z₀ k st).choose_spec.2.2.2.2.1
    hA_Ju := (schurStateStep_exists ha hGw hB_z₀ hw_z₀ k st).choose_spec.2.2.2.2.2.1
    hG_eq := (schurStateStep_exists ha hGw hB_z₀ hw_z₀ k st).choose_spec.2.2.2.2.2.2 }

private def schurSeq {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {G w : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hGw : ∀ z : ball (0 : ℂ) 1, ‖G.val z‖ + ‖w.val z‖ ≤ 1)
    {z₀ : ball (0 : ℂ) 1} (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0)
    (hw_z₀ : w.val z₀ ≠ 0) : (N : ℕ) → SchurState a G z₀ N
  | 0 =>
    { g := G
      hg := norm_lt_one_of_mobius_eq_G hGw hw_z₀
        ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const⟩
        (fun _ _ ↦ SMat2.isJContractive_one) (fun _ _ ↦ SMat2.isJUnitary_one)
        ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ by
          change ‖G.val z‖ ≤ 1; linarith [hGw z, norm_nonneg (w.val z)])
        (fun z ↦ by simp [SMat2.one, SMat2.mobius])
      A := fun _ ↦ SMat2.one
      hA_hol := ⟨differentiableOn_const _, differentiableOn_const _,
        differentiableOn_const _, differentiableOn_const _⟩
      hA_cont := ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const⟩
      hA_det := fun _ ↦ by simp [SMat2.one, SMat2.det, baseProd]
      hA_Jc := fun _ _ ↦ SMat2.isJContractive_one
      hA_Ju := fun _ _ ↦ SMat2.isJUnitary_one
      hG_eq := fun _ ↦ by simp [SMat2.one, SMat2.mobius] }
  | k + 1 => schurStateStep ha hGw hB_z₀ hw_z₀ k (schurSeq ha hGw hB_z₀ hw_z₀ k)

private lemma schurSeq_forward {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {G w : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hGw : ∀ z : ball (0 : ℂ) 1, ‖G.val z‖ + ‖w.val z‖ ≤ 1)
    {z₀ : ball (0 : ℂ) 1} (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0)
    (hw_z₀ : w.val z₀ ≠ 0) (N : ℕ)
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf : ‖f‖ ≤ 1)
    (hdiv : ∃ h : HInftyBanachAlg (ball (0 : ℂ) 1),
      ∀ z : ball (0 : ℂ) 1, f.val z - G.val z = baseProd a z₀.val N z.val * h.val z) :
    ∃ ω : HInftyBanachAlg (ball (0 : ℂ) 1), ‖ω‖ ≤ 1 ∧
      ∀ z : ball (0 : ℂ) 1, f.val z =
          ((schurSeq ha hGw hB_z₀ hw_z₀ N).A z.val).mobius (ω.val z) := by
  induction N with
  | zero => exact ⟨f, hf, fun _ ↦ by simp [schurSeq, SMat2.one, SMat2.mobius]⟩
  | succ N ih =>
    rcases hdiv with ⟨h, hh⟩
    let st := schurSeq ha hGw hB_z₀ hw_z₀ N
    have hb_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (baseFactor a z₀.val N) :=
      ⟨(differentiableOn_baseFactor_schurDomain a z₀.val N).mono
          (subset_union_left.trans (ball_union_sdiff_subset_schurDomain ha)),
        1, zero_le_one, fun z hz ↦
          norm_baseFactor_le_one_of_mem_closedBall ha hB_z₀ N (ball_subset_closedBall hz)⟩
    obtain ⟨ω₁, hω₁_le, hω₁_eq⟩ := ih ⟨toHInftyBanachAlg hb_bh * h, fun z ↦ by
      have h1 := hh z
      simp only [baseProd, Finset.prod_range_succ] at h1
      change f.val z - G.val z = baseProd a z₀.val N z.val * (baseFactor a z₀.val N z.val * h.val z)
      rw [h1]; dsimp only [baseProd]; ring⟩
    have hω₁_pt : ∀ z : ball (0 : ℂ) 1, ‖ω₁.val z‖ ≤ 1 := fun z ↦
      (BoundedContinuousFunction.norm_coe_le_norm ω₁.val z).trans hω₁_le
    let wk : ℂ := st.g.val ⟨a N, ha.1 N⟩
    have hwk : ‖wk‖ < 1 := st.hg ⟨a N, ha.1 N⟩
    have hω₁_at : ω₁.val ⟨a N, ha.1 N⟩ = wk := by
      have hBN_an : AnalyticOnNhd ℂ (baseProd a z₀.val N) (ball (0 : ℂ) 1) :=
        (DifferentiableOn.fun_finsetProd fun k _ ↦
          (differentiableOn_baseFactor_schurDomain a z₀.val k).mono
            (subset_union_left.trans (ball_union_sdiff_subset_schurDomain ha))).analyticOnNhd
          isOpen_ball
      have hBN_z₀ : baseProd a z₀.val N z₀.val ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
          rw [baseFactor_z₀ ha hB_z₀ k]
          exact Complex.ofReal_ne_zero.mpr (baseRho_pos_lt_one ha hB_z₀ k).1.ne'
      have hBN_nev : ¬ ∀ᶠ w in 𝓝 (a N), baseProd a z₀.val N w = 0 := fun hev ↦
        hBN_z₀ (hBN_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball (0 : ℂ) 1).isPreconnected (ha.1 N) hev z₀.property)
      obtain ⟨m, gB, hgB_an, hgB_ne, hgB_ev⟩ :=
        (hBN_an (a N) (ha.1 N)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hBN_nev
      have hBN_nz : ∀ᶠ w in 𝓝[≠] (a N), baseProd a z₀.val N w ≠ 0 := by
        filter_upwards [nhdsWithin_le_nhds hgB_ev,
          nhdsWithin_le_nhds (hgB_an.continuousAt.eventually_ne hgB_ne), self_mem_nhdsWithin]
          with w hBw hgBw hne
        rw [hBw, smul_eq_mul]; exact mul_ne_zero (pow_ne_zero m (sub_ne_zero.mpr hne)) hgBw
      let LHS : ℂ → ℂ := fun w ↦ bcfZeroExtend ω₁.val w - bcfZeroExtend st.g.val w
      let RHS : ℂ → ℂ := fun w ↦ baseFactor a z₀.val N w * bcfZeroExtend h.val w *
        (((st.A w).r * bcfZeroExtend ω₁.val w + (st.A w).s) *
          ((st.A w).r * bcfZeroExtend st.g.val w + (st.A w).s))
      have hA_c : ContinuousAt (fun w ↦ (st.A w).r) (a N) ∧
          ContinuousAt (fun w ↦ (st.A w).s) (a N) :=
        ⟨st.hA_hol.2.2.1.continuousOn.continuousAt
            ((isOpen_schurDomain ha).mem_nhds (ball_union_sdiff_subset_schurDomain ha
              (Or.inl (ha.1 N)))),
         st.hA_hol.2.2.2.continuousOn.continuousAt
            ((isOpen_schurDomain ha).mem_nhds (ball_union_sdiff_subset_schurDomain ha
              (Or.inl (ha.1 N))))⟩
      have hL_lim : Tendsto LHS (𝓝[≠] (a N)) (𝓝 (LHS (a N))) :=
        (((isBoundedHolomorphicOn_bcfZeroExtend ω₁).1.continuousOn.continuousAt
            (isOpen_ball.mem_nhds (ha.1 N))).sub
          ((isBoundedHolomorphicOn_bcfZeroExtend st.g).1.continuousOn.continuousAt
            (isOpen_ball.mem_nhds (ha.1 N)))).tendsto.mono_left nhdsWithin_le_nhds
      have hR_lim : Tendsto RHS (𝓝[≠] (a N)) (𝓝 (RHS (a N))) := by
        have hc1 : ContinuousAt (baseFactor a z₀.val N) (a N) :=
          (differentiableOn_baseFactor_schurDomain a z₀.val N).continuousOn.continuousAt
            ((isOpen_schurDomain ha).mem_nhds (ball_union_sdiff_subset_schurDomain ha
              (Or.inl (ha.1 N))))
        have hc2 := (isBoundedHolomorphicOn_bcfZeroExtend h).1.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (ha.1 N))
        have hc3 := (isBoundedHolomorphicOn_bcfZeroExtend ω₁).1.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (ha.1 N))
        have hc4 := (isBoundedHolomorphicOn_bcfZeroExtend st.g).1.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (ha.1 N))
        exact ((hc1.mul hc2).mul (((hA_c.1.mul hc3).add hA_c.2).mul
          ((hA_c.1.mul hc4).add hA_c.2))).tendsto.mono_left nhdsWithin_le_nhds
      have hEq_at : LHS (a N) = RHS (a N) := by
        refine tendsto_nhds_unique hL_lim (hR_lim.congr' ?_)
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (ha.1 N)), hBN_nz] with z hz hBnz
        dsimp only [LHS, RHS]
        rw [bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz]
        have hJc := st.hA_Jc z (ball_subset_closedBall hz)
        have hd1 := hJc.den_ne_zero (hω₁_pt ⟨z, hz⟩)
        have hd2 := hJc.den_ne_zero (st.hg ⟨z, hz⟩).le
        have hdiff := hh ⟨z, hz⟩
        rw [hω₁_eq ⟨z, hz⟩, st.hG_eq ⟨z, hz⟩, SMat2.mobius_sub hd1 hd2, st.hA_det z] at hdiff
        have hprod_succ : baseProd a z₀.val (N + 1) z =
            baseProd a z₀.val N z * baseFactor a z₀.val N z := by
          simp only [baseProd, Finset.prod_range_succ]
        rw [hprod_succ] at hdiff
        have h2 := congrArg (· * (((st.A z).r * ω₁.val ⟨z, hz⟩ + (st.A z).s) *
          ((st.A z).r * st.g.val ⟨z, hz⟩ + (st.A z).s))) hdiff
        rw [div_mul_cancel₀ _ (mul_ne_zero hd1 hd2)] at h2
        have h3 : baseProd a z₀.val N z * (ω₁.val ⟨z, hz⟩ - st.g.val ⟨z, hz⟩) =
            baseProd a z₀.val N z * (baseFactor a z₀.val N z * h.val ⟨z, hz⟩ *
              (((st.A z).r * ω₁.val ⟨z, hz⟩ + (st.A z).s) *
                ((st.A z).r * st.g.val ⟨z, hz⟩ + (st.A z).s))) := by
          linear_combination h2
        exact (mul_left_cancel₀ hBnz h3).symm
      dsimp only [LHS, RHS] at hEq_at
      rw [baseFactor_self, zero_mul, zero_mul, bcfZeroExtend_of_mem _ (ha.1 N),
        bcfZeroExtend_of_mem _ (ha.1 N)] at hEq_at
      exact sub_eq_zero.mp hEq_at
    let ψ : ℂ → ℂ := fun z ↦ (bcfZeroExtend ω₁.val z - wk) / (1 - conj wk * bcfZeroExtend ω₁.val z)
    have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
      ((isBoundedHolomorphicOn_bcfZeroExtend ω₁).1.sub (differentiableOn_const wk)).div
        ((differentiableOn_const 1).sub
          ((differentiableOn_const _).mul (isBoundedHolomorphicOn_bcfZeroExtend ω₁).1))
        fun z hz ↦ by
          rw [bcfZeroExtend_of_mem _ hz]
          exact (mobius_disk_contraction hwk (hω₁_pt ⟨z, hz⟩)).1
    have hψ_le : ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1 := fun z hz ↦ by
      dsimp only [ψ]; rw [bcfZeroExtend_of_mem _ hz]
      exact (mobius_disk_contraction hwk (hω₁_pt ⟨z, hz⟩)).2
    have hψ_zero : ψ (a N) = 0 := by
      dsimp only [ψ]; rw [bcfZeroExtend_of_mem _ (ha.1 N), hω₁_at]; simp
    obtain ⟨ω, hω_le, hω_mul⟩ := hInfty_div_baseFactor ha hB_z₀ N hψ_diff hψ_le hψ_zero
    refine ⟨ω, hω_le, fun z ↦ ?_⟩
    have hω_pt : ‖ω.val z‖ ≤ 1 := (BoundedContinuousFunction.norm_coe_le_norm ω.val z).trans hω_le
    have hM_Jc : (schurStepMat wk (baseFactor a z₀.val N z.val)).IsJContractive :=
      SMat2.isJContractive_mul (schurConst_isJUnitary hwk).isJContractive
        (diagFactor_isJContractive
          (norm_baseFactor_le_one_of_mem_closedBall ha hB_z₀ N (ball_subset_closedBall z.property)))
    have h1 := hω_mul z; dsimp only [ψ] at h1; rw [bcfZeroExtend_of_mem _ z.property] at h1
    have hstep := eq_schurStepMat_mobius_of_div hwk (hω₁_pt z)
      (norm_baseFactor_le_one_of_mem_closedBall ha hB_z₀ N
          (ball_subset_closedBall z.property)) hω_pt h1
    rw [hω₁_eq z, hstep, ← SMat2.mobius_mul (hM_Jc.den_ne_zero hω_pt)]
    rfl

/-- **Finite-level Schur–Nevanlinna recursion**: given a Blaschke sequence $a$, functions
$G, w \in H^\infty_b(B(0, 1))$ with $\|G\| + \|w\| \le 1$, and a basepoint $z_0 \in B(0, 1)$ with
$B_0(z_0) \ne 0$ and $w(z_0) \ne 0$, produces the basepoint-normalized Blaschke factors $b_k$,
moduli $\rho_k \in (0, 1)$, unimodular limit phase $u_0 \in \mathbb{T}$, strict Schur parameters
$|w_k| < 1$, finite-level transfer matrix entries $(A_p, A_q, A_r, A_s)$ holomorphic on the
reflected complement $\Omega = \{z \mid \forall \zeta \in \overline{\mathrm{range}(a)},\,
\bar\zeta z \ne 1\}$, remainder functions $g_N$,
  and the finite-$N$ forward Schur parametrization. -/
theorem exists_schurNevanlinna_finite_recursion
    {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {G w : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hGw : ∀ z : ball (0 : ℂ) 1, ‖G.val z‖ + ‖w.val z‖ ≤ 1)
    {z₀ : ball (0 : ℂ) 1}
    (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0)
    (hw_z₀ : w.val z₀ ≠ 0) :
    let Ω : Set ℂ := {z : ℂ | ∀ ζ ∈ closure (Set.range a), conj ζ * z ≠ 1}
    ∃ (b : ℕ → ℂ → ℂ) (ρ : ℕ → ℝ) (u₀ : Circle) (wk : ℕ → ℂ)
      (Ap Aq Ar As : ℕ → ℂ → ℂ) (gSeq : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1)),
      IsOpen Ω ∧
      ball (0 : ℂ) 1 ∪ (sphere (0 : ℂ) 1 \ closure (Set.range a)) ⊆ Ω ∧
      (∀ k, 0 < ρ k ∧ ρ k < 1 ∧ b k z₀.val = (ρ k : ℂ) ∧
        1 - ‖a k‖ ≤ (4 / (1 - ‖z₀.val‖ ^ 2)) * (1 - ρ k ^ 2)) ∧
      (∀ k, DifferentiableOn ℂ (b k) Ω ∧ ContinuousOn (b k) (closedBall (0 : ℂ) 1) ∧
        (∀ ζ ∈ sphere (0 : ℂ) 1, ‖b k ζ‖ = 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖b k z‖ ≤ 1)) ∧
      (∀ K ⊆ Ω, IsCompact K → ∃ C_K : ℝ, 0 ≤ C_K ∧
        ∀ᶠ k in atTop, ∀ z ∈ K, ‖b k z - 1‖ ≤ C_K * (1 - ‖a k‖)) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        Tendsto (fun N ↦ ∏ k ∈ Finset.range N, b k z) atTop
          (𝓝 ((u₀ : ℂ) * blaschkeSeqMap 1 a z))) ∧
      (∀ N, ∃ tail : HInftyBanachAlg (ball (0 : ℂ) 1), ∀ z : ball (0 : ℂ) 1,
        (blaschkeSeqHInfty 1 ha).val z = (∏ k ∈ Finset.range N, b k z.val) * tail.val z) ∧
      (∀ k, ‖wk k‖ < 1) ∧
      (∀ z, Ap 0 z = 1 ∧ Aq 0 z = 0 ∧ Ar 0 z = 0 ∧ As 0 z = 1) ∧
      (∀ k z,
        let c : ℂ := (Real.sqrt (1 - ‖wk k‖ ^ 2) : ℂ)⁻¹
        Ap (k + 1) z = c * ((Ap k z + Aq k z * conj (wk k)) * b k z) ∧
        Aq (k + 1) z = c * (Ap k z * wk k + Aq k z) ∧
        Ar (k + 1) z = c * ((Ar k z + As k z * conj (wk k)) * b k z) ∧
        As (k + 1) z = c * (Ar k z * wk k + As k z)) ∧
      (∀ N, DifferentiableOn ℂ (Ap N) Ω ∧ DifferentiableOn ℂ (Aq N) Ω ∧
        DifferentiableOn ℂ (Ar N) Ω ∧ DifferentiableOn ℂ (As N) Ω) ∧
      (∀ N, ContinuousOn (Ap N) (closedBall (0 : ℂ) 1) ∧
        ContinuousOn (Aq N) (closedBall (0 : ℂ) 1) ∧
        ContinuousOn (Ar N) (closedBall (0 : ℂ) 1) ∧
        ContinuousOn (As N) (closedBall (0 : ℂ) 1)) ∧
      (∀ N z, Ap N z * As N z - Aq N z * Ar N z = ∏ k ∈ Finset.range N, b k z) ∧
      (∀ N (z : ball (0 : ℂ) 1), ‖(gSeq N).val z‖ < 1 ∧
        G.val z = (Ap N z.val * (gSeq N).val z + Aq N z.val) /
          (Ar N z.val * (gSeq N).val z + As N z.val)) ∧
      (∀ N (f : HInftyBanachAlg (ball (0 : ℂ) 1)), ‖f‖ ≤ 1 →
        (∃ h : HInftyBanachAlg (ball (0 : ℂ) 1),
          ∀ z : ball (0 : ℂ) 1, f.val z - G.val z = (∏ k ∈ Finset.range N, b k z.val) * h.val z) →
        ∃ ω : HInftyBanachAlg (ball (0 : ℂ) 1), ‖ω‖ ≤ 1 ∧
          ∀ z : ball (0 : ℂ) 1,
            f.val z = (Ap N z.val * ω.val z + Aq N z.val) / (Ar N z.val * ω.val z +
                As N z.val)) := by
  obtain ⟨u₀, hu₀⟩ := exists_circle_tendsto_baseProd ha hB_z₀
  let seq := schurSeq ha hGw hB_z₀ hw_z₀
  refine ⟨baseFactor a z₀.val, baseRho a z₀.val, u₀,
    fun k ↦ (seq k).g.val ⟨a k, ha.1 k⟩,
    fun N z ↦ ((seq N).A z).p, fun N z ↦ ((seq N).A z).q,
    fun N z ↦ ((seq N).A z).r, fun N z ↦ ((seq N).A z).s,
    fun N ↦ (seq N).g,
    isOpen_schurDomain ha, ball_union_sdiff_subset_schurDomain ha,
    fun k ↦ ⟨(baseRho_pos_lt_one ha hB_z₀ k).1, (baseRho_pos_lt_one ha hB_z₀ k).2,
      baseFactor_z₀ ha hB_z₀ k, one_sub_norm_le_mul_one_sub_baseRho_sq ha k⟩,
    fun k ↦ ⟨differentiableOn_baseFactor_schurDomain a z₀.val k,
      continuousOn_baseFactor_closedBall ha z₀.val k,
      fun ζ hζ ↦ norm_baseFactor_eq_one_of_mem_sphere ha hB_z₀ k hζ,
      fun z hz ↦ norm_baseFactor_le_one_of_mem_closedBall ha hB_z₀ k hz⟩,
    fun K hKΩ hKc ↦ baseFactor_sub_one_bound_on_compact ha hB_z₀ hKΩ hKc,
    hu₀, exists_baseProd_mul_tail ha hB_z₀,
    fun k ↦ (seq k).hg ⟨a k, ha.1 k⟩,
    fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩,
    fun k z ↦ ?_,
    fun N ↦ (seq N).hA_hol,
    fun N ↦ (seq N).hA_cont,
    fun N z ↦ (seq N).hA_det z,
    fun N z ↦ ⟨(seq N).hg z, (seq N).hG_eq z⟩,
    fun N _ hf hdiv ↦ schurSeq_forward ha hGw hB_z₀ hw_z₀ N hf hdiv⟩
  change let c : ℂ := (Real.sqrt (1 - ‖(seq k).g.val ⟨a k, ha.1 k⟩‖ ^ 2) : ℂ)⁻¹; _
  have hA : (seq (k + 1)).A z =
      ((seq k).A z).mul (schurStepMat ((seq k).g.val ⟨a k, ha.1 k⟩)
          (baseFactor a z₀.val k z)) := rfl
  simp only [hA, schurStepMat, schurConst, diagFactor, SMat2.smul, SMat2.mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end FiniteSchurRecursion

end PaperLib.Complex

end

