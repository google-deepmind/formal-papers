/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SemilinearEllipticSplitting.BlShooting

/-!
# Kwong Wronskian Identities and Clopenness of the One-Zero Crossing Set

For all dimensions $N \ge 1$ and superlinear exponents $p > 2$, this module establishes Kwong's
weighted Wronskian identities for the radial shooting flow `radU` and its linearized variation
`radPhi`, and proves that the one-zero crossing set `shootNegOne` ($\mathcal{N}_1$) is clopen in
the crossing set `shootNeg` ($\mathcal{N}$).

## Main declarations
* `TauCeti.radWronskian`, `TauCeti.hasDerivAt_wronskian_u_phi`,
  `TauCeti.exists_first_zero_radPhi_of_mem_shootGround`: weighted Wronskian $W(u, \varphi)$ and
  existence of the first zero $\tau_1 > 0$ of $\varphi$ for every $\alpha \in \mathcal{G}$.
* `TauCeti.kwongV`, `TauCeti.kwongV'`, `TauCeti.hasDerivAt_wronskian_kwongV_phi`,
  `TauCeti.kwong_wronskian_strictAnti`: Kwong's auxiliary function $v_k = r u' + k u$ and strict
  monotonicity of $W(v_{k_1}, \varphi)$ on $[\tau_1, T]$.
* `TauCeti.shootNegOne`, `TauCeti.isOpen_shootNegOne`,
  `TauCeti.isClosed_in_shootNeg_shootNegOne`: clopenness of the one-zero crossing set
  $\mathcal{N}_1$ in $\mathcal{N}$.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

section KwongWronskian

/-! ### Section 1: Wronskian `W(u, φ)` and Kwong's `W(v_{k₁}, φ)` -/

/-- Weighted Wronskian `W(f, g)(r) = r^(N - 1) * (f'(r) g(r) - f(r) g'(r))`. -/
@[expose] noncomputable def radWronskian (N : ℕ) (f f' g g' : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ (N - 1) * (f' r * g r - f r * g' r)

lemma radWronskian_def (N : ℕ) (f f' g g' : ℝ → ℝ) (r : ℝ) :
    radWronskian N f f' g g' r = r ^ (N - 1) * (f' r * g r - f r * g' r) := rfl

@[simp]
lemma radWronskian_self (N : ℕ) (f f' : ℝ → ℝ) (r : ℝ) :
    radWronskian N f f' f f' r = 0 := by
  simp [radWronskian, mul_comm]

/-- Derivative of `W(u, φ)` equals `(p - 2) * r^(N - 1) * u(r)^(p - 1) * φ(r)` when `u(r) ≥ 0`. -/
lemma hasDerivAt_wronskian_u_phi {N : ℕ} (hN : 1 ≤ N) {p α r : ℝ} (hp : 2 < p)
    (hα : 0 ≤ α) (hr : 0 < r) (hu_nn : 0 ≤ radU N hN hp α r) :
    HasDerivAt (radWronskian N (radU N hN hp α) (radV N hN hp α)
        (radPhi N hN hp α) (radPhi' N hN hp α))
      ((p - 2) * r ^ (N - 1) * (radU N hN hp α r) ^ (p - 1) * radPhi N hN hp α r) r := by
  have hu := radU_spec hN hp hα
  have hφ := radPhi_spec hN hp hα
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (N - 1))
      (((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1)) r := by
    simpa using hasDerivAt_pow (N - 1) r
  have hdet : HasDerivAt
      (fun s ↦ radV N hN hp α s * radPhi N hN hp α s - radU N hN hp α s * radPhi' N hN hp α s)
      (((-(((N : ℝ) - 1) / r) * radV N hN hp α r + gExt p (radU N hN hp α r)) *
          radPhi N hN hp α r + radV N hN hp α r * radPhi' N hN hp α r) -
        (radV N hN hp α r * radPhi' N hN hp α r + radU N hN hp α r *
          (-(((N : ℝ) - 1) / r) * radPhi' N hN hp α r +
            gExtDeriv p (radU N hN hp α r) * radPhi N hN hp α r))) r :=
    ((hu.2.2.2.2.2.2 r hr).mul (hφ.2.2.2.2.1 r hr)).sub
      ((hu.2.2.2.2.2.1 r hr).mul (hφ.2.2.2.2.2 r hr))
  change HasDerivAt (fun s ↦ s ^ (N - 1) *
    (radV N hN hp α s * radPhi N hN hp α s - radU N hN hp α s * radPhi' N hN hp α s)) _ r
  convert hpow.mul hdet using 1
  rw [gExt_of_nonneg hu_nn, gExtDeriv_of_nonneg hu_nn]
  have hpow_u : radU N hN hp α r * (radU N hN hp α r) ^ (p - 2) =
      (radU N hN hp α r) ^ (p - 1) := by
    rcases eq_or_lt_of_le hu_nn with h0 | hpos
    · rw [← h0, zero_mul, Real.zero_rpow (by linarith)]
    · conv_rhs => rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hpos, Real.rpow_one]
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  rw [hcast]
  rcases N with _ | _ | m
  · omega
  · simp only [Nat.cast_one, sub_self, zero_div, neg_zero, zero_mul, zero_add, Nat.sub_self,
      pow_zero, one_mul]
    have hdiff : (radU 1 hN hp α r - (radU 1 hN hp α r) ^ (p - 1)) * radPhi 1 hN hp α r -
        radU 1 hN hp α r * (1 - (p - 1) * (radU 1 hN hp α r) ^ (p - 2)) * radPhi 1 hN hp α r =
        (p - 2) * (radU 1 hN hp α r) ^ (p - 1) * radPhi 1 hN hp α r := by
      calc _ = ((p - 1) * (radU 1 hN hp α r * (radU 1 hN hp α r) ^ (p - 2)) -
                  (radU 1 hN hp α r) ^ (p - 1)) * radPhi 1 hN hp α r := by ring
        _ = (p - 2) * (radU 1 hN hp α r) ^ (p - 1) * radPhi 1 hN hp α r := by rw [hpow_u]; ring
    linarith
  · have hsub1 : m + 2 - 1 = m + 1 := rfl
    have hsub2 : m + 1 - 1 = m := rfl
    simp only [hsub1, hsub2]
    have hpow_split : r ^ (m + 1) = r * r ^ m := by ring
    have hr_ne : r ≠ 0 := hr.ne'
    have hrm_ne : r ^ m ≠ 0 := pow_ne_zero _ hr_ne
    have hcancel :
        ((↑(m + 2) : ℝ) - 1) * r ^ m *
            (radV (m + 2) hN hp α r * radPhi (m + 2) hN hp α r -
              radU (m + 2) hN hp α r * radPhi' (m + 2) hN hp α r) +
          r ^ (m + 1) *
            ((-(((↑(m + 2) : ℝ) - 1) / r) * radV (m + 2) hN hp α r +
                (radU (m + 2) hN hp α r - (radU (m + 2) hN hp α r) ^ (p - 1))) *
                radPhi (m + 2) hN hp α r +
              radV (m + 2) hN hp α r * radPhi' (m + 2) hN hp α r -
              (radV (m + 2) hN hp α r * radPhi' (m + 2) hN hp α r +
                radU (m + 2) hN hp α r *
                  (-(((↑(m + 2) : ℝ) - 1) / r) * radPhi' (m + 2) hN hp α r +
                    (1 - (p - 1) * (radU (m + 2) hN hp α r) ^ (p - 2)) *
                      radPhi (m + 2) hN hp α r))) =
        r ^ (m + 1) * ((p - 1) * (radU (m + 2) hN hp α r * (radU (m + 2) hN hp α r) ^ (p - 2)) -
          (radU (m + 2) hN hp α r) ^ (p - 1)) * radPhi (m + 2) hN hp α r := by
      rw [hpow_split]; field_simp [hr_ne, hrm_ne]; ring
    rw [hcancel, hpow_u]; ring

/-- Every ground-state parameter `α ∈ 𝒢` has a first positive zero `τ₁ > 0` of `radPhi α`. -/
lemma exists_first_zero_radPhi_of_mem_shootGround {N : ℕ} (hN : 1 ≤ N) {p α : ℝ} (hp : 2 < p)
    (hα : α ∈ shootGround N hN hp) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ (∀ r ∈ Ico 0 τ₁, 0 < radPhi N hN hp α r) ∧
      radPhi N hN hp α τ₁ = 0 ∧ radPhi' N hN hp α τ₁ < 0 := by
  have hu := radU_spec hN hp (by linarith [hα.1] : 0 ≤ α)
  have hφ := radPhi_spec hN hp (by linarith [hα.1] : 0 ≤ α)
  have hu_pos : ∀ r : ℝ, 0 ≤ r → 0 < radU N hN hp α r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hpos
    · rw [hu.1]; linarith [hα.1]
    · exact (hα.2 r hpos).1
  have hex_nonpos : ∃ r : ℝ, 0 < r ∧ radPhi N hN hp α r ≤ 0 := by
    by_contra hpos_all
    push Not at hpos_all
    have hφ_pos : ∀ r : ℝ, 0 ≤ r → 0 < radPhi N hN hp α r := fun r hr ↦ by
      rcases eq_or_lt_of_le hr with rfl | hpos
      · rw [hφ.1]; exact zero_lt_one
      · exact hpos_all r hpos
    set W : ℝ → ℝ := radWronskian N (radU N hN hp α) (radV N hN hp α)
      (radPhi N hN hp α) (radPhi' N hN hp α)
    have hW0 : W 0 = 0 := by simp [W, radWronskian, hu.2.1, hφ.2.1]
    have hW_deriv : ∀ r : ℝ, 0 < r →
        HasDerivAt W ((p - 2) * r ^ (N - 1) * (radU N hN hp α r) ^ (p - 1) *
          radPhi N hN hp α r) r :=
      fun r hr ↦ hasDerivAt_wronskian_u_phi hN hp (by linarith [hα.1]) hr (hu_pos r hr.le).le
    have hW_cont : Continuous W := by
      unfold W radWronskian
      exact (continuous_id.pow (N - 1)).mul
        ((hu.2.2.2.1.mul hφ.2.2.1).sub (hu.2.2.1.mul hφ.2.2.2.1))
    have hW_mono : StrictMonoOn W (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0) hW_cont.continuousOn fun r hr ↦ by
        rw [interior_Ici] at hr
        rw [(hW_deriv r hr).deriv]
        exact mul_pos (mul_pos (mul_pos (by linarith) (pow_pos hr _))
          (Real.rpow_pos_of_pos (hu_pos r hr.le) _)) (hφ_pos r hr.le)
    set c₀ : ℝ := W 1
    have hc₀ : 0 < c₀ := by rw [← hW0]; exact hW_mono le_rfl zero_le_one zero_lt_one
    have hW_ge : ∀ r : ℝ, 1 ≤ r → c₀ ≤ W r :=
      fun r hr ↦ hW_mono.monotoneOn zero_le_one (by linarith : (0 : ℝ) ≤ r) hr
    obtain ⟨_, C, hC, hdecay⟩ := radU_exp_decay_of_mem_shootGround hN hp hα
    have hlim : Tendsto (fun r : ℝ ↦ r ^ (N - 1) * (radU N hN hp α r) ^ 2) atTop (𝓝 0) := by
      have hpoly : Tendsto (fun r : ℝ ↦ C ^ 2 * (r ^ (N - 1) * Real.exp (-r)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun r : ℝ ↦ r ^ (N - 1) * Real.exp (-r)) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N - 1)
        simpa using h1.const_mul (C ^ 2)
      refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun r hr ↦ by positivity⟩)
        (eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩) hpoly
      have h1 : (radU N hN hp α r) ^ 2 ≤ C ^ 2 * Real.exp (-r) := by
        have hu1 := (hdecay r hr).1
        have hsq := pow_le_pow_left₀ (hu_pos r (by linarith)).le hu1 2
        rw [mul_pow, ← Real.exp_natCast_mul] at hsq
        have heq : (2 : ℕ) * (-r / 2) = -r := by push_cast; ring
        rwa [heq] at hsq
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith : 0 ≤ r) (N - 1))
      linarith
    have hev_small := hlim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < c₀))
    rw [eventually_atTop] at hev_small
    obtain ⟨R₁, hR₁⟩ := hev_small
    set R₀ : ℝ := max 1 R₁
    set q : ℝ → ℝ := fun r ↦ radPhi N hN hp α r / radU N hN hp α r
    have hq_deriv : ∀ r : ℝ, 0 < r →
        HasDerivAt q (-W r / (r ^ (N - 1) * (radU N hN hp α r) ^ 2)) r := fun r hr ↦ by
      have hd := (hφ.2.2.2.2.1 r hr).div (hu.2.2.2.2.2.1 r hr) (hu_pos r hr.le).ne'
      convert hd using 1
      unfold W radWronskian
      have hr_ne : r ^ (N - 1) ≠ 0 := pow_ne_zero _ hr.ne'
      have hu_ne : radU N hN hp α r ≠ 0 := (hu_pos r hr.le).ne'
      field_simp [hr_ne, hu_ne]; ring
    set R₂ : ℝ := R₀ + q R₀ + 1
    have hR₂_gt : R₀ < R₂ := by
      have hq_pos : 0 < q R₀ := div_pos (hφ_pos R₀ (by linarith [le_max_left 1 R₁]))
        (hu_pos R₀ (by linarith [le_max_left 1 R₁]))
      linarith
    have hmvt := exists_hasDerivAt_eq_slope q
      (fun r ↦ -W r / (r ^ (N - 1) * (radU N hN hp α r) ^ 2)) hR₂_gt
      (fun r hr ↦
        (hq_deriv r (by linarith [le_max_left 1 R₁, hr.1])).continuousAt.continuousWithinAt)
      (fun r hr ↦ hq_deriv r (by linarith [le_max_left 1 R₁, hr.1]))
    obtain ⟨c, hc, hslope⟩ := hmvt
    have hc_ge1 : 1 ≤ c := le_trans (le_max_left 1 R₁) hc.1.le
    have hc_geR₁ : R₁ ≤ c := le_trans (le_max_right 1 R₁) hc.1.le
    have hden_pos : 0 < c ^ (N - 1) * (radU N hN hp α c) ^ 2 :=
      mul_pos (pow_pos (by linarith) _) (sq_pos_of_pos (hu_pos c (by linarith)))
    have hden_lt : c ^ (N - 1) * (radU N hN hp α c) ^ 2 < c₀ := hR₁ c hc_geR₁
    have hW_c : c₀ ≤ W c := hW_ge c hc_ge1
    have hderiv_le : -W c / (c ^ (N - 1) * (radU N hN hp α c) ^ 2) ≤ -1 := by
      rw [div_le_iff₀ hden_pos]; linarith
    have hmul : q R₂ - q R₀ =
        (-W c / (c ^ (N - 1) * (radU N hN hp α c) ^ 2)) * (R₂ - R₀) :=
      ((eq_div_iff (sub_ne_zero.mpr hR₂_gt.ne')).mp hslope).symm
    have hq_neg : q R₂ ≤ -1 := by
      nlinarith [mul_le_mul_of_nonneg_right hderiv_le (sub_pos.mpr hR₂_gt).le]
    have hq_pos : 0 < q R₂ := div_pos (hφ_pos R₂ (by linarith [le_max_left 1 R₁]))
      (hu_pos R₂ (by linarith [le_max_left 1 R₁]))
    linarith
  set S : Set ℝ := {r : ℝ | 0 ≤ r ∧ radPhi N hN hp α r ≤ 0}
  have hS_ne : S.Nonempty := by obtain ⟨r, hr, hle⟩ := hex_nonpos; exact ⟨r, hr.le, hle⟩
  have hS_bdd : BddBelow S := ⟨0, fun r hr ↦ hr.1⟩
  have hS_closed : IsClosed S := isClosed_Ici.inter (isClosed_le hφ.2.2.1 continuous_const)
  set τ₁ : ℝ := sInf S
  have hτ₁_mem : τ₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hτ₁_pos : 0 < τ₁ := by
    rcases eq_or_lt_of_le hτ₁_mem.1 with h0 | hpos
    · linarith [hτ₁_mem.2, h0 ▸ hφ.1]
    · exact hpos
  have hpos_before : ∀ r ∈ Ico 0 τ₁, 0 < radPhi N hN hp α r := fun r hr ↦ by
    by_contra hle; push Not at hle
    have hle' : τ₁ ≤ r := csInf_le hS_bdd ⟨hr.1, hle⟩
    linarith [hr.2]
  have hφτ : radPhi N hN hp α τ₁ = 0 := by
    have hge : 0 ≤ radPhi N hN hp α τ₁ := by
      have hten : Tendsto (radPhi N hN hp α) (𝓝[<] τ₁) (𝓝 (radPhi N hN hp α τ₁)) :=
        hφ.2.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hten ?_
      filter_upwards [Ioo_mem_nhdsLT hτ₁_pos] with r hr
      exact (hpos_before r ⟨hr.1.le, hr.2⟩).le
    linarith [hτ₁_mem.2]
  have hφ'τ_neg : radPhi' N hN hp α τ₁ < 0 := by
    have hle : radPhi' N hN hp α τ₁ ≤ 0 := by
      refine le_of_tendsto (hφ.2.2.2.2.1 τ₁ hτ₁_pos).tendsto_slope_zero_left ?_
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hτ₁_pos)] with t ht
      simp only [hφτ, sub_zero, smul_eq_mul, inv_mul_eq_div]
      exact (div_neg_of_pos_of_neg
        (hpos_before (τ₁ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩) ht.2).le
    exact lt_of_le_of_ne hle
      (radPhi_deriv_ne_zero_of_zero hN hp (by linarith [hα.1]) hτ₁_pos hφτ)
  exact ⟨τ₁, hτ₁_pos, hpos_before, hφτ, hφ'τ_neg⟩

/-- Kwong's auxiliary function `v_k(r) = r u'(r) + k u(r)` and its derivative
`v_k'(r) = (2 - N + k) u'(r) + r gExt p (u(r))`. -/
@[expose] noncomputable def kwongV (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) (α k r : ℝ) : ℝ :=
  r * radV N hN hp α r + k * radU N hN hp α r

lemma kwongV_def (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) (α k r : ℝ) :
    kwongV N hN hp α k r = r * radV N hN hp α r + k * radU N hN hp α r := rfl

/-- Radial derivative of Kwong's auxiliary function `v_k(r) = r u'(r) + k u(r)`. -/
@[expose] noncomputable def kwongV' (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) (α k r : ℝ) : ℝ :=
  (2 - (N : ℝ) + k) * radV N hN hp α r + r * gExt p (radU N hN hp α r)

lemma kwongV'_def (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) (α k r : ℝ) :
    kwongV' N hN hp α k r =
      (2 - (N : ℝ) + k) * radV N hN hp α r + r * gExt p (radU N hN hp α r) := rfl

lemma hasDerivAt_kwongV {N : ℕ} (hN : 1 ≤ N) {p α k r : ℝ} (hp : 2 < p)
    (hα : 0 ≤ α) (hr : 0 < r) :
    HasDerivAt (kwongV N hN hp α k) (kwongV' N hN hp α k r) r := by
  have hu := radU_spec hN hp hα
  have h1 := (hasDerivAt_id' r).mul (hu.2.2.2.2.2.2 r hr)
  have h2 := (hu.2.2.2.2.2.1 r hr).const_mul k
  change HasDerivAt (fun s ↦ s * radV N hN hp α s + k * radU N hN hp α s) _ r
  convert h1.add h2 using 1
  unfold kwongV'
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp [hr_ne]; ring

/-- Kwong's Wronskian derivative identity: for `r > 0` with `u(r) ≥ 0`,
`W(v_k, φ)'(r) = r^(N - 1) * (2 u(r) - (2 - (p - 2) k) u(r)^(p - 1)) * φ(r)`. -/
lemma hasDerivAt_wronskian_kwongV_phi {N : ℕ} (hN : 1 ≤ N) {p α k r : ℝ} (hp : 2 < p)
    (hα : 0 ≤ α) (hr : 0 < r) (hu_nn : 0 ≤ radU N hN hp α r) :
    HasDerivAt (radWronskian N (kwongV N hN hp α k) (kwongV' N hN hp α k)
        (radPhi N hN hp α) (radPhi' N hN hp α))
      (r ^ (N - 1) * (2 * radU N hN hp α r -
          (2 - (p - 2) * k) * (radU N hN hp α r) ^ (p - 1)) * radPhi N hN hp α r) r := by
  have hu := radU_spec hN hp hα
  have hφ := radPhi_spec hN hp hα
  have hv_d := hasDerivAt_kwongV hN hp hα hr (k := k)
  have hv'_d : HasDerivAt (kwongV' N hN hp α k)
      ((2 - (N : ℝ) + k) *
          (-(((N : ℝ) - 1) / r) * radV N hN hp α r + gExt p (radU N hN hp α r)) +
        (gExt p (radU N hN hp α r) +
          r * (gExtDeriv p (radU N hN hp α r) * radV N hN hp α r))) r := by
    have h1 := (hu.2.2.2.2.2.2 r hr).const_mul (2 - (N : ℝ) + k)
    have hg : HasDerivAt (fun s ↦ gExt p (radU N hN hp α s))
        (gExtDeriv p (radU N hN hp α r) * radV N hN hp α r) r :=
      (hasDerivAt_gExt hp (radU N hN hp α r)).comp r (hu.2.2.2.2.2.1 r hr)
    have h2 : HasDerivAt (fun s ↦ s * gExt p (radU N hN hp α s))
        (gExt p (radU N hN hp α r) +
          r * (gExtDeriv p (radU N hN hp α r) * radV N hN hp α r)) r := by
      simpa only [one_mul] using (hasDerivAt_id' r).fun_mul hg
    exact h1.fun_add h2
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (N - 1))
      (((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1)) r := by
    simpa using hasDerivAt_pow (N - 1) r
  have hdet := (hv'_d.mul (hφ.2.2.2.2.1 r hr)).sub (hv_d.mul (hφ.2.2.2.2.2 r hr))
  change HasDerivAt (fun s ↦ s ^ (N - 1) * (kwongV' N hN hp α k s * radPhi N hN hp α s -
    kwongV N hN hp α k s * radPhi' N hN hp α s)) _ r
  convert hpow.mul hdet using 1
  simp only [Pi.sub_apply, Pi.mul_apply]
  unfold kwongV kwongV'
  rw [gExt_of_nonneg hu_nn, gExtDeriv_of_nonneg hu_nn]
  have hpow_u : radU N hN hp α r * (radU N hN hp α r) ^ (p - 2) =
      (radU N hN hp α r) ^ (p - 1) := by
    rcases eq_or_lt_of_le hu_nn with h0 | hpos
    · rw [← h0, zero_mul, Real.zero_rpow (by linarith)]
    · conv_rhs => rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hpos, Real.rpow_one]
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  rw [hcast]
  rcases N with _ | _ | m
  · omega
  · simp only [Nat.cast_one, sub_self, zero_div, neg_zero, zero_mul, zero_add, Nat.sub_self,
      pow_zero, one_mul]
    symm
    calc _ = (2 * radU 1 hN hp α r - 2 * (radU 1 hN hp α r) ^ (p - 1) +
                k * ((p - 1) * (radU 1 hN hp α r * (radU 1 hN hp α r) ^ (p - 2)) -
                  (radU 1 hN hp α r) ^ (p - 1))) * radPhi 1 hN hp α r := by ring
      _ = (2 * radU 1 hN hp α r - (2 - (p - 2) * k) * (radU 1 hN hp α r) ^ (p - 1)) *
            radPhi 1 hN hp α r := by rw [hpow_u]; ring
  · have hsub1 : m + 2 - 1 = m + 1 := rfl
    have hsub2 : m + 1 - 1 = m := rfl
    simp only [hsub1, hsub2]
    have hpow_split : r ^ (m + 1) = r * r ^ m := by ring
    have hr_ne : r ≠ 0 := hr.ne'
    have hrm_ne : r ^ m ≠ 0 := pow_ne_zero _ hr_ne
    have hcancel :
        ((↑(m + 2) : ℝ) - 1) * r ^ m *
            (((2 - ↑(m + 2) + k) * radV (m + 2) hN hp α r +
                  r * (radU (m + 2) hN hp α r - (radU (m + 2) hN hp α r) ^ (p - 1))) *
                radPhi (m + 2) hN hp α r -
              (r * radV (m + 2) hN hp α r + k * radU (m + 2) hN hp α r) *
                radPhi' (m + 2) hN hp α r) +
          r ^ (m + 1) *
            ((((2 - ↑(m + 2) + k) *
                      (-(((↑(m + 2) : ℝ) - 1) / r) * radV (m + 2) hN hp α r +
                        (radU (m + 2) hN hp α r - (radU (m + 2) hN hp α r) ^ (p - 1))) +
                    (radU (m + 2) hN hp α r - (radU (m + 2) hN hp α r) ^ (p - 1) +
                      r * ((1 - (p - 1) * (radU (m + 2) hN hp α r) ^ (p - 2)) *
                        radV (m + 2) hN hp α r))) *
                  radPhi (m + 2) hN hp α r +
                ((2 - ↑(m + 2) + k) * radV (m + 2) hN hp α r +
                    r * (radU (m + 2) hN hp α r - (radU (m + 2) hN hp α r) ^ (p - 1))) *
                  radPhi' (m + 2) hN hp α r) -
              (((2 - ↑(m + 2) + k) * radV (m + 2) hN hp α r +
                    r * (radU (m + 2) hN hp α r - (radU (m + 2) hN hp α r) ^ (p - 1))) *
                  radPhi' (m + 2) hN hp α r +
                (r * radV (m + 2) hN hp α r + k * radU (m + 2) hN hp α r) *
                  (-(((↑(m + 2) : ℝ) - 1) / r) * radPhi' (m + 2) hN hp α r +
                    (1 - (p - 1) * (radU (m + 2) hN hp α r) ^ (p - 2)) *
                      radPhi (m + 2) hN hp α r))) =
        r ^ (m + 1) * (2 * radU (m + 2) hN hp α r - 2 * (radU (m + 2) hN hp α r) ^ (p - 1) +
            k * ((p - 1) * (radU (m + 2) hN hp α r * (radU (m + 2) hN hp α r) ^ (p - 2)) -
              (radU (m + 2) hN hp α r) ^ (p - 1))) * radPhi (m + 2) hN hp α r := by
      rw [hpow_split]; field_simp [hr_ne, hrm_ne]; ring
    rw [hcancel, hpow_u]; ring

/-- Kwong's key Wronskian lemma: if `u > 0` and `u' < 0` on `(0, T)` (with `u(T) ≥ 0`), and `φ`
has first zero `τ₁ ∈ (0, T)` and remains `< 0` on `(τ₁, T)`, then with
`k₁ = -τ₁ u'(τ₁) / u(τ₁)` we have `W(v_{k₁}, φ)(τ₁) = 0` and `W(v_{k₁}, φ)` is strictly
decreasing on `[τ₁, T]`. -/
lemma kwong_wronskian_strictAnti {N : ℕ} (hN : 1 ≤ N) {p α τ₁ T : ℝ} (hp : 2 < p)
    (hα : 1 < α) (hτ₁ : 0 < τ₁) (hτ₁T : τ₁ < T)
    (hu_pos : ∀ r ∈ Ico 0 T, 0 < radU N hN hp α r) (hu_T : 0 ≤ radU N hN hp α T)
    (hv_neg : ∀ r ∈ Ioo 0 T, radV N hN hp α r < 0)
    (hφ_pos : ∀ r ∈ Ico 0 τ₁, 0 < radPhi N hN hp α r)
    (hφ_τ : radPhi N hN hp α τ₁ = 0)
    (hφ_neg : ∀ r ∈ Ioo τ₁ T, radPhi N hN hp α r < 0) :
    let k₁ : ℝ := -(τ₁ * radV N hN hp α τ₁) / radU N hN hp α τ₁
    let Wk : ℝ → ℝ := radWronskian N (kwongV N hN hp α k₁) (kwongV' N hN hp α k₁)
      (radPhi N hN hp α) (radPhi' N hN hp α)
    Wk τ₁ = 0 ∧ StrictAntiOn Wk (Icc τ₁ T) := by
  intro k₁ Wk
  have hu := radU_spec hN hp (by linarith : 0 ≤ α)
  have hφ := radPhi_spec hN hp (by linarith : 0 ≤ α)
  have hu_nn : ∀ r ∈ Icc 0 T, 0 ≤ radU N hN hp α r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · exact hu_T
    · exact (hu_pos r ⟨hr.1, hlt⟩).le
  have hu_anti : StrictAntiOn (radU N hN hp α) (Icc 0 T) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 T) hu.2.2.1.continuousOn fun r hr ↦ by
      rw [interior_Icc] at hr
      rw [(hu.2.2.2.2.2.1 r hr.1).deriv]
      exact hv_neg r hr
  have hWk_cont : Continuous Wk := by
    unfold Wk radWronskian kwongV kwongV'
    exact (continuous_id.pow (N - 1)).mul
      ((((continuous_const.mul hu.2.2.2.1).add
        (continuous_id.mul ((continuous_gExt hp).comp hu.2.2.1))).mul hφ.2.2.1).sub
        (((continuous_id.mul hu.2.2.2.1).add (continuous_const.mul hu.2.2.1)).mul hφ.2.2.2.1))
  have hWk_deriv : ∀ r ∈ Ioo 0 T,
      HasDerivAt Wk (r ^ (N - 1) * (2 * radU N hN hp α r -
          (2 - (p - 2) * k₁) * (radU N hN hp α r) ^ (p - 1)) * radPhi N hN hp α r) r :=
    fun r hr ↦
      hasDerivAt_wronskian_kwongV_phi hN hp (by linarith) hr.1 (hu_nn r ⟨hr.1.le, hr.2.le⟩)
  have hWk0 : Wk 0 = 0 := by
    simp [Wk, radWronskian, kwongV, kwongV', hu.2.1, hφ.2.1]
  have hvk_τ : kwongV N hN hp α k₁ τ₁ = 0 := by
    unfold kwongV
    dsimp only [k₁]
    have hne : radU N hN hp α τ₁ ≠ 0 := (hu_pos τ₁ ⟨hτ₁.le, hτ₁T⟩).ne'
    field_simp [hne]; ring
  have hWk_τ : Wk τ₁ = 0 := by
    simp [Wk, radWronskian, hvk_τ, hφ_τ]
  set L : ℝ → ℝ := fun r ↦
    2 * radU N hN hp α r - (2 - (p - 2) * k₁) * (radU N hN hp α r) ^ (p - 1)
  have hL_cont : Continuous L :=
    (continuous_const.mul hu.2.2.1).sub
      (continuous_const.mul (hu.2.2.1.rpow_const fun _ ↦ Or.inr (by linarith)))
  have hint_zero : ∫ r in (0 : ℝ)..τ₁, r ^ (N - 1) * L r * radPhi N hN hp α r = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ₁.le
      hWk_cont.continuousOn (fun r hr ↦ hWk_deriv r ⟨hr.1, lt_trans hr.2 hτ₁T⟩)
      ((((continuous_id.pow (N - 1)).mul hL_cont).mul
        hφ.2.2.1).continuousOn.intervalIntegrable_of_Icc hτ₁.le)
    rw [hWk_τ, hWk0, sub_self] at hftc
    exact hftc
  set c : ℝ := 1 - (p - 2) * k₁ / 2
  have hL_fac : ∀ r ∈ Ico 0 T,
      L r = 2 * radU N hN hp α r * (1 - c * (radU N hN hp α r) ^ (p - 2)) := fun r hr ↦ by
    have hur := hu_pos r hr
    have hpow : (radU N hN hp α r) ^ (p - 1) =
        radU N hN hp α r * (radU N hN hp α r) ^ (p - 2) := by
      conv_lhs => rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hur, Real.rpow_one]
    dsimp only [L, c]
    rw [hpow]; ring
  have hint_cont : Continuous (fun r : ℝ ↦ r ^ (N - 1) * L r * radPhi N hN hp α r) :=
    ((continuous_pow (N - 1)).mul hL_cont).mul hφ.2.2.1
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle
    have hpos_int : 0 < ∫ r in (0 : ℝ)..τ₁, r ^ (N - 1) * L r * radPhi N hN hp α r := by
      refine intervalIntegral.integral_pos hτ₁ hint_cont.continuousOn
        (fun r hr ↦ ?_) ⟨τ₁ / 2, ⟨(half_pos hτ₁).le, (half_lt_self hτ₁).le⟩, ?_⟩
      · have hrT : r ∈ Ico 0 T := ⟨hr.1.le, lt_of_le_of_lt hr.2 hτ₁T⟩
        rw [hL_fac r hrT]
        have h1 : 0 ≤ 1 - c * (radU N hN hp α r) ^ (p - 2) := by
          have : c * (radU N hN hp α r) ^ (p - 2) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hle (Real.rpow_nonneg (hu_pos r hrT).le _)
          linarith
        have hφ_nn : 0 ≤ radPhi N hN hp α r := by
          rcases eq_or_lt_of_le hr.2 with rfl | hlt
          · rw [hφ_τ]
          · exact (hφ_pos r ⟨hr.1.le, hlt⟩).le
        exact mul_nonneg (mul_nonneg (pow_nonneg hr.1.le _)
          (mul_nonneg (by linarith [hu_pos r hrT]) h1)) hφ_nn
      · have hm_in : τ₁ / 2 ∈ Ico 0 T :=
          ⟨(half_pos hτ₁).le, lt_trans (half_lt_self hτ₁) hτ₁T⟩
        rw [hL_fac (τ₁ / 2) hm_in]
        have h1 : 0 < 1 - c * (radU N hN hp α (τ₁ / 2)) ^ (p - 2) := by
          have : c * (radU N hN hp α (τ₁ / 2)) ^ (p - 2) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hle (Real.rpow_nonneg (hu_pos _ hm_in).le _)
          linarith
        exact mul_pos (mul_pos (pow_pos (half_pos hτ₁) _)
          (mul_pos (by linarith [hu_pos _ hm_in]) h1))
          (hφ_pos (τ₁ / 2) ⟨(half_pos hτ₁).le, half_lt_self hτ₁⟩)
    linarith
  have hfac_τ_pos : 0 < 1 - c * (radU N hN hp α τ₁) ^ (p - 2) := by
    by_contra hle; push Not at hle
    have hneg_int : ∫ r in (0 : ℝ)..τ₁, r ^ (N - 1) * L r * radPhi N hN hp α r < 0 := by
      have hpos_neg : 0 < ∫ r in (0 : ℝ)..τ₁, -(r ^ (N - 1) * L r * radPhi N hN hp α r) := by
        refine intervalIntegral.integral_pos hτ₁ hint_cont.neg.continuousOn
          (fun r hr ↦ ?_) ⟨τ₁ / 2, ⟨(half_pos hτ₁).le, (half_lt_self hτ₁).le⟩, ?_⟩
        · have hrT : r ∈ Ico 0 T := ⟨hr.1.le, lt_of_le_of_lt hr.2 hτ₁T⟩
          rw [neg_nonneg, hL_fac r hrT]
          have hu_ge : radU N hN hp α τ₁ ≤ radU N hN hp α r :=
            hu_anti.antitoneOn ⟨hr.1.le, hrT.2.le⟩ ⟨hτ₁.le, hτ₁T.le⟩ hr.2
          have hpow_ge : (radU N hN hp α τ₁) ^ (p - 2) ≤ (radU N hN hp α r) ^ (p - 2) :=
            Real.rpow_le_rpow (hu_pos τ₁ ⟨hτ₁.le, hτ₁T⟩).le hu_ge (by linarith)
          have h1 : 1 - c * (radU N hN hp α r) ^ (p - 2) ≤ 0 := by nlinarith
          have hφ_nn : 0 ≤ radPhi N hN hp α r := by
            rcases eq_or_lt_of_le hr.2 with rfl | hlt
            · rw [hφ_τ]
            · exact (hφ_pos r ⟨hr.1.le, hlt⟩).le
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr.1.le _)
              (mul_nonpos_of_nonneg_of_nonpos (by linarith [hu_pos r hrT]) h1)) hφ_nn
        · have hm_in : τ₁ / 2 ∈ Ico 0 T :=
            ⟨(half_pos hτ₁).le, lt_trans (half_lt_self hτ₁) hτ₁T⟩
          rw [neg_pos, hL_fac (τ₁ / 2) hm_in]
          have hu_gt : radU N hN hp α τ₁ < radU N hN hp α (τ₁ / 2) :=
            hu_anti ⟨(half_pos hτ₁).le, hm_in.2.le⟩ ⟨hτ₁.le, hτ₁T.le⟩ (half_lt_self hτ₁)
          have hpow_gt :
              (radU N hN hp α τ₁) ^ (p - 2) < (radU N hN hp α (τ₁ / 2)) ^ (p - 2) :=
            Real.rpow_lt_rpow (hu_pos τ₁ ⟨hτ₁.le, hτ₁T⟩).le hu_gt (by linarith)
          have h1 : 1 - c * (radU N hN hp α (τ₁ / 2)) ^ (p - 2) < 0 := by nlinarith
          exact mul_neg_of_neg_of_pos
            (mul_neg_of_pos_of_neg (pow_pos (half_pos hτ₁) _)
              (mul_neg_of_pos_of_neg (by linarith [hu_pos _ hm_in]) h1))
            (hφ_pos (τ₁ / 2) ⟨(half_pos hτ₁).le, half_lt_self hτ₁⟩)
      rw [intervalIntegral.integral_neg] at hpos_neg; linarith
    linarith
  refine ⟨hWk_τ,
    strictAntiOn_of_deriv_neg (convex_Icc τ₁ T) hWk_cont.continuousOn fun r hr ↦ ?_⟩
  rw [interior_Icc] at hr
  rw [(hWk_deriv r ⟨lt_trans hτ₁ hr.1, hr.2⟩).deriv]
  have hrT : r ∈ Ico 0 T := ⟨(lt_trans hτ₁ hr.1).le, hr.2⟩
  have hL_pos : 0 < 2 * radU N hN hp α r -
      (2 - (p - 2) * k₁) * (radU N hN hp α r) ^ (p - 1) := by
    change 0 < L r
    rw [hL_fac r hrT]
    have hu_lt : radU N hN hp α r < radU N hN hp α τ₁ :=
      hu_anti ⟨hτ₁.le, hτ₁T.le⟩ ⟨hrT.1, hr.2.le⟩ hr.1
    have hpow_lt : (radU N hN hp α r) ^ (p - 2) < (radU N hN hp α τ₁) ^ (p - 2) :=
      Real.rpow_lt_rpow (hu_pos r hrT).le hu_lt (by linarith)
    have h1 : 0 < 1 - c * (radU N hN hp α r) ^ (p - 2) := by nlinarith
    exact mul_pos (by linarith [hu_pos r hrT]) h1
  exact mul_neg_of_pos_of_neg (mul_pos (pow_pos (lt_trans hτ₁ hr.1) _) hL_pos) (hφ_neg r hr)

/-! ### Section 2: Clopenness of `𝒩₁`, local shooting, and Morse-index-one uniqueness -/

/-- One-zero crossing set `𝒩₁ ⊆ 𝒩`: crossing trajectories whose linearized variation `radPhi`
has a unique zero `τ₁ ∈ (0, b)` on `[0, b]` and stays strictly negative on `(τ₁, b]`. -/
@[expose] def shootNegOne (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) : Set ℝ :=
  {α : ℝ | 1 < α ∧ ∃ b : ℝ, 0 < b ∧ (∀ r ∈ Ico 0 b, 0 < radU N hN hp α r) ∧
    radU N hN hp α b = 0 ∧
    ∃ τ₁ ∈ Ioo 0 b, (∀ r ∈ Ico 0 τ₁, 0 < radPhi N hN hp α r) ∧
      radPhi N hN hp α τ₁ = 0 ∧ (∀ r ∈ Ioc τ₁ b, radPhi N hN hp α r < 0)}

/-- At the first zero `τ₁ > 0` of `radPhi α`, the derivative `radPhi' α τ₁` is strictly negative. -/
lemma radPhi'_neg_at_first_zero {N : ℕ} (hN : 1 ≤ N) {p α τ₁ : ℝ} (hp : 2 < p)
    (hα : 0 ≤ α) (hτ₁ : 0 < τ₁) (hpos : ∀ r ∈ Ico 0 τ₁, 0 < radPhi N hN hp α r)
    (hφ0 : radPhi N hN hp α τ₁ = 0) : radPhi' N hN hp α τ₁ < 0 := by
  have hφ := radPhi_spec hN hp hα
  have hle : radPhi' N hN hp α τ₁ ≤ 0 := by
    have hten := (hφ.2.2.2.2.1 τ₁ hτ₁).tendsto_slope_zero_left
    refine le_of_tendsto hten ?_
    filter_upwards [Ioo_mem_nhdsLT (show -τ₁ < 0 by linarith)] with t ht
    simp only [hφ0, sub_zero, smul_eq_mul, inv_mul_eq_div]
    exact (div_neg_of_pos_of_neg (hpos (τ₁ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩) ht.2).le
  exact lt_of_le_of_ne hle (radPhi_deriv_ne_zero_of_zero hN hp hα hτ₁ hφ0)

/-- For every crossing parameter `α ∈ 𝒩` with first zero `b > 0`, `radPhi α` has a first zero
`τ₁ ∈ (0, b)`. -/
lemma exists_first_zero_radPhi_of_mem_shootNeg {N : ℕ} (hN : 1 ≤ N) {p α b : ℝ} (hp : 2 < p)
    (hα : 1 < α) (hb : 0 < b) (hpos : ∀ r ∈ Ico 0 b, 0 < radU N hN hp α r)
    (hub : radU N hN hp α b = 0) :
    ∃ τ₁ ∈ Ioo 0 b, (∀ r ∈ Ico 0 τ₁, 0 < radPhi N hN hp α r) ∧
      radPhi N hN hp α τ₁ = 0 := by
  have hu := radU_spec hN hp (by linarith : 0 ≤ α)
  have hφ := radPhi_spec hN hp (by linarith : 0 ≤ α)
  have hvb : radV N hN hp α b < 0 :=
    radV_neg_on_crossing hN hp hα hb hpos hub b ⟨hb, le_rfl⟩
  have hex : ∃ r ∈ Ioo 0 b, radPhi N hN hp α r ≤ 0 := by
    by_contra hnot
    push Not at hnot
    have hφ_pos : ∀ r ∈ Ico 0 b, 0 < radPhi N hN hp α r := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hrp
      · rw [hφ.1]; exact zero_lt_one
      · exact hnot r ⟨hrp, hr.2⟩
    have hφb_nn : 0 ≤ radPhi N hN hp α b := by
      have hten : Tendsto (radPhi N hN hp α) (𝓝[<] b) (𝓝 (radPhi N hN hp α b)) :=
        hφ.2.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hten ?_
      filter_upwards [Ioo_mem_nhdsLT hb] with r hr
      exact (hφ_pos r ⟨hr.1.le, hr.2⟩).le
    set W : ℝ → ℝ := radWronskian N (radU N hN hp α) (radV N hN hp α)
      (radPhi N hN hp α) (radPhi' N hN hp α)
    have hW_cont : Continuous W :=
      (continuous_id.pow (N - 1)).mul
        ((hu.2.2.2.1.mul hφ.2.2.1).sub (hu.2.2.1.mul hφ.2.2.2.1))
    set F : ℝ → ℝ := fun r ↦
      (p - 2) * r ^ (N - 1) * (radU N hN hp α r) ^ (p - 1) * radPhi N hN hp α r
    have hF_cont : Continuous F :=
      (((continuous_const.mul (continuous_id.pow (N - 1))).mul
        (hu.2.2.1.rpow_const fun _ ↦ Or.inr (by linarith))).mul hφ.2.2.1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hW_cont.continuousOn
      (fun r hr ↦ hasDerivAt_wronskian_u_phi hN hp (by linarith) hr.1
        (hpos r ⟨hr.1.le, hr.2⟩).le)
      (hF_cont.continuousOn.intervalIntegrable_of_Icc hb.le)
    have hW0 : W 0 = 0 := by simp [W, radWronskian, hu.2.1, hφ.2.1]
    have hWb_le : W b ≤ 0 := by
      simp only [W, radWronskian, hub, zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hb.le _)
        (mul_nonpos_of_nonpos_of_nonneg hvb.le hφb_nn)
    have hint_pos : 0 < ∫ r in (0 : ℝ)..b, F r := by
      refine intervalIntegral.integral_pos hb hF_cont.continuousOn (fun r hr ↦ ?_)
        ⟨b / 2, ⟨(half_pos hb).le, (half_lt_self hb).le⟩, ?_⟩
      · have hur_nn : 0 ≤ radU N hN hp α r := by
          rcases eq_or_lt_of_le hr.2 with rfl | hlt
          · rw [hub]
          · exact (hpos r ⟨hr.1.le, hlt⟩).le
        have hφr_nn : 0 ≤ radPhi N hN hp α r := by
          rcases eq_or_lt_of_le hr.2 with rfl | hlt
          · exact hφb_nn
          · exact (hφ_pos r ⟨hr.1.le, hlt⟩).le
        exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hr.1.le _))
          (Real.rpow_nonneg hur_nn _)) hφr_nn
      · exact mul_pos (mul_pos (mul_pos (by linarith) (pow_pos (half_pos hb) _))
          (Real.rpow_pos_of_pos (hpos (b / 2) ⟨(half_pos hb).le, half_lt_self hb⟩) _))
          (hφ_pos (b / 2) ⟨(half_pos hb).le, half_lt_self hb⟩)
    rw [hW0, sub_zero] at hftc
    linarith
  set S : Set ℝ := {r : ℝ | 0 ≤ r ∧ radPhi N hN hp α r ≤ 0}
  obtain ⟨r₁, hr₁, hφ_le⟩ := hex
  have hS_ne : S.Nonempty := ⟨r₁, hr₁.1.le, hφ_le⟩
  have hS_bdd : BddBelow S := ⟨0, fun r hr ↦ hr.1⟩
  have hS_closed : IsClosed S := isClosed_Ici.inter (isClosed_le hφ.2.2.1 continuous_const)
  set τ₁ : ℝ := sInf S
  have hτ_mem : τ₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hτ_pos : 0 < τ₁ := by
    rcases eq_or_lt_of_le hτ_mem.1 with h0 | hpos'
    · linarith [hτ_mem.2, h0 ▸ hφ.1]
    · exact hpos'
  have hτ_lt : τ₁ < b :=
    lt_of_le_of_lt (csInf_le hS_bdd ⟨hr₁.1.le, hφ_le⟩) hr₁.2
  have hφ_before : ∀ r ∈ Ico 0 τ₁, 0 < radPhi N hN hp α r := fun r hr ↦ by
    by_contra hle
    push Not at hle
    have hle' : τ₁ ≤ r := csInf_le hS_bdd ⟨hr.1, hle⟩
    linarith [hr.2]
  have hφ_τ : radPhi N hN hp α τ₁ = 0 := by
    have hge : 0 ≤ radPhi N hN hp α τ₁ := by
      have hten : Tendsto (radPhi N hN hp α) (𝓝[<] τ₁) (𝓝 (radPhi N hN hp α τ₁)) :=
        hφ.2.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hten ?_
      filter_upwards [Ioo_mem_nhdsLT hτ_pos] with r hr
      exact (hφ_before r ⟨hr.1.le, hr.2⟩).le
    linarith [hτ_mem.2]
  exact ⟨τ₁, ⟨hτ_pos, hτ_lt⟩, hφ_before, hφ_τ⟩

/-- The one-zero crossing set `𝒩₁` is open in `ℝ`. -/
theorem isOpen_shootNegOne {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) :
    IsOpen (shootNegOne N hN hp) := by
  rw [isOpen_iff_mem_nhds]
  intro α ⟨hα, b, hb, hpos_b, hub, τ₁, hτ₁, hφ_pos, hφ_τ, hφ_neg⟩
  have hu := radU_spec hN hp (by linarith : 0 ≤ α)
  have hφ := radPhi_spec hN hp (by linarith : 0 ≤ α)
  have hvb : radV N hN hp α b < 0 :=
    radV_neg_on_crossing hN hp hα hb hpos_b hub b ⟨hb, le_rfl⟩
  have hφ'τ : radPhi' N hN hp α τ₁ < 0 :=
    radPhi'_neg_at_first_zero hN hp (by linarith) hτ₁.1 hφ_pos hφ_τ
  -- Choose `η₁ > 0` with `[τ₁ - η₁, τ₁ + η₁] ⊂ (0, b)` on which `radPhi' α < 0`.
  have hev_φ' := (hφ.2.2.2.1.continuousAt (x := τ₁)).tendsto.eventually (Iio_mem_nhds hφ'τ)
  rw [Metric.eventually_nhds_iff] at hev_φ'
  obtain ⟨δ₁, hδ₁, hball_φ'⟩ := hev_φ'
  set η₁ : ℝ := min (min (τ₁ / 2) ((b - τ₁) / 2)) (δ₁ / 2)
  have hη₁ : 0 < η₁ := lt_min (lt_min (half_pos hτ₁.1) (by linarith [hτ₁.2])) (half_pos hδ₁)
  have hτ_sub_pos : 0 < τ₁ - η₁ := by
    have : η₁ ≤ τ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith [hτ₁.1]
  have hτ_add_lt : τ₁ + η₁ < b := by
    have : η₁ ≤ (b - τ₁) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [hτ₁.2]
  have hφ'_neg_on : ∀ r ∈ Icc (τ₁ - η₁) (τ₁ + η₁), radPhi' N hN hp α r < 0 := fun r hr ↦ by
    have hη_le : η₁ ≤ δ₁ / 2 := min_le_right _ _
    exact hball_φ' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  -- Choose `η₂ > 0` with `u(α, b + η₂) < 0` and `φ(α, r) < 0` on `[b, b + η₂]`.
  have hev_u := (hu.2.2.2.2.2.1 b hb).tendsto_slope_zero_right.eventually (Iio_mem_nhds hvb)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_u
  obtain ⟨δ₂, hδ₂, hball_u⟩ := hev_u
  have hφb_neg : radPhi N hN hp α b < 0 := hφ_neg b ⟨hτ₁.2, le_rfl⟩
  have hev_φb := (hφ.2.2.1.continuousAt (x := b)).tendsto.eventually (Iio_mem_nhds hφb_neg)
  rw [Metric.eventually_nhds_iff] at hev_φb
  obtain ⟨δ₃, hδ₃, hball_φb⟩ := hev_φb
  set η₂ : ℝ := min (δ₂ / 2) (δ₃ / 2)
  have hη₂ : 0 < η₂ := lt_min (half_pos hδ₂) (half_pos hδ₃)
  have hu_bη : radU N hN hp α (b + η₂) < 0 := by
    have hη_lt : η₂ < δ₂ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₂)
    have hs := hball_u (by rw [Real.dist_eq, sub_zero, abs_of_pos hη₂]; exact hη_lt) hη₂
    simp only [hub, sub_zero, smul_eq_mul, inv_mul_eq_div] at hs
    have hmul := mul_neg_of_neg_of_pos hs hη₂
    rwa [div_mul_cancel₀ _ hη₂.ne'] at hmul
  set R : ℝ := b + η₂
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hφ_neg_tail : ∀ r ∈ Icc (τ₁ + η₁) R, radPhi N hN hp α r < 0 := fun r hr ↦ by
    by_cases hle : r ≤ b
    · exact hφ_neg r ⟨by linarith [hr.1], hle⟩
    · push Not at hle
      have hη_le : η₂ ≤ δ₃ / 2 := min_le_right _ _
      exact hball_φb (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        dsimp only [R] at hr; linarith [hr.2])
  -- Extract strict compactness margins on the four compact intervals.
  obtain ⟨r₁, hr₁_mem, hr₁_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hτ_sub_pos.le) (hφ.2.2.1.continuousOn (s := Icc 0 (τ₁ - η₁)))
  obtain ⟨r₂, hr₂_mem, hr₂_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : τ₁ - η₁ ≤ τ₁ + η₁))
    (hφ.2.2.2.1.continuousOn (s := Icc (τ₁ - η₁) (τ₁ + η₁)))
  obtain ⟨r₃, hr₃_mem, hr₃_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by dsimp only [R]; linarith))
    (hφ.2.2.1.continuousOn (s := Icc (τ₁ + η₁) R))
  obtain ⟨r₄, hr₄_mem, hr₄_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : (0 : ℝ) ≤ τ₁ + η₁))
    (hu.2.2.1.continuousOn (s := Icc 0 (τ₁ + η₁)))
  set m_φ : ℝ := min (radPhi N hN hp α r₁)
    (min (-radPhi' N hN hp α r₂) (-radPhi N hN hp α r₃))
  have hm_φ : 0 < m_φ :=
    lt_min (hφ_pos r₁ ⟨hr₁_mem.1, by linarith [hr₁_mem.2]⟩)
      (lt_min (by linarith [hφ'_neg_on r₂ hr₂_mem]) (by linarith [hφ_neg_tail r₃ hr₃_mem]))
  set m_u : ℝ := min (radU N hN hp α r₄) (-radU N hN hp α R)
  have hm_u : 0 < m_u :=
    lt_min (hpos_b r₄ ⟨hr₄_mem.1, lt_of_le_of_lt hr₄_mem.2 hτ_add_lt⟩) (by linarith [hu_bη])
  obtain ⟨C_u, hCu_pos, hCu⟩ := radU_lipschitz_in_alpha hN hp (A := α + 1) hR_pos
  obtain ⟨δ_φ, hδ_φ, hCφ⟩ :=
    radPhi_uniform_continuous_in_alpha hN hp (by linarith : 0 ≤ α) hR_pos (half_pos hm_φ)
  set δ : ℝ := min (min (α - 1) 1) (min (m_u / (2 * C_u)) δ_φ)
  have hδ : 0 < δ :=
    lt_min (lt_min (by linarith) zero_lt_one) (lt_min (by positivity) hδ_φ)
  refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun β hβ ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hβ
  have hβ_gt1 : 1 < β := by
    have hlt := lt_of_lt_of_le hβ ((min_le_left _ _).trans (min_le_left _ _))
    linarith [(abs_lt.mp hlt).1]
  have hβ_mem : β ∈ Icc (0 : ℝ) (α + 1) := by
    have hlt := lt_of_lt_of_le hβ ((min_le_left _ _).trans (min_le_right _ _))
    exact ⟨by linarith, by linarith [(abs_lt.mp hlt).2]⟩
  have hCu_lt : C_u * |β - α| < m_u / 2 := by
    have hlt := lt_of_lt_of_le hβ ((min_le_right _ _).trans (min_le_left _ _))
    have := (lt_div_iff₀' (by positivity : 0 < 2 * C_u)).mp hlt
    linarith
  have hβ_dφ : |β - α| < δ_φ :=
    lt_of_lt_of_le hβ ((min_le_right _ _).trans (min_le_right _ _))
  -- `radU β` crosses `0` at some `b_β ∈ (τ₁ + η₁, R)`.
  have huβ_R : radU N hN hp β R < 0 := by
    have hd := (hCu β hβ_mem α ⟨by linarith, by linarith⟩ R ⟨hR_pos.le, le_rfl⟩).1
    have h1 := (abs_le.mp hd).2
    have h2 : m_u ≤ -radU N hN hp α R := min_le_right _ _
    linarith
  obtain ⟨_, bβ, hbβ_pos, hpos_β, hubβ⟩ :=
    mem_shootNeg_of_exists_nonpos hN hp hβ_gt1 hR_pos.le huβ_R.le
  have hbβ_lt_R : bβ < R := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hlt
    · linarith [hEq ▸ hubβ, huβ_R]
    · linarith [hpos_β R ⟨hR_pos.le, hlt⟩, huβ_R]
  have huβ_pos_left : ∀ r ∈ Icc 0 (τ₁ + η₁), 0 < radU N hN hp β r := fun r hr ↦ by
    have hrR : r ∈ Icc 0 R := ⟨hr.1, hr.2.trans (by dsimp only [R]; linarith)⟩
    have hd := (hCu β hβ_mem α ⟨by linarith, by linarith⟩ r hrR).1
    have h1 := (abs_le.mp hd).1
    have h2 : m_u ≤ radU N hN hp α r := (min_le_left _ _).trans (hr₄_min hr)
    linarith
  have hτ_add_lt_bβ : τ₁ + η₁ < bβ := by
    by_contra hle; push Not at hle
    linarith [huβ_pos_left bβ ⟨hbβ_pos.le, hle⟩, hubβ]
  -- Sign and monotonicity of `radPhi β` on `[0, τ₁ - η₁]`, `[τ₁ - η₁, τ₁ + η₁]`, `[τ₁ + η₁, R]`.
  have hφβ := radPhi_spec hN hp (by linarith : 0 ≤ β)
  have hφβ_pos_left : ∀ r ∈ Icc 0 (τ₁ - η₁), 0 < radPhi N hN hp β r := fun r hr ↦ by
    have hrR : r ∈ Icc 0 R := ⟨hr.1, hr.2.trans (by dsimp only [R]; linarith)⟩
    have hd := (hCφ β (by linarith) hβ_dφ r hrR).1
    have h1 := (abs_lt.mp hd).1
    have h2 : m_φ ≤ radPhi N hN hp α r := (min_le_left _ _).trans (hr₁_min hr)
    linarith
  have hφβ'_neg_mid : ∀ r ∈ Icc (τ₁ - η₁) (τ₁ + η₁), radPhi' N hN hp β r < 0 := fun r hr ↦ by
    have hrR : r ∈ Icc 0 R := ⟨by linarith [hr.1], hr.2.trans (by dsimp only [R]; linarith)⟩
    have hd := (hCφ β (by linarith) hβ_dφ r hrR).2
    have h1 := (abs_lt.mp hd).2
    have h2 : m_φ ≤ -radPhi' N hN hp α r :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans (neg_le_neg (hr₂_max hr))
    linarith
  have hφβ_neg_right : ∀ r ∈ Icc (τ₁ + η₁) R, radPhi N hN hp β r < 0 := fun r hr ↦ by
    have hrR : r ∈ Icc 0 R := ⟨by linarith [hr.1], hr.2⟩
    have hd := (hCφ β (by linarith) hβ_dφ r hrR).1
    have h1 := (abs_lt.mp hd).2
    have h2 : m_φ ≤ -radPhi N hN hp α r :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (neg_le_neg (hr₃_max hr))
    linarith
  have hφβ_anti : StrictAntiOn (radPhi N hN hp β) (Icc (τ₁ - η₁) (τ₁ + η₁)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hφβ.2.2.1.continuousOn fun r hr ↦ by
      rw [interior_Icc] at hr
      rw [(hφβ.2.2.2.2.1 r (by linarith [hr.1])).deriv]
      exact hφβ'_neg_mid r ⟨hr.1.le, hr.2.le⟩
  have h0_mem : (0 : ℝ) ∈ Icc (radPhi N hN hp β (τ₁ + η₁)) (radPhi N hN hp β (τ₁ - η₁)) :=
    ⟨(hφβ_neg_right (τ₁ + η₁) ⟨le_rfl, by dsimp only [R]; linarith⟩).le,
      (hφβ_pos_left (τ₁ - η₁) ⟨hτ_sub_pos.le, le_rfl⟩).le⟩
  obtain ⟨τβ, hτβ_mem, hφβ_τ⟩ := intermediate_value_Icc' (by linarith : τ₁ - η₁ ≤ τ₁ + η₁)
    hφβ.2.2.1.continuousOn h0_mem
  have hτβ_gt : τ₁ - η₁ < τβ := by
    rcases eq_or_lt_of_le hτβ_mem.1 with hEq | hlt
    · linarith [hφβ_pos_left (τ₁ - η₁) ⟨hτ_sub_pos.le, le_rfl⟩, hEq ▸ hφβ_τ]
    · exact hlt
  have hτβ_lt : τβ < τ₁ + η₁ := by
    rcases eq_or_lt_of_le hτβ_mem.2 with hEq | hlt
    · linarith [hφβ_neg_right (τ₁ + η₁) ⟨le_rfl, by dsimp only [R]; linarith⟩, hEq ▸ hφβ_τ]
    · exact hlt
  refine ⟨hβ_gt1, bβ, hbβ_pos, hpos_β, hubβ, τβ, ⟨by linarith, by linarith⟩, ?_, hφβ_τ, ?_⟩
  · intro r hr
    by_cases hle : r ≤ τ₁ - η₁
    · exact hφβ_pos_left r ⟨hr.1, hle⟩
    · push Not at hle
      have := hφβ_anti ⟨hle.le, hr.2.le.trans hτβ_mem.2⟩ hτβ_mem hr.2
      linarith
  · intro r hr
    by_cases hle : r ≤ τ₁ + η₁
    · have := hφβ_anti hτβ_mem ⟨hτβ_mem.1.trans hr.1.le, hle⟩ hr.1
      linarith
    · push Not at hle
      exact hφβ_neg_right r ⟨hle.le, hr.2.trans hbβ_lt_R.le⟩

/-- `𝒩₁` is relatively closed in `𝒩`: `𝒩 ∩ closure 𝒩₁ ⊆ 𝒩₁`. -/
theorem isClosed_in_shootNeg_shootNegOne {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) :
    shootNeg N hN hp ∩ closure (shootNegOne N hN hp) ⊆ shootNegOne N hN hp := by
  intro α ⟨⟨hα, b, hb, hpos_b, hub⟩, hclos⟩
  have hu := radU_spec hN hp (by linarith : 0 ≤ α)
  have hφ := radPhi_spec hN hp (by linarith : 0 ≤ α)
  have hvb : radV N hN hp α b < 0 :=
    radV_neg_on_crossing hN hp hα hb hpos_b hub b ⟨hb, le_rfl⟩
  obtain ⟨τ₁, hτ₁, hφ_pos, hφ_τ⟩ :=
    exists_first_zero_radPhi_of_mem_shootNeg hN hp hα hb hpos_b hub
  have hφ'τ : radPhi' N hN hp α τ₁ < 0 :=
    radPhi'_neg_at_first_zero hN hp (by linarith) hτ₁.1 hφ_pos hφ_τ
  -- Step 1: `radPhi α r ≤ 0` for all `r ∈ (τ₁, b]`.
  have hφ_le_zero : ∀ r ∈ Ioc τ₁ b, radPhi N hN hp α r ≤ 0 := by
    intro r₂ hr₂
    by_contra hpos2
    push Not at hpos2
    -- Pick `r₁ ∈ (τ₁, r₂)` with `radPhi α r₁ < 0` using `radPhi' α τ₁ < 0`.
    have hev1 := (hφ.2.2.2.2.1 τ₁ hτ₁.1).tendsto_slope_zero_right.eventually (Iio_mem_nhds hφ'τ)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1
    obtain ⟨δ₁, hδ₁, hball1⟩ := hev1
    set η₁ : ℝ := min (δ₁ / 2) ((r₂ - τ₁) / 2)
    have hη₁ : 0 < η₁ := lt_min (half_pos hδ₁) (by linarith [hr₂.1])
    set r₁ : ℝ := τ₁ + η₁
    have hr₁_gt : τ₁ < r₁ := by dsimp only [r₁]; linarith
    have hr₁_lt : r₁ < r₂ := by
      have : η₁ ≤ (r₂ - τ₁) / 2 := min_le_right _ _
      dsimp only [r₁]; linarith
    have hφ_r₁_neg : radPhi N hN hp α r₁ < 0 := by
      have hη_lt : η₁ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
      have hs := hball1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hη₁]; exact hη_lt) hη₁
      simp only [hφ_τ, sub_zero, smul_eq_mul, inv_mul_eq_div] at hs
      have hmul := mul_neg_of_neg_of_pos hs hη₁
      rwa [div_mul_cancel₀ _ hη₁.ne'] at hmul
    -- Pick `r₃ ∈ (r₁, b)` with `radPhi α r₃ > 0`.
    obtain ⟨r₃, hr₃_gt, hr₃_lt, hφ_r₃_pos⟩ :
        ∃ r₃ : ℝ, r₁ < r₃ ∧ r₃ < b ∧ 0 < radPhi N hN hp α r₃ := by
      rcases eq_or_lt_of_le hr₂.2 with rfl | hlt
      · have hev3 := (hφ.2.2.1.continuousAt (x := r₂)).tendsto.eventually (Ioi_mem_nhds hpos2)
        rw [Metric.eventually_nhds_iff] at hev3
        obtain ⟨δ₃, hδ₃, hball3⟩ := hev3
        set η₃ : ℝ := min (δ₃ / 2) ((r₂ - r₁) / 2)
        have hη₃ : 0 < η₃ := lt_min (half_pos hδ₃) (by linarith)
        refine ⟨r₂ - η₃, ?_, by linarith, hball3 ?_⟩
        · have : η₃ ≤ (r₂ - r₁) / 2 := min_le_right _ _; linarith
        · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hη₃]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₃)
      · exact ⟨r₂, hr₁_lt, hlt, hpos2⟩
    -- Perturb to a nearby `β ∈ 𝒩₁`: `u(β, ·) > 0` on `[0, r₃]`, `φ(β, r₁) < 0`, `φ(β, r₃) > 0`.
    have hr₃_pos : 0 < r₃ := by linarith [hτ₁.1]
    obtain ⟨ru, hru_mem, hru_min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr hr₃_pos.le) (hu.2.2.1.continuousOn (s := Icc 0 r₃))
    have hmu : 0 < radU N hN hp α ru := hpos_b ru ⟨hru_mem.1, lt_of_le_of_lt hru_mem.2 hr₃_lt⟩
    set m_φ : ℝ := min (-radPhi N hN hp α r₁) (radPhi N hN hp α r₃)
    have hm_φ : 0 < m_φ := lt_min (by linarith) hφ_r₃_pos
    obtain ⟨C_u, hCu_pos, hCu⟩ := radU_lipschitz_in_alpha hN hp (A := α + 1) hr₃_pos
    obtain ⟨δ_φ, hδ_φ, hCφ⟩ :=
      radPhi_uniform_continuous_in_alpha hN hp (by linarith : 0 ≤ α) hr₃_pos (half_pos hm_φ)
    set δ : ℝ := min (min (α - 1) 1) (min (radU N hN hp α ru / (2 * C_u)) δ_φ)
    have hδ : 0 < δ :=
      lt_min (lt_min (by linarith) zero_lt_one) (lt_min (by positivity) hδ_φ)
    rw [Metric.mem_closure_iff] at hclos
    obtain ⟨β, hβ_mem1, hβ_dist⟩ := hclos δ hδ
    rw [Real.dist_eq, abs_sub_comm] at hβ_dist
    have hβ_Icc : β ∈ Icc (0 : ℝ) (α + 1) := by
      have h1 := lt_of_lt_of_le hβ_dist ((min_le_left _ _).trans (min_le_left _ _))
      have h2 := lt_of_lt_of_le hβ_dist ((min_le_left _ _).trans (min_le_right _ _))
      exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
    have hCu_lt : C_u * |β - α| < radU N hN hp α ru / 2 := by
      have hlt := lt_of_lt_of_le hβ_dist ((min_le_right _ _).trans (min_le_left _ _))
      have := (lt_div_iff₀' (by positivity : 0 < 2 * C_u)).mp hlt
      linarith
    have hβ_dφ : |β - α| < δ_φ :=
      lt_of_lt_of_le hβ_dist ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨_, bβ, hbβ_pos, hpos_β, hubβ, τβ, hτβ, hφβ_pos, hφβ_τ, hφβ_neg⟩ := hβ_mem1
    have hr₃_lt_bβ : r₃ < bβ := by
      by_contra hle; push Not at hle
      have hd := (hCu β hβ_Icc α ⟨by linarith, by linarith⟩ bβ ⟨hbβ_pos.le, hle⟩).1
      have h1 := (abs_le.mp hd).1
      have h2 : radU N hN hp α ru ≤ radU N hN hp α bβ := hru_min ⟨hbβ_pos.le, hle⟩
      linarith [hubβ]
    have hφβ_r₁_neg : radPhi N hN hp β r₁ < 0 := by
      have hd := (hCφ β hβ_Icc.1 hβ_dφ r₁ ⟨by linarith [hτ₁.1], hr₃_gt.le⟩).1
      have h1 := (abs_lt.mp hd).2
      have h2 : m_φ ≤ -radPhi N hN hp α r₁ := min_le_left _ _
      linarith
    have hφβ_r₃_pos : 0 < radPhi N hN hp β r₃ := by
      have hd := (hCφ β hβ_Icc.1 hβ_dφ r₃ ⟨hr₃_pos.le, le_rfl⟩).1
      have h1 := (abs_lt.mp hd).1
      have h2 : m_φ ≤ radPhi N hN hp α r₃ := min_le_right _ _
      linarith
    have hτβ_lt_r₁ : τβ < r₁ := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with hEq | hlt
      · linarith [hEq ▸ hφβ_τ, hφβ_r₁_neg]
      · linarith [hφβ_pos r₁ ⟨by linarith [hτ₁.1], hlt⟩, hφβ_r₁_neg]
    linarith [hφβ_neg r₃ ⟨lt_trans hτβ_lt_r₁ hr₃_gt, hr₃_lt_bβ.le⟩, hφβ_r₃_pos]
  -- Step 2: Strict negativity on `(τ₁, b)` by interior local-maximum exclusion.
  have hφ_neg_open : ∀ r ∈ Ioo τ₁ b, radPhi N hN hp α r < 0 := fun r hr ↦ by
    refine lt_of_le_of_ne (hφ_le_zero r ⟨hr.1, hr.2.le⟩) fun h0 ↦ ?_
    have hmax : IsLocalMax (radPhi N hN hp α) r := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
      rw [h0]
      exact hφ_le_zero t ⟨ht.1, ht.2.le⟩
    exact radPhi_deriv_ne_zero_of_zero hN hp (by linarith) (lt_trans hτ₁.1 hr.1) h0
      (hmax.hasDerivAt_eq_zero (hφ.2.2.2.2.1 r (lt_trans hτ₁.1 hr.1)))
  -- Step 3: Rule out `radPhi α b = 0` via Kwong's strict monotonicity `Wk(b) < Wk(τ₁) = 0`.
  have hφ_b_neg : radPhi N hN hp α b < 0 := by
    refine lt_of_le_of_ne (hφ_le_zero b ⟨hτ₁.2, le_rfl⟩) fun h0 ↦ ?_
    have hWk := kwong_wronskian_strictAnti hN hp hα hτ₁.1 hτ₁.2 hpos_b (by rw [hub])
      (fun r hr ↦ radV_neg_on_crossing hN hp hα hb hpos_b hub r ⟨hr.1, hr.2.le⟩)
      hφ_pos hφ_τ hφ_neg_open
    have hWk_b_neg :
        radWronskian N (kwongV N hN hp α (-(τ₁ * radV N hN hp α τ₁) / radU N hN hp α τ₁))
          (kwongV' N hN hp α (-(τ₁ * radV N hN hp α τ₁) / radU N hN hp α τ₁))
          (radPhi N hN hp α) (radPhi' N hN hp α) b < 0 := by
      have hlt := hWk.2 ⟨le_rfl, hτ₁.2.le⟩ ⟨hτ₁.2.le, le_rfl⟩ hτ₁.2
      linarith [hWk.1]
    have hφ'b_ge : 0 ≤ radPhi' N hN hp α b := by
      have hten := (hφ.2.2.2.2.1 b hb).tendsto_slope_zero_left
      refine ge_of_tendsto hten ?_
      filter_upwards [Ioo_mem_nhdsLT (show -(b - τ₁) < 0 by linarith [hτ₁.2])] with t ht
      simp only [h0, sub_zero, smul_eq_mul, inv_mul_eq_div]
      exact (div_pos_of_neg_of_neg (hφ_neg_open (b + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        ht.2).le
    have hφ'b_pos : 0 < radPhi' N hN hp α b :=
      lt_of_le_of_ne hφ'b_ge (Ne.symm (radPhi_deriv_ne_zero_of_zero hN hp (by linarith) hb h0))
    have hWk_b_pos :
        0 < radWronskian N (kwongV N hN hp α (-(τ₁ * radV N hN hp α τ₁) / radU N hN hp α τ₁))
          (kwongV' N hN hp α (-(τ₁ * radV N hN hp α τ₁) / radU N hN hp α τ₁))
          (radPhi N hN hp α) (radPhi' N hN hp α) b := by
      simp only [radWronskian, kwongV, h0, hub, mul_zero, add_zero, zero_sub, mul_neg]
      have hneg : b * radV N hN hp α b * radPhi' N hN hp α b < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb hvb) hφ'b_pos
      have : 0 < b ^ (N - 1) * (-(b * radV N hN hp α b * radPhi' N hN hp α b)) :=
        mul_pos (pow_pos hb _) (by linarith)
      linarith
    linarith
  refine ⟨hα, b, hb, hpos_b, hub, τ₁, hτ₁, hφ_pos, hφ_τ, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · exact hφ_b_neg
  · exact hφ_neg_open r ⟨hr.1, hlt⟩


end KwongWronskian

end TauCeti
