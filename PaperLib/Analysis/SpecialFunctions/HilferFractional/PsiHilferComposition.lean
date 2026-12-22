module

public import PaperLib.Analysis.SpecialFunctions.HilferFractional.PsiHilferDerivative

import PaperLib.Analysis.SpecialFunctions.HilferFractional.PsiHilferInversion

/-!
# Right-Inverse Identities for Higher-Order $\psi$-Hilfer Fractional Derivatives

Proves right-inverse composition laws $\mathcal{D}_{a^+}^{\mu, \nu; \psi, n}(I_{a^+}^{\mu; \psi} f)
= f$ on $(a, b)$ for higher-order $\psi$-Hilfer fractional derivatives on $\psi$-weighted Banach
spaces $C_{\gamma; \psi}([a, b]; E)$ over general real Banach spaces $E$ under standard Lean
axioms: unconditionally across $\gamma < 1$ when $\nu = 0$, under the sharp weighted-derivative
criterion on $I_{a^+}^{1 - \nu(2 - \mu); \psi} f$ (together with boundary vanishing of the
intermediate integral and its $\psi$-derivative) when $n = 2$, and across all $n \ge 1$ and
$0 \le \nu \le 1$ when $f$ is continuous on $[a, b]$ with $\delta_\psi f \in C_{\eta; \psi}([a, b];
E)$ (in particular for $f \in C^1([a, b]; E)$ or $f \circ \psi_{[a, b]}^{-1} \in C^m([\psi(a),
\psi(b)]; E)$).

## Main declarations

- `PsiHilfer.psiHilferDerivOrder_psiRiemannLiouvilleIntegral_zero_type`:
  unconditional right-inverse $\mathcal{D}_{a^+}^{\mu, 0; \psi, n}(I_{a^+}^{\mu; \psi} f) = f$ on
  $(a, b)$ for all $n \ge 1$ and $f \in C_{\gamma; \psi}([a, b]; E)$ ($\gamma < 1$).
- `PsiHilfer.psiHilferDerivOrder_two_psiRiemannLiouvilleIntegral`,
  `PsiHilfer.psiHilferDerivOrder_two_psiRiemannLiouvilleIntegral_of_lt`:
  second-order ($n = 2$) right-inverse and boundary-limit vanishing theorems on
  $C_{\gamma; \psi}([a, b]; E)$.
- `PsiHilfer.psiHilferDerivOrder_psiRiemannLiouvilleIntegral_of_psiDeriv_mem`,
  `PsiHilfer.psiHilferDerivOrder_two_psiRiemannLiouvilleIntegral_of_psiDeriv_mem`:
  general-$n$ and $n = 2$ weighted-$C^1$ right-inverse theorems across $0 \le \nu \le 1$.
- `PsiHilfer.psiHilferDerivOrder_psiRiemannLiouvilleIntegral_of_contDiffOn_one`,
  `PsiHilfer.psiHilferDerivOrder_psiRiemannLiouvilleIntegral_of_contDiffOn`:
  smooth $C^1$ and $C^m$ right-inverse theorems across $0 \le \nu \le 1$.
- `PsiHilfer.exists_psiHilferDerivOrder_ne_zero`:
  non-vacuity witness for the range of `psiHilferDerivOrder`.

## References

* Ashwini D. Mali, Kishor D. Kucche, *Nonlocal Boundary Value Problem for Generalized Hilfer
  Implicit Fractional Differential Equations*, arXiv:2001.08479 (2020) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology Interval

namespace PsiHilfer

section NormedHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mem_Ioo_psi_of_mem_Ioo {a b t : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOn a b ψ) (ht : t ∈ Ioo a b) : ψ t ∈ Ioo (ψ a) (ψ b) := by
  have hab : a ≤ b := (ht.1.trans ht.2).le
  have hmono := hψ.strictMonoOn hab
  exact ⟨hmono (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self ht) ht.1,
    hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hab) ht.2⟩

private lemma mem_Ioc_psi_of_mem_Ioc {a b t : ℝ} {ψ : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (ht : t ∈ Ioc a b) : ψ t ∈ Ioc (ψ a) (ψ b) := by
  have hmono := hψ.strictMonoOn hab.le
  refine ⟨hmono (left_mem_Icc.mpr hab.le) (Ioc_subset_Icc_self ht) ht.1, ?_⟩
  rcases ht.2.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (hmono (Ioc_subset_Icc_self ht) (right_mem_Icc.mpr hab.le) hlt).le

private lemma unitalPsiRiemannLiouvilleIntegral_congr_on_Ioo {α a b x : ℝ} {ψ : ℝ → ℝ}
    {f g : ℝ → E} (hx : x ∈ Ioo a b) (h : EqOn f g (Ioo a b)) :
    unitalPsiRiemannLiouvilleIntegral α a ψ f x =
      unitalPsiRiemannLiouvilleIntegral α a ψ g x := by
  rw [unitalPsiRiemannLiouvilleIntegral_def, unitalPsiRiemannLiouvilleIntegral_def]
  split_ifs
  · exact h hx
  · exact psiRiemannLiouvilleIntegral_congr fun t ht ↦ h ⟨ht.1, ht.2.trans hx.2⟩

private lemma iteratedDeriv_sub_rpow_smul_on_Ioo (n : ℕ) {A B w : ℝ} (γ : ℝ) (v : E)
    (hw : w ∈ Ioo A B) :
    (∀ j < n, DifferentiableAt ℝ (iteratedDeriv j (fun s : ℝ ↦ (s - A) ^ γ • v)) w) ∧
      iteratedDeriv n (fun s : ℝ ↦ (s - A) ^ γ • v) w =
        ((∏ k ∈ Finset.range n, (γ - (k : ℝ))) * (w - A) ^ (γ - (n : ℝ))) • v := by
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · have hcd : ContDiffOn ℝ n (fun s : ℝ ↦ (s - A) ^ γ • v) (Ioo A B) := fun z hz ↦
      ((contDiffAt_sub_rpow hz.1).smul contDiffAt_const).contDiffWithinAt
    exact ((hcd.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hj)
      isOpen_Ioo.uniqueDiffOn).differentiableAt (Ioo_mem_nhds hw.1 hw.2)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioo_mem_nhds hw.1 hw.2) fun z hz ↦
        (iteratedDerivWithin_of_isOpen isOpen_Ioo hz).symm)
  · rw [iteratedDeriv_smul_const (contDiffAt_sub_rpow hw.1) v, iteratedDeriv_sub_rpow n γ hw.1]

private lemma iteratedDeriv_add_on_Ioo_aux {n : ℕ} {A B w : ℝ} {U₁ U₂ : ℝ → E}
    (h₁ : ∀ j < n, ∀ z ∈ Ioo A B, DifferentiableAt ℝ (iteratedDeriv j U₁) z)
    (h₂ : ∀ j < n, ∀ z ∈ Ioo A B, DifferentiableAt ℝ (iteratedDeriv j U₂) z)
    (hw : w ∈ Ioo A B) :
    iteratedDeriv n (U₁ + U₂) w = iteratedDeriv n U₁ w + iteratedDeriv n U₂ w := by
  induction n generalizing w with
  | zero => rfl
  | succ m ih =>
    have hev : iteratedDeriv m (U₁ + U₂) =ᶠ[𝓝 w] iteratedDeriv m U₁ + iteratedDeriv m U₂ :=
      eventuallyEq_of_mem (Ioo_mem_nhds hw.1 hw.2) fun z hz ↦
        ih (fun j hj ↦ h₁ j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ h₂ j (Nat.lt_succ_of_lt hj)) hz
    rw [iteratedDeriv_succ, hev.deriv_eq,
      ((h₁ m (Nat.lt_succ_self m) w hw).hasDerivAt.add
        (h₂ m (Nat.lt_succ_self m) w hw).hasDerivAt).deriv,
      ← iteratedDeriv_succ, ← iteratedDeriv_succ]

private lemma prod_sub_div_gamma_add_one :
    ∀ (m : ℕ) {α : ℝ}, 0 < α →
      (∏ k ∈ Finset.range (m + 1), ((m : ℝ) + α - (k : ℝ))) /
        Real.Gamma ((m : ℝ) + α + 1) = (Real.Gamma α)⁻¹
  | 0, α, hα => by
    simp only [Finset.range_one, Finset.prod_singleton, Nat.cast_zero, zero_add, sub_zero]
    rw [Real.Gamma_add_one hα.ne']
    have hne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    field_simp [hα.ne', hne]
  | m + 1, α, hα => by
    rw [Finset.prod_range_succ']
    have hcast : ((m + 1 : ℕ) : ℝ) + α = ((m : ℝ) + α + 1) := by push_cast; ring
    have hprod_eq : (∏ k ∈ Finset.range (m + 1), (((m + 1 : ℕ) : ℝ) + α - ((k + 1 : ℕ) : ℝ))) =
        ∏ k ∈ Finset.range (m + 1), ((m : ℝ) + α - (k : ℝ)) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      push_cast; ring
    rw [Nat.cast_zero, sub_zero, hprod_eq, hcast, Real.Gamma_add_one (by positivity),
      mul_comm (∏ k ∈ Finset.range (m + 1), _), mul_div_mul_left _ _ (by positivity)]
    exact prod_sub_div_gamma_add_one m hα

end NormedHelpers

section Complete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma eqOn_zero_of_riemannLiouvilleIntegral_eq_zero_Ioo_aux
    {α μ A B : ℝ} {g : ℝ → E} (hα₀ : 0 < α) (hα₁ : α < 1) (hμ₁ : μ < 1)
    (hg : MemWeightedContinuousOn μ A B g)
    (hzero : ∀ s ∈ Ioo A B, riemannLiouvilleIntegral α A g s = 0) : EqOn g 0 (Ioc A B) :=
  eqOn_zero_of_riemannLiouvilleIntegral_eq_zero_of_memWeightedContinuousOn hα₀ hα₁ hμ₁ hg
    (eqOn_Ioc_of_eqOn_Ioo_of_memWeightedContinuousOn
      (memWeightedContinuousOn_riemannLiouvilleIntegral hα₀ hμ₁ hg)
      (MemWeightedContinuousOn.zero_fun 0 A B) hzero)

private lemma hasDerivAt_riemannLiouvilleIntegral_one_of_memWeightedContinuousOn
    {γ A B w : ℝ} {H : ℝ → E} (hγ : γ < 1) (hH : MemWeightedContinuousOn γ A B H)
    (hw : w ∈ Ioo A B) :
    HasDerivAt (riemannLiouvilleIntegral 1 A H) (H w) w := by
  let a' := (A + w) / 2
  have ha'A : A < a' := by dsimp only [a']; linarith [hw.1]
  have ha'w : a' < w := by dsimp only [a']; linarith [hw.1]
  have hH_cont : ContinuousOn H (Icc a' B) :=
    hH.continuousOn_Ioc.mono fun z hz ↦ ⟨ha'A.trans_le hz.1, hz.2⟩
  have hH_contAt : ContinuousAt H w := hH_cont.continuousAt (Icc_mem_nhds ha'w hw.2)
  have hH_meas : StronglyMeasurableAtFilter H (𝓝 w) volume := by
    have h_int : IntervalIntegrable H volume a' B :=
      hH_cont.intervalIntegrable_of_Icc (ha'w.trans hw.2).le
    exact _root_.AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem h_int.1.aestronglyMeasurable
      (Ioc_mem_nhds ha'w hw.2)
  have hd : HasDerivAt (fun y ↦ (∫ s in A..a', H s) + ∫ s in a'..y, H s) (H w) w :=
    (intervalIntegral.integral_hasDerivAt_right
      ((hH_cont.mono (Icc_subset_Icc_right hw.2.le)).intervalIntegrable_of_Icc ha'w.le)
      hH_meas hH_contAt).const_add (∫ s in A..a', H s)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ha'w hw.2] with y hy
  have hy_cc : y ∈ Icc A B := ⟨(ha'A.trans hy.1).le, hy.2.le⟩
  rw [intervalIntegral.integral_add_adjacent_intervals
      (hH.intervalIntegrable hγ ⟨ha'A.le, (ha'w.trans hw.2).le⟩)
      ((hH_cont.mono (Icc_subset_Icc_right hy.2.le)).intervalIntegrable_of_Icc hy.1.le),
    riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hy_cc.1]

private lemma iteratedDeriv_riemannLiouvilleIntegral_nat_of_memWeightedContinuousOn :
    ∀ (m : ℕ) {γ A B : ℝ} {H : ℝ → E},
      γ < 1 → MemWeightedContinuousOn γ A B H →
      (∀ j < m + 1, ∀ w ∈ Ioo A B,
        DifferentiableAt ℝ (iteratedDeriv j (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) A H)) w) ∧
      ∀ w ∈ Ioo A B,
        iteratedDeriv (m + 1) (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) A H) w = H w
  | 0, _, A, B, H, hγ, hH => by
    have hd : ∀ w ∈ Ioo A B, HasDerivAt (riemannLiouvilleIntegral 1 A H) (H w) w :=
      fun _ hw ↦ hasDerivAt_riemannLiouvilleIntegral_one_of_memWeightedContinuousOn hγ hH hw
    refine ⟨fun j hj w hw ↦ ?_, fun w hw ↦ ?_⟩
    · obtain rfl : j = 0 := by omega
      simpa using (hd w hw).differentiableAt
    · simpa [iteratedDeriv_one] using (hd w hw).deriv
  | m + 1, γ, A, B, H, hγ, hH => by
    obtain ⟨hdiff_prev, heq_prev⟩ :=
      iteratedDeriv_riemannLiouvilleIntegral_nat_of_memWeightedContinuousOn m hγ hH
    set G := riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) A H
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hG_mem : MemWeightedContinuousOn γ A B G :=
      memWeightedContinuousOn_riemannLiouvilleIntegral hm1 hγ hH
    have hd : ∀ w ∈ Ioo A B,
        HasDerivAt (riemannLiouvilleIntegral ((m + 2 : ℕ) : ℝ) A H) (G w) w := fun w hw ↦ by
      refine (hasDerivAt_riemannLiouvilleIntegral_one_of_memWeightedContinuousOn hγ hG_mem
        hw).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hw.1 hw.2] with y hy
      rw [riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn one_pos hm1 hγ hH
        (Ioo_subset_Icc_self hy)]
      congr 1; push_cast; ring
    have hev_deriv : ∀ w ∈ Ioo A B,
        deriv (riemannLiouvilleIntegral ((m + 2 : ℕ) : ℝ) A H) =ᶠ[𝓝 w] G := fun w hw ↦
      eventually_of_mem (Ioo_mem_nhds hw.1 hw.2) fun y hy ↦ (hd y hy).deriv
    refine ⟨fun j hj w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · exact (hd w hw).differentiableAt
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj_pos)
        rw [iteratedDeriv_succ']
        refine (hdiff_prev k (by omega) w hw).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hw.1 hw.2] with z hz
        exact (hev_deriv z hz).iteratedDeriv_eq k
    · rw [iteratedDeriv_succ', (hev_deriv w hw).iteratedDeriv_eq (m + 1), heq_prev w hw]

/-- **Unconditional Riemann–Liouville right-inverse ($\nu = 0$)** for all $n \ge 1$:
if $n - 1 < \mu < n$, $\gamma < 1$, and $f \in C_{\gamma; \psi}([a, b]; E)$, then
$\mathcal{D}_{a^+}^{\mu, 0; \psi, n}(I_{a^+}^{\mu; \psi} f)(x) = f(x)$ for every $x \in (a, b)$. -/
theorem psiHilferDerivOrder_psiRiemannLiouvilleIntegral_zero_type
    {n : ℕ} {μ γ a b x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ < (n : ℝ))
    (hγ : γ < 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hf : MemPsiWeightedContinuousOn γ a b ψ f) (hx : x ∈ Ioo a b) :
    psiHilferDerivOrder n μ 0 a ψ (psiRiemannLiouvilleIntegral μ a ψ f) x = f x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  set A := ψ a; set B := ψ b; set φ := psiInvOn a b ψ
  set F := f ∘ φ
  have hF : MemWeightedContinuousOn γ A B F :=
    (memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hf
  have hμ_pos : 0 < μ := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast at hμ_lo; linarith
  have hnμ_pos : 0 < (1 - 0) * (((m + 1 : ℕ) : ℝ) - μ) := by linarith
  set U := unitalRiemannLiouvilleIntegral ((1 - 0) * (((m + 1 : ℕ) : ℝ) - μ)) A
    ((psiRiemannLiouvilleIntegral μ a ψ f) ∘ φ)
  have hU_eq : EqOn U (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) A F) (Ioo A B) := fun w hw ↦ by
    dsimp only [U]
    rw [unitalRiemannLiouvilleIntegral_of_pos hnμ_pos,
      riemannLiouvilleIntegral_congr (g := riemannLiouvilleIntegral μ A F) fun z hz ↦ by
        have hz_cc : z ∈ Icc A B := ⟨hz.1.le, (hz.2.trans hw.2).le⟩
        dsimp only [Function.comp_apply]
        rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hψ
            (psiInvOn_mem_Icc hab.le hψ hz_cc),
          apply_psiInvOn hab.le hψ hz_cc],
      riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn hnμ_pos hμ_pos hγ hF
        (Ioo_subset_Icc_self hw)]
    congr 1; ring
  obtain ⟨hIn_diff, hIn_eq⟩ :=
    iteratedDeriv_riemannLiouvilleIntegral_nat_of_memWeightedContinuousOn m hγ hF
  have hU_diff : ∀ j < m + 1, ∀ w ∈ Ioo A B, DifferentiableAt ℝ (iteratedDeriv j U) w := by
    intro j hj w hw
    refine (hIn_diff j hj w hw).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hw.1 hw.2] with z hz
    exact Filter.EventuallyEq.iteratedDeriv_eq j
      (eventuallyEq_of_mem (Ioo_mem_nhds hz.1 hz.2) hU_eq)
  rw [psiHilferDerivOrder_eq_hilferDerivOrder_on_Ioo hab hψ hU_diff hx,
    hilferDerivOrder_def, zero_mul, unitalRiemannLiouvilleIntegral_zero_order]
  have hψx : ψ x ∈ Ioo A B := mem_Ioo_psi_of_mem_Ioo hψ hx
  rw [Filter.EventuallyEq.iteratedDeriv_eq (m + 1)
      (eventuallyEq_of_mem (Ioo_mem_nhds hψx.1 hψx.2) hU_eq),
    hIn_eq (ψ x) hψx]
  dsimp only [F, Function.comp_apply, φ]
  rw [psiInvOn_apply_self hab.le hψ (Ioo_subset_Icc_self hx)]

/-- **Second-order ($n = 2$) right-inverse and boundary vanishing theorem**:
for $1 < \mu < 2$, $0 \le \nu \le 1$, $\gamma < 1$, and $f \in C_{\gamma; \psi}([a, b]; E)$,
set $g = I_{a^+}^{1 - \nu(2 - \mu); \psi} f$ and
$u = \widetilde{I}_{a^+}^{2 - \xi_2(\mu, \nu); \psi}(I_{a^+}^{\mu; \psi} f)$. If either $\nu = 0$,
or $\lim_{t \to a^+} g(t) = 0$ and $g$ is differentiable on $(a, b)$ with $\delta_\psi g$ agreeing
on $(a, b)$ with an element of $C_{\eta; \psi}([a, b]; E)$ ($\eta < 1$), then
$\mathcal{D}_{a^+}^{\mu, \nu; \psi, 2}(I_{a^+}^{\mu; \psi} f) = f$ on $(a, b)$ and $u$ satisfies
$\lim_{t \to a^+} u(t) = 0$, $\lim_{t \to a^+} (\delta_\psi u)(t) = 0$, and the differentiability
hypotheses of `psiRiemannLiouvilleIntegral_psiHilferDerivOrder_two`. -/
theorem psiHilferDerivOrder_two_psiRiemannLiouvilleIntegral
    {μ ν γ a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hγ : γ < 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hf : MemPsiWeightedContinuousOn γ a b ψ f)
    (hreg : ν = 0 ∨ ∃ η < 1, ∃ d : ℝ → E,
      MemPsiWeightedContinuousOn η a b ψ d ∧
      Tendsto (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a ψ f) (𝓝[>] a) (𝓝 0) ∧
      (∀ t ∈ Ioo a b, DifferentiableAt ℝ (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a ψ f) t) ∧
      EqOn (psiDeriv ψ (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a ψ f)) d (Ioo a b)) :
    (∀ x ∈ Ioo a b,
      psiHilferDerivOrder 2 μ ν a ψ (psiRiemannLiouvilleIntegral μ a ψ f) x = f x) ∧
    Tendsto
      (unitalPsiRiemannLiouvilleIntegral (2 - hilferParamOrder 2 μ ν) a ψ
        (psiRiemannLiouvilleIntegral μ a ψ f)) (𝓝[>] a) (𝓝 0) ∧
    Tendsto
      (psiDeriv ψ (unitalPsiRiemannLiouvilleIntegral (2 - hilferParamOrder 2 μ ν) a ψ
        (psiRiemannLiouvilleIntegral μ a ψ f))) (𝓝[>] a) (𝓝 0) ∧
    (∀ j < 2, ∀ t ∈ Ioo a b, DifferentiableAt ℝ
      (iteratedPsiDeriv j ψ (unitalPsiRiemannLiouvilleIntegral (2 - hilferParamOrder 2 μ ν) a ψ
        (psiRiemannLiouvilleIntegral μ a ψ f))) t) ∧
    ∃ ζ < 1, ∃ d₂ : ℝ → E, MemPsiWeightedContinuousOn ζ a b ψ d₂ ∧
      EqOn (iteratedPsiDeriv 2 ψ
        (unitalPsiRiemannLiouvilleIntegral (2 - hilferParamOrder 2 μ ν) a ψ
          (psiRiemannLiouvilleIntegral μ a ψ f))) d₂ (Ioo a b) := by
  set A := ψ a; set B := ψ b; set φ := psiInvOn a b ψ
  set F := f ∘ φ
  have hAB : A < B :=
    hψ.strictMonoOn hab.le (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have hF : MemWeightedContinuousOn γ A B F :=
    (memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hf
  have hμ_pos : 0 < μ := by linarith
  set α := 1 - ν * (2 - μ)
  have hα_pos : 0 < α := by dsimp only [α]; nlinarith
  set g := psiRiemannLiouvilleIntegral α a ψ f
  set G := riemannLiouvilleIntegral α A F
  have hG_mem : MemWeightedContinuousOn γ A B G :=
    memWeightedContinuousOn_riemannLiouvilleIntegral hα_pos hγ hF
  have hg_eq : ∀ t ∈ Icc a b, g t = G (ψ t) := fun t ht ↦
    psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hψ ht
  set u := unitalPsiRiemannLiouvilleIntegral (2 - hilferParamOrder 2 μ ν) a ψ
    (psiRiemannLiouvilleIntegral μ a ψ f)
  set U := riemannLiouvilleIntegral 1 A G
  have hu_eq : ∀ t ∈ Icc a b, u t = U (ψ t) := by
    intro t ht
    have hψt : ψ t ∈ Icc A B :=
      ⟨(hψ.strictMonoOn hab.le).monotoneOn (left_mem_Icc.mpr hab.le) ht ht.1,
        (hψ.strictMonoOn hab.le).monotoneOn ht (right_mem_Icc.mpr hab.le) ht.2⟩
    dsimp only [u, U]
    rw [unitalPsiRiemannLiouvilleIntegral_eq_unitalRiemannLiouvilleIntegral hab hψ ht]
    have hIf_eq : EqOn ((psiRiemannLiouvilleIntegral μ a ψ f) ∘ φ)
        (riemannLiouvilleIntegral μ A F) (Icc A B) := fun z hz ↦ by
      dsimp only [Function.comp_apply]
      rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hψ
          (psiInvOn_mem_Icc hab.le hψ hz),
        apply_psiInvOn hab.le hψ hz]
    rcases hν₁.eq_or_lt with rfl | hν_lt
    · rw [hilferParamOrder_one_right, Nat.cast_ofNat, sub_self,
        unitalRiemannLiouvilleIntegral_zero_order, hIf_eq hψt,
        riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn one_pos hα_pos hγ hF hψt]
      congr 1; dsimp only [α]; ring
    · have h2ξ : 0 < 2 - hilferParamOrder 2 μ ν := by
        simpa using sub_hilferParamOrder_pos (n := 2) (by norm_num; exact hμ_hi) hν_lt
      rw [unitalRiemannLiouvilleIntegral_of_pos h2ξ,
        riemannLiouvilleIntegral_congr (fun z hz ↦ hIf_eq ⟨hz.1.le, (hz.2.le.trans hψt.2)⟩),
        riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn h2ξ hμ_pos hγ hF hψt,
        riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn one_pos hα_pos hγ hF hψt]
      congr 1; dsimp only [α]; rw [hilferParamOrder_def]; norm_num; ring
  have hU_cont : ContinuousOn U (Icc A B) :=
    continuousOn_Icc_riemannLiouvilleIntegral_of_lt one_pos hγ hγ hG_mem
  have hu_lim : Tendsto u (𝓝[>] a) (𝓝 0) := by
    have hψ_tend : Tendsto ψ (𝓝[>] a) (𝓝[Icc A B] A) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨(hψ.continuousOn.continuousWithinAt (left_mem_Icc.mpr hab.le)).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hab) Ioc_subset_Icc_self)),
        eventually_of_mem (Ioc_mem_nhdsGT hab) fun t ht ↦
          Ioc_subset_Icc_self (mem_Ioc_psi_of_mem_Ioc hab hψ ht)⟩
    have hcontA : Tendsto U (𝓝[Icc A B] A) (𝓝 (U A)) :=
      hU_cont.continuousWithinAt (left_mem_Icc.mpr hAB.le)
    rw [show U A = 0 from riemannLiouvilleIntegral_same 1 A G] at hcontA
    exact (hcontA.comp hψ_tend).congr'
      (eventuallyEq_of_mem (Ioc_mem_nhdsGT hab) fun t ht ↦ (hu_eq t (Ioc_subset_Icc_self ht)).symm)
  have hU_deriv : ∀ w ∈ Ioo A B, HasDerivAt U (G w) w :=
    fun _ hw ↦ hasDerivAt_riemannLiouvilleIntegral_one_of_memWeightedContinuousOn hγ hG_mem hw
  have hu_diff₀ : ∀ t ∈ Ioo a b, DifferentiableAt ℝ u t := fun t ht ↦
    (((hU_deriv (ψ t) (mem_Ioo_psi_of_mem_Ioo hψ ht)).differentiableAt).comp t
      (hψ.hasDerivAt_on_Ioo ht).differentiableAt).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
        hu_eq s (Ioo_subset_Icc_self hs))
  have hdu_eq_g : EqOn (psiDeriv ψ u) g (Ioo a b) := fun t ht ↦ by
    have hU_diff_t := (hU_deriv (ψ t) (mem_Ioo_psi_of_mem_Ioo hψ ht)).differentiableAt
    rw [psiDeriv_congr_on_Ioo (g := U ∘ ψ) ht (fun s hs ↦ hu_eq s (Ioo_subset_Icc_self hs)),
      psiDeriv_comp_eq_on_Ioo hψ ht hU_diff_t,
      (hU_deriv (ψ t) (mem_Ioo_psi_of_mem_Ioo hψ ht)).deriv, hg_eq t (Ioo_subset_Icc_self ht)]
  rcases hreg with rfl | ⟨η, hη, d, hd_mem, hg_lim, hg_diff, hdg_eq⟩
  · have hα1 : α = 1 := by dsimp only [α]; ring
    have hg_cont : ContinuousOn g (Icc a b) := by
      change ContinuousOn (psiRiemannLiouvilleIntegral α a ψ f) (Icc a b)
      rw [hα1]
      exact continuousOn_Icc_psiRiemannLiouvilleIntegral_of_lt one_pos hγ hγ hab hψ hf
    have hg_lim0 : Tendsto g (𝓝[>] a) (𝓝 0) := by
      have hc : Tendsto g (𝓝[Icc a b] a) (𝓝 (g a)) :=
        hg_cont.continuousWithinAt (left_mem_Icc.mpr hab.le)
      rw [show g a = 0 from psiRiemannLiouvilleIntegral_same α a ψ f] at hc
      exact hc.mono_left (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioc_mem_nhdsGT hab) Ioc_subset_Icc_self))
    have hG_deriv : ∀ w ∈ Ioo A B, HasDerivAt G (F w) w := fun w hw ↦ by
      change HasDerivAt (riemannLiouvilleIntegral α A F) (F w) w
      rw [hα1]
      exact hasDerivAt_riemannLiouvilleIntegral_one_of_memWeightedContinuousOn hγ hF hw
    have hg_diff0 : ∀ t ∈ Ioo a b, DifferentiableAt ℝ g t := fun t ht ↦
      (((hG_deriv (ψ t) (mem_Ioo_psi_of_mem_Ioo hψ ht)).differentiableAt).comp t
        (hψ.hasDerivAt_on_Ioo ht).differentiableAt).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
          hg_eq s (Ioo_subset_Icc_self hs))
    have hd2_eq : EqOn (iteratedPsiDeriv 2 ψ u) f (Ioo a b) := fun t ht ↦ by
      rw [iteratedPsiDeriv_two, psiDeriv_congr_on_Ioo ht hdu_eq_g,
        psiDeriv_congr_on_Ioo (g := G ∘ ψ) ht (fun s hs ↦ hg_eq s (Ioo_subset_Icc_self hs)),
        psiDeriv_comp_eq_on_Ioo hψ ht
          (hG_deriv (ψ t) (mem_Ioo_psi_of_mem_Ioo hψ ht)).differentiableAt,
        (hG_deriv (ψ t) (mem_Ioo_psi_of_mem_Ioo hψ ht)).deriv]
      dsimp only [F, Function.comp_apply, φ]
      rw [psiInvOn_apply_self hab.le hψ (Ioo_subset_Icc_self ht)]
    refine ⟨fun x hx ↦ psiHilferDerivOrder_psiRiemannLiouvilleIntegral_zero_type
        (by omega) (by norm_num; exact hμ_lo) (by norm_num; exact hμ_hi) hγ hab hψ hf hx,
      hu_lim,
      hg_lim0.congr' (eventuallyEq_of_mem (Ioo_mem_nhdsGT hab) fun t ht ↦ (hdu_eq_g ht).symm),
      fun j hj t ht ↦ ?_, γ, hγ, f, hf, hd2_eq⟩
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simpa using hu_diff₀ t ht
    · simpa using (hg_diff0 t ht).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hdu_eq_g hs)
  · have hdu_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (psiDeriv ψ u) t := fun t ht ↦
      (hg_diff t ht).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hdu_eq_g hs)
    have hd2_eq : EqOn (iteratedPsiDeriv 2 ψ u) d (Ioo a b) := fun t ht ↦ by
      rw [iteratedPsiDeriv_two, psiDeriv_congr_on_Ioo ht hdu_eq_g]
      exact hdg_eq ht
    refine ⟨fun x hx ↦ ?_, hu_lim,
      hg_lim.congr' (eventuallyEq_of_mem (Ioo_mem_nhdsGT hab) fun t ht ↦ (hdu_eq_g ht).symm),
      fun j hj t ht ↦ ?_, η, hη, d, hd_mem, hd2_eq⟩
    · rcases hν₀.eq_or_lt with rfl | hν_pos
      · exact psiHilferDerivOrder_psiRiemannLiouvilleIntegral_zero_type
          (by omega) (by norm_num; exact hμ_lo) (by norm_num; exact hμ_hi) hγ hab hψ hf hx
      · have hα_lt : α < 1 := by dsimp only [α]; nlinarith
        have h1α_pos : 0 < ν * (2 - μ) := mul_pos hν_pos (sub_pos.mpr hμ_hi)
        set D := d ∘ φ
        have hD_mem : MemWeightedContinuousOn η A B D :=
          (memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hd_mem
        have hG_diff_inv : ∀ w ∈ Ioo A B, DifferentiableAt ℝ G w := fun w hw ↦ by
          have heq : EqOn (g ∘ φ) G (Ioo A B) := fun z hz ↦ by
            dsimp only [Function.comp_apply]
            rw [hg_eq (φ z) (Ioo_subset_Icc_self (psiInvOn_mem_Ioo hab hψ hz)),
              apply_psiInvOn hab.le hψ (Ioo_subset_Icc_self hz)]
          exact ((hg_diff (φ w) (psiInvOn_mem_Ioo hab hψ hw)).comp w
            (hasDerivAt_psiInvOn_on_Ioo hab hψ hw).differentiableAt).congr_of_eventuallyEq
            (eventuallyEq_of_mem (Ioo_mem_nhds hw.1 hw.2) heq.symm)
        have hG_deriv_D : EqOn (deriv G) D (Ioo A B) := fun w hw ↦ by
          have heq : EqOn (g ∘ φ) G (Ioo A B) := fun z hz ↦ by
            dsimp only [Function.comp_apply]
            rw [hg_eq (φ z) (Ioo_subset_Icc_self (psiInvOn_mem_Ioo hab hψ hz)),
              apply_psiInvOn hab.le hψ (Ioo_subset_Icc_self hz)]
          rw [← (eventuallyEq_of_mem (Ioo_mem_nhds hw.1 hw.2) heq).deriv_eq,
            deriv_comp_psiInvOn_eq_on_Ioo hab hψ hw (hg_diff (φ w) (psiInvOn_mem_Ioo hab hψ hw))]
          exact hdg_eq (psiInvOn_mem_Ioo hab hψ hw)
        have hG_lim0 : Tendsto G (𝓝[>] A) (𝓝 0) :=
          (hg_lim.comp (tendsto_psiInvOn_nhdsGT hab hψ)).congr'
            (eventuallyEq_of_mem (Ioc_mem_nhdsGT hAB) fun w hw ↦ by
              dsimp only [Function.comp_apply]
              rw [hg_eq (φ w) (Ioc_subset_Icc_self (psiInvOn_mem_Ioc hab hψ hw)),
                apply_psiInvOn hab.le hψ (Ioc_subset_Icc_self hw)])
        have hftc_G : ∀ s ∈ Ioo A B, riemannLiouvilleIntegral 1 A D s = G s := fun s hs ↦ by
          simpa using riemannLiouvilleIntegral_one_eq_sub_of_hasDeriv_on_Ioo_of_tendsto
            hη hG_diff_inv hG_lim0 hD_mem hG_deriv_D hs
        have hzero : ∀ s ∈ Ioo A B,
            riemannLiouvilleIntegral α A
              (riemannLiouvilleIntegral (ν * (2 - μ)) A D - F) s = 0 := fun s hs ↦ by
          have hs_cc : s ∈ Icc A B := Ioo_subset_Icc_self hs
          rw [riemannLiouvilleIntegral_sub
              (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hα_pos hη
                (memWeightedContinuousOn_riemannLiouvilleIntegral h1α_pos hη hD_mem) hs_cc)
              (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hα_pos hγ hF hs_cc),
            riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn hα_pos h1α_pos hη hD_mem
              hs_cc,
            show α + ν * (2 - μ) = 1 by dsimp only [α]; ring,
            hftc_G s hs, sub_self]
        have hEqOn : EqOn (riemannLiouvilleIntegral (ν * (2 - μ)) A D) F (Ioc A B) := fun w hw ↦
          sub_eq_zero.mp (eqOn_zero_of_riemannLiouvilleIntegral_eq_zero_Ioo_aux
            hα_pos hα_lt (max_lt hη hγ)
            (((memWeightedContinuousOn_riemannLiouvilleIntegral h1α_pos hη hD_mem).mono_weight
              (le_max_left _ _)).sub (hF.mono_weight (le_max_right _ _)))
            hzero hw)
        have hu_sub : unitalPsiRiemannLiouvilleIntegral ((1 - ν) * (2 - μ)) a ψ
            (psiRiemannLiouvilleIntegral μ a ψ f) = u := by
          dsimp only [u]
          have hsub2 := sub_hilferParamOrder 2 μ ν
          norm_num at hsub2
          rw [← hsub2]
        rw [psiHilferDerivOrder_def, Nat.cast_ofNat, hu_sub,
          unitalPsiRiemannLiouvilleIntegral_congr_on_Ioo hx hd2_eq,
          unitalPsiRiemannLiouvilleIntegral_of_pos h1α_pos,
          psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hψ (Ioo_subset_Icc_self hx),
          hEqOn ⟨(mem_Ioo_psi_of_mem_Ioo hψ hx).1, (mem_Ioo_psi_of_mem_Ioo hψ hx).2.le⟩]
        dsimp only [F, Function.comp_apply, φ]
        rw [psiInvOn_apply_self hab.le hψ (Ioo_subset_Icc_self hx)]
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simpa using hu_diff₀ t ht
      · simpa using hdu_diff t ht

/-- Specialization of `psiHilferDerivOrder_two_psiRiemannLiouvilleIntegral` when
$\gamma < 1 - \nu(2 - \mu)$ (which holds in particular for $\gamma \le 2 - \xi_2(\mu, \nu)$ and
for $\gamma \le 0$), discharging $\lim_{t \to a^+} g(t) = 0$ automatically. -/
theorem psiHilferDerivOrder_two_psiRiemannLiouvilleIntegral_of_lt
    {μ ν γ a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hγ_lt : γ < 1 - ν * (2 - μ)) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hf : MemPsiWeightedContinuousOn γ a b ψ f)
    (hreg : ν = 0 ∨ ∃ η < 1, ∃ d : ℝ → E,
      MemPsiWeightedContinuousOn η a b ψ d ∧
      (∀ t ∈ Ioo a b, DifferentiableAt ℝ (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a ψ f) t) ∧
      EqOn (psiDeriv ψ (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a ψ f)) d (Ioo a b)) :
    (∀ x ∈ Ioo a b,
      psiHilferDerivOrder 2 μ ν a ψ (psiRiemannLiouvilleIntegral μ a ψ f) x = f x) ∧
    Tendsto
      (unitalPsiRiemannLiouvilleIntegral (2 - hilferParamOrder 2 μ ν) a ψ
        (psiRiemannLiouvilleIntegral μ a ψ f)) (𝓝[>] a) (𝓝 0) ∧
    Tendsto
      (psiDeriv ψ (unitalPsiRiemannLiouvilleIntegral (2 - hilferParamOrder 2 μ ν) a ψ
        (psiRiemannLiouvilleIntegral μ a ψ f))) (𝓝[>] a) (𝓝 0) := by
  have hγ1 : γ < 1 := by nlinarith
  have hα_pos : 0 < 1 - ν * (2 - μ) := by nlinarith
  have hg_cont : ContinuousOn (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a ψ f) (Icc a b) :=
    continuousOn_Icc_psiRiemannLiouvilleIntegral_of_lt hα_pos hγ1 hγ_lt hab hψ hf
  have hg_lim : Tendsto (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a ψ f) (𝓝[>] a) (𝓝 0) := by
    have hc : Tendsto (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a ψ f) (𝓝[Icc a b] a)
        (𝓝 (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a ψ f a)) :=
      hg_cont.continuousWithinAt (left_mem_Icc.mpr hab.le)
    rw [psiRiemannLiouvilleIntegral_same] at hc
    exact hc.mono_left (nhdsWithin_le_iff.mpr
      (mem_of_superset (Ioc_mem_nhdsGT hab) Ioc_subset_Icc_self))
  obtain ⟨h1, h2, h3, -⟩ := psiHilferDerivOrder_two_psiRiemannLiouvilleIntegral
    hμ_lo hμ_hi hν₀ hν₁ hγ1 hab hψ hf
    (hreg.imp id fun ⟨η, hη, d, hd_mem, hdiff, hdeq⟩ ↦ ⟨η, hη, d, hd_mem, hg_lim, hdiff, hdeq⟩)
  exact ⟨h1, h2, h3⟩

private lemma psiHilferDerivOrder_psiRiemannLiouvilleIntegral_of_eqOn_psiDeriv
    {n : ℕ} {μ ν η a b x : ℝ} {ψ : ℝ → ℝ} {f d : ℝ → E}
    (hn : 1 ≤ n) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ < (n : ℝ))
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hη : η < 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hd_mem : MemPsiWeightedContinuousOn η a b ψ d)
    (hd_eq : EqOn (psiDeriv ψ f) d (Ioo a b))
    (hx : x ∈ Ioo a b) :
    psiHilferDerivOrder n μ ν a ψ (psiRiemannLiouvilleIntegral μ a ψ f) x = f x := by
  have hf_mem : MemPsiWeightedContinuousOn 0 a b ψ f :=
    MemPsiWeightedContinuousOn.of_continuousOn le_rfl hψ hf_cont
  rcases hν₀.eq_or_lt with rfl | hν_pos
  · exact psiHilferDerivOrder_psiRiemannLiouvilleIntegral_zero_type hn hμ_lo hμ_hi zero_lt_one hab
      hψ hf_mem hx
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    set A := ψ a; set B := ψ b; set φ := psiInvOn a b ψ
    have hAB : A < B :=
      hψ.strictMonoOn hab.le (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
    have hμ_pos : 0 < μ := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      push_cast at hμ_lo; linarith
    set α := 1 - ν * (((m + 1 : ℕ) : ℝ) - μ)
    have hα_pos : 0 < α := by dsimp only [α]; nlinarith
    have hα_lt : α < 1 := by dsimp only [α]; nlinarith [mul_pos hν_pos (sub_pos.mpr hμ_hi)]
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
    set F := f ∘ φ
    set DF := d ∘ φ
    have hF_cont : ContinuousOn F (Icc A B) := hf_cont.comp (continuousOn_psiInvOn hab.le hψ)
      fun w hw ↦ psiInvOn_mem_Icc hab.le hψ hw
    have hF_mem : MemWeightedContinuousOn 0 A B F :=
      MemWeightedContinuousOn.of_continuousOn le_rfl hF_cont
    have hDF_mem : MemWeightedContinuousOn η A B DF :=
      (memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hd_mem
    have hF_ftc : ∀ w ∈ Ioo A B, F w = F A + riemannLiouvilleIntegral 1 A DF w := fun w hw ↦ by
      have hF_lim : Tendsto F (𝓝[>] A) (𝓝 (F A)) :=
        (hF_cont.continuousWithinAt (left_mem_Icc.mpr hAB.le)).mono_left
          (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hAB) Ioc_subset_Icc_self))
      have h := riemannLiouvilleIntegral_one_eq_sub_of_hasDeriv_on_Ioo_of_tendsto hη
        (fun z hz ↦ (hf_diff (φ z) (psiInvOn_mem_Ioo hab hψ hz)).comp z
          (hasDerivAt_psiInvOn_on_Ioo hab hψ hz).differentiableAt)
        hF_lim hDF_mem
        (fun z hz ↦ (deriv_comp_psiInvOn_eq_on_Ioo hab hψ hz
          (hf_diff (φ z) (psiInvOn_mem_Ioo hab hψ hz))).trans
          (hd_eq (psiInvOn_mem_Ioo hab hψ hz))) hw
      rw [h, add_sub_cancel]
    set H := riemannLiouvilleIntegral α A DF
    have hH_mem : MemWeightedContinuousOn η A B H :=
      memWeightedContinuousOn_riemannLiouvilleIntegral hα_pos hη hDF_mem
    set U₁ : ℝ → E := fun w ↦
      ((w - A) ^ ((m : ℝ) + α) / Real.Gamma ((m : ℝ) + α + 1)) • F A
    set U₂ : ℝ → E := riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) A H
    set U := unitalRiemannLiouvilleIntegral ((1 - ν) * (((m + 1 : ℕ) : ℝ) - μ)) A
      ((psiRiemannLiouvilleIntegral μ a ψ f) ∘ φ)
    have hU_eq : EqOn U (U₁ + U₂) (Ioo A B) := fun w hw ↦ by
      have hw_cc : w ∈ Icc A B := Ioo_subset_Icc_self hw
      have hIf_eq : EqOn ((psiRiemannLiouvilleIntegral μ a ψ f) ∘ φ)
          (riemannLiouvilleIntegral μ A F) (Icc A B) := fun z hz ↦ by
        dsimp only [Function.comp_apply]
        rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hψ
            (psiInvOn_mem_Icc hab.le hψ hz),
          apply_psiInvOn hab.le hψ hz]
      have hU_step1 : U w = riemannLiouvilleIntegral ((m : ℝ) + α) A F w := by
        dsimp only [U]
        rcases hν₁.eq_or_lt with rfl | hν_lt
        · rw [sub_self, zero_mul, unitalRiemannLiouvilleIntegral_zero_order, hIf_eq hw_cc]
          congr 1; dsimp only [α]; push_cast; ring
        · have hpos_in : 0 < (1 - ν) * (((m + 1 : ℕ) : ℝ) - μ) :=
            mul_pos (sub_pos.mpr hν_lt) (sub_pos.mpr hμ_hi)
          rw [unitalRiemannLiouvilleIntegral_of_pos hpos_in,
            riemannLiouvilleIntegral_congr (fun z hz ↦ hIf_eq ⟨hz.1.le, (hz.2.trans hw.2).le⟩),
            riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn hpos_in hμ_pos zero_lt_one
              hF_mem hw_cc]
          congr 1; dsimp only [α]; push_cast; ring
      have hmα_pos : 0 < (m : ℝ) + α := by positivity
      have hF_split : riemannLiouvilleIntegral ((m : ℝ) + α) A F w =
          riemannLiouvilleIntegral ((m : ℝ) + α) A (fun _ ↦ F A) w +
          riemannLiouvilleIntegral ((m : ℝ) + α) A (riemannLiouvilleIntegral 1 A DF) w := by
        rw [riemannLiouvilleIntegral_congr (g := (fun _ ↦ F A) + riemannLiouvilleIntegral 1 A DF)
            (fun z hz ↦ hF_ftc z ⟨hz.1, hz.2.trans hw.2⟩),
          riemannLiouvilleIntegral_add
            (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hmα_pos zero_lt_one
              (MemWeightedContinuousOn.const le_rfl (F A)) hw_cc)
            (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hmα_pos hη
              (memWeightedContinuousOn_riemannLiouvilleIntegral one_pos hη hDF_mem) hw_cc)]
      rw [hU_step1, hF_split, riemannLiouvilleIntegral_const hmα_pos hw.1.le (F A),
        riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn hmα_pos one_pos hη hDF_mem hw_cc]
      dsimp only [Pi.add_apply, U₁, U₂, H]
      rw [riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn
          (Nat.cast_pos.mpr (Nat.succ_pos m)) hα_pos hη hDF_mem hw_cc,
        show (m : ℝ) + α + 1 = ((m + 1 : ℕ) : ℝ) + α by push_cast; ring]
    have hU₁_info : ∀ w ∈ Ioo A B,
        (∀ j < m + 1, DifferentiableAt ℝ (iteratedDeriv j U₁) w) ∧
        iteratedDeriv (m + 1) U₁ w = ((w - A) ^ (α - 1) / Real.Gamma α) • F A := fun w hw ↦ by
      have hu1_eq : U₁ = fun z ↦ (z - A) ^ ((m : ℝ) + α) •
          ((Real.Gamma ((m : ℝ) + α + 1))⁻¹ • F A) := by
        ext z; dsimp only [U₁]; rw [div_eq_mul_inv, mul_smul]
      rw [hu1_eq]
      obtain ⟨hd1, he1⟩ := iteratedDeriv_sub_rpow_smul_on_Ioo (m + 1) ((m : ℝ) + α)
        ((Real.Gamma ((m : ℝ) + α + 1))⁻¹ • F A) hw
      refine ⟨hd1, ?_⟩
      rw [he1, smul_smul, show (m : ℝ) + α - ((m + 1 : ℕ) : ℝ) = α - 1 by push_cast; ring]
      congr 1
      have hrec := prod_sub_div_gamma_add_one m hα_pos
      rw [div_eq_mul_inv] at hrec
      calc (∏ k ∈ Finset.range (m + 1), ((m : ℝ) + α - (k : ℝ))) *
            (w - A) ^ (α - 1) * (Real.Gamma ((m : ℝ) + α + 1))⁻¹
        _ = ((∏ k ∈ Finset.range (m + 1), ((m : ℝ) + α - (k : ℝ))) *
              (Real.Gamma ((m : ℝ) + α + 1))⁻¹) * (w - A) ^ (α - 1) := by ring
        _ = (w - A) ^ (α - 1) / Real.Gamma α := by rw [hrec, inv_mul_eq_div]
    obtain ⟨hU₂_diff, hU₂_eq⟩ :=
      iteratedDeriv_riemannLiouvilleIntegral_nat_of_memWeightedContinuousOn m hη hH_mem
    have hU_diff : ∀ j < m + 1, ∀ w ∈ Ioo A B, DifferentiableAt ℝ (iteratedDeriv j U) w := by
      intro j hj w hw
      have hsum_diff : DifferentiableAt ℝ (iteratedDeriv j (U₁ + U₂)) w :=
        (((hU₁_info w hw).1 j hj).add (hU₂_diff j hj w hw)).congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ioo_mem_nhds hw.1 hw.2) fun z hz ↦
            iteratedDeriv_add_on_Ioo_aux
              (fun i hi y hy ↦ (hU₁_info y hy).1 i (lt_of_lt_of_le hi hj.le))
              (fun i hi y hy ↦ hU₂_diff i (lt_of_lt_of_le hi hj.le) y hy) hz)
      refine hsum_diff.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hw.1 hw.2] with z hz
      exact Filter.EventuallyEq.iteratedDeriv_eq j
        (eventuallyEq_of_mem (Ioo_mem_nhds hz.1 hz.2) hU_eq)
    have hU_iter_n : ∀ w ∈ Ioo A B,
        iteratedDeriv (m + 1) U w = ((w - A) ^ (α - 1) / Real.Gamma α) • F A + H w := fun w hw ↦ by
      rw [Filter.EventuallyEq.iteratedDeriv_eq (m + 1)
          (eventuallyEq_of_mem (Ioo_mem_nhds hw.1 hw.2) hU_eq),
        iteratedDeriv_add_on_Ioo_aux (fun j hj y hy ↦ (hU₁_info y hy).1 j hj) hU₂_diff hw,
        (hU₁_info w hw).2, hU₂_eq w hw]
    rw [psiHilferDerivOrder_eq_hilferDerivOrder_on_Ioo hab hψ hU_diff hx,
      hilferDerivOrder_def]
    have hψx : ψ x ∈ Ioo A B := mem_Ioo_psi_of_mem_Ioo hψ hx
    have hψx_cc : ψ x ∈ Icc A B := Ioo_subset_Icc_self hψx
    have hout_pos : 0 < ν * (((m + 1 : ℕ) : ℝ) - μ) := mul_pos hν_pos (sub_pos.mpr hμ_hi)
    have hout_eq : ν * (((m + 1 : ℕ) : ℝ) - μ) = 1 - α := by dsimp only [α]; ring
    rw [unitalRiemannLiouvilleIntegral_of_pos hout_pos, hout_eq,
      riemannLiouvilleIntegral_congr
        (g := (fun w ↦ ((w - A) ^ (α - 1) / Real.Gamma α) • F A) + H)
        (fun w hw ↦ hU_iter_n w ⟨hw.1, hw.2.trans hψx.2⟩),
      riemannLiouvilleIntegral_add
        (riemannLiouvilleIntegrable_of_memWeightedContinuousOn h1α_pos (sub_lt_self 1 hα_pos)
          (memWeightedContinuousOn_sub_rpow_div_gamma_smul α A B (F A)) hψx_cc)
        (riemannLiouvilleIntegrable_of_memWeightedContinuousOn h1α_pos hη hH_mem hψx_cc),
      riemannLiouvilleIntegral_sub_rpow_div_gamma_smul hα_pos h1α_pos hψx.1 (F A),
      riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn h1α_pos hα_pos hη hDF_mem hψx_cc,
      sub_add_cancel, ← hF_ftc (ψ x) hψx]
    dsimp only [F, Function.comp_apply, φ]
    rw [psiInvOn_apply_self hab.le hψ (Ioo_subset_Icc_self hx)]

/-- **General-$n$ weighted-$C^1$ right-inverse**:
for $n \ge 1$, $n - 1 < \mu < n$, and $0 \le \nu \le 1$, if $f$ is continuous on $[a, b]$,
differentiable on $(a, b)$, and $\delta_\psi f \in C_{\eta; \psi}([a, b]; E)$ ($\eta < 1$), then
$\mathcal{D}_{a^+}^{\mu, \nu; \psi, n}(I_{a^+}^{\mu; \psi} f)(x) = f(x)$ for all $x \in (a, b)$. -/
theorem psiHilferDerivOrder_psiRiemannLiouvilleIntegral_of_psiDeriv_mem
    {n : ℕ} {μ ν η a b x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ < (n : ℝ))
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hη : η < 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hdf : MemPsiWeightedContinuousOn η a b ψ (psiDeriv ψ f))
    (hx : x ∈ Ioo a b) :
    psiHilferDerivOrder n μ ν a ψ (psiRiemannLiouvilleIntegral μ a ψ f) x = f x :=
  psiHilferDerivOrder_psiRiemannLiouvilleIntegral_of_eqOn_psiDeriv hn hμ_lo hμ_hi hν₀ hν₁ hη hab
    hψ hf_cont hf_diff hdf (eqOn_refl _ _) hx

/-- Second-order ($n = 2$) specialization of
`psiHilferDerivOrder_psiRiemannLiouvilleIntegral_of_psiDeriv_mem`. -/
theorem psiHilferDerivOrder_two_psiRiemannLiouvilleIntegral_of_psiDeriv_mem
    {μ ν η a b x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hη : η < 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hdf : MemPsiWeightedContinuousOn η a b ψ (psiDeriv ψ f))
    (hx : x ∈ Ioo a b) :
    psiHilferDerivOrder 2 μ ν a ψ (psiRiemannLiouvilleIntegral μ a ψ f) x = f x :=
  psiHilferDerivOrder_psiRiemannLiouvilleIntegral_of_psiDeriv_mem
    (by omega) (by norm_num; exact hμ_lo) (by norm_num; exact hμ_hi) hν₀ hν₁ hη hab hψ hf_cont
    hf_diff hdf hx

/-- Right-inverse identity across $0 \le \nu \le 1$ when $f \in C^1([a, b]; E)$. -/
theorem psiHilferDerivOrder_psiRiemannLiouvilleIntegral_of_contDiffOn_one
    {n : ℕ} {μ ν a b x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ < (n : ℝ))
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Ioo a b) :
    psiHilferDerivOrder n μ ν a ψ (psiRiemannLiouvilleIntegral μ a ψ f) x = f x := by
  have hdf_cont : ContinuousOn (fun t ↦ (derivWithin ψ (Icc a b) t)⁻¹ •
      derivWithin f (Icc a b) t) (Icc a b) :=
    ((hψ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).inv₀
      fun t ht ↦ (hψ.derivWithin_pos ht).ne').smul
      (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)
  exact psiHilferDerivOrder_psiRiemannLiouvilleIntegral_of_eqOn_psiDeriv hn hμ_lo hμ_hi hν₀ hν₁
    zero_lt_one hab hψ hf.continuousOn
    (fun t ht ↦ (hf.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero)
    (MemPsiWeightedContinuousOn.of_continuousOn le_rfl hψ hdf_cont)
    (fun t ht ↦ by
      rw [psiDeriv_def, hψ.derivWithin_eq_deriv ht,
        derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]) hx

/-- Right-inverse identity across $0 \le \nu \le 1$ when
$f \circ \psi_{[a, b]}^{-1} \in C^m([\psi(a), \psi(b)]; E)$ for any $m \ge 1$ (in particular
$m = 1$ or $m = n$). -/
theorem psiHilferDerivOrder_psiRiemannLiouvilleIntegral_of_contDiffOn
    {n m : ℕ} {μ ν a b x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ < (n : ℝ))
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hf : ContDiffOn ℝ m (f ∘ psiInvOn a b ψ) (Icc (ψ a) (ψ b))) (hx : x ∈ Ioo a b) :
    psiHilferDerivOrder n μ ν a ψ (psiRiemannLiouvilleIntegral μ a ψ f) x = f x := by
  set F := f ∘ psiInvOn a b ψ
  have hAB : ψ a < ψ b :=
    hψ.strictMonoOn hab.le (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have hF1 : ContDiffOn ℝ 1 F (Icc (ψ a) (ψ b)) := hf.of_le (Nat.one_le_cast.mpr hm)
  have hf_eq : EqOn f (F ∘ ψ) (Icc a b) := fun t ht ↦ by
    dsimp only [F, Function.comp_apply]; rw [psiInvOn_apply_self hab.le hψ ht]
  have hf_cont : ContinuousOn f (Icc a b) :=
    (hF1.continuousOn.comp hψ.continuousOn fun t ht ↦
      ⟨(hψ.strictMonoOn hab.le).monotoneOn (left_mem_Icc.mpr hab.le) ht ht.1,
       (hψ.strictMonoOn hab.le).monotoneOn ht (right_mem_Icc.mpr hab.le) ht.2⟩).congr hf_eq
  have hf_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t := fun t ht ↦ by
    have hψt : ψ t ∈ Ioo (ψ a) (ψ b) := mem_Ioo_psi_of_mem_Ioo hψ ht
    exact (((hF1.contDiffAt (Icc_mem_nhds hψt.1 hψt.2)).differentiableAt one_ne_zero).comp t
      (hψ.hasDerivAt_on_Ioo ht).differentiableAt).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ hf_eq hs)
  have hd_cont : ContinuousOn (fun t ↦ derivWithin F (Icc (ψ a) (ψ b)) (ψ t)) (Icc a b) :=
    (hF1.continuousOn_derivWithin (uniqueDiffOn_Icc hAB) le_rfl).comp hψ.continuousOn fun t ht ↦
      ⟨(hψ.strictMonoOn hab.le).monotoneOn (left_mem_Icc.mpr hab.le) ht ht.1,
       (hψ.strictMonoOn hab.le).monotoneOn ht (right_mem_Icc.mpr hab.le) ht.2⟩
  exact psiHilferDerivOrder_psiRiemannLiouvilleIntegral_of_eqOn_psiDeriv hn hμ_lo hμ_hi hν₀ hν₁
    zero_lt_one hab hψ hf_cont hf_diff
    (MemPsiWeightedContinuousOn.of_continuousOn le_rfl hψ hd_cont)
    (fun t ht ↦ by
      have hψt : ψ t ∈ Ioo (ψ a) (ψ b) := mem_Ioo_psi_of_mem_Ioo hψ ht
      rw [psiDeriv_congr_on_Ioo ht (hf_eq.mono Ioo_subset_Icc_self),
        psiDeriv_comp_eq_on_Ioo hψ ht
          ((hF1.contDiffAt (Icc_mem_nhds hψt.1 hψt.2)).differentiableAt one_ne_zero),
        derivWithin_of_mem_nhds (Icc_mem_nhds hψt.1 hψt.2)]) hx

/-- Non-vacuity witness for the range of `psiHilferDerivOrder`: on any nontrivial Banach space
$E$, there exists $f \in C([a, b]; E)$ with $\mathcal{D}_{a^+}^{\mu, \nu; \psi, n} f(x) \ne 0$. -/
theorem exists_psiHilferDerivOrder_ne_zero [Nontrivial E]
    {n : ℕ} {μ ν a b x : ℝ} {ψ : ℝ → ℝ}
    (hn : 1 ≤ n) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ < (n : ℝ))
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hx : x ∈ Ioo a b) :
    ∃ f : ℝ → E, ContinuousOn f (Icc a b) ∧ psiHilferDerivOrder n μ ν a ψ f x ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hμ_pos : 0 < μ := by linarith [(Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ (n : ℝ))]
  refine ⟨psiRiemannLiouvilleIntegral μ a ψ (fun _ ↦ v),
    continuousOn_Icc_psiRiemannLiouvilleIntegral_of_lt hμ_pos zero_lt_one hμ_pos hab hψ
      (MemPsiWeightedContinuousOn.const le_rfl hψ v), ?_⟩
  rwa [psiHilferDerivOrder_psiRiemannLiouvilleIntegral_of_contDiffOn_one hn hμ_lo hμ_hi hν₀ hν₁
    hab hψ contDiffOn_const hx]

end Complete

end PsiHilfer
