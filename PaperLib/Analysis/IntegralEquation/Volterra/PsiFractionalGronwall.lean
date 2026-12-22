module

public import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
public import PaperLib.Analysis.SpecialFunctions.HilferFractional.PsiRiemannLiouville

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# $\psi$-Fractional Gronwall Inequalities and Mittag-Leffler Stability Bounds

Develops the weakly singular $\psi$-fractional Gronwall inequality of Sousa and Capelas de Oliveira
for arbitrary fractional order $\mu > 0$ and any admissible $C^1$ scale function
$\psi : \mathbb{R} \to \mathbb{R}$ on $[a, b]$ (`PsiHilfer.IsPsiScaleOn`), under standard Lean
axioms. Conjugating $[a, b]$ to $[0, \psi(b) - \psi(a)]$ via $s \mapsto \psi(s) - \psi(a)$ and its
inverse `PsiHilfer.psiInvOn` transfers the Volterra resolvent bound from
`MeasureTheory.fractionalGronwallSeries` and yields explicit Mittag-Leffler bounds
(`Real.mittagLefflerOne`) for nondecreasing forcing terms and $\psi$-Riemann–Liouville inequalities.

## Main declarations

- `PsiHilfer.fractionalGronwallTerm_sub_right`,
  `PsiHilfer.fractionalGronwallSeries_sub_right`,
  `PsiHilfer.intervalIntegrable_deriv_mul_of_isPsiScaleOn`,
  `PsiHilfer.intervalIntegrable_comp_psiScale_iff`,
  `PsiHilfer.integral_deriv_mul_comp_psiScale`,
  `PsiHilfer.one_add_integral_deriv_mul_fractionalGronwallSeries`: shift invariance of the
  resolvent kernel, Jacobian conjugation along $\psi(s) - \psi(a)$, and Mittag-Leffler evaluation.
- `PsiHilfer.intervalIntegrable_deriv_mul_fractionalGronwallSeries_mul`,
  `PsiHilfer.psi_fractional_gronwall_Ioc_of_intervalIntegrable`,
  `PsiHilfer.psi_fractional_gronwall_Icc_of_intervalIntegrable`,
  `PsiHilfer.psi_fractional_gronwall_Icc`,
  `PsiHilfer.psi_fractional_gronwall_Icc_of_memPsiWeightedContinuousOn`,
  `PsiHilfer.psi_fractional_gronwall_Icc_of_one_le`,
  `PsiHilfer.psi_fractional_gronwall_Ioc_of_bdd`,
  `PsiHilfer.psi_fractional_gronwall_Icc_of_bdd`,
  `PsiHilfer.psi_fractional_gronwall_Icc_of_continuousOn`: pointwise $\psi$-fractional Gronwall
  series inequalities and unconditional bounds for $\mu \ge 1$ or bounded/continuous forcing.
- `PsiHilfer.psi_fractional_gronwall_mittagLeffler_Ioc`,
  `PsiHilfer.psi_fractional_gronwall_mittagLeffler`,
  `PsiHilfer.psi_fractional_gronwall_mittagLeffler_of_psiRiemannLiouville_Ioc`,
  `PsiHilfer.psi_fractional_gronwall_mittagLeffler_of_psiRiemannLiouville`,
  `PsiHilfer.psi_fractional_gronwall_of_psiRiemannLiouvilleIntegral_le`,
  `PsiHilfer.psi_fractional_gronwall_Icc_of_psiRiemannLiouvilleIntegral_le`,
  `PsiHilfer.psi_fractional_gronwall_of_memPsiWeightedContinuousOn`: Mittag-Leffler Gronwall
  bounds for nondecreasing forcing in raw kernel and `psiRiemannLiouvilleIntegral` forms.
- `PsiHilfer.psi_fractional_gronwall_mittagLeffler_eq_witness`,
  `PsiHilfer.psi_fractional_gronwall_not_mittagLeffler_of_not_monotone`: exact Mittag-Leffler
  equality witness and smooth counterexample showing necessity of `MonotoneOn` on forcing.

## References

* Ashwini D. Mali, Kishor D. Kucche, *Nonlocal Boundary Value Problem for Generalized Hilfer
  Implicit Fractional Differential Equations*, arXiv:2001.08479 (2020) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology Interval

namespace PsiHilfer

/-! ### 1. Resolvent Shift Invariance and Scale-Diffeomorphism Conjugation -/

section ScaleConjugation

/-- Simultaneous translation invariance of `fractionalGronwallTerm` in its two state arguments. -/
@[simp] theorem fractionalGronwallTerm_sub_right (β w : ℝ) (k : ℕ) (t s c : ℝ) :
    fractionalGronwallTerm β w k (t - c) (s - c) = fractionalGronwallTerm β w k t s := by
  rw [fractionalGronwallTerm_def, fractionalGronwallTerm_def, sub_sub_sub_cancel_right]

/-- Simultaneous translation invariance of `fractionalGronwallSeries` in its two state arguments. -/
@[simp] theorem fractionalGronwallSeries_sub_right (β w t s c : ℝ) :
    fractionalGronwallSeries β w (t - c) (s - c) = fractionalGronwallSeries β w t s := by
  simp only [fractionalGronwallSeries_def, fractionalGronwallTerm_sub_right]

private lemma image_Ioo_sub_psi {a b x : ℝ} (hab : a ≤ b) {ψ : ℝ → ℝ} (hψ : IsPsiScaleOn a b ψ)
    (hx : x ∈ Icc a b) : (fun s ↦ ψ s - ψ a) '' Ioo a x = Ioo 0 (ψ x - ψ a) := by
  have hsm := hψ.strictMonoOn hab
  refine Subset.antisymm (fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸
    ⟨sub_pos.mpr (hsm ⟨le_rfl, hab⟩ ⟨hs.1.le, hs.2.le.trans hx.2⟩ hs.1),
      sub_lt_sub_right (hsm ⟨hs.1.le, hs.2.le.trans hx.2⟩ hx hs.2) _⟩) fun σ hσ ↦ ?_
  have hψxb : ψ x ≤ ψ b := hsm.monotoneOn hx ⟨hab, le_rfl⟩ hx.2
  have hmem : ψ a + σ ∈ Icc (ψ a) (ψ b) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have ha_mem : ψ a ∈ Icc (ψ a) (ψ b) := ⟨le_rfl, by linarith [hσ.1, hσ.2]⟩
  have hx_mem : ψ x ∈ Icc (ψ a) (ψ b) := ⟨by linarith [hσ.1, hσ.2], hψxb⟩
  have hsm_inv := strictMonoOn_psiInvOn hab hψ
  refine ⟨psiInvOn a b ψ (ψ a + σ), ⟨?_, ?_⟩, ?_⟩
  · simpa [psiInvOn_apply_self hab hψ ⟨le_rfl, hab⟩] using hsm_inv ha_mem hmem (by linarith [hσ.1])
  · simpa [psiInvOn_apply_self hab hψ hx] using hsm_inv hmem hx_mem (by linarith [hσ.2])
  · dsimp only; rw [apply_psiInvOn hab hψ hmem, add_sub_cancel_left]

private lemma hasDerivWithinAt_sub_psi {a b x : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOn a b ψ)
    (hx : x ∈ Icc a b) :
    ∀ s ∈ Ioo a x, HasDerivWithinAt (fun s ↦ ψ s - ψ a) (deriv ψ s) (Ioo a x) s :=
  fun _ hs ↦ ((hψ.hasDerivAt_on_Ioo ⟨hs.1, hs.2.trans_le hx.2⟩).sub_const (ψ a)).hasDerivWithinAt

private lemma injOn_sub_psi {a b x : ℝ} (hab : a ≤ b) {ψ : ℝ → ℝ} (hψ : IsPsiScaleOn a b ψ)
    (hx : x ∈ Icc a b) : InjOn (fun s ↦ ψ s - ψ a) (Ioo a x) := fun _ hs₁ _ hs₂ hEq ↦
  (hψ.strictMonoOn hab).injOn ⟨hs₁.1.le, hs₁.2.le.trans hx.2⟩
    ⟨hs₂.1.le, hs₂.2.le.trans hx.2⟩ (sub_left_inj.mp hEq)

/-- Multiplying an interval-integrable function on $[a, x] \subseteq [a, b]$ by `deriv ψ` preserves
interval integrability for any admissible $C^1$ scale function $\psi$. -/
theorem intervalIntegrable_deriv_mul_of_isPsiScaleOn {a b x : ℝ} {ψ f : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hx : x ∈ Icc a b)
    (hf : IntervalIntegrable f volume a x) :
    IntervalIntegrable (fun s ↦ deriv ψ s * f s) volume a x := by
  have hcont : ContinuousOn (derivWithin ψ (Icc a b)) (uIcc a x) :=
    (hψ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).mono
      (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
  have hprod := hf.continuousOn_mul hcont
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1] at hprod ⊢
  exact hprod.congr_fun (fun s hs ↦ by
    dsimp only; rw [hψ.derivWithin_eq_deriv ⟨hs.1, hs.2.trans_le hx.2⟩]) measurableSet_Ioo

/-- **Jacobian interval-integrability conjugation**: $F$ is interval integrable on
$[0, \psi(x) - \psi(a)]$ if and only if $s \mapsto \psi'(s) F(\psi(s) - \psi(a))$ is interval
integrable on $[a, x]$. -/
theorem intervalIntegrable_comp_psiScale_iff {a b x : ℝ} {ψ F : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hx : x ∈ Icc a b) :
    IntervalIntegrable F volume 0 (ψ x - ψ a) ↔
      IntervalIntegrable (fun s ↦ deriv ψ s * F (ψ s - ψ a)) volume a x := by
  have hψax : 0 ≤ ψ x - ψ a :=
    sub_nonneg.mpr ((hψ.strictMonoOn hab.le).monotoneOn ⟨le_rfl, hab.le⟩ hx hx.1)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hψax,
    intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1, ← image_Ioo_sub_psi hab.le hψ hx,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (hasDerivWithinAt_sub_psi hψ hx) (injOn_sub_psi hab.le hψ hx)]
  refine ⟨fun h ↦ h.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo,
    fun h ↦ h.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo⟩ <;> {
    dsimp only
    rw [abs_of_pos (hψ.deriv_pos_on_Ioo ⟨hs.1, hs.2.trans_le hx.2⟩), smul_eq_mul] }

/-- **Jacobian interval-integral conjugation**: changing variables along
$\sigma = \psi(s) - \psi(a)$ identifies $\int_a^x \psi'(s) F(\psi(s) - \psi(a))\,\mathrm{d}s$ with
$\int_0^{\psi(x) - \psi(a)} F(\sigma)\,\mathrm{d}\sigma$. -/
theorem integral_deriv_mul_comp_psiScale {a b x : ℝ} {ψ F : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hx : x ∈ Icc a b) :
    (∫ s in a..x, deriv ψ s * F (ψ s - ψ a)) = ∫ σ in (0 : ℝ)..(ψ x - ψ a), F σ := by
  have hψax : 0 ≤ ψ x - ψ a :=
    sub_nonneg.mpr ((hψ.strictMonoOn hab.le).monotoneOn ⟨le_rfl, hab.le⟩ hx hx.1)
  rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hψax,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← image_Ioo_sub_psi hab.le hψ hx,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (hasDerivWithinAt_sub_psi hψ hx) (injOn_sub_psi hab.le hψ hx)]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [abs_of_pos (hψ.deriv_pos_on_Ioo ⟨hs.1, hs.2.trans_le hx.2⟩), smul_eq_mul]

/-- Exact Mittag-Leffler evaluation of the $\psi$-deformed fractional Gronwall resolvent integral:
$1 + \int_a^t \psi'(s) R_{\mu, w}(\psi(t), \psi(s))\,\mathrm{d}s
= E_\mu(w \Gamma(\mu) (\psi(t) - \psi(a))^\mu)$ for all $t \in [a, b]$. -/
theorem one_add_integral_deriv_mul_fractionalGronwallSeries {μ w a b t : ℝ} {ψ : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hμ : 0 < μ) (hw : 0 ≤ w) (ht : t ∈ Icc a b) :
    1 + (∫ s in a..t, deriv ψ s * fractionalGronwallSeries μ w (ψ t) (ψ s)) =
      Real.mittagLefflerOne μ (w * Real.Gamma μ * (ψ t - ψ a) ^ μ) := by
  rcases ht.1.eq_or_lt with rfl | hta
  · simp [Real.zero_rpow hμ.ne', Real.mittagLefflerOne_zero]
  · have hτ : 0 < ψ t - ψ a := hψ.sub_pos ⟨hta, ht.2⟩
    have hcongr : (∫ s in a..t, deriv ψ s * fractionalGronwallSeries μ w (ψ t) (ψ s)) =
        ∫ σ in (0 : ℝ)..(ψ t - ψ a), fractionalGronwallSeries μ w (ψ t - ψ a) σ := by
      rw [← integral_deriv_mul_comp_psiScale hab hψ ht]
      exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun _ _ ↦ by
        rw [fractionalGronwallSeries_sub_right])
    have hml := integral_fractionalGronwallSeries_mul_rpow hμ zero_lt_one hw hτ
    simp only [sub_self, Real.rpow_zero, mul_one, Real.Gamma_one, one_mul,
      ← Real.mittagLefflerOne_def] at hml
    rw [hcongr, hml]

end ScaleConjugation

/-! ### 2. Pointwise $\psi$-Fractional Gronwall Series Inequalities -/

section SeriesBounds

private lemma intervalIntegrable_Ioo_congr {p q : ℝ} {f₁ f₂ : ℝ → ℝ} (hpq : p ≤ q)
    (h : EqOn f₁ f₂ (Ioo p q)) :
    IntervalIntegrable f₁ volume p q ↔ IntervalIntegrable f₂ volume p q := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpq,
    intervalIntegrable_iff_integrableOn_Ioo_of_le hpq]
  exact ⟨fun hf ↦ hf.congr_fun h measurableSet_Ioo,
    fun hf ↦ hf.congr_fun h.symm measurableSet_Ioo⟩

private lemma intervalIntegral_Ioo_congr {p q : ℝ} {f₁ f₂ : ℝ → ℝ} (hpq : p ≤ q)
    (h : EqOn f₁ f₂ (Ioo p q)) : (∫ s in p..q, f₁ s) = ∫ s in p..q, f₂ s := by
  rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegrable_mul_comp_psiInvOn_iff {a b x : ℝ} {ψ K f : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hx : x ∈ Icc a b) :
    IntervalIntegrable (fun σ ↦ K σ * f (psiInvOn a b ψ (ψ a + σ))) volume 0 (ψ x - ψ a) ↔
      IntervalIntegrable (fun s ↦ deriv ψ s * K (ψ s - ψ a) * f s) volume a x := by
  rw [intervalIntegrable_comp_psiScale_iff hab hψ hx]
  refine intervalIntegrable_Ioo_congr hx.1 fun s hs ↦ ?_
  rw [add_sub_cancel, psiInvOn_apply_self hab.le hψ ⟨hs.1.le, hs.2.le.trans hx.2⟩, mul_assoc]

private lemma intervalIntegrable_comp_psiInvOn_iff {a b x : ℝ} {ψ f : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hx : x ∈ Icc a b) :
    IntervalIntegrable (fun σ ↦ f (psiInvOn a b ψ (ψ a + σ))) volume 0 (ψ x - ψ a) ↔
      IntervalIntegrable (fun s ↦ deriv ψ s * f s) volume a x := by
  simpa [one_mul, mul_one] using
    intervalIntegrable_mul_comp_psiInvOn_iff (K := fun _ ↦ 1) (f := f) hab hψ hx

private lemma intervalIntegrable_update_zero_comp_psiInvOn {a b x : ℝ} {ψ f : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hx : x ∈ Icc a b)
    (hf : IntervalIntegrable (fun s ↦ deriv ψ s * f s) volume a x) :
    IntervalIntegrable (Function.update (fun σ ↦ f (psiInvOn a b ψ (ψ a + σ))) 0 0)
      volume 0 (ψ x - ψ a) := by
  have hψax : 0 ≤ ψ x - ψ a :=
    sub_nonneg.mpr ((hψ.strictMonoOn hab.le).monotoneOn ⟨le_rfl, hab.le⟩ hx hx.1)
  exact (intervalIntegrable_Ioo_congr hψax fun _ hσ ↦ Function.update_of_ne hσ.1.ne' _ _).mpr
    ((intervalIntegrable_comp_psiInvOn_iff hab hψ hx).mpr hf)

/-- Interval integrability of the $\psi$-deformed fractional Gronwall resolvent against $v$ under
integrability of finitely many singular modes $(k + 1)\mu < 1$. -/
theorem intervalIntegrable_deriv_mul_fractionalGronwallSeries_mul {μ a b t : ℝ} (w : ℝ)
    {ψ v : ℝ → ℝ} (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hμ : 0 < μ) (ht : t ∈ Icc a b)
    (hv_int : IntervalIntegrable (fun s ↦ deriv ψ s * v s) volume a t)
    (hv_sing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * μ < 1 →
      IntervalIntegrable
        (fun s ↦ deriv ψ s * (ψ t - ψ s) ^ (((k + 1 : ℕ) : ℝ) * μ - 1) * v s) volume a t) :
    IntervalIntegrable
      (fun s ↦ deriv ψ s * fractionalGronwallSeries μ w (ψ t) (ψ s) * v s) volume a t := by
  have hτ_nn : 0 ≤ ψ t - ψ a :=
    sub_nonneg.mpr ((hψ.strictMonoOn hab.le).monotoneOn ⟨le_rfl, hab.le⟩ ht ht.1)
  have hV_int := (intervalIntegrable_comp_psiInvOn_iff hab hψ ht).mpr hv_int
  have hV_sing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * μ < 1 →
      IntervalIntegrable
        (fun σ ↦ ((ψ t - ψ a) - σ) ^ (((k + 1 : ℕ) : ℝ) * μ - 1) *
          v (psiInvOn a b ψ (ψ a + σ))) volume 0 (ψ t - ψ a) := fun k hk ↦
    (intervalIntegrable_mul_comp_psiInvOn_iff
      (K := fun σ ↦ ((ψ t - ψ a) - σ) ^ (((k + 1 : ℕ) : ℝ) * μ - 1)) hab hψ ht).mpr
      (by simpa [sub_sub_sub_cancel_right] using hv_sing k hk)
  have hser := intervalIntegrable_fractionalGronwallSeries_mul w hμ hτ_nn hV_int hV_sing
  simpa [fractionalGronwallSeries_sub_right] using
    (intervalIntegrable_mul_comp_psiInvOn_iff
      (K := fun σ ↦ fractionalGronwallSeries μ w (ψ t - ψ a) σ) hab hψ ht).mp hser

/-- Pointwise $\psi$-fractional Gronwall series inequality on $(a, b]$ without any endpoint
condition at $a$. -/
theorem psi_fractional_gronwall_Ioc_of_intervalIntegrable {μ a b : ℝ} {ψ u v g : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hμ : 0 < μ)
    (hv_nn : ∀ s ∈ Ioc a b, 0 ≤ v s) (hu_nn : ∀ s ∈ Ioc a b, 0 ≤ u s)
    (hv_int : IntervalIntegrable (fun s ↦ deriv ψ s * v s) volume a b)
    (hu_int : IntervalIntegrable (fun s ↦ deriv ψ s * u s) volume a b)
    (hg_nn : ∀ s ∈ Icc a b, 0 ≤ g s) (hg_mono : MonotoneOn g (Icc a b))
    (hstep : ∀ r ∈ Ioc a b,
      u r ≤ v r + g r * ∫ s in a..r, deriv ψ s * (ψ r - ψ s) ^ (μ - 1) * u s)
    {t : ℝ} (ht : t ∈ Ioc a b)
    (hv_sing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * μ < 1 →
      IntervalIntegrable
        (fun s ↦ deriv ψ s * (ψ t - ψ s) ^ (((k + 1 : ℕ) : ℝ) * μ - 1) * v s) volume a t) :
    u t ≤ v t + ∫ s in a..t, deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s) * v s := by
  let L : ℝ := ψ b - ψ a
  let Φ : ℝ → ℝ := fun σ ↦ psiInvOn a b ψ (ψ a + σ)
  let V : ℝ → ℝ := Function.update (fun σ ↦ v (Φ σ)) 0 0
  let U : ℝ → ℝ := Function.update (fun σ ↦ u (Φ σ)) 0 0
  let G : ℝ → ℝ := fun σ ↦ g (Φ σ)
  have hb_mem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hΦ_Icc : ∀ σ ∈ Icc 0 L, Φ σ ∈ Icc a b := fun σ hσ ↦
    psiInvOn_mem_Icc hab.le hψ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hΦ_Ioc : ∀ σ ∈ Ioc 0 L, Φ σ ∈ Ioc a b := fun σ hσ ↦
    psiInvOn_mem_Ioc hab hψ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hΦ_mono : MonotoneOn Φ (Icc 0 L) := fun _ hσ₁ _ hσ₂ hle ↦
    (strictMonoOn_psiInvOn hab.le hψ).monotoneOn
      ⟨by linarith [hσ₁.1], by linarith [hσ₁.2]⟩
      ⟨by linarith [hσ₂.1], by linarith [hσ₂.2]⟩ (by linarith)
  have hV_int : IntervalIntegrable V volume 0 L :=
    intervalIntegrable_update_zero_comp_psiInvOn hab hψ hb_mem hv_int
  have hU_int : IntervalIntegrable U volume 0 L :=
    intervalIntegrable_update_zero_comp_psiInvOn hab hψ hb_mem hu_int
  have hstep_conj : ∀ τ ∈ Ioc 0 L,
      U τ ≤ V τ + G τ * ∫ σ in (0 : ℝ)..τ, (τ - σ) ^ (μ - 1) * U σ := fun τ hτ ↦ by
    let r : ℝ := Φ τ
    have hr : r ∈ Ioc a b := hΦ_Ioc τ hτ
    have hψr : ψ r - ψ a = τ := by
      dsimp only [r, Φ]
      rw [apply_psiInvOn hab.le hψ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, add_sub_cancel_left]
    have hint_eq : (∫ σ in (0 : ℝ)..τ, (τ - σ) ^ (μ - 1) * U σ) =
        ∫ s in a..r, deriv ψ s * (ψ r - ψ s) ^ (μ - 1) * u s := by
      rw [← hψr, ← integral_deriv_mul_comp_psiScale hab hψ (Ioc_subset_Icc_self hr)]
      refine intervalIntegral_Ioo_congr hr.1.le fun s hs ↦ ?_
      have hs_pos : ψ s - ψ a ≠ 0 := (hψ.sub_pos ⟨hs.1, hs.2.le.trans hr.2⟩).ne'
      dsimp only [U, Φ]
      rw [Function.update_of_ne hs_pos, sub_sub_sub_cancel_right, add_sub_cancel,
        psiInvOn_apply_self hab.le hψ ⟨hs.1.le, hs.2.le.trans hr.2⟩, mul_assoc]
    dsimp only [U, V, G]
    rw [Function.update_of_ne hτ.1.ne', Function.update_of_ne hτ.1.ne', hint_eq]
    exact hstep r hr
  let τ : ℝ := ψ t - ψ a
  have hτ : τ ∈ Ioc 0 L := ⟨hψ.sub_pos ht, sub_le_sub_right
    ((hψ.strictMonoOn hab.le).monotoneOn (Ioc_subset_Icc_self ht) hb_mem ht.2) _⟩
  have hΦτ : Φ τ = t := by
    dsimp only [Φ, τ]; rw [add_sub_cancel, psiInvOn_apply_self hab.le hψ (Ioc_subset_Icc_self ht)]
  have hV_sing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * μ < 1 →
      IntervalIntegrable (fun σ ↦ (τ - σ) ^ (((k + 1 : ℕ) : ℝ) * μ - 1) * V σ) volume 0 τ :=
    fun k hk ↦ by
      have h1 : IntervalIntegrable
          (fun σ ↦ (τ - σ) ^ (((k + 1 : ℕ) : ℝ) * μ - 1) * v (Φ σ)) volume 0 τ :=
        (intervalIntegrable_mul_comp_psiInvOn_iff
          (K := fun σ ↦ (τ - σ) ^ (((k + 1 : ℕ) : ℝ) * μ - 1)) hab hψ
          (Ioc_subset_Icc_self ht)).mpr (by simpa [τ, sub_sub_sub_cancel_right] using hv_sing k hk)
      exact (intervalIntegrable_Ioo_congr hτ.1.le fun _ hσ ↦ by
        dsimp only [V]; rw [Function.update_of_ne hσ.1.ne']).mpr h1
  have hfg := fractional_gronwall_Icc_of_intervalIntegrable hμ
    (fun σ hσ ↦ by dsimp only [V]; rw [Function.update_of_ne hσ.1.ne']; exact hv_nn _ (hΦ_Ioc σ hσ))
    (fun σ hσ ↦ by dsimp only [U]; rw [Function.update_of_ne hσ.1.ne']; exact hu_nn _ (hΦ_Ioc σ hσ))
    hV_int hU_int (fun σ hσ ↦ hg_nn (Φ σ) (hΦ_Icc σ hσ)) (hg_mono.comp hΦ_mono hΦ_Icc)
    (by simp [U, V]) hstep_conj (Ioc_subset_Icc_self hτ) hV_sing
  have hrhs_eq : (∫ σ in (0 : ℝ)..τ, fractionalGronwallSeries μ (G τ) τ σ * V σ) =
      ∫ s in a..t, deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s) * v s := by
    rw [show G τ = g t by dsimp only [G]; rw [hΦτ],
      ← integral_deriv_mul_comp_psiScale hab hψ (Ioc_subset_Icc_self ht)]
    refine intervalIntegral_Ioo_congr ht.1.le fun s hs ↦ ?_
    have hs_pos : ψ s - ψ a ≠ 0 := (hψ.sub_pos ⟨hs.1, hs.2.le.trans ht.2⟩).ne'
    dsimp only [V, Φ, τ]
    rw [Function.update_of_ne hs_pos, fractionalGronwallSeries_sub_right, add_sub_cancel,
      psiInvOn_apply_self hab.le hψ ⟨hs.1.le, hs.2.le.trans ht.2⟩, mul_assoc]
  rw [hrhs_eq] at hfg; dsimp only [U, V] at hfg
  rw [Function.update_of_ne hτ.1.ne', Function.update_of_ne hτ.1.ne', hΦτ] at hfg
  exact hfg

/-- **Pointwise $\psi$-fractional Gronwall series inequality** on $[a, b]$ under integrability of
finitely many singular modes $(k + 1)\mu < 1$ at $t \in [a, b]$. -/
theorem psi_fractional_gronwall_Icc_of_intervalIntegrable {μ a b : ℝ} {ψ u v g : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hμ : 0 < μ)
    (hv_nn : ∀ s ∈ Ioc a b, 0 ≤ v s) (hu_nn : ∀ s ∈ Ioc a b, 0 ≤ u s)
    (hv_int : IntervalIntegrable (fun s ↦ deriv ψ s * v s) volume a b)
    (hu_int : IntervalIntegrable (fun s ↦ deriv ψ s * u s) volume a b)
    (hg_nn : ∀ s ∈ Icc a b, 0 ≤ g s) (hg_mono : MonotoneOn g (Icc a b)) (ha : u a ≤ v a)
    (hstep : ∀ r ∈ Ioc a b,
      u r ≤ v r + g r * ∫ s in a..r, deriv ψ s * (ψ r - ψ s) ^ (μ - 1) * u s)
    {t : ℝ} (ht : t ∈ Icc a b)
    (hv_sing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * μ < 1 →
      IntervalIntegrable
        (fun s ↦ deriv ψ s * (ψ t - ψ s) ^ (((k + 1 : ℕ) : ℝ) * μ - 1) * v s) volume a t) :
    u t ≤ v t + ∫ s in a..t, deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s) * v s := by
  rcases ht.1.eq_or_lt with rfl | hta
  · simpa using ha
  · exact psi_fractional_gronwall_Ioc_of_intervalIntegrable hab hψ hμ hv_nn hu_nn hv_int hu_int
      hg_nn hg_mono hstep ⟨hta, ht.2⟩ hv_sing

/-- Pointwise $\psi$-fractional Gronwall series inequality on $[a, b]$ assuming direct interval
integrability of $u$ and $v$ on $[a, b]$. -/
theorem psi_fractional_gronwall_Icc {μ a b : ℝ} {ψ u v g : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hμ : 0 < μ)
    (hv_nn : ∀ s ∈ Ioc a b, 0 ≤ v s) (hu_nn : ∀ s ∈ Ioc a b, 0 ≤ u s)
    (hv_int : IntervalIntegrable v volume a b) (hu_int : IntervalIntegrable u volume a b)
    (hg_nn : ∀ s ∈ Icc a b, 0 ≤ g s) (hg_mono : MonotoneOn g (Icc a b)) (ha : u a ≤ v a)
    (hstep : ∀ r ∈ Ioc a b,
      u r ≤ v r + g r * ∫ s in a..r, deriv ψ s * (ψ r - ψ s) ^ (μ - 1) * u s)
    {t : ℝ} (ht : t ∈ Icc a b)
    (hv_sing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * μ < 1 →
      IntervalIntegrable
        (fun s ↦ deriv ψ s * (ψ t - ψ s) ^ (((k + 1 : ℕ) : ℝ) * μ - 1) * v s) volume a t) :
    u t ≤ v t + ∫ s in a..t, deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s) * v s :=
  psi_fractional_gronwall_Icc_of_intervalIntegrable hab hψ hμ hv_nn hu_nn
    (intervalIntegrable_deriv_mul_of_isPsiScaleOn hab hψ ⟨hab.le, le_rfl⟩ hv_int)
    (intervalIntegrable_deriv_mul_of_isPsiScaleOn hab hψ ⟨hab.le, le_rfl⟩ hu_int)
    hg_nn hg_mono ha hstep ht hv_sing

/-- Pointwise $\psi$-fractional Gronwall series inequality on $[a, b]$ for weighted-continuous
states $u \in C_{\gamma; \psi}([a, b]; \mathbb{R})$ with $\gamma < 1$. -/
theorem psi_fractional_gronwall_Icc_of_memPsiWeightedContinuousOn {μ γ a b : ℝ} {ψ u v g : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hμ : 0 < μ) (hγ : γ < 1)
    (hv_nn : ∀ s ∈ Ioc a b, 0 ≤ v s) (hu_nn : ∀ s ∈ Ioc a b, 0 ≤ u s)
    (hv_int : IntervalIntegrable v volume a b) (hu_mem : MemPsiWeightedContinuousOn γ a b ψ u)
    (hg_nn : ∀ s ∈ Icc a b, 0 ≤ g s) (hg_mono : MonotoneOn g (Icc a b)) (ha : u a ≤ v a)
    (hstep : ∀ r ∈ Ioc a b,
      u r ≤ v r + g r * ∫ s in a..r, deriv ψ s * (ψ r - ψ s) ^ (μ - 1) * u s)
    {t : ℝ} (ht : t ∈ Icc a b)
    (hv_sing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * μ < 1 →
      IntervalIntegrable
        (fun s ↦ deriv ψ s * (ψ t - ψ s) ^ (((k + 1 : ℕ) : ℝ) * μ - 1) * v s) volume a t) :
    u t ≤ v t + ∫ s in a..t, deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s) * v s :=
  psi_fractional_gronwall_Icc hab hψ hμ hv_nn hu_nn hv_int
    (hu_mem.intervalIntegrable hψ hγ ⟨hab.le, le_rfl⟩) hg_nn hg_mono ha hstep ht hv_sing

/-- Unconditional $\psi$-fractional Gronwall series inequality on $[a, b]$ for order $\mu \ge 1$,
where no weakly singular modes $(k + 1)\mu < 1$ exist. -/
theorem psi_fractional_gronwall_Icc_of_one_le {μ a b : ℝ} {ψ u v g : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hμ : 1 ≤ μ)
    (hv_nn : ∀ s ∈ Ioc a b, 0 ≤ v s) (hu_nn : ∀ s ∈ Ioc a b, 0 ≤ u s)
    (hv_int : IntervalIntegrable v volume a b) (hu_int : IntervalIntegrable u volume a b)
    (hg_nn : ∀ s ∈ Icc a b, 0 ≤ g s) (hg_mono : MonotoneOn g (Icc a b)) (ha : u a ≤ v a)
    (hstep : ∀ r ∈ Ioc a b,
      u r ≤ v r + g r * ∫ s in a..r, deriv ψ s * (ψ r - ψ s) ^ (μ - 1) * u s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    u t ≤ v t + ∫ s in a..t, deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s) * v s := by
  refine psi_fractional_gronwall_Icc hab hψ (zero_lt_one.trans_le hμ)
    hv_nn hu_nn hv_int hu_int hg_nn hg_mono ha hstep ht fun k hk ↦ ?_
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  exact False.elim (hk.not_ge (by nlinarith))

private lemma intervalIntegrable_sing_of_bddAbove {α a b t : ℝ} {ψ v : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hα : 0 < α) (ht : t ∈ Icc a b)
    (hv_nn : ∀ s ∈ Ioc a b, 0 ≤ v s)
    (hv_int : IntervalIntegrable v volume a b) (hv_bdd : BddAbove (v '' Ioc a b)) :
    IntervalIntegrable (fun s ↦ deriv ψ s * (ψ t - ψ s) ^ (α - 1) * v s) volume a t := by
  rcases ht.1.eq_or_lt with rfl | hta
  · simp
  · obtain ⟨C, hC⟩ := hv_bdd
    have hτ_pos : 0 < ψ t - ψ a := hψ.sub_pos ⟨hta, ht.2⟩
    have hV_int := (intervalIntegrable_comp_psiInvOn_iff hab hψ ht).mpr
      (intervalIntegrable_deriv_mul_of_isPsiScaleOn hab hψ ht (hv_int.mono_set
        (by rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right ht.2)))
    have hkern : IntervalIntegrable (fun σ ↦ ((ψ t - ψ a) - σ) ^ (α - 1)) volume 0 (ψ t - ψ a) := by
      have hbeta := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
        (p := 0) (q := ψ t - ψ a) (α := 0) (β := α - 1) (by norm_num) (by linarith)
      refine hbeta.congr fun _ hσ ↦ ?_
      rw [uIoc_of_le hτ_pos.le] at hσ
      rw [Real.rpow_zero, one_mul, abs_of_nonpos (sub_nonpos.mpr hσ.2), neg_sub]
    have hdom : IntegrableOn
        (fun σ ↦ ((ψ t - ψ a) - σ) ^ (α - 1) * v (psiInvOn a b ψ (ψ a + σ)))
        (Ioo 0 (ψ t - ψ a)) volume := by
      have hk_on := (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ_pos.le).mp hkern
      have hV_on := (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ_pos.le).mp hV_int
      refine (hk_on.const_mul (max C 0)).mono'
        (hk_on.aestronglyMeasurable.mul hV_on.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
      have hψtb : ψ t ≤ ψ b := (hψ.strictMonoOn hab.le).monotoneOn ht ⟨hab.le, le_rfl⟩ ht.2
      have hmem : psiInvOn a b ψ (ψ a + σ) ∈ Ioc a b :=
        psiInvOn_mem_Ioc hab hψ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      have hr_nn : 0 ≤ ((ψ t - ψ a) - σ) ^ (α - 1) :=
        Real.rpow_nonneg (sub_nonneg.mpr hσ.2.le) _
      rw [Real.norm_of_nonneg (mul_nonneg hr_nn (hv_nn _ hmem)), mul_comm (max C 0)]
      exact mul_le_mul_of_nonneg_left ((hC ⟨_, hmem, rfl⟩).trans (le_max_left C 0)) hr_nn
    simpa [sub_sub_sub_cancel_right] using
      (intervalIntegrable_mul_comp_psiInvOn_iff
        (K := fun σ ↦ ((ψ t - ψ a) - σ) ^ (α - 1)) hab hψ ht).mp
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ_pos.le).mpr hdom)

/-- Unconditional $\psi$-fractional Gronwall series inequality on $(a, b]$ for arbitrary $\mu > 0$
when $v$ is interval integrable and bounded above on $(a, b]$. -/
theorem psi_fractional_gronwall_Ioc_of_bdd {μ a b : ℝ} {ψ u v g : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hμ : 0 < μ)
    (hv_nn : ∀ s ∈ Ioc a b, 0 ≤ v s) (hu_nn : ∀ s ∈ Ioc a b, 0 ≤ u s)
    (hv_int : IntervalIntegrable v volume a b) (hv_bdd : BddAbove (v '' Ioc a b))
    (hu_int : IntervalIntegrable u volume a b)
    (hg_nn : ∀ s ∈ Icc a b, 0 ≤ g s) (hg_mono : MonotoneOn g (Icc a b))
    (hstep : ∀ r ∈ Ioc a b,
      u r ≤ v r + g r * ∫ s in a..r, deriv ψ s * (ψ r - ψ s) ^ (μ - 1) * u s)
    {t : ℝ} (ht : t ∈ Ioc a b) :
    u t ≤ v t + ∫ s in a..t, deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s) * v s :=
  psi_fractional_gronwall_Ioc_of_intervalIntegrable hab hψ hμ hv_nn hu_nn
    (intervalIntegrable_deriv_mul_of_isPsiScaleOn hab hψ ⟨hab.le, le_rfl⟩ hv_int)
    (intervalIntegrable_deriv_mul_of_isPsiScaleOn hab hψ ⟨hab.le, le_rfl⟩ hu_int)
    hg_nn hg_mono hstep ht fun k _ ↦
      intervalIntegrable_sing_of_bddAbove hab hψ (by positivity) (Ioc_subset_Icc_self ht)
        hv_nn hv_int hv_bdd

/-- Unconditional $\psi$-fractional Gronwall series inequality on $[a, b]$ for arbitrary $\mu > 0$
when $v$ is interval integrable and bounded above on $(a, b]$. -/
theorem psi_fractional_gronwall_Icc_of_bdd {μ a b : ℝ} {ψ u v g : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hμ : 0 < μ)
    (hv_nn : ∀ s ∈ Ioc a b, 0 ≤ v s) (hu_nn : ∀ s ∈ Ioc a b, 0 ≤ u s)
    (hv_int : IntervalIntegrable v volume a b) (hv_bdd : BddAbove (v '' Ioc a b))
    (hu_int : IntervalIntegrable u volume a b)
    (hg_nn : ∀ s ∈ Icc a b, 0 ≤ g s) (hg_mono : MonotoneOn g (Icc a b)) (ha : u a ≤ v a)
    (hstep : ∀ r ∈ Ioc a b,
      u r ≤ v r + g r * ∫ s in a..r, deriv ψ s * (ψ r - ψ s) ^ (μ - 1) * u s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    u t ≤ v t + ∫ s in a..t, deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s) * v s := by
  rcases ht.1.eq_or_lt with rfl | hta
  · simpa using ha
  · exact psi_fractional_gronwall_Ioc_of_bdd hab hψ hμ hv_nn hu_nn hv_int hv_bdd hu_int
      hg_nn hg_mono hstep ⟨hta, ht.2⟩

/-- Unconditional $\psi$-fractional Gronwall series inequality on $[a, b]$ for arbitrary $\mu > 0$
when the forcing function $v$ is continuous on $[a, b]$. -/
theorem psi_fractional_gronwall_Icc_of_continuousOn {μ a b : ℝ} {ψ u v g : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hμ : 0 < μ)
    (hv_nn : ∀ s ∈ Ioc a b, 0 ≤ v s) (hv_cont : ContinuousOn v (Icc a b))
    (hu_nn : ∀ s ∈ Ioc a b, 0 ≤ u s) (hu_int : IntervalIntegrable u volume a b)
    (hg_nn : ∀ s ∈ Icc a b, 0 ≤ g s) (hg_mono : MonotoneOn g (Icc a b)) (ha : u a ≤ v a)
    (hstep : ∀ r ∈ Ioc a b,
      u r ≤ v r + g r * ∫ s in a..r, deriv ψ s * (ψ r - ψ s) ^ (μ - 1) * u s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    u t ≤ v t + ∫ s in a..t, deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s) * v s :=
  psi_fractional_gronwall_Icc_of_bdd hab hψ hμ hv_nn hu_nn
    (hv_cont.intervalIntegrable_of_Icc hab.le)
    ((isCompact_Icc.image_of_continuousOn hv_cont).bddAbove.mono (image_mono Ioc_subset_Icc_self))
    hu_int hg_nn hg_mono ha hstep ht

end SeriesBounds

/-! ### 3. Nondecreasing Forcing Mittag-Leffler Bounds -/

section MittagLefflerBounds

/-- **$\psi$-fractional Gronwall Mittag-Leffler bound on $(a, b]$**: when the forcing function $v$
is nonnegative and nondecreasing on $[a, b]$, every $t \in (a, b]$ satisfies
$u(t) \le v(t)\,E_\mu(g(t) \Gamma(\mu) (\psi(t) - \psi(a))^\mu)$ without requiring $u(a) \le v(a)$.
-/
theorem psi_fractional_gronwall_mittagLeffler_Ioc {μ a b : ℝ} {ψ u v g : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hμ : 0 < μ)
    (hv_nn : ∀ s ∈ Icc a b, 0 ≤ v s) (hv_mono : MonotoneOn v (Icc a b))
    (hu_nn : ∀ s ∈ Ioc a b, 0 ≤ u s) (hu_int : IntervalIntegrable u volume a b)
    (hg_nn : ∀ s ∈ Icc a b, 0 ≤ g s) (hg_mono : MonotoneOn g (Icc a b))
    (hstep : ∀ r ∈ Ioc a b,
      u r ≤ v r + g r * ∫ s in a..r, deriv ψ s * (ψ r - ψ s) ^ (μ - 1) * u s)
    {t : ℝ} (ht : t ∈ Ioc a b) :
    u t ≤ v t * Real.mittagLefflerOne μ (g t * Real.Gamma μ * (ψ t - ψ a) ^ μ) := by
  have hv_int : IntervalIntegrable v volume a b :=
    (show MonotoneOn v (uIcc a b) by rwa [uIcc_of_le hab.le]).intervalIntegrable
  have hv_bdd : BddAbove (v '' Ioc a b) :=
    ⟨v b, fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ hv_mono (Ioc_subset_Icc_self hs) ⟨hab.le, le_rfl⟩ hs.2⟩
  have hser := psi_fractional_gronwall_Ioc_of_bdd hab hψ hμ
    (fun s hs ↦ hv_nn s (Ioc_subset_Icc_self hs)) hu_nn hv_int hv_bdd hu_int hg_nn hg_mono hstep ht
  have ht_Icc : t ∈ Icc a b := Ioc_subset_Icc_self ht
  have hgt_nn : 0 ≤ g t := hg_nn t ht_Icc
  have hint_lhs : IntervalIntegrable
      (fun s ↦ deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s) * v s) volume a t :=
    intervalIntegrable_deriv_mul_fractionalGronwallSeries_mul (g t) hab hψ hμ ht_Icc
      (intervalIntegrable_deriv_mul_of_isPsiScaleOn hab hψ ht_Icc (hv_int.mono_set
        (by rw [uIcc_of_le ht.1.le, uIcc_of_le hab.le]; exact Icc_subset_Icc_right ht.2)))
      fun k _ ↦ intervalIntegrable_sing_of_bddAbove hab hψ (by positivity) ht_Icc
        (fun s hs ↦ hv_nn s (Ioc_subset_Icc_self hs)) hv_int hv_bdd
  have hint_one : IntervalIntegrable
      (fun s ↦ deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s) * (1 : ℝ)) volume a t :=
    intervalIntegrable_deriv_mul_fractionalGronwallSeries_mul (g t) hab hψ hμ ht_Icc
      (intervalIntegrable_deriv_mul_of_isPsiScaleOn hab hψ ht_Icc intervalIntegrable_const)
      fun k _ ↦ intervalIntegrable_sing_of_bddAbove hab hψ (by positivity) ht_Icc
        (fun _ _ ↦ zero_le_one) intervalIntegrable_const ⟨1, fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ le_rfl⟩
  have hmono_int : (∫ s in a..t, deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s) * v s) ≤
      v t * ∫ s in a..t, deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s) := by
    rw [(intervalIntegral.integral_const_mul _ _).symm, intervalIntegral.integral_of_le ht.1.le,
      intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    have hl_on := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp hint_lhs
    have h1 : IntegrableOn
        (fun s ↦ v t * (deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s) * 1))
        (Ioo a t) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp hint_one).const_mul (v t)
    have hr_on : IntegrableOn
        (fun s ↦ v t * (deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s)))
        (Ioo a t) volume := h1.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioo
    refine setIntegral_mono_on hl_on hr_on measurableSet_Ioo fun s hs ↦ ?_
    have hd : 0 ≤ deriv ψ s := (hψ.deriv_pos_on_Ioo ⟨hs.1, hs.2.trans_le ht.2⟩).le
    have hψst : ψ s ≤ ψ t :=
      (hψ.strictMonoOn hab.le).monotoneOn ⟨hs.1.le, hs.2.le.trans ht.2⟩ ht_Icc hs.2.le
    have hR : 0 ≤ fractionalGronwallSeries μ (g t) (ψ t) (ψ s) :=
      fractionalGronwallSeries_nonneg hμ hgt_nn hψst
    have hvs : v s ≤ v t := hv_mono ⟨hs.1.le, hs.2.le.trans ht.2⟩ ht_Icc hs.2.le
    calc deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s) * v s
        ≤ deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s) * v t :=
          mul_le_mul_of_nonneg_left hvs (mul_nonneg hd hR)
      _ = v t * (deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s)) := by ring
  calc u t ≤ v t + ∫ s in a..t, deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s) * v s :=
        hser
    _ ≤ v t + v t * ∫ s in a..t, deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s) :=
        add_le_add_right hmono_int (v t)
    _ = v t * (1 + ∫ s in a..t, deriv ψ s * fractionalGronwallSeries μ (g t) (ψ t) (ψ s)) := by
        ring
    _ = v t * Real.mittagLefflerOne μ (g t * Real.Gamma μ * (ψ t - ψ a) ^ μ) := by
        rw [one_add_integral_deriv_mul_fractionalGronwallSeries hab hψ hμ hgt_nn ht_Icc]

/-- **$\psi$-fractional Gronwall Mittag-Leffler bound on $[a, b]$**: when $v$ is nonnegative and
nondecreasing on $[a, b]$ and $u(a) \le v(a)$, every $t \in [a, b]$ satisfies
$u(t) \le v(t)\,E_\mu(g(t) \Gamma(\mu) (\psi(t) - \psi(a))^\mu)$. -/
theorem psi_fractional_gronwall_mittagLeffler {μ a b : ℝ} {ψ u v g : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hμ : 0 < μ)
    (hv_nn : ∀ s ∈ Icc a b, 0 ≤ v s) (hv_mono : MonotoneOn v (Icc a b))
    (hu_nn : ∀ s ∈ Ioc a b, 0 ≤ u s) (hu_int : IntervalIntegrable u volume a b)
    (hg_nn : ∀ s ∈ Icc a b, 0 ≤ g s) (hg_mono : MonotoneOn g (Icc a b)) (ha : u a ≤ v a)
    (hstep : ∀ r ∈ Ioc a b,
      u r ≤ v r + g r * ∫ s in a..r, deriv ψ s * (ψ r - ψ s) ^ (μ - 1) * u s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    u t ≤ v t * Real.mittagLefflerOne μ (g t * Real.Gamma μ * (ψ t - ψ a) ^ μ) := by
  rcases ht.1.eq_or_lt with rfl | hta
  · simpa [Real.zero_rpow hμ.ne', Real.mittagLefflerOne_zero] using ha
  · exact psi_fractional_gronwall_mittagLeffler_Ioc hab hψ hμ hv_nn hv_mono hu_nn hu_int
      hg_nn hg_mono hstep ⟨hta, ht.2⟩

/-- Nondecreasing-forcing Mittag-Leffler Gronwall bound on $(a, b]$ in normalized
`psiRiemannLiouvilleIntegral` form:
$u(r) \le v(r) + g(r) (I_{a^+}^{\mu; \psi} u)(r)$ implies
$u(t) \le v(t)\,E_\mu(g(t) (\psi(t) - \psi(a))^\mu)$. -/
theorem psi_fractional_gronwall_mittagLeffler_of_psiRiemannLiouville_Ioc
    {μ a b : ℝ} {ψ u v g : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hμ : 0 < μ)
    (hv_nn : ∀ s ∈ Icc a b, 0 ≤ v s) (hv_mono : MonotoneOn v (Icc a b))
    (hu_nn : ∀ s ∈ Ioc a b, 0 ≤ u s) (hu_int : IntervalIntegrable u volume a b)
    (hg_nn : ∀ s ∈ Icc a b, 0 ≤ g s) (hg_mono : MonotoneOn g (Icc a b))
    (hstep : ∀ r ∈ Ioc a b, u r ≤ v r + g r * psiRiemannLiouvilleIntegral μ a ψ u r)
    {t : ℝ} (ht : t ∈ Ioc a b) :
    u t ≤ v t * Real.mittagLefflerOne μ (g t * (ψ t - ψ a) ^ μ) := by
  have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
  have hml := psi_fractional_gronwall_mittagLeffler_Ioc hab hψ hμ hv_nn hv_mono hu_nn hu_int
    (g := fun s ↦ g s / Real.Gamma μ)
    (fun s hs ↦ div_nonneg (hg_nn s hs) hG.le)
    (fun _ hs₁ _ hs₂ hle ↦ div_le_div_of_nonneg_right (hg_mono hs₁ hs₂ hle) hG.le)
    (fun r hr ↦ by
      have hrl := psiRiemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral
        (μ := μ) ψ u hr.1.le
      simp only [smul_eq_mul] at hrl
      refine (hstep r hr).trans_eq ?_
      rw [hrl, div_eq_mul_inv, mul_assoc (g r)]) ht
  simpa [div_mul_cancel₀ _ hG.ne'] using hml

/-- Nondecreasing-forcing Mittag-Leffler Gronwall bound on $[a, b]$ in normalized
`psiRiemannLiouvilleIntegral` form. -/
theorem psi_fractional_gronwall_mittagLeffler_of_psiRiemannLiouville
    {μ a b : ℝ} {ψ u v g : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hμ : 0 < μ)
    (hv_nn : ∀ s ∈ Icc a b, 0 ≤ v s) (hv_mono : MonotoneOn v (Icc a b))
    (hu_nn : ∀ s ∈ Ioc a b, 0 ≤ u s) (hu_int : IntervalIntegrable u volume a b)
    (hg_nn : ∀ s ∈ Icc a b, 0 ≤ g s) (hg_mono : MonotoneOn g (Icc a b)) (ha : u a ≤ v a)
    (hstep : ∀ r ∈ Ioc a b, u r ≤ v r + g r * psiRiemannLiouvilleIntegral μ a ψ u r)
    {t : ℝ} (ht : t ∈ Icc a b) :
    u t ≤ v t * Real.mittagLefflerOne μ (g t * (ψ t - ψ a) ^ μ) := by
  rcases ht.1.eq_or_lt with rfl | hta
  · simpa [Real.zero_rpow hμ.ne', Real.mittagLefflerOne_zero] using ha
  · exact psi_fractional_gronwall_mittagLeffler_of_psiRiemannLiouville_Ioc hab hψ hμ
      hv_nn hv_mono hu_nn hu_int hg_nn hg_mono hstep ⟨hta, ht.2⟩

/-- Constant-coefficient $\psi$-Riemann–Liouville Gronwall inequality on $(a, b]$:
if $c \ge 0$ and $u(r) \le v(r) + c\,(I_{a^+}^{\mu; \psi} u)(r)$ on $(a, b]$, then
$u(t) \le v(t)\,E_\mu(c (\psi(t) - \psi(a))^\mu)$ for all $t \in (a, b]$. -/
theorem psi_fractional_gronwall_of_psiRiemannLiouvilleIntegral_le
    {μ c a b : ℝ} {ψ u v : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hμ : 0 < μ) (hc : 0 ≤ c)
    (hv_nn : ∀ s ∈ Icc a b, 0 ≤ v s) (hv_mono : MonotoneOn v (Icc a b))
    (hu_nn : ∀ s ∈ Ioc a b, 0 ≤ u s) (hu_int : IntervalIntegrable u volume a b)
    (hstep : ∀ r ∈ Ioc a b, u r ≤ v r + c * psiRiemannLiouvilleIntegral μ a ψ u r)
    {t : ℝ} (ht : t ∈ Ioc a b) :
    u t ≤ v t * Real.mittagLefflerOne μ (c * (ψ t - ψ a) ^ μ) :=
  psi_fractional_gronwall_mittagLeffler_of_psiRiemannLiouville_Ioc hab hψ hμ hv_nn hv_mono
    hu_nn hu_int (fun _ _ ↦ hc) monotoneOn_const hstep ht

/-- Constant-coefficient $\psi$-Riemann–Liouville Gronwall inequality on $[a, b]$. -/
theorem psi_fractional_gronwall_Icc_of_psiRiemannLiouvilleIntegral_le
    {μ c a b : ℝ} {ψ u v : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hμ : 0 < μ) (hc : 0 ≤ c)
    (hv_nn : ∀ s ∈ Icc a b, 0 ≤ v s) (hv_mono : MonotoneOn v (Icc a b))
    (hu_nn : ∀ s ∈ Ioc a b, 0 ≤ u s) (hu_int : IntervalIntegrable u volume a b) (ha : u a ≤ v a)
    (hstep : ∀ r ∈ Ioc a b, u r ≤ v r + c * psiRiemannLiouvilleIntegral μ a ψ u r)
    {t : ℝ} (ht : t ∈ Icc a b) :
    u t ≤ v t * Real.mittagLefflerOne μ (c * (ψ t - ψ a) ^ μ) :=
  psi_fractional_gronwall_mittagLeffler_of_psiRiemannLiouville hab hψ hμ hv_nn hv_mono
    hu_nn hu_int (fun _ _ ↦ hc) monotoneOn_const ha hstep ht

/-- Weighted-space specialization of the constant-coefficient $\psi$-Riemann–Liouville Gronwall
inequality for $u \in C_{\gamma; \psi}([a, b]; \mathbb{R})$ with $\gamma < 1$. -/
theorem psi_fractional_gronwall_of_memPsiWeightedContinuousOn
    {μ γ c a b : ℝ} {ψ u v : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hμ : 0 < μ) (hγ : γ < 1) (hc : 0 ≤ c)
    (hv_nn : ∀ s ∈ Icc a b, 0 ≤ v s) (hv_mono : MonotoneOn v (Icc a b))
    (hu_nn : ∀ s ∈ Ioc a b, 0 ≤ u s) (hu_mem : MemPsiWeightedContinuousOn γ a b ψ u)
    (hstep : ∀ r ∈ Ioc a b, u r ≤ v r + c * psiRiemannLiouvilleIntegral μ a ψ u r)
    {t : ℝ} (ht : t ∈ Ioc a b) :
    u t ≤ v t * Real.mittagLefflerOne μ (c * (ψ t - ψ a) ^ μ) :=
  psi_fractional_gronwall_of_psiRiemannLiouvilleIntegral_le hab hψ hμ hc hv_nn hv_mono hu_nn
    (hu_mem.intervalIntegrable hψ hγ ⟨hab.le, le_rfl⟩) hstep ht

end MittagLefflerBounds

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

section SharpnessWitnesses

/-- **Exact Mittag-Leffler equality witness**: for any admissible scale $\psi$ on $[a, b]$,
$\mu > 0$, and $c \ge 0$, the profile $u(t) = E_\mu(c(\psi(t) - \psi(a))^\mu)$ is strictly
positive and interval integrable on $[a, b]$ and satisfies the $\psi$-Volterra equation with exact
equality at every $t \in [a, b]$ (attaining the Mittag-Leffler Gronwall bound for $v = 1$). -/
theorem psi_fractional_gronwall_mittagLeffler_eq_witness {μ c a b : ℝ} {ψ : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hμ : 0 < μ) (hc : 0 ≤ c) :
    let u : ℝ → ℝ := fun t ↦ Real.mittagLefflerOne μ (c * (ψ t - ψ a) ^ μ)
    (∀ t ∈ Icc a b, 0 < u t) ∧
      IntervalIntegrable u volume a b ∧
      (∀ r ∈ Icc a b, u r = 1 + c * psiRiemannLiouvilleIntegral μ a ψ u r) ∧
      (∀ r ∈ Icc a b,
        u r = 1 + (c / Real.Gamma μ) * ∫ s in a..r, deriv ψ s * (ψ r - ψ s) ^ (μ - 1) * u s) := by
  intro u
  have hcont : ContinuousOn u (Icc a b) :=
    (Real.contDiff_mittagLefflerOne hμ).continuous.comp_continuousOn
      (continuousOn_const.mul ((hψ.continuousOn.sub continuousOn_const).rpow_const fun _ _ ↦
        Or.inr hμ.le))
  have heq_rl : ∀ r ∈ Icc a b, u r = 1 + c * psiRiemannLiouvilleIntegral μ a ψ u r := fun r hr ↦ by
    linarith [mul_psiRiemannLiouvilleIntegral_mittagLefflerOne hμ c hab hψ hr]
  refine ⟨fun t ht ↦ Real.mittagLefflerOne_pos hμ (mul_nonneg hc (Real.rpow_nonneg
      (sub_nonneg.mpr ((hψ.strictMonoOn hab.le).monotoneOn ⟨le_rfl, hab.le⟩ ht ht.1)) _)),
    hcont.intervalIntegrable_of_Icc hab.le, heq_rl, fun r hr ↦ ?_⟩
  have hrl := psiRiemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral (μ := μ) ψ u hr.1
  simp only [smul_eq_mul] at hrl
  rw [heq_rl r hr, hrl, div_eq_mul_inv, mul_assoc]

/-- **Sharpness of `MonotoneOn v`**: on $[0, 1]$ with $\mu = 1$ and $\psi = \mathrm{id}$, the
continuous nonnegative decreasing forcing function $v(t) = 1 - t$ and constant state $u(t) = 1$
with $g(t) = 1$ satisfy all other hypotheses of `psi_fractional_gronwall_mittagLeffler`, yet
violate the conclusion $u(1) \le v(1) E_1(g(1) \Gamma(1) (1 - 0)^1)$ since $1 \not\le 0$. -/
theorem psi_fractional_gronwall_not_mittagLeffler_of_not_monotone :
    let u : ℝ → ℝ := fun _ ↦ 1
    let v : ℝ → ℝ := fun t ↦ 1 - t
    let g : ℝ → ℝ := fun _ ↦ 1
    (∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ v s) ∧
      ContinuousOn v (Icc 0 1) ∧
      (∀ r ∈ Ioc (0 : ℝ) 1,
        u r ≤ v r + g r * ∫ s in (0 : ℝ)..r, deriv id s * (id r - id s) ^ ((1 : ℝ) - 1) * u s) ∧
      u 0 ≤ v 0 ∧
      ¬ (u 1 ≤ v 1 * Real.mittagLefflerOne 1 (g 1 * Real.Gamma 1 * (id 1 - id 0) ^ (1 : ℝ))) := by
  dsimp only
  refine ⟨fun _ hs ↦ sub_nonneg.mpr hs.2, (continuous_const.sub continuous_id).continuousOn,
    fun _ _ ↦ ?_, by norm_num, ?_⟩ <;> simp

end SharpnessWitnesses

end PsiHilfer
