module

public import PaperLib.Analysis.ODE.HalfLinearDirichlet.WeightedPrufer

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Spectral Theory of Weighted Half-Linear Dirichlet Problems and Zhang's Bounds

This module develops the Dirichlet eigenvalue and eigenfunction theory for the divergence-form
weighted half-linear second-order boundary value problem
$$\begin{cases}
  \bigl(P(t)\,\Phi_p(v'(t))\bigr)' + \lambda\,q(t)\,\Phi_p(v(t)) = 0, & t \in [a, b], \\
  v(a) = v(b) = 0,
\end{cases}$$
for $p > 1$, $a < b$, and positive continuous weights $P, q \in C([a, b])$ ($P > 0, q > 0$ on
$[a, b]$), **without** requiring differentiability of the leading weight $P$.

## Main declarations

* `ODE.eqOn_weightedPruferSol_of_isHalfLinearWeightSolOn`: backward $p$-Prüfer uniqueness
  identifying any solution on $[a, b]$ with $u(a) = 0$ as
  $u(t) = P(a)^{1/(p-1)} u'_{[a,b]}(a) \cdot \mathrm{weightedPruferSol}\,p\,\alpha\,P\,q\,a\,b\,t$.
* `ODE.IsHalfLinearDirichletSolOn`, `ODE.isHalfLinearDirichletSolOn_def`,
  `ODE.isHalfLinearDirichletSolOn_iff`, `ODE.IsHalfLinearDirichletSolOn.neg`,
  `ODE.IsHalfLinearDirichletSolOn.const_mul`: Dirichlet boundary-value solution predicate on
  $[a, b]$.
* `ODE.IsHalfLinearDirichletEigenpair`, `ODE.isHalfLinearDirichletEigenpair_def`,
  `ODE.isHalfLinearDirichletEigenpair_iff`, `ODE.IsHalfLinearDirichletEigenpair.neg`,
  `ODE.IsHalfLinearDirichletEigenpair.const_mul`: nodal Dirichlet eigenpair predicate for the
  $k$-th mode ($k \ge 1$, exact interior zero count $k - 1$).
* `ODE.halfLinearDirichletEig`, `ODE.halfLinearDirichletEig_spec`,
  `ODE.eq_halfLinearDirichletEig_of_isHalfLinearDirichletEigenpair`,
  `ODE.halfLinearDirichletEig_pos`, `ODE.strictMono_halfLinearDirichletEig`,
  `ODE.tendsto_halfLinearDirichletEig_atTop`,
  `ODE.existsUnique_halfLinearDirichletEig_of_isHalfLinearDirichletSolOn`,
  `ODE.setOf_exists_isHalfLinearDirichletSolOn_eq`,
  `ODE.ncard_zeros_of_isHalfLinearDirichletSolOn_eig`, `ODE.halfLinearDirichletEig_one`:
  existence, uniqueness, positivity, strict monotonicity in $k \ge 1$, unbounded growth as
  $k \to \infty$, unindexed spectral exhaustion, nodal characterization, and exact constant-weight
  evaluation $\lambda_k = (k\,\pi_p^{\mathrm{Z}} / (b - a))^p$.
* `ODE.zhangMeanNeg`, `ODE.zhangMeanNeg_def`, `ODE.zhangMeanNeg_pos`,
  `ODE.zhangMeanPos`, `ODE.zhangMeanPos_def`, `ODE.zhangMeanPos_pos`,
  `ODE.zhang_bounds_halfLinearDirichletEig`, `ODE.le_halfLinearDirichletEig_zhang`,
  `ODE.halfLinearDirichletEig_le_zhang`, `ODE.exists_isHalfLinearDirichletEigenpair_witness`,
  `ODE.not_isHalfLinearDirichletEigenpair_witness`:
  Zhang's integral means $\int_a^b \min(1, q(t))\,dt$ and $\int_a^b \max(1, q(t))\,dt$, Zhang's
  two-sided eigenvalue bounds for $P \equiv 1$, and positive and negative witnesses.

## References

* Anderson L. A. de Araujo, *Asymptotic behavior for the radial eigenvalues of p-Laplacian in
  certain annular domains*, arXiv:1705.05182 (2017) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.Manifold
open scoped Topology

namespace ODE

/-! ### Private Helpers: Calculus, Periodicity, and Normalized Backward Uniqueness -/

private lemma conj_gt_one {p : ℝ} (hp : 1 < p) : 1 < p / (p - 1) := by
  rw [one_lt_div (sub_pos.mpr hp)]; linarith

private lemma periodic_add_int {f : ℝ → ℝ} {T : ℝ} (h : ∀ x, f (x + T) = f x) (x : ℝ) (k : ℤ) :
    f (x + k * T) = f x :=
  Function.Periodic.int_mul h k x

private lemma rpow_div_sub_one_lt_iff {p x y : ℝ} (hp : 1 < p) (hx : 0 < x) (hy : 0 < y) :
    (x / (p - 1)) ^ (1 / p) < (y / (p - 1)) ^ (1 / p) ↔ x < y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine ⟨fun h ↦ ?_, fun h ↦ rpow_lt_rpow (div_pos hx hp1).le
    ((div_lt_div_iff_of_pos_right hp1).mpr h) (one_div_pos.mpr hp0)⟩
  have hpow := rpow_lt_rpow (rpow_nonneg (div_pos hx hp1).le _) h hp0
  rw [← rpow_mul (div_pos hx hp1).le, ← rpow_mul (div_pos hy hp1).le,
    one_div_mul_cancel hp0.ne', rpow_one, rpow_one, div_lt_div_iff_of_pos_right hp1] at hpow
  exact hpow

private lemma hasDerivWithinAt_primitive_Icc {f : ℝ → ℝ} {a b r : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hr : r ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ ∫ t in a..x, f t) (f r) (Icc a b) r := by
  have h1 : IntervalIntegrable f volume a r :=
    (hf.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
  rcases eq_or_lt_of_le hr.1 with har_eq | har
  · subst har_eq
    have hnhds : 𝓝[Ioo a b] a = 𝓝[>] a := nhdsWithin_Ioo_eq_nhdsGT hab
    exact (intervalIntegral.integral_hasDerivWithinAt_right h1
      (by rw [← hnhds]
          exact (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
            measurableSet_Ioo a)
      (by rw [ContinuousWithinAt, ← hnhds]; exact (hf a hr).mono Ioo_subset_Icc_self)).mono
      Icc_subset_Ici_self
  · rcases eq_or_lt_of_le hr.2 with hrb_eq | hrb
    · subst hrb_eq
      have hnhds : 𝓝[Icc a r] r = 𝓝[≤] r := nhdsWithin_Icc_eq_nhdsLE hab
      exact (intervalIntegral.integral_hasDerivWithinAt_right h1
        (by rw [← hnhds]; exact hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
        (by rw [ContinuousWithinAt, ← hnhds]; exact hf r hr)).mono Icc_subset_Iic_self
    · have hmem : Icc a b ∈ 𝓝 r := Icc_mem_nhds har hrb
      exact (intervalIntegral.integral_hasDerivAt_right h1
        ⟨Icc a b, hmem, hf.aestronglyMeasurable measurableSet_Icc⟩
        (hf.continuousAt hmem)).hasDerivWithinAt

private lemma hasDerivWithinAt_Icc_of_hasDerivAt_Ioo {f f' : ℝ → ℝ} {a b s : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hd : ∀ r ∈ Ioo a b, HasDerivAt f (f' r) r) (hs : s ∈ Icc a b) :
    HasDerivWithinAt f (f' s) (Icc a b) s := by
  have hdiff : DifferentiableOn ℝ f (Ioo a b) :=
    fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt
  rcases eq_or_lt_of_le hs.1 with h1 | hgt
  · subst h1
    have hnhds : 𝓝[Ioo a b] a = 𝓝[>] a := by
      rw [← nhdsWithin_inter_of_mem (Ioo_mem_nhdsGT hab), inter_eq_left.mpr Ioo_subset_Ioi_self]
    have hlim : Tendsto (fun x ↦ deriv f x) (𝓝[>] a) (𝓝 (f' a)) := by
      rw [← hnhds]
      exact ((hf' a (left_mem_Icc.mpr hab.le)).mono_left
        (nhdsWithin_mono a Ioo_subset_Icc_self)).congr'
        (eventually_nhdsWithin_of_forall fun r hr ↦ (hd r hr).deriv.symm)
    exact (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff
      ((hf a (left_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsGT hab) hlim).mono Icc_subset_Ici_self
  · rcases eq_or_lt_of_le hs.2 with h2 | hlt
    · subst h2
      have hnhds : 𝓝[Ioo a s] s = 𝓝[<] s := by
        rw [← nhdsWithin_inter_of_mem (Ioo_mem_nhdsLT hgt), inter_eq_left.mpr Ioo_subset_Iio_self]
      have hlim : Tendsto (fun x ↦ deriv f x) (𝓝[<] s) (𝓝 (f' s)) := by
        rw [← hnhds]
        exact ((hf' s (right_mem_Icc.mpr hab.le)).mono_left
          (nhdsWithin_mono s Ioo_subset_Icc_self)).congr'
          (eventually_nhdsWithin_of_forall fun r hr ↦ (hd r hr).deriv.symm)
      exact (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff
        ((hf s (right_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self)
        (Ioo_mem_nhdsLT hgt) hlim).mono Icc_subset_Iic_self
    · exact (hd s ⟨hgt, hlt⟩).hasDerivWithinAt

private lemma continuousOn_weightedPruferRhs_comp {p α a b : ℝ} (hp : 1 < p)
    {P q θ : ℝ → ℝ} (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_ne : ∀ r ∈ Icc a b, P r ≠ 0) (hθ : ContinuousOn θ (Icc a b)) :
    ContinuousOn (fun r ↦ weightedPruferRhs p α P q r (θ r)) (Icc a b) := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
  have hPr_c : ContinuousOn (fun r ↦ P r ^ (-(1 / (p - 1)))) (Icc a b) :=
    hP.rpow_const fun r hr ↦ Or.inl (hP_ne r hr)
  exact ((continuousOn_const (c := α)).mul
    ((hPr_c.mul (((continuous_cosP hp).comp_continuousOn hθ).abs.rpow_const
      fun _ _ ↦ Or.inr hp0)).add
      (hq.mul (((continuous_sinP hp).comp_continuousOn hθ).abs.rpow_const
        fun _ _ ↦ Or.inr hp0)))).congr fun r _ ↦ by
    rw [weightedPruferRhs_def]
    rfl

private lemma exists_int_two_piP_of_sinP_cosP_eq {p x y : ℝ} (hp : 1 < p)
    (hsin : sinP p x = sinP p y) (hcos : cosP p x = cosP p y) :
    ∃ k : ℤ, x - y = k * (2 * piP p) := by
  have h2T : 0 < 2 * piP p := by linarith [piP_pos hp]
  let sh : ℝ → ℤ := fun z ↦ ⌊(z + piP p / 2) / (2 * piP p)⌋
  let red : ℝ → ℝ := fun z ↦ z - sh z * (2 * piP p)
  have hmem : ∀ z, red z ∈ Ico (-(piP p / 2)) (3 * piP p / 2) := fun z ↦
    ⟨by have := (le_div_iff₀ h2T).mp (Int.floor_le ((z + piP p / 2) / (2 * piP p)))
        dsimp [red]; linarith,
     by have := (div_lt_iff₀ h2T).mp (Int.lt_floor_add_one ((z + piP p / 2) / (2 * piP p)))
        dsimp [red]; linarith⟩
  have hsin' : ∀ z, sinP p (red z) = sinP p z := fun z ↦ by
    simpa [red, sub_eq_add_neg, neg_mul] using
      periodic_add_int (f := sinP p) (T := 2 * piP p) (sinP_add_two_piP hp) z (-sh z)
  have hcos' : ∀ z, cosP p (red z) = cosP p z := fun z ↦ by
    simpa [red, sub_eq_add_neg, neg_mul] using
      periodic_add_int (f := cosP p) (T := 2 * piP p) (cosP_add_two_piP hp) z (-sh z)
  have hcs : ∀ z ∈ Ico (-(piP p / 2)) (3 * piP p / 2),
      (z ≤ piP p / 2 → 0 ≤ cosP p z) ∧ (piP p / 2 < z → cosP p z < 0) := fun z hz ↦
    ⟨fun hle ↦ by
      rcases eq_or_lt_of_le hz.1 with rfl | h1
      · rw [cosP_neg_piP_div_two hp]
      · rcases eq_or_lt_of_le hle with rfl | h2
        · rw [cosP_piP_div_two hp]
        · exact (cosP_pos_of_mem_Ioo hp ⟨h1, h2⟩).le,
     fun hgt ↦ by
      have hpos := cosP_pos_of_mem_Ioo (x := piP p - z) hp ⟨by linarith [hz.2], by linarith⟩
      rw [cosP_piP_sub hp] at hpos; linarith⟩
  have heq : red x = red y := by
    have hx := hmem x; have hy := hmem y
    have hs : sinP p (red x) = sinP p (red y) := by rw [hsin', hsin', hsin]
    have hc : cosP p (red x) = cosP p (red y) := by rw [hcos', hcos', hcos]
    rcases le_or_gt (red x) (piP p / 2) with hx1 | hx2 <;>
      rcases le_or_gt (red y) (piP p / 2) with hy1 | hy2
    · exact (strictMonoOn_sinP hp).injOn ⟨hx.1, hx1⟩ ⟨hy.1, hy1⟩ hs
    · linarith [(hcs _ hx).1 hx1, (hcs _ hy).2 hy2]
    · linarith [(hcs _ hx).2 hx2, (hcs _ hy).1 hy1]
    · linarith [(strictMonoOn_sinP hp).injOn (x₁ := piP p - red x) (x₂ := piP p - red y)
        ⟨by linarith [hx.2], by linarith⟩ ⟨by linarith [hy.2], by linarith⟩
        (by rw [sinP_piP_sub hp, sinP_piP_sub hp, hs])]
  exact ⟨sh x - sh y, by push_cast; dsimp [red] at heq; linarith⟩

private lemma eqOn_weightedPruferSol_of_normalized {p α a b : ℝ} (hp : 1 < p) (hα : 0 < α)
    (hab : a < b) {P q w : ℝ → ℝ} (hP : ContinuousOn P (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hP_pos : ∀ s ∈ Icc a b, 0 < P s)
    (hq_pos : ∀ s ∈ Icc a b, 0 < q s)
    (hw : IsHalfLinearWeightSolOn p ((p - 1) * α ^ p) P q (Icc a b) w) (hwa : w a = 0)
    (hw'a : derivWithin w (Icc a b) a = P a ^ (-(1 / (p - 1)))) :
    ∀ t ∈ Icc a b, w t = weightedPruferSol p α P q a b t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 0 < p / (p - 1) := zero_lt_one.trans (conj_gt_one hp)
  have hP_ne : ∀ s ∈ Icc a b, P s ≠ 0 := fun s hs ↦ (hP_pos s hs).ne'
  have hw_iff := isHalfLinearWeightSolOn_iff.mp hw
  let z : ℝ → ℝ := fun s ↦ P s * signedPower p (derivWithin w (Icc a b) s)
  let E : ℝ → ℝ := fun s ↦ |α * w s| ^ p + |z s| ^ (p / (p - 1))
  let eu : ℝ → ℝ := fun s ↦ (E s) ^ (1 / p)
  let X : ℝ → ℝ := fun s ↦ α * w s / eu s
  let Y : ℝ → ℝ := fun s ↦ P s ^ (1 / (p - 1)) * derivWithin w (Icc a b) s / eu s
  have hza : z a = 1 := by
    have hPa : 0 < P a := hP_pos a (left_mem_Icc.mpr hab.le)
    dsimp only [z]
    rw [hw'a, signedPower_of_nonneg hp (rpow_nonneg hPa.le _), ← rpow_mul hPa.le,
      show -(1 / (p - 1)) * (p - 1) = -1 by field_simp [hp1.ne'],
      rpow_neg_one, mul_inv_cancel₀ hPa.ne']
  have hEa : E a = 1 := by simp [E, hwa, hza, Real.zero_rpow hp0.ne']
  have heua : eu a = 1 := by simp [eu, hEa]
  have hXa : X a = 0 := by simp [X, hwa, heua]
  have hYa : Y a = 1 := by
    have hPa : 0 < P a := hP_pos a (left_mem_Icc.mpr hab.le)
    dsimp only [Y]
    rw [hw'a, heua, div_one, ← rpow_add hPa, add_neg_cancel, rpow_zero]
  have hE_pos : ∀ s ∈ Icc a b, 0 < E s := by
    intro s hs
    by_contra hle; push Not at hle
    have h1 : |α * w s| ^ p = 0 := le_antisymm
      (by linarith [rpow_nonneg (abs_nonneg (z s)) (p / (p - 1))]) (rpow_nonneg (abs_nonneg _) _)
    have h2 : |z s| ^ (p / (p - 1)) = 0 := le_antisymm
      (by linarith [rpow_nonneg (abs_nonneg (α * w s)) p]) (rpow_nonneg (abs_nonneg _) _)
    have hws : w s = 0 :=
      (mul_eq_zero.mp (abs_eq_zero.mp ((rpow_eq_zero (abs_nonneg _) hp0.ne').mp h1))).resolve_left
        hα.ne'
    have hzs : z s = 0 := abs_eq_zero.mp ((rpow_eq_zero (abs_nonneg _) hq1.ne').mp h2)
    have hdws : derivWithin w (Icc a b) s = 0 :=
      (signedPower_eq_zero_iff p _).mp ((mul_eq_zero.mp hzs).resolve_left (hP_ne s hs))
    have hda0 := (eq_zero_on_Icc_of_isHalfLinearWeightSolOn hp hP hq hP_ne hw hs hws hdws a
      (left_mem_Icc.mpr hab.le)).2
    rw [hw'a] at hda0
    exact (rpow_pos_of_pos (hP_pos a (left_mem_Icc.mpr hab.le)) _).ne' hda0
  have heu_pos : ∀ s ∈ Icc a b, 0 < eu s := fun s hs ↦ rpow_pos_of_pos (hE_pos s hs) _
  have heu_p : ∀ s ∈ Icc a b, (eu s) ^ p = E s := fun s hs ↦ by
    dsimp only [eu]; rw [← rpow_mul (hE_pos s hs).le, one_div_mul_cancel hp0.ne', rpow_one]
  have hz_eq : ∀ s ∈ Icc a b, z s = (eu s) ^ (p - 1) * signedPower p (Y s) := by
    intro s hs
    have hPs : 0 < P s := hP_pos s hs
    have heus : 0 < eu s := heu_pos s hs
    have hPY : P s ^ (1 / (p - 1)) * derivWithin w (Icc a b) s = Y s * eu s := by
      dsimp only [Y]; rw [div_mul_cancel₀ _ heus.ne']
    have hsp : signedPower p (P s ^ (1 / (p - 1)) * derivWithin w (Icc a b) s) = z s := by
      dsimp only [z]
      rw [signedPower_mul, signedPower_of_nonneg hp (rpow_nonneg hPs.le _), ← rpow_mul hPs.le,
        one_div_mul_cancel hp1.ne', rpow_one]
    rw [← hsp, hPY, signedPower_mul, signedPower_of_nonneg hp heus.le, mul_comm]
  have hXY_pyth : ∀ s ∈ Icc a b, |X s| ^ p + |Y s| ^ p = 1 := by
    intro s hs
    have heus : 0 < eu s := heu_pos s hs
    have hz_abs : |z s| ^ (p / (p - 1)) = |Y s| ^ p * (eu s) ^ p := by
      rw [hz_eq s hs, abs_mul, abs_of_pos (rpow_pos_of_pos heus (p - 1)), abs_signedPower hp,
        mul_rpow (rpow_nonneg heus.le _) (rpow_nonneg (abs_nonneg _) _),
        ← rpow_mul heus.le, ← rpow_mul (abs_nonneg _),
        show (p - 1) * (p / (p - 1)) = p by field_simp [hp1.ne'], mul_comm]
    have hX_abs : |X s| ^ p = |α * w s| ^ p / (eu s) ^ p := by
      dsimp only [X]; rw [abs_div, abs_of_pos heus, div_rpow (abs_nonneg _) heus.le]
    have hY_abs : |Y s| ^ p = |z s| ^ (p / (p - 1)) / (eu s) ^ p := by
      rw [hz_abs, mul_div_cancel_right₀ _ (rpow_pos_of_pos heus p).ne']
    rw [hX_abs, hY_abs, ← add_div]
    change E s / (eu s) ^ p = 1
    rw [heu_p s hs, div_self (hE_pos s hs).ne']
  have hdwY : ∀ t ∈ Icc a b,
      derivWithin w (Icc a b) t = P t ^ (-(1 / (p - 1))) * (Y t * eu t) := fun t ht ↦ by
    dsimp only [Y]
    rw [div_mul_cancel₀ _ (heu_pos t ht).ne', ← mul_assoc, ← rpow_add (hP_pos t ht),
      neg_add_cancel, rpow_zero, one_mul]
  have hE_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt E
        (p * (eu t) ^ p * α * (P t ^ (-(1 / (p - 1))) - q t) * (signedPower p (X t) * Y t))
        (Icc a b) t := by
    intro t ht
    have hPt : 0 < P t := hP_pos t ht
    have heut : 0 < eu t := heu_pos t ht
    refine (hasDerivWithinAt_halfLinearWeightEnergy_of_eq hp hα rfl hw ht).congr_deriv ?_
    have hspP : signedPower (p / (p - 1)) (P t) = P t ^ (1 / (p - 1)) := by
      rw [signedPower_of_nonneg (conj_gt_one hp) hPt.le, div_sub_one hp1.ne']
      congr 1; ring
    have hspw : signedPower p (w t) = (eu t) ^ (p - 1) / α ^ (p - 1) * signedPower p (X t) := by
      have hwX : w t = (eu t / α) * X t := by dsimp only [X]; field_simp [hα.ne', heut.ne']
      rw [hwX, signedPower_mul, signedPower_of_nonneg hp (div_pos heut hα).le,
        div_rpow heut.le hα.le]
    have hα_pow : α ^ p = α ^ (p - 1) * α := by
      rw [← rpow_add_one hα.ne' (p - 1), sub_add_cancel]
    have heu_pow : (eu t) ^ (p - 1) * eu t = (eu t) ^ p := by
      rw [← rpow_add_one heut.ne' (p - 1), sub_add_cancel]
    have hP_cancel : (1 - q t * P t ^ (1 / (p - 1))) * P t ^ (-(1 / (p - 1))) =
        P t ^ (-(1 / (p - 1))) - q t := by
      rw [sub_mul, one_mul, mul_assoc, ← rpow_add hPt, add_neg_cancel, rpow_zero, mul_one]
    rw [hspP, hspw, hdwY t ht, hα_pow]
    calc p / (p - 1) * ((p - 1) * (α ^ (p - 1) * α)) * (1 - q t * P t ^ (1 / (p - 1))) *
          ((eu t) ^ (p - 1) / α ^ (p - 1) * signedPower p (X t)) *
          (P t ^ (-(1 / (p - 1))) * (Y t * eu t))
        = (p / (p - 1) * (p - 1)) * (α ^ (p - 1) / α ^ (p - 1)) *
            ((1 - q t * P t ^ (1 / (p - 1))) * P t ^ (-(1 / (p - 1)))) *
            ((eu t) ^ (p - 1) * eu t) * α * (signedPower p (X t) * Y t) := by ring
      _ = p * (eu t) ^ p * α * (P t ^ (-(1 / (p - 1))) - q t) * (signedPower p (X t) * Y t) := by
          rw [div_mul_cancel₀ _ hp1.ne', div_self (rpow_pos_of_pos hα (p - 1)).ne',
            hP_cancel, heu_pow]; ring
  have heu_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt eu
        (α * (P t ^ (-(1 / (p - 1))) - q t) * (signedPower p (X t) * Y t) * eu t) (Icc a b) t := by
    intro t ht
    have heut : 0 < eu t := heu_pos t ht
    refine (((hE_deriv t ht).rpow_const (p := 1 / p) (Or.inl (hE_pos t ht).ne'))).congr_deriv ?_
    have hE_pow : (E t) ^ (1 / p - 1) * (eu t) ^ p = eu t := by
      rw [← heu_p t ht, ← rpow_mul heut.le, ← rpow_add heut]
      convert rpow_one (eu t) using 2
      field_simp [hp0.ne']; ring
    calc p * (eu t) ^ p * α * (P t ^ (-(1 / (p - 1))) - q t) * (signedPower p (X t) * Y t) *
          (1 / p) * (E t) ^ (1 / p - 1)
        = (p * (1 / p)) * ((E t) ^ (1 / p - 1) * (eu t) ^ p) *
            (α * (P t ^ (-(1 / (p - 1))) - q t) * (signedPower p (X t) * Y t)) := by ring
      _ = α * (P t ^ (-(1 / (p - 1))) - q t) * (signedPower p (X t) * Y t) * eu t := by
          rw [mul_one_div_cancel hp0.ne', hE_pow]; ring
  have hX_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt X
        (Y t * (α * (P t ^ (-(1 / (p - 1))) * |Y t| ^ p + q t * |X t| ^ p))) (Icc a b) t := by
    intro t ht
    have heut : 0 < eu t := heu_pos t ht
    refine (((hw_iff.1 t ht).hasDerivWithinAt.const_mul α).div (heu_deriv t ht)
      heut.ne').congr_deriv ?_
    have hY_pow : |Y t| ^ p = 1 - |X t| ^ p := by linarith [hXY_pyth t ht]
    have hw_eq : α * w t = X t * eu t := by dsimp only [X]; rw [div_mul_cancel₀ _ heut.ne']
    rw [hdwY t ht, hw_eq]
    calc (α * (P t ^ (-(1 / (p - 1))) * (Y t * eu t)) * eu t -
            X t * eu t * (α * (P t ^ (-(1 / (p - 1))) - q t) *
              (signedPower p (X t) * Y t) * eu t)) / (eu t) ^ 2
        = (Y t * (α * (P t ^ (-(1 / (p - 1))) * (1 - signedPower p (X t) * X t) +
            q t * (signedPower p (X t) * X t)))) * ((eu t) ^ 2 / (eu t) ^ 2) := by ring
      _ = Y t * (α * (P t ^ (-(1 / (p - 1))) * |Y t| ^ p + q t * |X t| ^ p)) := by
          rw [div_self (sq_pos_of_pos heut).ne', mul_one, signedPower_mul_self hp (X t), ← hY_pow]
  have hX_c : ContinuousOn X (Icc a b) := fun t ht ↦ (hX_deriv t ht).continuousWithinAt
  have heu_c : ContinuousOn eu (Icc a b) := fun t ht ↦ (heu_deriv t ht).continuousWithinAt
  have hY_c : ContinuousOn Y (Icc a b) :=
    ((hP.rpow_const fun s hs ↦ Or.inl (hP_ne s hs)).mul
      (hw.continuousOn_derivWithin hp hP hP_ne)).div heu_c (fun s hs ↦ (heu_pos s hs).ne')
  let ψ : ℝ → ℝ := weightedPruferPhase p α P q a b
  have hψc : ContinuousOn ψ (Icc a b) :=
    continuousOn_weightedPruferPhase (α := α) hp hab.le hP hq hP_pos
  let S : Set ℝ := {t ∈ Icc a b | ∀ s ∈ Icc a t, X s = sinP p (ψ s) ∧ Y s = cosP p (ψ s)}
  have haS : a ∈ S := by
    refine ⟨left_mem_Icc.mpr hab.le, fun s hs ↦ ?_⟩
    rw [le_antisymm hs.2 hs.1, hXa, hYa]
    dsimp only [ψ]; rw [weightedPruferPhase_left, sinP_zero hp, cosP_zero hp]; exact ⟨rfl, rfl⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_icc : t₀ ∈ Icc a b := ⟨le_csSup hS_bdd haS, csSup_le ⟨a, haS⟩ fun _ hs ↦ hs.1.2⟩
  have ht₀S : t₀ ∈ S := by
    refine ⟨ht₀_icc, fun s hs ↦ ?_⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hslt
    · rcases eq_or_lt_of_le ht₀_icc.1 with hta | halt
      · exact haS.2 t₀ ⟨hs.1, hta.ge⟩
      · have hne_ioo : (𝓝[Ioo a t₀] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ioo halt.ne]; exact right_mem_Icc.mpr halt.le)
        have hsub_ioo : Ioo a t₀ ⊆ Icc a b :=
          Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht₀_icc.2)
        have hev : ∀ᶠ r in 𝓝[Ioo a t₀] t₀, X r = sinP p (ψ r) ∧ Y r = cosP p (ψ r) :=
          eventually_nhdsWithin_of_forall fun r hr ↦ by
            obtain ⟨t', ht'S, hrt'⟩ := (lt_csSup_iff hS_bdd ⟨a, haS⟩).mp hr.2
            exact ht'S.2 r ⟨hr.1.le, hrt'.le⟩
        exact ⟨tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[Ioo a t₀] t₀)
            (f := X) (g := fun r ↦ sinP p (ψ r))
            ((hX_c t₀ ht₀_icc).mono_left (nhdsWithin_mono t₀ hsub_ioo))
            (((continuous_sinP hp).continuousAt.comp_continuousWithinAt (hψc t₀ ht₀_icc)).mono_left
              (nhdsWithin_mono t₀ hsub_ioo)) (hev.mono fun _ h ↦ h.1),
          tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[Ioo a t₀] t₀)
            (f := Y) (g := fun r ↦ cosP p (ψ r))
            ((hY_c t₀ ht₀_icc).mono_left (nhdsWithin_mono t₀ hsub_ioo))
            (((continuous_cosP hp).continuousAt.comp_continuousWithinAt (hψc t₀ ht₀_icc)).mono_left
              (nhdsWithin_mono t₀ hsub_ioo)) (hev.mono fun _ h ↦ h.2)⟩
    · obtain ⟨t', ht'S, hst'⟩ := (lt_csSup_iff hS_bdd ⟨a, haS⟩).mp hslt
      exact ht'S.2 s ⟨hs.1, hst'.le⟩
  have ht₀_eq_b : t₀ = b := by
    by_contra hne_b
    have ht₀_lt : t₀ < b := lt_of_le_of_ne ht₀_icc.2 hne_b
    have hX_le : ∀ s ∈ Icc a b, |X s| ≤ 1 := fun s hs ↦ by
      by_contra hgt; push Not at hgt
      linarith [rpow_lt_rpow zero_le_one hgt hp0, one_rpow p, hXY_pyth s hs,
        rpow_nonneg (abs_nonneg (Y s)) p]
    have h_arcsin_eq : ∀ s ∈ Icc a b,
        sinP p (arcsinP p (X s)) = X s ∧ cosP p (arcsinP p (X s)) = |Y s| := by
      intro s hs
      have hs0 : sinP p (arcsinP p (X s)) = X s := sinP_arcsinP hp (abs_le.mp (hX_le s hs))
      have hc_nn : 0 ≤ cosP p (arcsinP p (X s)) := by
        have hmem := (bijOn_arcsinP hp).mapsTo (abs_le.mp (hX_le s hs))
        rcases eq_or_lt_of_le hmem.1 with h1 | h1
        · rw [← h1, cosP_neg_piP_div_two hp]
        · rcases eq_or_lt_of_le hmem.2 with h2 | h2
          · rw [h2, cosP_piP_div_two hp]
          · exact (cosP_pos_of_mem_Ioo hp ⟨h1, h2⟩).le
      have hcp : (cosP p (arcsinP p (X s))) ^ p = |Y s| ^ p := by
        have h1 := abs_sinP_rpow_add_abs_cosP_rpow hp (arcsinP p (X s))
        rw [hs0, abs_of_nonneg hc_nn] at h1; linarith [hXY_pyth s hs]
      exact ⟨hs0, by simpa only [← rpow_mul hc_nn, ← rpow_mul (abs_nonneg _),
        mul_one_div_cancel hp0.ne', rpow_one] using congrArg (· ^ (1 / p)) hcp⟩
    have h_arcsin_deriv : ∀ {s : ℝ}, s ∈ Ioo t₀ b → Y s ≠ 0 →
        HasDerivAt (fun r ↦ arcsinP p (X r))
          (|Y s|⁻¹ * (Y s * (α * (P s ^ (-(1 / (p - 1))) * |Y s| ^ p + q s * |X s| ^ p)))) s := by
      intro s hs hYs
      have hsIcc : s ∈ Icc a b := ⟨ht₀_icc.1.trans hs.1.le, hs.2.le⟩
      have hX_lt : |X s| < 1 := by
        by_contra hge; push Not at hge
        linarith [rpow_le_rpow zero_le_one hge hp0.le, one_rpow p, hXY_pyth s hsIcc,
          rpow_pos_of_pos (abs_pos.mpr hYs) p]
      have hXd : HasDerivAt X
          (Y s * (α * (P s ^ (-(1 / (p - 1))) * |Y s| ^ p + q s * |X s| ^ p))) s :=
        (hX_deriv s hsIcc).hasDerivAt (Icc_mem_nhds (ht₀_icc.1.trans_lt hs.1) hs.2)
      refine ((hasDerivAt_arcsinP hp (abs_lt.mp hX_lt)).comp s hXd).congr_deriv ?_
      rw [show 1 - |X s| ^ p = |Y s| ^ p by linarith [hXY_pyth s hsIcc],
        ← rpow_mul (abs_nonneg _), show p * -(1 / p) = -1 by field_simp [hp0.ne'], rpow_neg_one]
    have hpos_branch : ∀ {t₁ : ℝ}, t₁ ∈ Ioc t₀ b → (∀ s ∈ Ioc t₀ t₁, 0 < Y s) →
        ContinuousOn (fun s ↦ arcsinP p (X s)) (Icc t₀ t₁) ∧
        (∀ s ∈ Icc t₀ t₁, X s = sinP p (arcsinP p (X s)) ∧ Y s = cosP p (arcsinP p (X s))) ∧
        (∀ s ∈ Ioo t₀ t₁, HasDerivAt (fun r ↦ arcsinP p (X r))
          (weightedPruferRhs p α P q s (arcsinP p (X s))) s) := by
      intro t₁ ht₁ hY_pos
      have hsub : Icc t₀ t₁ ⊆ Icc a b := Icc_subset_Icc ht₀_icc.1 ht₁.2
      have hne_ioc : (𝓝[Ioc t₀ t₁] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioc ht₁.1.ne]; exact left_mem_Icc.mpr ht₁.1.le)
      have hY_nn : ∀ s ∈ Icc t₀ t₁, 0 ≤ Y s := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · exact ge_of_tendsto (x := 𝓝[Ioc t₀ t₁] t₀) (f := Y) ((hY_c t₀ ht₀_icc).mono_left
            (nhdsWithin_mono t₀ fun (r : ℝ) (hr : r ∈ Ioc t₀ t₁) ↦
              ⟨ht₀_icc.1.trans hr.1.le, hr.2.trans ht₁.2⟩))
            (eventually_nhdsWithin_of_forall fun r hr ↦ (hY_pos r hr).le)
        · exact (hY_pos s ⟨hgt, hs.2⟩).le
      refine ⟨(continuousOn_arcsinP hp).comp (hX_c.mono hsub)
          fun s hs ↦ abs_le.mp (hX_le s (hsub hs)),
        fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · obtain ⟨hs0, hc0⟩ := h_arcsin_eq s (hsub hs)
        rw [abs_of_nonneg (hY_nn s hs)] at hc0; exact ⟨hs0.symm, hc0.symm⟩
      · have hs' : s ∈ Ioo t₀ b := ⟨hs.1, hs.2.trans_le ht₁.2⟩
        have hYs : 0 < Y s := hY_pos s (Ioo_subset_Ioc_self hs)
        obtain ⟨hs0, hc0⟩ := h_arcsin_eq s (hsub (Ioo_subset_Icc_self hs))
        rw [abs_of_pos hYs] at hc0
        refine (h_arcsin_deriv hs' hYs.ne').congr_deriv ?_
        rw [weightedPruferRhs_def, hs0, hc0, abs_of_pos hYs, inv_mul_cancel_left₀ hYs.ne']
    have hneg_branch : ∀ {t₁ : ℝ}, t₁ ∈ Ioc t₀ b → (∀ s ∈ Ioc t₀ t₁, Y s < 0) →
        ContinuousOn (fun s ↦ piP p - arcsinP p (X s)) (Icc t₀ t₁) ∧
        (∀ s ∈ Icc t₀ t₁,
          X s = sinP p (piP p - arcsinP p (X s)) ∧ Y s = cosP p (piP p - arcsinP p (X s))) ∧
        (∀ s ∈ Ioo t₀ t₁, HasDerivAt (fun r ↦ piP p - arcsinP p (X r))
          (weightedPruferRhs p α P q s (piP p - arcsinP p (X s))) s) := by
      intro t₁ ht₁ hY_neg
      have hsub : Icc t₀ t₁ ⊆ Icc a b := Icc_subset_Icc ht₀_icc.1 ht₁.2
      have hne_ioc : (𝓝[Ioc t₀ t₁] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioc ht₁.1.ne]; exact left_mem_Icc.mpr ht₁.1.le)
      have hY_np : ∀ s ∈ Icc t₀ t₁, Y s ≤ 0 := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · exact le_of_tendsto (x := 𝓝[Ioc t₀ t₁] t₀) (f := Y) ((hY_c t₀ ht₀_icc).mono_left
            (nhdsWithin_mono t₀ fun (r : ℝ) (hr : r ∈ Ioc t₀ t₁) ↦
              ⟨ht₀_icc.1.trans hr.1.le, hr.2.trans ht₁.2⟩))
            (eventually_nhdsWithin_of_forall fun r hr ↦ (hY_neg r hr).le)
        · exact (hY_neg s ⟨hgt, hs.2⟩).le
      refine ⟨continuousOn_const.sub ((continuousOn_arcsinP hp).comp (hX_c.mono hsub)
          fun s hs ↦ abs_le.mp (hX_le s (hsub hs))),
        fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · obtain ⟨hs0, hc0⟩ := h_arcsin_eq s (hsub hs)
        rw [abs_of_nonpos (hY_np s hs)] at hc0
        exact ⟨by rw [sinP_piP_sub hp, hs0], by rw [cosP_piP_sub hp, hc0, neg_neg]⟩
      · have hs' : s ∈ Ioo t₀ b := ⟨hs.1, hs.2.trans_le ht₁.2⟩
        have hYs : Y s < 0 := hY_neg s (Ioo_subset_Ioc_self hs)
        obtain ⟨hs0, hc0⟩ := h_arcsin_eq s (hsub (Ioo_subset_Icc_self hs))
        rw [abs_of_neg hYs] at hc0
        refine ((hasDerivAt_const s (piP p)).sub (h_arcsin_deriv hs' hYs.ne)).congr_deriv ?_
        rw [weightedPruferRhs_def, sinP_piP_sub hp, cosP_piP_sub hp, hs0, hc0, abs_neg,
          abs_of_neg hYs, abs_neg, abs_of_neg hYs]
        field_simp [hYs.ne]; ring
    have h_step_ioc : ∀ {Q : ℝ → Prop}, (∀ᶠ s in 𝓝[Ioc t₀ b] t₀, Q s) →
        ∃ t₁ ∈ Ioc t₀ b, ∀ s ∈ Ioc t₀ t₁, Q s := by
      intro Q hev
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      let t₁ : ℝ := min b (t₀ + δ / 2)
      have ht₁ : t₁ ∈ Ioc t₀ b := ⟨lt_min ht₀_lt (by linarith), min_le_left _ _⟩
      refine ⟨t₁, ht₁, fun s hs ↦ hδ ?_ ⟨hs.1, hs.2.trans ht₁.2⟩⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
      linarith [hs.2.trans (min_le_right b (t₀ + δ / 2))]
    have hlift : ∃ t₁ ∈ Ioc t₀ b, ∃ θ : ℝ → ℝ,
        ContinuousOn θ (Icc t₀ t₁) ∧
        (∀ s ∈ Icc t₀ t₁, X s = sinP p (θ s) ∧ Y s = cosP p (θ s)) ∧
        (∀ s ∈ Ioo t₀ t₁, HasDerivAt θ (weightedPruferRhs p α P q s (θ s)) s) := by
      rcases lt_trichotomy (Y t₀) 0 with hY0_neg | hY0_zero | hY0_pos
      · obtain ⟨t₁, ht₁, hY_neg⟩ := h_step_ioc
          (((hY_c t₀ ht₀_icc).mono_left (nhdsWithin_mono t₀ fun (r : ℝ) (hr : r ∈ Ioc t₀ b) ↦
            ⟨ht₀_icc.1.trans hr.1.le, hr.2⟩)).eventually (Iio_mem_nhds hY0_neg))
        obtain ⟨hc, hxy, hd⟩ := hneg_branch ht₁ hY_neg
        exact ⟨t₁, ht₁, _, hc, hxy, hd⟩
      · have hX0_sq : |X t₀| ^ p = 1 := by
          simpa [hY0_zero, Real.zero_rpow hp0.ne'] using hXY_pyth t₀ ht₀_icc
        have hX0_abs : |X t₀| = 1 := by
          simpa only [← rpow_mul (abs_nonneg _), one_rpow, mul_one_div_cancel hp0.ne',
            rpow_one] using congrArg (· ^ (1 / p)) hX0_sq
        have hzt₀ : z t₀ = 0 := by rw [hz_eq t₀ ht₀_icc, hY0_zero, signedPower_zero, mul_zero]
        have hzd : HasDerivWithinAt z (-((p - 1) * α ^ p) * q t₀ * signedPower p (w t₀))
            (Icc a b) t₀ := hw_iff.2 t₀ ht₀_icc
        have hpos1 : 0 < (p - 1) * α ^ p := mul_pos hp1 (rpow_pos_of_pos hα p)
        have hpos2 : 0 < q t₀ := hq_pos t₀ ht₀_icc
        have hioc_sub : Ioc t₀ b ⊆ Icc a b \ {t₀} := fun (r : ℝ) (hr : r ∈ Ioc t₀ b) ↦
          ⟨⟨ht₀_icc.1.trans hr.1.le, hr.2⟩, hr.1.ne'⟩
        rcases abs_eq zero_le_one |>.mp hX0_abs with hX0_one | hX0_neg_one
        · have hwt₀ : w t₀ = eu t₀ / α := by
            have h1 : w t₀ * α = eu t₀ := by
              dsimp only [X] at hX0_one
              rwa [div_eq_one_iff_eq (heu_pos t₀ ht₀_icc).ne', mul_comm] at hX0_one
            exact (eq_div_iff hα.ne').mpr h1
          have hz'_neg : -((p - 1) * α ^ p) * q t₀ * signedPower p (w t₀) < 0 := by
            have hpos3 : 0 < signedPower p (w t₀) := by
              rw [hwt₀, signedPower_of_nonneg hp (div_pos (heu_pos t₀ ht₀_icc) hα).le]
              exact rpow_pos_of_pos (div_pos (heu_pos t₀ ht₀_icc) hα) _
            nlinarith [mul_pos (mul_pos hpos1 hpos2) hpos3]
          have hev : ∀ᶠ s in 𝓝[Ioc t₀ b] t₀, Y s < 0 := by
            filter_upwards [nhdsWithin_mono t₀ hioc_sub
              ((hasDerivWithinAt_iff_tendsto_slope.mp hzd).eventually (Iio_mem_nhds hz'_neg)),
              self_mem_nhdsWithin] with s hsl hs_ioc
            rw [slope_def_field, hzt₀, sub_zero] at hsl
            have hzs : z s < 0 := by
              have hmul := mul_neg_of_neg_of_pos hsl (sub_pos.mpr hs_ioc.1)
              rwa [div_mul_cancel₀ _ (sub_pos.mpr hs_ioc.1).ne'] at hmul
            have hsIcc : s ∈ Icc a b := ⟨ht₀_icc.1.trans hs_ioc.1.le, hs_ioc.2⟩
            rw [hz_eq s hsIcc] at hzs
            have hsp_neg : signedPower p (Y s) < 0 :=
              neg_of_mul_neg_right hzs (rpow_pos_of_pos (heu_pos s hsIcc) (p - 1)).le
            by_contra hge; push Not at hge
            linarith [(signedPower_nonneg_iff p _).mpr hge]
          obtain ⟨t₁, ht₁, hY_neg⟩ := h_step_ioc hev
          obtain ⟨hc, hxy, hd⟩ := hneg_branch ht₁ hY_neg
          exact ⟨t₁, ht₁, _, hc, hxy, hd⟩
        · have hwt₀ : w t₀ = -(eu t₀ / α) := by
            have h1 : w t₀ * α = -eu t₀ := by
              dsimp only [X] at hX0_neg_one
              rw [div_eq_iff (heu_pos t₀ ht₀_icc).ne', mul_comm] at hX0_neg_one; linarith
            exact ((eq_div_iff hα.ne').mpr h1).trans (neg_div α (eu t₀))
          have hz'_pos : 0 < -((p - 1) * α ^ p) * q t₀ * signedPower p (w t₀) := by
            have hneg3 : signedPower p (w t₀) < 0 := by
              rw [hwt₀, signedPower_neg, signedPower_of_nonneg hp
                (div_pos (heu_pos t₀ ht₀_icc) hα).le]
              exact neg_lt_zero.mpr (rpow_pos_of_pos (div_pos (heu_pos t₀ ht₀_icc) hα) _)
            nlinarith [mul_neg_of_pos_of_neg (mul_pos hpos1 hpos2) hneg3]
          have hev : ∀ᶠ s in 𝓝[Ioc t₀ b] t₀, 0 < Y s := by
            filter_upwards [nhdsWithin_mono t₀ hioc_sub
              ((hasDerivWithinAt_iff_tendsto_slope.mp hzd).eventually (Ioi_mem_nhds hz'_pos)),
              self_mem_nhdsWithin] with s hsl hs_ioc
            rw [slope_def_field, hzt₀, sub_zero] at hsl
            have hzs : 0 < z s := by
              have hmul := mul_pos hsl (sub_pos.mpr hs_ioc.1)
              rwa [div_mul_cancel₀ _ (sub_pos.mpr hs_ioc.1).ne'] at hmul
            have hsIcc : s ∈ Icc a b := ⟨ht₀_icc.1.trans hs_ioc.1.le, hs_ioc.2⟩
            rw [hz_eq s hsIcc] at hzs
            have hsp_pos : 0 < signedPower p (Y s) :=
              pos_of_mul_pos_right hzs (rpow_pos_of_pos (heu_pos s hsIcc) (p - 1)).le
            exact lt_of_le_of_ne ((signedPower_nonneg_iff p _).mp hsp_pos.le)
              (fun h ↦ by rw [← h, signedPower_zero] at hsp_pos; exact lt_irrefl 0 hsp_pos)
          obtain ⟨t₁, ht₁, hY_pos⟩ := h_step_ioc hev
          obtain ⟨hc, hxy, hd⟩ := hpos_branch ht₁ hY_pos
          exact ⟨t₁, ht₁, _, hc, hxy, hd⟩
      · obtain ⟨t₁, ht₁, hY_pos⟩ := h_step_ioc
          (((hY_c t₀ ht₀_icc).mono_left (nhdsWithin_mono t₀ fun (r : ℝ) (hr : r ∈ Ioc t₀ b) ↦
            ⟨ht₀_icc.1.trans hr.1.le, hr.2⟩)).eventually (Ioi_mem_nhds hY0_pos))
        obtain ⟨hc, hxy, hd⟩ := hpos_branch ht₁ hY_pos
        exact ⟨t₁, ht₁, _, hc, hxy, hd⟩
    obtain ⟨t₁, ht₁, θ, hθ_c, hθ_xy, hθ_d⟩ := hlift
    obtain ⟨k, hk⟩ := exists_int_two_piP_of_sinP_cosP_eq hp
      ((ht₀S.2 t₀ ⟨ht₀_icc.1, le_rfl⟩).1.symm.trans (hθ_xy t₀ (left_mem_Icc.mpr ht₁.1.le)).1)
      ((ht₀S.2 t₀ ⟨ht₀_icc.1, le_rfl⟩).2.symm.trans (hθ_xy t₀ (left_mem_Icc.mpr ht₁.1.le)).2)
    let θ' : ℝ → ℝ := fun s ↦ θ s + k * (2 * piP p)
    have hθ'_init : θ' t₀ = ψ t₀ := by dsimp only [θ']; linarith
    have hsub : Icc t₀ t₁ ⊆ Icc a b := Icc_subset_Icc ht₀_icc.1 ht₁.2
    have hper : ∀ s, weightedPruferRhs p α P q s (θ' s) = weightedPruferRhs p α P q s (θ s) :=
      fun s ↦ by
        dsimp only [θ']
        rw [weightedPruferRhs_def, weightedPruferRhs_def,
          periodic_add_int (sinP_add_two_piP hp) (θ s) k,
          periodic_add_int (cosP_add_two_piP hp) (θ s) k]
    have hθ'_c : ContinuousOn θ' (Icc t₀ t₁) := hθ_c.add continuousOn_const
    have hθ'_sol : IsWeightedPruferPhaseSolOn p α P q (Icc t₀ t₁) θ' := by
      rw [isWeightedPruferPhaseSolOn_iff]
      exact fun s hs ↦ hasDerivWithinAt_Icc_of_hasDerivAt_Ioo ht₁.1 hθ'_c
        (continuousOn_weightedPruferRhs_comp hp (hP.mono hsub) (hq.mono hsub)
          (fun r hr ↦ hP_ne r (hsub hr)) hθ'_c)
        (fun r hr ↦ by rw [hper]; exact (hθ_d r hr).add_const _) hs
    have heq_θ'ψ := eqOn_of_isWeightedPruferPhaseSolOn hp ht₁.1.le (hP.mono hsub) (hq.mono hsub)
      (fun s hs ↦ hP_pos s (hsub hs)) hθ'_sol
      ((isWeightedPruferPhaseSolOn_weightedPruferPhase hp hab.le hP hq hP_pos).mono hsub) hθ'_init
    have ht₁S : t₁ ∈ S := by
      refine ⟨⟨ht₀_icc.1.trans ht₁.1.le, ht₁.2⟩, fun s hs ↦ ?_⟩
      rcases le_or_gt s t₀ with hle | hgt
      · exact ht₀S.2 s ⟨hs.1, hle⟩
      · have hs' : s ∈ Icc t₀ t₁ := ⟨hgt.le, hs.2⟩
        change X s = sinP p (weightedPruferPhase p α P q a b s) ∧
          Y s = cosP p (weightedPruferPhase p α P q a b s)
        rw [← heq_θ'ψ hs']
        dsimp only [θ']
        rw [periodic_add_int (sinP_add_two_piP hp) (θ s) k,
          periodic_add_int (cosP_add_two_piP hp) (θ s) k]
        exact hθ_xy s hs'
    exact ht₁.1.not_ge (le_csSup hS_bdd ht₁S)
  have hXY_eq : ∀ s ∈ Icc a b, X s = sinP p (ψ s) ∧ Y s = cosP p (ψ s) := fun s hs ↦ by
    rw [← ht₀_eq_b] at hs; exact ht₀S.2 s hs
  let e : ℝ → ℝ := weightedPruferAmp p α P q a b
  let g : ℝ → ℝ := fun s ↦
    α * (P s ^ (-(1 / (p - 1))) - q s) * (signedPower p (sinP p (ψ s)) * cosP p (ψ s))
  have heu_ode : ∀ t ∈ Icc a b, HasDerivWithinAt eu (g t * eu t) (Icc a b) t := fun t ht ↦ by
    refine (heu_deriv t ht).congr_deriv ?_
    dsimp only [g]; rw [(hXY_eq t ht).1, (hXY_eq t ht).2]
  have he_ode : ∀ t ∈ Icc a b, HasDerivWithinAt e (g t * e t) (Icc a b) t := fun t ht ↦ by
    have hPr_c : ContinuousOn (fun s ↦ P s ^ (-(1 / (p - 1)))) (Icc a b) :=
      hP.rpow_const fun s hs ↦ Or.inl (hP_ne s hs)
    have hg_c : ContinuousOn g (Icc a b) :=
      (continuousOn_const.mul (hPr_c.sub hq)).mul
        ((((continuous_signedPower hp).comp (continuous_sinP hp)).mul
          (continuous_cosP hp)).comp_continuousOn hψc)
    change HasDerivWithinAt (fun x ↦ weightedPruferAmp p α P q a b x)
      (g t * weightedPruferAmp p α P q a b t) (Icc a b) t
    simp only [weightedPruferAmp_def, g, ψ]
    exact ((hasDerivWithinAt_primitive_Icc hab hg_c ht).exp).congr_deriv (mul_comm _ _)
  have hq_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ eu s / e s) 0 (Icc a b) t :=
    fun t ht ↦ ((heu_ode t ht).div (he_ode t ht) (weightedPruferAmp_pos ..).ne').congr_deriv
      (by ring)
  have hq_const : ∀ t ∈ Icc a b, eu t / e t = 1 := by
    intro t ht
    have hle := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      hq_deriv (C := 0) (fun _ _ ↦ by rw [norm_zero]) (left_mem_Icc.mpr hab.le) ht
    have hinit : eu a / e a = 1 := by dsimp only [e]; rw [heua, weightedPruferAmp_left, div_one]
    rw [hinit, zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
    exact hle
  intro t ht
  have heut_eq : eu t = e t := (div_eq_one_iff_eq (weightedPruferAmp_pos ..).ne').mp (hq_const t ht)
  have hwX : w t = eu t / α * X t := by dsimp only [X]; field_simp [hα.ne', (heu_pos t ht).ne']
  rw [hwX, heut_eq, (hXY_eq t ht).1, weightedPruferSol_def]

/-! ### Section 1: Backward Weighted $p$-Prüfer Uniqueness -/

section BackwardUniqueness

/-- **Backward $p$-Prüfer uniqueness without differentiating `P`:** if $p > 1$, $\alpha > 0$,
$a < b$, $P, q \in C([a, b])$ with $P > 0$ and $q > 0$ on $[a, b]$, and $u$ satisfies
`ODE.IsHalfLinearWeightSolOn p ((p - 1) * α ^ p) P q (Icc a b) u` with $u(a) = 0$, then
$$u(t) = P(a)^{1/(p-1)} u'_{[a,b]}(a) \cdot \mathrm{weightedPruferSol}\,p\,\alpha\,P\,q\,a\,b\,t$$
for all $t \in [a, b]$. -/
theorem eqOn_weightedPruferSol_of_isHalfLinearWeightSolOn {p α a b : ℝ} (hp : 1 < p) (hα : 0 < α)
    (hab : a < b) {P q u : ℝ → ℝ} (hP : ContinuousOn P (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hP_pos : ∀ s ∈ Icc a b, 0 < P s)
    (hq_pos : ∀ s ∈ Icc a b, 0 < q s)
    (hu : IsHalfLinearWeightSolOn p ((p - 1) * α ^ p) P q (Icc a b) u) (hua : u a = 0) :
    ∀ t ∈ Icc a b,
      u t = P a ^ (1 / (p - 1)) * derivWithin u (Icc a b) a *
        weightedPruferSol p α P q a b t := by
  have hP_ne : ∀ s ∈ Icc a b, P s ≠ 0 := fun s hs ↦ (hP_pos s hs).ne'
  by_cases hda : derivWithin u (Icc a b) a = 0
  · intro t ht
    have huz := (eq_zero_on_Icc_of_isHalfLinearWeightSolOn hp hP hq hP_ne hu
      (left_mem_Icc.mpr hab.le) hua hda t ht).1
    rw [huz, hda, mul_zero, zero_mul]
  · have hPa : 0 < P a := hP_pos a (left_mem_Icc.mpr hab.le)
    let c : ℝ := P a ^ (1 / (p - 1)) * derivWithin u (Icc a b) a
    have hc_ne : c ≠ 0 := mul_ne_zero (rpow_pos_of_pos hPa _).ne' hda
    let w : ℝ → ℝ := fun s ↦ c⁻¹ * u s
    have hw : IsHalfLinearWeightSolOn p ((p - 1) * α ^ p) P q (Icc a b) w := hu.const_mul c⁻¹
    have hwa : w a = 0 := by simp [w, hua]
    have hw'a : derivWithin w (Icc a b) a = P a ^ (-(1 / (p - 1))) := by
      have hd : derivWithin w (Icc a b) a = c⁻¹ * derivWithin u (Icc a b) a :=
        derivWithin_const_mul_field c⁻¹
      rw [hd]; dsimp only [c]; rw [rpow_neg hPa.le]
      field_simp [(rpow_pos_of_pos hPa (1 / (p - 1))).ne', hda]
    have hw_eq := eqOn_weightedPruferSol_of_normalized hp hα hab hP hq hP_pos hq_pos hw hwa hw'a
    intro t ht
    have hwt := hw_eq t ht
    dsimp only [w] at hwt
    exact (inv_mul_eq_iff_eq_mul₀ hc_ne).mp hwt

end BackwardUniqueness

/-! ### Section 2: Dirichlet Eigenpairs and Principal Eigenvalue Sequence -/

section DirichletSpectrum

/-- Within-interval Dirichlet boundary-value solution predicate on $[a, b]$:
`ODE.IsHalfLinearWeightSolOn p lam P q (Icc a b) v ∧ v a = 0 ∧ v b = 0`. -/
def IsHalfLinearDirichletSolOn (p lam : ℝ) (P q : ℝ → ℝ) (a b : ℝ) (v : ℝ → ℝ) : Prop :=
  IsHalfLinearWeightSolOn p lam P q (Icc a b) v ∧ v a = 0 ∧ v b = 0

/-- Definitional unfolding of `ODE.IsHalfLinearDirichletSolOn`. -/
theorem isHalfLinearDirichletSolOn_def (p lam : ℝ) (P q : ℝ → ℝ) (a b : ℝ) (v : ℝ → ℝ) :
    IsHalfLinearDirichletSolOn p lam P q a b v =
      (IsHalfLinearWeightSolOn p lam P q (Icc a b) v ∧ v a = 0 ∧ v b = 0) := by
  rw [IsHalfLinearDirichletSolOn]

/-- Pointwise characterization of `ODE.IsHalfLinearDirichletSolOn`. -/
@[simp, grind =]
theorem isHalfLinearDirichletSolOn_iff {p lam a b : ℝ} {P q v : ℝ → ℝ} :
    IsHalfLinearDirichletSolOn p lam P q a b v ↔
      IsHalfLinearWeightSolOn p lam P q (Icc a b) v ∧ v a = 0 ∧ v b = 0 :=
  Iff.rfl

/-- Negation invariance of `ODE.IsHalfLinearDirichletSolOn`. -/
theorem IsHalfLinearDirichletSolOn.neg {p lam a b : ℝ} {P q v : ℝ → ℝ}
    (hv : IsHalfLinearDirichletSolOn p lam P q a b v) :
    IsHalfLinearDirichletSolOn p lam P q a b (-v) :=
  ⟨hv.1.neg, by simp [hv.2.1], by simp [hv.2.2]⟩

/-- Scalar homogeneity of `ODE.IsHalfLinearDirichletSolOn`. -/
theorem IsHalfLinearDirichletSolOn.const_mul {p lam a b : ℝ} {P q v : ℝ → ℝ}
    (hv : IsHalfLinearDirichletSolOn p lam P q a b v) (c : ℝ) :
    IsHalfLinearDirichletSolOn p lam P q a b (fun s ↦ c * v s) :=
  ⟨hv.1.const_mul c, by simp [hv.2.1], by simp [hv.2.2]⟩

/-- $k$-th nodal Dirichlet eigenpair predicate on $[a, b]$ ($k \ge 1$): `v` is a nontrivial
Dirichlet solution on $[a, b]$ with eigenvalue `lam` whose interior zero set
$\{t \in (a, b) : v(t) = 0\}$ is finite of cardinality $k - 1$. -/
def IsHalfLinearDirichletEigenpair (p : ℝ) (P q : ℝ → ℝ) (a b : ℝ) (k : ℕ) (lam : ℝ)
    (v : ℝ → ℝ) : Prop :=
  IsHalfLinearDirichletSolOn p lam P q a b v ∧
    (∃ t ∈ Icc a b, v t ≠ 0) ∧
    {t ∈ Ioo a b | v t = 0}.Finite ∧
    {t ∈ Ioo a b | v t = 0}.ncard = k - 1

/-- Definitional unfolding of `ODE.IsHalfLinearDirichletEigenpair`. -/
theorem isHalfLinearDirichletEigenpair_def (p : ℝ) (P q : ℝ → ℝ) (a b : ℝ) (k : ℕ) (lam : ℝ)
    (v : ℝ → ℝ) :
    IsHalfLinearDirichletEigenpair p P q a b k lam v =
      (IsHalfLinearDirichletSolOn p lam P q a b v ∧
        (∃ t ∈ Icc a b, v t ≠ 0) ∧
        {t ∈ Ioo a b | v t = 0}.Finite ∧
        {t ∈ Ioo a b | v t = 0}.ncard = k - 1) := by
  rw [IsHalfLinearDirichletEigenpair]

/-- Pointwise characterization of `ODE.IsHalfLinearDirichletEigenpair`. -/
@[simp, grind =]
theorem isHalfLinearDirichletEigenpair_iff {p a b lam : ℝ} {P q v : ℝ → ℝ} {k : ℕ} :
    IsHalfLinearDirichletEigenpair p P q a b k lam v ↔
      IsHalfLinearDirichletSolOn p lam P q a b v ∧
        (∃ t ∈ Icc a b, v t ≠ 0) ∧
        {t ∈ Ioo a b | v t = 0}.Finite ∧
        {t ∈ Ioo a b | v t = 0}.ncard = k - 1 :=
  Iff.rfl

/-- Negation invariance of `ODE.IsHalfLinearDirichletEigenpair`. -/
theorem IsHalfLinearDirichletEigenpair.neg {p a b lam : ℝ} {P q v : ℝ → ℝ} {k : ℕ}
    (hv : IsHalfLinearDirichletEigenpair p P q a b k lam v) :
    IsHalfLinearDirichletEigenpair p P q a b k lam (-v) := by
  have hset : {t ∈ Ioo a b | (-v) t = 0} = {t ∈ Ioo a b | v t = 0} := by ext t; simp
  obtain ⟨t₀, ht₀, hvt₀⟩ := hv.2.1
  exact ⟨hv.1.neg, ⟨t₀, ht₀, neg_ne_zero.mpr hvt₀⟩,
    by rw [hset]; exact hv.2.2.1, by rw [hset]; exact hv.2.2.2⟩

/-- Nonzero scalar homogeneity of `ODE.IsHalfLinearDirichletEigenpair`. -/
theorem IsHalfLinearDirichletEigenpair.const_mul {p a b lam c : ℝ} {P q v : ℝ → ℝ} {k : ℕ}
    (hv : IsHalfLinearDirichletEigenpair p P q a b k lam v) (hc : c ≠ 0) :
    IsHalfLinearDirichletEigenpair p P q a b k lam (fun s ↦ c * v s) := by
  have hset : {t ∈ Ioo a b | c * v t = 0} = {t ∈ Ioo a b | v t = 0} := by
    ext t; simp [mul_eq_zero, hc]
  obtain ⟨t₀, ht₀, hvt₀⟩ := hv.2.1
  exact ⟨hv.1.const_mul c, ⟨t₀, ht₀, mul_ne_zero hc hvt₀⟩,
    by rw [hset]; exact hv.2.2.1, by rw [hset]; exact hv.2.2.2⟩

private lemma exists_halfLinearDirichletEigenpair {p a b : ℝ} {k : ℕ} (hp : 1 < p) (hab : a < b)
    (hk : 0 < k) {P q : ℝ → ℝ} (hP : ContinuousOn P (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hP_pos : ∀ t ∈ Icc a b, 0 < P t)
    (hq_pos : ∀ t ∈ Icc a b, 0 < q t) :
    ∃ lam : ℝ, ∃ v : ℝ → ℝ, IsHalfLinearDirichletEigenpair p P q a b k lam v := by
  have hT : 0 < piP p := piP_pos hp
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have htend := tendsto_weightedPruferPhase_end_atTop hp hab hP hq hP_pos hq_pos
  obtain ⟨α_hi, hα_hi_gt, hψ_hi⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and
      (htend.eventually (eventually_ge_atTop ((k : ℝ) * piP p)))).exists
  have hmem : (k : ℝ) * piP p ∈
      Icc (weightedPruferPhase p 0 P q a b b) (weightedPruferPhase p α_hi P q a b b) := by
    rw [weightedPruferPhase_zero hp hab.le hP hq hP_pos (right_mem_Icc.mpr hab.le)]
    exact ⟨(mul_pos hk_pos hT).le, hψ_hi⟩
  obtain ⟨α, hα_mem, hψα⟩ := intermediate_value_Icc hα_hi_gt.le
    (continuous_weightedPruferPhase_end hp hab.le hP hq hP_pos).continuousOn hmem
  dsimp only at hψα
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα_mem.1 fun h0 ↦ ?_
    rw [← h0, weightedPruferPhase_zero hp hab.le hP hq hP_pos (right_mem_Icc.mpr hab.le)] at hψα
    exact (mul_pos hk_pos hT).ne hψα
  let lam : ℝ := (p - 1) * α ^ p
  let v : ℝ → ℝ := weightedPruferSol p α P q a b
  obtain ⟨hsol, _, _⟩ := weightedPruferSol_isHalfLinearWeightSolOn hp hα_pos hab hP hq hP_pos
  have hvb : v b = 0 := by
    dsimp only [v]
    rw [weightedPruferSol_right, hψα, (sinP_eq_zero_iff hp).mpr ⟨(k : ℤ), by push_cast; rfl⟩,
      mul_zero]
  have hhalf_mem : piP p / 2 ∈
      Icc (weightedPruferPhase p α P q a b a) (weightedPruferPhase p α P q a b b) := by
    rw [weightedPruferPhase_left, hψα]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact ⟨(half_pos hT).le, by nlinarith⟩
  obtain ⟨t₀, ht₀, hψt₀⟩ := intermediate_value_Icc hab.le
    (continuousOn_weightedPruferPhase (α := α) hp hab.le hP hq hP_pos) hhalf_mem
  have hnontriv : ∃ t ∈ Icc a b, v t ≠ 0 := by
    refine ⟨t₀, ht₀, ?_⟩
    dsimp only [v]; rw [weightedPruferSol_def, hψt₀, sinP_piP_div_two hp, mul_one]
    exact (div_pos (weightedPruferAmp_pos ..) hα_pos).ne'
  obtain ⟨hfin, hcard⟩ := ncard_zeros_weightedPruferSol hp hα_pos hab hP hq hP_pos hk hψα
  exact ⟨lam, v, ⟨hsol, weightedPruferSol_left hp α P q a b, hvb⟩, hnontriv, hfin, hcard⟩

/-- Principal $k$-th Dirichlet eigenvalue $\lambda_k(p, P, q; a, b)$ ($k \ge 1$) of
$(P(t)\Phi_p(v'(t)))' + \lambda q(t)\Phi_p(v(t)) = 0$ on $[a, b]$ with $v(a) = v(b) = 0$. -/
def halfLinearDirichletEig (p : ℝ) (P q : ℝ → ℝ) (a b : ℝ) (k : ℕ) : ℝ := by
  classical
  exact if h : 1 < p ∧ a < b ∧ 0 < k ∧ ContinuousOn P (Icc a b) ∧ ContinuousOn q (Icc a b) ∧
      (∀ t ∈ Icc a b, 0 < P t) ∧ (∀ t ∈ Icc a b, 0 < q t) then
    Classical.choose (exists_halfLinearDirichletEigenpair h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2)
  else 0

/-- **Existence of the $k$-th Dirichlet eigenfunction:** for $p > 1$, $a < b$, $k \ge 1$, and
positive continuous weights $P, q \in C([a, b])$, `ODE.halfLinearDirichletEig p P q a b k`
admits a corresponding eigenfunction satisfying `ODE.IsHalfLinearDirichletEigenpair`. -/
theorem halfLinearDirichletEig_spec {p a b : ℝ} {k : ℕ} (hp : 1 < p) (hab : a < b) (hk : 0 < k)
    {P q : ℝ → ℝ} (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ t ∈ Icc a b, 0 < P t) (hq_pos : ∀ t ∈ Icc a b, 0 < q t) :
    ∃ v : ℝ → ℝ, IsHalfLinearDirichletEigenpair p P q a b k
      (halfLinearDirichletEig p P q a b k) v := by
  classical
  have hcond : 1 < p ∧ a < b ∧ 0 < k ∧ ContinuousOn P (Icc a b) ∧ ContinuousOn q (Icc a b) ∧
      (∀ t ∈ Icc a b, 0 < P t) ∧ (∀ t ∈ Icc a b, 0 < q t) :=
    ⟨hp, hab, hk, hP, hq, hP_pos, hq_pos⟩
  have heq : halfLinearDirichletEig p P q a b k =
      Classical.choose (exists_halfLinearDirichletEigenpair hp hab hk hP hq hP_pos hq_pos) := by
    dsimp only [halfLinearDirichletEig]; split_ifs; rfl
  rw [heq]
  exact Classical.choose_spec (exists_halfLinearDirichletEigenpair hp hab hk hP hq hP_pos hq_pos)

private lemma exists_weightedPruferPhase_nat_of_isHalfLinearDirichletSolOn {p a b lam : ℝ}
    (hp : 1 < p) (hab : a < b) {P q v : ℝ → ℝ} (hP : ContinuousOn P (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hP_pos : ∀ t ∈ Icc a b, 0 < P t)
    (hq_pos : ∀ t ∈ Icc a b, 0 < q t) (hv : IsHalfLinearDirichletSolOn p lam P q a b v)
    (hne : ∃ t ∈ Icc a b, v t ≠ 0) :
    0 < lam ∧ ∃ m : ℕ, 0 < m ∧
      weightedPruferPhase p ((lam / (p - 1)) ^ (1 / p)) P q a b b = (m : ℝ) * piP p ∧
      IsHalfLinearDirichletEigenpair p P q a b m lam v := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hlam_pos : 0 < lam := pos_of_isHalfLinearWeightSolOn_dirichlet hp hab hP hq hP_pos
    hq_pos hv.1 hv.2.1 hv.2.2 hne
  let α : ℝ := (lam / (p - 1)) ^ (1 / p)
  have hα_pos : 0 < α := rpow_pos_of_pos (div_pos hlam_pos hp1) _
  have hα_eq : (p - 1) * α ^ p = lam := by
    dsimp only [α]
    rw [← rpow_mul (div_pos hlam_pos hp1).le, one_div_mul_cancel hp0.ne', rpow_one,
      mul_div_cancel₀ _ hp1.ne']
  have hv_sol : IsHalfLinearWeightSolOn p ((p - 1) * α ^ p) P q (Icc a b) v := hα_eq.symm ▸ hv.1
  let c : ℝ := P a ^ (1 / (p - 1)) * derivWithin v (Icc a b) a
  have hv_eq := eqOn_weightedPruferSol_of_isHalfLinearWeightSolOn hp hα_pos hab hP hq hP_pos
    hq_pos hv_sol hv.2.1
  have hc_ne : c ≠ 0 := by
    intro hc0
    obtain ⟨t, ht, hvt⟩ := hne
    have hvt' := hv_eq t ht
    dsimp only [c] at hc0; rw [hc0, zero_mul] at hvt'; exact hvt hvt'
  have hvb : weightedPruferSol p α P q a b b = 0 := by
    have h1 := hv_eq b (right_mem_Icc.mpr hab.le)
    rw [hv.2.2] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hc_ne
  rw [weightedPruferSol_right] at hvb
  have hsinb : sinP p (weightedPruferPhase p α P q a b b) = 0 :=
    (mul_eq_zero.mp hvb).resolve_left (div_pos (weightedPruferAmp_pos ..) hα_pos).ne'
  obtain ⟨m_int, hm_int⟩ := (sinP_eq_zero_iff hp).mp hsinb
  have hm_pos_int : 0 < m_int := by
    have hpos := weightedPruferPhase_pos hp hα_pos hab hP hq hP_pos ⟨hab, le_rfl⟩
    rw [hm_int] at hpos
    exact Int.cast_pos.mp (pos_of_mul_pos_left hpos (piP_pos hp).le)
  lift m_int to ℕ using hm_pos_int.le with m
  have hm_pos : 0 < m := by omega
  have hψb : weightedPruferPhase p α P q a b b = (m : ℝ) * piP p := by simpa using hm_int
  have hzeros : {t ∈ Ioo a b | v t = 0} = {t ∈ Ioo a b | weightedPruferSol p α P q a b t = 0} := by
    ext t; exact and_congr_right fun ht ↦ by
      rw [hv_eq t (Ioo_subset_Icc_self ht), mul_eq_zero, or_iff_right hc_ne]
  have hnc := ncard_zeros_weightedPruferSol hp hα_pos hab hP hq hP_pos hm_pos hψb
  exact ⟨hlam_pos, m, hm_pos, hψb, hv, hne, hzeros ▸ hnc.1, hzeros ▸ hnc.2⟩

private lemma weightedPruferPhase_end_eq_of_eigenpair {p a b lam : ℝ} {k : ℕ} (hp : 1 < p)
    (hab : a < b) (hk : 0 < k) {P q v : ℝ → ℝ} (hP : ContinuousOn P (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hP_pos : ∀ t ∈ Icc a b, 0 < P t)
    (hq_pos : ∀ t ∈ Icc a b, 0 < q t)
    (heig : IsHalfLinearDirichletEigenpair p P q a b k lam v) :
    0 < lam ∧
      weightedPruferPhase p ((lam / (p - 1)) ^ (1 / p)) P q a b b = (k : ℝ) * piP p := by
  obtain ⟨hlam, m, hm, hψb, heig_m⟩ :=
    exists_weightedPruferPhase_nat_of_isHalfLinearDirichletSolOn hp hab hP hq hP_pos hq_pos
      heig.1 heig.2.1
  have hcard : m - 1 = k - 1 := heig_m.2.2.2.symm.trans heig.2.2.2
  have hm_eq : m = k := by omega
  exact ⟨hlam, hm_eq ▸ hψb⟩

/-- **Uniqueness of the $k$-th Dirichlet eigenvalue:** any `lam` admitting a $k$-th nodal
eigenfunction (`ODE.IsHalfLinearDirichletEigenpair p P q a b k lam v`) must equal
`ODE.halfLinearDirichletEig p P q a b k`. -/
theorem eq_halfLinearDirichletEig_of_isHalfLinearDirichletEigenpair {p a b lam : ℝ} {k : ℕ}
    (hp : 1 < p) (hab : a < b) (hk : 0 < k) {P q v : ℝ → ℝ} (hP : ContinuousOn P (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hP_pos : ∀ t ∈ Icc a b, 0 < P t)
    (hq_pos : ∀ t ∈ Icc a b, 0 < q t)
    (heig : IsHalfLinearDirichletEigenpair p P q a b k lam v) :
    lam = halfLinearDirichletEig p P q a b k := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨v₀, heig₀⟩ := halfLinearDirichletEig_spec hp hab hk hP hq hP_pos hq_pos
  obtain ⟨hlam1, hψ1⟩ :=
    weightedPruferPhase_end_eq_of_eigenpair hp hab hk hP hq hP_pos hq_pos heig
  obtain ⟨hlam2, hψ2⟩ :=
    weightedPruferPhase_end_eq_of_eigenpair hp hab hk hP hq hP_pos hq_pos heig₀
  have hα_eq : (lam / (p - 1)) ^ (1 / p) =
      (halfLinearDirichletEig p P q a b k / (p - 1)) ^ (1 / p) :=
    (strictMono_weightedPruferPhase_end hp hab hP hq hP_pos hq_pos).injective (hψ1.trans hψ2.symm)
  have hpow := congrArg (fun x : ℝ ↦ (p - 1) * x ^ p) hα_eq
  rw [← rpow_mul (div_pos hlam1 hp1).le, ← rpow_mul (div_pos hlam2 hp1).le,
    one_div_mul_cancel hp0.ne', rpow_one, rpow_one, mul_div_cancel₀ _ hp1.ne',
    mul_div_cancel₀ _ hp1.ne'] at hpow
  exact hpow

/-- Positivity of `ODE.halfLinearDirichletEig p P q a b k` for $k \ge 1$. -/
theorem halfLinearDirichletEig_pos {p a b : ℝ} {k : ℕ} (hp : 1 < p) (hab : a < b) (hk : 0 < k)
    {P q : ℝ → ℝ} (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ t ∈ Icc a b, 0 < P t) (hq_pos : ∀ t ∈ Icc a b, 0 < q t) :
    0 < halfLinearDirichletEig p P q a b k := by
  obtain ⟨v, heig⟩ := halfLinearDirichletEig_spec hp hab hk hP hq hP_pos hq_pos
  exact (weightedPruferPhase_end_eq_of_eigenpair hp hab hk hP hq hP_pos hq_pos heig).1

/-- **Strict monotonicity of Dirichlet eigenvalues in the mode index:** for $p > 1$, $a < b$,
positive continuous weights $P, q \in C([a, b])$, and $1 \le k_1 < k_2$,
$\lambda_{k_1}(p, P, q; a, b) < \lambda_{k_2}(p, P, q; a, b)$. -/
theorem strictMono_halfLinearDirichletEig {p a b : ℝ} {k₁ k₂ : ℕ} (hp : 1 < p) (hab : a < b)
    (hk₁ : 0 < k₁) (hk : k₁ < k₂) {P q : ℝ → ℝ} (hP : ContinuousOn P (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hP_pos : ∀ t ∈ Icc a b, 0 < P t)
    (hq_pos : ∀ t ∈ Icc a b, 0 < q t) :
    halfLinearDirichletEig p P q a b k₁ < halfLinearDirichletEig p P q a b k₂ := by
  have hk₂ : 0 < k₂ := hk₁.trans hk
  obtain ⟨v₁, heig₁⟩ := halfLinearDirichletEig_spec hp hab hk₁ hP hq hP_pos hq_pos
  obtain ⟨v₂, heig₂⟩ := halfLinearDirichletEig_spec hp hab hk₂ hP hq hP_pos hq_pos
  obtain ⟨hlam₁, hψ₁⟩ :=
    weightedPruferPhase_end_eq_of_eigenpair hp hab hk₁ hP hq hP_pos hq_pos heig₁
  obtain ⟨hlam₂, hψ₂⟩ :=
    weightedPruferPhase_end_eq_of_eigenpair hp hab hk₂ hP hq hP_pos hq_pos heig₂
  have hψ_lt : weightedPruferPhase p
      ((halfLinearDirichletEig p P q a b k₁ / (p - 1)) ^ (1 / p)) P q a b b <
      weightedPruferPhase p
      ((halfLinearDirichletEig p P q a b k₂ / (p - 1)) ^ (1 / p)) P q a b b := by
    rw [hψ₁, hψ₂]; exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hk) (piP_pos hp)
  have hα_lt : (halfLinearDirichletEig p P q a b k₁ / (p - 1)) ^ (1 / p) <
      (halfLinearDirichletEig p P q a b k₂ / (p - 1)) ^ (1 / p) := by
    by_contra hge; push Not at hge
    exact ((strictMono_weightedPruferPhase_end hp hab hP hq hP_pos hq_pos).monotone hge).not_gt
      hψ_lt
  exact (rpow_div_sub_one_lt_iff hp hlam₁ hlam₂).mp hα_lt

/-- **Unbounded growth of Dirichlet eigenvalues:** for $p > 1$, $a < b$, and positive continuous
weights $P, q \in C([a, b])$, $\lim_{k \to \infty} \lambda_k(p, P, q; a, b) = \infty$. -/
theorem tendsto_halfLinearDirichletEig_atTop {p a b : ℝ} (hp : 1 < p) (hab : a < b)
    {P q : ℝ → ℝ} (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ t ∈ Icc a b, 0 < P t) (hq_pos : ∀ t ∈ Icc a b, 0 < q t) :
    Tendsto (fun k : ℕ ↦ halfLinearDirichletEig p P q a b k) atTop atTop := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hT : 0 < piP p := piP_pos hp
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  obtain ⟨N, hN⟩ :=
    exists_nat_gt (weightedPruferPhase p ((M / (p - 1)) ^ (1 / p)) P q a b b / piP p)
  refine eventually_atTop.mpr ⟨max N 1, fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hk)
  obtain ⟨v, heig⟩ := halfLinearDirichletEig_spec hp hab hk_pos hP hq hP_pos hq_pos
  obtain ⟨hlam, hψ⟩ :=
    weightedPruferPhase_end_eq_of_eigenpair hp hab hk_pos hP hq hP_pos hq_pos heig
  have hψ_lt : weightedPruferPhase p ((M / (p - 1)) ^ (1 / p)) P q a b b <
      weightedPruferPhase p
        ((halfLinearDirichletEig p P q a b k / (p - 1)) ^ (1 / p)) P q a b b := by
    rw [hψ]
    have hNk : (N : ℝ) ≤ k := Nat.cast_le.mpr ((le_max_left N 1).trans hk)
    exact ((div_lt_iff₀ hT).mp hN).trans_le (mul_le_mul_of_nonneg_right hNk hT.le)
  have hα_lt : (M / (p - 1)) ^ (1 / p) <
      (halfLinearDirichletEig p P q a b k / (p - 1)) ^ (1 / p) := by
    by_contra hge; push Not at hge
    exact ((strictMono_weightedPruferPhase_end hp hab hP hq hP_pos hq_pos).monotone hge).not_gt
      hψ_lt
  exact (le_max_left B 1).trans ((rpow_div_sub_one_lt_iff hp hM_pos hlam).mp hα_lt).le

/-- **Spectral exhaustion for weighted half-linear Dirichlet solutions:** for $p > 1$, $a < b$,
and positive continuous weights $P, q \in C([a, b])$, every nontrivial Dirichlet solution $v$ at
parameter `lam` belongs to a unique nodal mode $k \ge 1$ with
`lam = ODE.halfLinearDirichletEig p P q a b k` and
`ODE.IsHalfLinearDirichletEigenpair p P q a b k lam v`. -/
theorem existsUnique_halfLinearDirichletEig_of_isHalfLinearDirichletSolOn {p lam a b : ℝ}
    (hp : 1 < p) (hab : a < b) {P q v : ℝ → ℝ} (hP : ContinuousOn P (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hP_pos : ∀ t ∈ Icc a b, 0 < P t)
    (hq_pos : ∀ t ∈ Icc a b, 0 < q t) (hv : IsHalfLinearDirichletSolOn p lam P q a b v)
    (hne : ∃ t ∈ Icc a b, v t ≠ 0) :
    ∃! k : ℕ, 0 < k ∧ lam = halfLinearDirichletEig p P q a b k ∧
      IsHalfLinearDirichletEigenpair p P q a b k lam v := by
  obtain ⟨_, m, hm, _, heig_m⟩ :=
    exists_weightedPruferPhase_nat_of_isHalfLinearDirichletSolOn hp hab hP hq hP_pos hq_pos hv hne
  refine ⟨m, ⟨hm, eq_halfLinearDirichletEig_of_isHalfLinearDirichletEigenpair hp hab hm hP hq
    hP_pos hq_pos heig_m, heig_m⟩, ?_⟩
  rintro k ⟨hk, _, heig_k⟩
  have hcard : k - 1 = m - 1 := heig_k.2.2.2.symm.trans heig_m.2.2.2
  omega

/-- **Full weighted half-linear Dirichlet spectrum:** for $p > 1$, $a < b$, and positive
continuous weights $P, q \in C([a, b])$, the set of parameters `lam` admitting a nontrivial
weighted half-linear Dirichlet solution on $[a, b]$ coincides with
`{ODE.halfLinearDirichletEig p P q a b k | k ≥ 1}`. -/
theorem setOf_exists_isHalfLinearDirichletSolOn_eq {p a b : ℝ} (hp : 1 < p) (hab : a < b)
    {P q : ℝ → ℝ} (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ t ∈ Icc a b, 0 < P t) (hq_pos : ∀ t ∈ Icc a b, 0 < q t) :
    {lam : ℝ | ∃ v, IsHalfLinearDirichletSolOn p lam P q a b v ∧ ∃ t ∈ Icc a b, v t ≠ 0} =
      halfLinearDirichletEig p P q a b '' Ici 1 := by
  ext lam; constructor
  · rintro ⟨v, hv, hne⟩
    obtain ⟨k, ⟨hk, rfl, _⟩, _⟩ :=
      existsUnique_halfLinearDirichletEig_of_isHalfLinearDirichletSolOn hp hab hP hq hP_pos
        hq_pos hv hne
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨v, heig⟩ := halfLinearDirichletEig_spec hp hab hk hP hq hP_pos hq_pos
    exact ⟨v, heig.1, heig.2.1⟩

/-- **Nodal characterization of weighted half-linear Dirichlet eigenfunctions:** for $p > 1$,
$a < b$, $k \ge 1$, and positive continuous weights $P, q \in C([a, b])$, every nontrivial
Dirichlet solution at `ODE.halfLinearDirichletEig p P q a b k` has finitely many interior zeros in
$(a, b)$, with exact count $k - 1$. -/
theorem ncard_zeros_of_isHalfLinearDirichletSolOn_eig {p a b : ℝ} {k : ℕ} (hp : 1 < p)
    (hab : a < b) (hk : 0 < k) {P q v : ℝ → ℝ} (hP : ContinuousOn P (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hP_pos : ∀ t ∈ Icc a b, 0 < P t)
    (hq_pos : ∀ t ∈ Icc a b, 0 < q t)
    (hv : IsHalfLinearDirichletSolOn p (halfLinearDirichletEig p P q a b k) P q a b v)
    (hne : ∃ t ∈ Icc a b, v t ≠ 0) :
    {t ∈ Ioo a b | v t = 0}.Finite ∧ {t ∈ Ioo a b | v t = 0}.ncard = k - 1 := by
  obtain ⟨m, ⟨hm, heq, heig⟩, _⟩ :=
    existsUnique_halfLinearDirichletEig_of_isHalfLinearDirichletSolOn hp hab hP hq hP_pos
      hq_pos hv hne
  have hmk : m = k := by
    rcases lt_trichotomy m k with hlt | rfl | hgt
    · exact absurd heq.symm
        (strictMono_halfLinearDirichletEig hp hab hm hlt hP hq hP_pos hq_pos).ne
    · rfl
    · exact absurd heq (strictMono_halfLinearDirichletEig hp hab hk hgt hP hq hP_pos hq_pos).ne
  exact ⟨heig.2.2.1, hmk ▸ heig.2.2.2⟩

/-- **Exact constant-weight Dirichlet eigenvalues:** for $p > 1$, $a < b$, and $k \ge 1$,
$$\lambda_k(p, 1, 1; a, b) = \left(\frac{k\,\pi_p^{\mathrm{Z}}}{b - a}\right)^p.$$ -/
theorem halfLinearDirichletEig_one {p a b : ℝ} {k : ℕ} (hp : 1 < p) (hab : a < b) (hk : 0 < k) :
    halfLinearDirichletEig p (fun _ ↦ 1) (fun _ ↦ 1) a b k =
      ((k : ℝ) * zhangPiP p / (b - a)) ^ p := by
  have hspec := isHalfLinearWeightSolOn_sinP hp hab k
  let v : ℝ → ℝ := fun t ↦ sinP p (k * piP p * (t - a) / (b - a))
  have hba : 0 < b - a := sub_pos.mpr hab
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let t₀ : ℝ := a + (b - a) / (2 * k)
  have ht₀_icc : t₀ ∈ Icc a b := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp only [t₀]
    refine ⟨by linarith [div_pos hba (by positivity : (0 : ℝ) < 2 * k)], ?_⟩
    have hle : (b - a) / (2 * k) ≤ b - a := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hvt₀ : v t₀ ≠ 0 := by
    dsimp only [v, t₀]
    rw [show (k : ℝ) * piP p * (a + (b - a) / (2 * k) - a) / (b - a) = piP p / 2 by
      field_simp [hba.ne', hk_pos.ne']; ring, sinP_piP_div_two hp]
    exact one_ne_zero
  have hfin : {t ∈ Ioo a b | v t = 0}.Finite := by
    let f : Fin (k - 1) → ℝ := fun m ↦ a + ((m : ℕ) + 1 : ℝ) * (b - a) / k
    refine (Set.finite_range f).subset fun t ⟨ht_ioo, hvt⟩ ↦ ?_
    obtain ⟨m, hm1, hmk, rfl⟩ := (hspec.2.2.2 hk t ht_ioo).mp hvt
    refine ⟨⟨(m - 1).toNat, by omega⟩, ?_⟩
    dsimp only [f]
    have hcast : (((m - 1).toNat : ℝ) + 1) = (m : ℝ) := by
      have h1 : ((m - 1).toNat : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast show ((m - 1).toNat : ℤ) + 1 = m by omega
    rw [hcast]
  have heig : IsHalfLinearDirichletEigenpair p (fun _ ↦ 1) (fun _ ↦ 1) a b k
      (((k : ℝ) * zhangPiP p / (b - a)) ^ p) v :=
    ⟨⟨hspec.1, hspec.2.1, hspec.2.2.1⟩, ⟨t₀, ht₀_icc, hvt₀⟩, hfin,
      ncard_zeros_sinP_eigenfunction hp hab hk⟩
  exact (eq_halfLinearDirichletEig_of_isHalfLinearDirichletEigenpair hp hab hk
    continuousOn_const continuousOn_const (fun _ _ ↦ zero_lt_one)
    (fun _ _ ↦ zero_lt_one) heig).symm

end DirichletSpectrum

/-! ### Section 3: Zhang's Integral Means, Two-Sided Eigenvalue Bounds, and Witnesses -/

section ZhangBounds

/-- Lower truncated integral mean $\int_a^b \min(1, q(t))\,dt$ appearing in Zhang's upper
Dirichlet eigenvalue bound. -/
def zhangMeanNeg (q : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, min 1 (q t)

/-- Definitional unfolding of `ODE.zhangMeanNeg`. -/
theorem zhangMeanNeg_def (q : ℝ → ℝ) (a b : ℝ) :
    zhangMeanNeg q a b = ∫ t in a..b, min 1 (q t) := by
  rw [zhangMeanNeg]

/-- Positivity of `ODE.zhangMeanNeg q a b` when $a < b$ and $q \in C([a, b])$ is strictly
positive on $[a, b]$. -/
theorem zhangMeanNeg_pos {a b : ℝ} (hab : a < b) {q : ℝ → ℝ} (hq : ContinuousOn q (Icc a b))
    (hq_pos : ∀ t ∈ Icc a b, 0 < q t) :
    0 < zhangMeanNeg q a b := by
  have hc : ContinuousOn (fun t ↦ min 1 (q t)) (Icc a b) :=
    (continuous_const.min continuous_id).comp_continuousOn hq
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩ hc
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab.le intervalIntegrable_const
    (hc.intervalIntegrable_of_Icc hab.le) (fun t ht ↦ hmin ht)
  rw [zhangMeanNeg_def]; rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact (mul_pos (sub_pos.mpr hab) (lt_min zero_lt_one (hq_pos t₀ ht₀))).trans_le hmono

/-- Upper truncated integral mean $\int_a^b \max(1, q(t))\,dt$ appearing in Zhang's lower
Dirichlet eigenvalue bound. -/
def zhangMeanPos (q : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, max 1 (q t)

/-- Definitional unfolding of `ODE.zhangMeanPos`. -/
theorem zhangMeanPos_def (q : ℝ → ℝ) (a b : ℝ) :
    zhangMeanPos q a b = ∫ t in a..b, max 1 (q t) := by
  rw [zhangMeanPos]

/-- Positivity of `ODE.zhangMeanPos q a b` when $a < b$ and $q \in C([a, b])$. -/
theorem zhangMeanPos_pos {a b : ℝ} (hab : a < b) {q : ℝ → ℝ} (hq : ContinuousOn q (Icc a b)) :
    0 < zhangMeanPos q a b := by
  have hc : ContinuousOn (fun t ↦ max 1 (q t)) (Icc a b) :=
    (continuous_const.max continuous_id).comp_continuousOn hq
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab.le intervalIntegrable_const
    (hc.intervalIntegrable_of_Icc hab.le) (fun _ _ ↦ le_max_left 1 _)
  rw [zhangMeanPos_def]; rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
  exact (sub_pos.mpr hab).trans_le hmono

/-- **Zhang's two-sided Dirichlet eigenvalue estimate:** for $p > 1$, $a < b$, $k \ge 1$, and
positive continuous weight $q \in C([a, b])$ ($P \equiv 1$),
$$\left(\frac{k\,\pi_p^{\mathrm{Z}}}{\int_a^b \max(1, q(t))\,dt}\right)^p
  \le \lambda_k(p, 1, q; a, b) \le
  \left(\frac{k\,\pi_p^{\mathrm{Z}}}{\int_a^b \min(1, q(t))\,dt}\right)^p.$$ -/
theorem zhang_bounds_halfLinearDirichletEig {p a b : ℝ} {k : ℕ} (hp : 1 < p) (hab : a < b)
    (hk : 0 < k) {q : ℝ → ℝ} (hq : ContinuousOn q (Icc a b))
    (hq_pos : ∀ t ∈ Icc a b, 0 < q t) :
    ((k : ℝ) * zhangPiP p / zhangMeanPos q a b) ^ p ≤
      halfLinearDirichletEig p (fun _ ↦ 1) q a b k ∧
      halfLinearDirichletEig p (fun _ ↦ 1) q a b k ≤
        ((k : ℝ) * zhangPiP p / zhangMeanNeg q a b) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hT : 0 < piP p := piP_pos hp
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨v, heig⟩ := halfLinearDirichletEig_spec hp hab hk continuousOn_const hq
    (fun _ _ ↦ zero_lt_one) hq_pos
  obtain ⟨hlam, hψ⟩ := weightedPruferPhase_end_eq_of_eigenpair hp hab hk continuousOn_const hq
    (fun _ _ ↦ zero_lt_one) hq_pos heig
  let α : ℝ := (halfLinearDirichletEig p (fun _ ↦ 1) q a b k / (p - 1)) ^ (1 / p)
  have hα_pos : 0 < α := rpow_pos_of_pos (div_pos hlam hp1) _
  let ψ : ℝ → ℝ := weightedPruferPhase p α (fun _ ↦ 1) q a b
  have hψc : ContinuousOn ψ (Icc a b) :=
    continuousOn_weightedPruferPhase (α := α) hp hab.le continuousOn_const hq
      (fun _ _ ↦ zero_lt_one)
  let g : ℝ → ℝ := fun t ↦ weightedPruferRhs p α (fun _ ↦ 1) q t (ψ t)
  have hg_c : ContinuousOn g (Icc a b) :=
    continuousOn_weightedPruferRhs_comp hp continuousOn_const hq (fun _ _ ↦ one_ne_zero) hψc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hψc
    (fun t ht ↦ (hasDerivWithinAt_weightedPruferPhase (α := α) hp hab.le continuousOn_const hq
      (fun _ _ ↦ zero_lt_one) (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hg_c.intervalIntegrable_of_Icc hab.le)
  dsimp only [ψ] at hftc
  rw [weightedPruferPhase_left, sub_zero] at hftc
  have hmin_c : ContinuousOn (fun t ↦ α * min 1 (q t)) (Icc a b) :=
    continuousOn_const.mul ((continuous_const.min continuous_id).comp_continuousOn hq)
  have hmax_c : ContinuousOn (fun t ↦ α * max 1 (q t)) (Icc a b) :=
    continuousOn_const.mul ((continuous_const.max continuous_id).comp_continuousOn hq)
  have hpt_bounds : ∀ t ∈ Icc a b,
      α * min 1 (q t) ≤ g t ∧ g t ≤ α * max 1 (q t) := by
    intro t _
    dsimp only [g]
    rw [weightedPruferRhs_def, Real.one_rpow, one_mul]
    have hcos_nn : 0 ≤ |cosP p (ψ t)| ^ p := rpow_nonneg (abs_nonneg _) _
    have hsin_nn : 0 ≤ |sinP p (ψ t)| ^ p := rpow_nonneg (abs_nonneg _) _
    have hpyth : |sinP p (ψ t)| ^ p + |cosP p (ψ t)| ^ p = 1 :=
      abs_sinP_rpow_add_abs_cosP_rpow hp (ψ t)
    refine ⟨mul_le_mul_of_nonneg_left ?_ hα_pos.le, mul_le_mul_of_nonneg_left ?_ hα_pos.le⟩
    · calc min 1 (q t) = min 1 (q t) * |cosP p (ψ t)| ^ p + min 1 (q t) * |sinP p (ψ t)| ^ p := by
            rw [← mul_add, add_comm, hpyth, mul_one]
        _ ≤ |cosP p (ψ t)| ^ p + q t * |sinP p (ψ t)| ^ p := by
            linarith [mul_le_mul_of_nonneg_right (min_le_left 1 (q t)) hcos_nn,
              mul_le_mul_of_nonneg_right (min_le_right 1 (q t)) hsin_nn]
    · calc |cosP p (ψ t)| ^ p + q t * |sinP p (ψ t)| ^ p
          ≤ max 1 (q t) * |cosP p (ψ t)| ^ p + max 1 (q t) * |sinP p (ψ t)| ^ p := by
            linarith [mul_le_mul_of_nonneg_right (le_max_left 1 (q t)) hcos_nn,
              mul_le_mul_of_nonneg_right (le_max_right 1 (q t)) hsin_nn]
        _ = max 1 (q t) := by rw [← mul_add, add_comm, hpyth, mul_one]
  have hint_lo := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (hmin_c.intervalIntegrable_of_Icc hab.le) (hg_c.intervalIntegrable_of_Icc hab.le)
    (fun t ht ↦ (hpt_bounds t ht).1)
  have hint_hi := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (hg_c.intervalIntegrable_of_Icc hab.le) (hmax_c.intervalIntegrable_of_Icc hab.le)
    (fun t ht ↦ (hpt_bounds t ht).2)
  rw [intervalIntegral.integral_const_mul, ← zhangMeanNeg_def] at hint_lo
  rw [intervalIntegral.integral_const_mul, ← zhangMeanPos_def] at hint_hi
  have hψ_eq : ∫ t in a..b, g t = (k : ℝ) * piP p := hftc.trans hψ
  rw [hψ_eq] at hint_lo hint_hi
  have hneg_pos : 0 < zhangMeanNeg q a b := zhangMeanNeg_pos hab hq hq_pos
  have hpos_pos : 0 < zhangMeanPos q a b := zhangMeanPos_pos hab hq
  have hα_ge : (k : ℝ) * piP p / zhangMeanPos q a b ≤ α :=
    (div_le_iff₀ hpos_pos).mpr (by linarith)
  have hα_le : α ≤ (k : ℝ) * piP p / zhangMeanNeg q a b :=
    (le_div_iff₀ hneg_pos).mpr (by linarith)
  have hlam_eq : (p - 1) * α ^ p = halfLinearDirichletEig p (fun _ ↦ 1) q a b k := by
    dsimp only [α]
    rw [← rpow_mul (div_pos hlam hp1).le, one_div_mul_cancel hp0.ne', rpow_one,
      mul_div_cancel₀ _ hp1.ne']
  have hconv : ∀ {M : ℝ}, 0 < M →
      (p - 1) * ((k : ℝ) * piP p / M) ^ p = ((k : ℝ) * zhangPiP p / M) ^ p := fun hM ↦ by
    rw [div_rpow (mul_nonneg hk_pos.le hT.le) hM.le, ← mul_div_assoc,
      rpow_p_mul_sub_one_piP hp hk_pos.le,
      ← div_rpow (mul_nonneg hk_pos.le (zhangPiP_pos hp).le) hM.le]
  have h_lo_mul := mul_le_mul_of_nonneg_left
    (rpow_le_rpow (div_nonneg (mul_nonneg hk_pos.le hT.le) hpos_pos.le) hα_ge hp0.le) hp1.le
  have h_hi_mul := mul_le_mul_of_nonneg_left
    (rpow_le_rpow hα_pos.le hα_le hp0.le) hp1.le
  rw [hlam_eq, hconv hpos_pos] at h_lo_mul
  rw [hlam_eq, hconv hneg_pos] at h_hi_mul
  exact ⟨h_lo_mul, h_hi_mul⟩

/-- Zhang's lower bound for `ODE.halfLinearDirichletEig p (fun _ ↦ 1) q a b k`. -/
theorem le_halfLinearDirichletEig_zhang {p a b : ℝ} {k : ℕ} (hp : 1 < p) (hab : a < b)
    (hk : 0 < k) {q : ℝ → ℝ} (hq : ContinuousOn q (Icc a b))
    (hq_pos : ∀ t ∈ Icc a b, 0 < q t) :
    ((k : ℝ) * zhangPiP p / zhangMeanPos q a b) ^ p ≤
      halfLinearDirichletEig p (fun _ ↦ 1) q a b k :=
  (zhang_bounds_halfLinearDirichletEig hp hab hk hq hq_pos).1

/-- Zhang's upper bound for `ODE.halfLinearDirichletEig p (fun _ ↦ 1) q a b k`. -/
theorem halfLinearDirichletEig_le_zhang {p a b : ℝ} {k : ℕ} (hp : 1 < p) (hab : a < b)
    (hk : 0 < k) {q : ℝ → ℝ} (hq : ContinuousOn q (Icc a b))
    (hq_pos : ∀ t ∈ Icc a b, 0 < q t) :
    halfLinearDirichletEig p (fun _ ↦ 1) q a b k ≤
      ((k : ℝ) * zhangPiP p / zhangMeanNeg q a b) ^ p :=
  (zhang_bounds_halfLinearDirichletEig hp hab hk hq hq_pos).2

/-- Positive non-vacuity witness: on $[0, 1]$ with $p = 3$, $P \equiv 1$, and $q(t) = 1 + t > 0$,
`ODE.halfLinearDirichletEig` produces a genuine fundamental eigenpair satisfying Zhang's
two-sided bounds $(\pi_3^{\mathrm{Z}} / (3/2))^3 \le \lambda_1 \le (\pi_3^{\mathrm{Z}})^3$. -/
theorem exists_isHalfLinearDirichletEigenpair_witness :
    let q : ℝ → ℝ := fun t ↦ 1 + t
    let lam₁ : ℝ := halfLinearDirichletEig 3 (fun _ ↦ 1) q 0 1 1
    (∃ v : ℝ → ℝ, IsHalfLinearDirichletEigenpair 3 (fun _ ↦ 1) q 0 1 1 lam₁ v) ∧
      (zhangPiP 3 / (3 / 2)) ^ (3 : ℝ) ≤ lam₁ ∧ lam₁ ≤ (zhangPiP 3) ^ (3 : ℝ) := by
  intro q lam₁
  have hp : (1 : ℝ) < 3 := by norm_num
  have hab : (0 : ℝ) < 1 := zero_lt_one
  have hqc : ContinuousOn q (Icc 0 1) := (continuous_const.add continuous_id).continuousOn
  have hq_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < q t := fun t ht ↦ by dsimp only [q]; linarith [ht.1]
  have hspec := halfLinearDirichletEig_spec hp hab Nat.zero_lt_one continuousOn_const hqc
    (fun _ _ ↦ zero_lt_one) hq_pos
  have hzb := zhang_bounds_halfLinearDirichletEig hp hab Nat.zero_lt_one hqc hq_pos
  have hmean_neg : zhangMeanNeg q 0 1 = 1 := by
    rw [zhangMeanNeg_def]
    have heq : EqOn (fun t ↦ min 1 (q t)) (fun _ ↦ (1 : ℝ)) (Icc 0 1) := fun t ht ↦
      min_eq_left (by dsimp only [q]; linarith [ht.1])
    rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le hab.le]),
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hmean_pos : zhangMeanPos q 0 1 = 3 / 2 := by
    rw [zhangMeanPos_def]
    have heq : EqOn (fun t ↦ max 1 (q t)) q (Icc 0 1) := fun t ht ↦
      max_eq_right (by dsimp only [q]; linarith [ht.1])
    rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le hab.le])]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x + x * x / 2)
      (fun x _ ↦ by
        have hd := (hasDerivAt_id x).add (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2)
        convert hd using 1
        · ext y; simp
        · dsimp only [q]; simp)
      (hqc.intervalIntegrable_of_Icc hab.le)
    simpa [q] using hftc.trans (by norm_num)
  simp only [Nat.cast_one, one_mul, hmean_neg, hmean_pos, div_one] at hzb
  exact ⟨hspec, hzb.1, hzb.2⟩

/-- Negative witness: the constant function $1$ is not a Dirichlet eigenpair on $[0, 1]$, and no
eigenpair can exist with eigenvalue $\lambda \le 0$. -/
theorem not_isHalfLinearDirichletEigenpair_witness :
    ¬ IsHalfLinearDirichletEigenpair 2 (fun _ ↦ 1) (fun _ ↦ 1) 0 1 1 1 (fun _ ↦ 1) ∧
    ∀ (lam : ℝ) (v : ℝ → ℝ), lam ≤ 0 →
      ¬ IsHalfLinearDirichletEigenpair 2 (fun _ ↦ 1) (fun _ ↦ 1) 0 1 1 lam v := by
  refine ⟨fun h ↦ by have h0 := h.1.2.1; norm_num at h0, fun lam v hlam h ↦ ?_⟩
  have hpos := pos_of_isHalfLinearWeightSolOn_dirichlet one_lt_two zero_lt_one
    continuousOn_const continuousOn_const (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
    h.1.1 h.1.2.1 h.1.2.2 h.2.1
  linarith

end ZhangBounds

end ODE
