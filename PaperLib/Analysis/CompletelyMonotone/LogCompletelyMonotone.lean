/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CompletelyMonotone.GeneralizedStieltjes

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.Analysis.CompletelyMonotone.Composition
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Holomorphic
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Pick
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Logarithmically Completely Monotone and Horn–Bernstein Functions

This module formalizes logarithmically completely monotone functions ($\mathcal{LCM}$) on
$(0, \infty)$ and Horn–Bernstein functions ($\mathcal{HBF}$) on $[0, \infty)$. A positive smooth
function $f$ on $(0, \infty)$ is logarithmically completely monotone if its logarithmic derivative
$-f' / f = -(\log f)'$ is completely monotone on $(0, \infty)$; a continuous nonnegative function
on $[0, \infty)$, smooth on $(0, \infty)$, is a Horn–Bernstein function if it is either constant on
$[0, \infty)$ or has derivative in $\mathcal{LCM}$.

We establish algebraic and power closure properties of $\mathcal{LCM}$ and $\mathcal{HBF}$, prove
the inclusions $\mathcal{LCM} \subseteq \mathcal{CM}$ and $\mathcal{HBF} \subseteq \mathcal{BF}$,
prove that every nonvanishing Stieltjes function is logarithmically completely monotone via the
slit-plane Pick characterization of complete Bernstein functions, prove that any holomorphic
extension of an $\mathcal{LCM}$ function to the open right half-plane $\{z \in \mathbb{C} \mid
\mathrm{Re}\, z > 0\}$ is zero-free there, and construct an explicit function in
$\mathcal{S}_3 \setminus \mathcal{LCM}$.

## Main declarations

* `CompletelyMonotone.IsLogCompletelyMonotone`, `CompletelyMonotone.IsHornBernsteinFunction`:
  predicates for logarithmically completely monotone functions on $(0, \infty)$ and
  Horn–Bernstein functions on $[0, \infty)$.
* `CompletelyMonotone.IsLogCompletelyMonotone.mul`,
  `CompletelyMonotone.IsLogCompletelyMonotone.rpow_const`,
  `CompletelyMonotone.IsLogCompletelyMonotone.smul`,
  `CompletelyMonotone.isLogCompletelyMonotone_const`,
  `CompletelyMonotone.isLogCompletelyMonotone_exp_neg_mul`,
  `CompletelyMonotone.isLogCompletelyMonotone_inv_add_rpow`,
  `CompletelyMonotone.IsLogCompletelyMonotone.isCompletelyMonotoneOnIoi`: closure properties,
  basic examples, and the inclusion $\mathcal{LCM} \subseteq \mathcal{CM}$.
* `CompletelyMonotone.IsHornBernsteinFunction.isBernsteinFunction`,
  `CompletelyMonotone.IsHornBernsteinFunction.smul`,
  `CompletelyMonotone.isHornBernsteinFunction_const`,
  `CompletelyMonotone.isHornBernsteinFunction_id`,
  `CompletelyMonotone.isHornBernsteinFunction_log_one_add`: basic API and examples for
  $\mathcal{HBF}$ and $\mathcal{HBF} \subseteq \mathcal{BF}$.
* `TauCeti.IsStieltjesFunction.isLogCompletelyMonotone`: every Stieltjes function not vanishing on
  $(0, \infty)$ is logarithmically completely monotone.
* `CompletelyMonotone.IsLogCompletelyMonotone.ne_zero_of_analyticOnNhd_re_pos`: every holomorphic
  extension of an $\mathcal{LCM}$ function to $\{\mathrm{Re}\, z > 0\}$ is zero-free there.
* `CompletelyMonotone.exists_isGenStieltjesFunction_three_and_not_isLogCompletelyMonotone`: explicit
  witness $f(t) = (t + 1)^{-3} + 64 (t + 20)^{-3} \in \mathcal{S}_3 \setminus \mathcal{LCM}$.

## References

* Christian Berg, *A complete Bernstein function related to the fractal dimension of Pascal's
  pyramid modulo a prime*, arXiv:2402.08378 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal
open TauCeti

namespace CompletelyMonotone

/-! ### Logarithmically completely monotone functions -/

/-- A function $f \colon \mathbb{R} \to \mathbb{R}$ is **logarithmically completely monotone** on
$(0, \infty)$ if $f(t) > 0$ for all $t > 0$, $f \in C^\infty((0, \infty))$, and
$t \mapsto -f'(t) / f(t)$ is completely monotone on $(0, \infty)$. -/
def IsLogCompletelyMonotone (f : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → 0 < f t) ∧ ContDiffOn ℝ ∞ f (Ioi 0) ∧
    IsCompletelyMonotoneOnIoi (fun t ↦ -(deriv f t) / f t)

/-- Definitional unfolding of `IsLogCompletelyMonotone`. -/
theorem isLogCompletelyMonotone_def (f : ℝ → ℝ) :
    IsLogCompletelyMonotone f ↔
      (∀ t : ℝ, 0 < t → 0 < f t) ∧ ContDiffOn ℝ ∞ f (Ioi 0) ∧
        IsCompletelyMonotoneOnIoi (fun t ↦ -(deriv f t) / f t) := by rfl

@[simp, grind =]
theorem isLogCompletelyMonotone_iff {f : ℝ → ℝ} :
    IsLogCompletelyMonotone f ↔
      (∀ t : ℝ, 0 < t → 0 < f t) ∧ ContDiffOn ℝ ∞ f (Ioi 0) ∧
        IsCompletelyMonotoneOnIoi (fun t ↦ -(deriv f t) / f t) := by rfl

namespace IsLogCompletelyMonotone

variable {f g : ℝ → ℝ}

/-- A logarithmically completely monotone function is strictly positive on $(0, \infty)$. -/
@[grind =>]
theorem pos (hf : IsLogCompletelyMonotone f) {t : ℝ} (ht : 0 < t) : 0 < f t := hf.1 t ht

/-- A logarithmically completely monotone function is smooth on $(0, \infty)$. -/
@[grind →]
theorem contDiffOn (hf : IsLogCompletelyMonotone f) : ContDiffOn ℝ ∞ f (Ioi 0) := hf.2.1

/-- The negated logarithmic derivative $-f' / f$ of an $\mathcal{LCM}$ function is completely
monotone on $(0, \infty)$. -/
theorem neg_deriv_div_isCompletelyMonotoneOnIoi (hf : IsLogCompletelyMonotone f) :
    IsCompletelyMonotoneOnIoi (fun t ↦ -(deriv f t) / f t) := hf.2.2

/-- Logarithmic complete monotonicity depends only on values on $(0, \infty)$. -/
theorem congr (hf : IsLogCompletelyMonotone f) (hfg : EqOn g f (Ioi 0)) :
    IsLogCompletelyMonotone g := by
  refine ⟨fun t ht ↦ (hfg ht).symm ▸ hf.pos ht, hf.contDiffOn.congr hfg, ?_⟩
  refine hf.neg_deriv_div_isCompletelyMonotoneOnIoi.congr fun t ht ↦ ?_
  have hderiv : deriv g t = deriv f t :=
    (hfg.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht)).deriv_eq
  dsimp only
  rw [hderiv, hfg ht]

/-- Positive scalar multiples of logarithmically completely monotone functions are logarithmically
completely monotone. -/
theorem smul (hf : IsLogCompletelyMonotone f) {c : ℝ} (hc : 0 < c) :
    IsLogCompletelyMonotone (c • f) := by
  refine ⟨fun t ht ↦ mul_pos hc (hf.pos ht), hf.contDiffOn.const_smul c, ?_⟩
  refine hf.neg_deriv_div_isCompletelyMonotoneOnIoi.congr fun t ht ↦ ?_
  have hdf : DifferentiableAt ℝ f t :=
    (hf.contDiffOn.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  simp only [Pi.smul_apply, deriv_const_smul c hdf, smul_eq_mul]
  field_simp [hc.ne', (hf.pos ht).ne']

/-- Pointwise products of logarithmically completely monotone functions are logarithmically
completely monotone. -/
theorem mul (hf : IsLogCompletelyMonotone f) (hg : IsLogCompletelyMonotone g) :
    IsLogCompletelyMonotone (f * g) := by
  refine ⟨fun t ht ↦ mul_pos (hf.pos ht) (hg.pos ht), hf.contDiffOn.mul hg.contDiffOn, ?_⟩
  refine (hf.neg_deriv_div_isCompletelyMonotoneOnIoi.add
    hg.neg_deriv_div_isCompletelyMonotoneOnIoi).congr fun t ht ↦ ?_
  have hdf : DifferentiableAt ℝ f t :=
    (hf.contDiffOn.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hdg : DifferentiableAt ℝ g t :=
    (hg.contDiffOn.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  simp only [Pi.mul_apply, Pi.add_apply]
  have hd : deriv (f * g) t = deriv f t * g t + f t * deriv g t := deriv_mul hdf hdg
  rw [hd]
  field_simp [(hf.pos ht).ne', (hg.pos ht).ne']
  ring

/-- Nonnegative real powers $t \mapsto f(t)^p$ ($p \ge 0$) of a logarithmically completely monotone
function are logarithmically completely monotone. -/
theorem rpow_const (hf : IsLogCompletelyMonotone f) {p : ℝ} (hp : 0 ≤ p) :
    IsLogCompletelyMonotone (fun t ↦ f t ^ p) := by
  refine ⟨fun t ht ↦ Real.rpow_pos_of_pos (hf.pos ht) p, ?_, ?_⟩
  · intro t ht
    exact ((hf.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds ht)).rpow_const_of_ne
      (hf.pos ht).ne').contDiffWithinAt
  · refine (hf.neg_deriv_div_isCompletelyMonotoneOnIoi.smul hp).congr fun t ht ↦ ?_
    have hdf : HasDerivAt f (deriv f t) t :=
      ((hf.contDiffOn.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds ht)).hasDerivAt
    have hdrpow : HasDerivAt (fun u ↦ f u ^ p) (deriv f t * p * f t ^ (p - 1)) t :=
      hdf.rpow_const (Or.inl (hf.pos ht).ne')
    have hsplit : f t ^ p = f t ^ (p - 1) * f t := by
      simpa using Real.rpow_add_one (hf.pos ht).ne' (p - 1)
    dsimp only
    rw [hdrpow.deriv, Pi.smul_apply, smul_eq_mul, hsplit]
    have hne1 : f t ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos (hf.pos ht) _).ne'
    field_simp [hne1, (hf.pos ht).ne']

/-- **Every logarithmically completely monotone function is completely monotone on $(0, \infty)$.**
For each $c > 0$, $\psi_c(s) = \log f(c) - \log f(s + c)$ is a Bernstein function on $[0, \infty)$,
so $s \mapsto f(s + c) = f(c) e^{-\psi_c(s)}$ is completely monotone on $(0, \infty)$. -/
theorem isCompletelyMonotoneOnIoi (hf : IsLogCompletelyMonotone f) :
    IsCompletelyMonotoneOnIoi f := by
  refine isCompletelyMonotoneOnIoi_of_forall_comp_add_const fun c hc ↦ ?_
  let ψ : ℝ → ℝ := fun s ↦ Real.log (f c) - Real.log (f (s + c))
  have hmaps_Ici : MapsTo (fun s : ℝ ↦ s + c) (Ici 0) (Ioi 0) := fun s hs ↦
    mem_Ioi.mpr (by linarith [mem_Ici.mp hs])
  have hψ_smooth_Ici : ContDiffOn ℝ ∞ ψ (Ici 0) := by
    intro s hs
    have hsc : 0 < s + c := hmaps_Ici hs
    have hf_at : ContDiffAt ℝ ∞ (fun u : ℝ ↦ f (u + c)) s :=
      (hf.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds hsc)).comp s (by fun_prop)
    exact (contDiffAt_const.sub (hf_at.log (hf.pos hsc).ne')).contDiffWithinAt
  have hψ_deriv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt ψ (-(deriv f (s + c)) / f (s + c)) s := fun s hs ↦ by
    have hsc : 0 < s + c := by linarith
    have hdf : HasDerivAt f (deriv f (s + c)) (s + c) :=
      ((hf.contDiffOn.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds hsc)).hasDerivAt
    have hshift : HasDerivAt (fun u : ℝ ↦ f (u + c)) (deriv f (s + c)) s := by
      simpa [Function.comp_def] using hdf.comp s ((hasDerivAt_id s).add_const c)
    refine ((hasDerivAt_const s (Real.log (f c))).sub
      (hshift.log (hf.pos hsc).ne')).congr_deriv ?_
    ring
  have hψ_cm_deriv : IsCompletelyMonotoneOnIoi (deriv ψ) := by
    have hshift_cm :=
      (hf.neg_deriv_div_isCompletelyMonotoneOnIoi.isCompletelyMonotone_comp_add_const
        hc).isCompletelyMonotoneOnIoi
    exact hshift_cm.congr fun s hs ↦ (hψ_deriv s (mem_Ioi.mp hs).le).deriv
  have hψ_mono : MonotoneOn ψ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hψ_smooth_Ici.continuousOn
      ((hψ_smooth_Ici.differentiableOn (by simp)).mono interior_subset) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    exact hψ_cm_deriv.nonneg hs
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ_bf : IsBernsteinFunction ψ :=
    isBernsteinFunction_iff.mpr
      ⟨hψ_smooth_Ici.continuousOn, hψ_smooth_Ici.mono Ioi_subset_Ici_self,
        fun s hs ↦ hψ0 ▸ hψ_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs, hψ_cm_deriv⟩
  have hexp_cm : IsCompletelyMonotoneOnIoi (fun s ↦ Real.exp (-1 * ψ s)) :=
    (hψ_bf.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul zero_le_one).isCompletelyMonotoneOnIoi
  refine (hexp_cm.smul (hf.pos hc).le).congr fun s hs ↦ ?_
  have hsc : 0 < s + c := by linarith [mem_Ioi.mp hs]
  simp only [Pi.smul_apply, smul_eq_mul, ψ]
  have harg : -1 * (Real.log (f c) - Real.log (f (s + c))) =
      Real.log (f (s + c)) - Real.log (f c) := by ring
  rw [harg, Real.exp_sub, Real.exp_log (hf.pos hsc), Real.exp_log (hf.pos hc),
    mul_div_cancel₀ _ (hf.pos hc).ne']

end IsLogCompletelyMonotone

/-- Every strictly positive constant is logarithmically completely monotone. -/
theorem isLogCompletelyMonotone_const {c : ℝ} (hc : 0 < c) :
    IsLogCompletelyMonotone (fun _ ↦ c) := by
  refine ⟨fun _ _ ↦ hc, contDiffOn_const, ?_⟩
  refine (isCompletelyMonotone_const le_rfl).isCompletelyMonotoneOnIoi.congr fun _ _ ↦ ?_
  simp

/-- For $a \ge 0$, the decaying exponential $t \mapsto e^{-a t}$ is logarithmically completely
monotone. -/
theorem isLogCompletelyMonotone_exp_neg_mul {a : ℝ} (ha : 0 ≤ a) :
    IsLogCompletelyMonotone (fun t ↦ Real.exp (-a * t)) := by
  refine ⟨fun _ _ ↦ Real.exp_pos _, by fun_prop, ?_⟩
  refine (isCompletelyMonotone_const ha).isCompletelyMonotoneOnIoi.congr fun t _ ↦ ?_
  have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * u)) (-a * Real.exp (-a * t)) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ -a * u) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    exact hlin.exp.congr_deriv (by ring)
  dsimp only
  rw [hd.deriv]
  field_simp [(Real.exp_pos (-a * t)).ne']

/-- For $\lambda \ge 0$ and $x \ge 0$, the shifted negative power $t \mapsto ((t + x)^\lambda)^{-1}$
is logarithmically completely monotone. -/
theorem isLogCompletelyMonotone_inv_add_rpow {lam x : ℝ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    IsLogCompletelyMonotone (fun t ↦ ((t + x) ^ lam)⁻¹) := by
  refine ⟨fun t ht ↦ inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) lam), ?_, ?_⟩
  · intro t ht
    have htx : t + x ≠ 0 := (add_pos_of_pos_of_nonneg ht hx).ne'
    exact (((contDiffAt_id.add contDiffAt_const).rpow_const_of_ne htx).inv
      (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg ht hx) lam).ne').contDiffWithinAt
  · refine ((isStieltjesFunction_inv_const_add hx).isCompletelyMonotoneOnIoi.smul hlam).congr
      fun t ht ↦ ?_
    have htx : 0 < t + x := add_pos_of_pos_of_nonneg ht hx
    have hlin : HasDerivAt (fun u : ℝ ↦ u + x) 1 t := by
      simpa using (hasDerivAt_id t).add_const x
    have hdrpow : HasDerivAt (fun u : ℝ ↦ (u + x) ^ (-lam))
        (-lam * (t + x) ^ (-lam - 1)) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := -lam) (Or.inl htx.ne')).comp t hlin
    have hcongr_f : (fun u : ℝ ↦ ((u + x) ^ lam)⁻¹) =ᶠ[𝓝 t] fun u ↦ (u + x) ^ (-lam) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
      exact (Real.rpow_neg (add_pos_of_pos_of_nonneg hu hx).le lam).symm
    dsimp only
    rw [hcongr_f.deriv_eq, hdrpow.deriv, ← Real.rpow_neg htx.le, Pi.smul_apply, smul_eq_mul]
    have hsplit : (t + x) ^ (-lam) = (t + x) ^ (-lam - 1) * (t + x) := by
      simpa using Real.rpow_add_one htx.ne' (-lam - 1)
    rw [hsplit, add_comm x t]
    have hne : (t + x) ^ (-lam - 1) ≠ 0 := (Real.rpow_pos_of_pos htx _).ne'
    field_simp [hne, htx.ne']

/-! ### Horn–Bernstein functions -/

/-- A function $f \colon \mathbb{R} \to \mathbb{R}$ is a **Horn–Bernstein function** if it is
continuous and nonnegative on $[0, \infty)$, smooth on $(0, \infty)$, and either constant on
$[0, \infty)$ or has logarithmically completely monotone derivative on $(0, \infty)$. -/
@[expose] def IsHornBernsteinFunction (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ ContDiffOn ℝ ∞ f (Ioi 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ f t) ∧
    ((∃ c : ℝ, EqOn f (fun _ ↦ c) (Ici 0)) ∨ IsLogCompletelyMonotone (deriv f))

/-- Definitional unfolding of `IsHornBernsteinFunction`. -/
theorem isHornBernsteinFunction_def (f : ℝ → ℝ) :
    IsHornBernsteinFunction f ↔
      ContinuousOn f (Ici 0) ∧ ContDiffOn ℝ ∞ f (Ioi 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ f t) ∧
        ((∃ c : ℝ, EqOn f (fun _ ↦ c) (Ici 0)) ∨ IsLogCompletelyMonotone (deriv f)) := by rfl

@[simp, grind =]
theorem isHornBernsteinFunction_iff {f : ℝ → ℝ} :
    IsHornBernsteinFunction f ↔
      ContinuousOn f (Ici 0) ∧ ContDiffOn ℝ ∞ f (Ioi 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ f t) ∧
        ((∃ c : ℝ, EqOn f (fun _ ↦ c) (Ici 0)) ∨ IsLogCompletelyMonotone (deriv f)) := by rfl

namespace IsHornBernsteinFunction

variable {f g : ℝ → ℝ}

/-- Every Horn–Bernstein function is a Bernstein function ($\mathcal{HBF} \subseteq \mathcal{BF}$).
-/
@[grind =>]
theorem isBernsteinFunction (hf : IsHornBernsteinFunction f) : IsBernsteinFunction f := by
  obtain ⟨hcont, hsmooth, hnn, hcases⟩ := hf
  rcases hcases with ⟨c, hc⟩ | hlcm
  · have hc0 : 0 ≤ c := by
      have h0 := hc (mem_Ici.mpr le_rfl)
      dsimp only at h0
      linarith [hnn 0 le_rfl]
    exact (isBernsteinFunction_const hc0).congr hc
  · exact isBernsteinFunction_iff.mpr ⟨hcont, hsmooth, hnn, hlcm.isCompletelyMonotoneOnIoi⟩

/-- Being a Horn–Bernstein function depends only on values on $[0, \infty)$. -/
theorem congr (hf : IsHornBernsteinFunction f) (hfg : EqOn g f (Ici 0)) :
    IsHornBernsteinFunction g := by
  obtain ⟨hcont, hsmooth, hnn, hcases⟩ := hf
  have hIoi : EqOn g f (Ioi 0) := hfg.mono Ioi_subset_Ici_self
  refine ⟨hcont.congr hfg, hsmooth.congr hIoi, fun t ht ↦ hfg ht ▸ hnn t ht, ?_⟩
  rcases hcases with ⟨c, hc⟩ | hlcm
  · exact Or.inl ⟨c, hfg.trans hc⟩
  · refine Or.inr (hlcm.congr fun t ht ↦ ?_)
    exact (hIoi.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht)).deriv_eq

/-- Horn–Bernstein functions are closed under nonnegative scalar multiplication. -/
theorem smul (hf : IsHornBernsteinFunction f) {r : ℝ} (hr : 0 ≤ r) :
    IsHornBernsteinFunction (r • f) := by
  obtain ⟨hcont, hsmooth, hnn, hcases⟩ := hf
  refine ⟨hcont.const_smul r, hsmooth.const_smul r,
    fun t ht ↦ mul_nonneg hr (hnn t ht), ?_⟩
  rcases hr.eq_or_lt with rfl | hr_pos
  · exact Or.inl ⟨0, fun _ _ ↦ by simp⟩
  · rcases hcases with ⟨c, hc⟩ | hlcm
    · exact Or.inl ⟨r * c, fun t ht ↦ by simp [hc ht]⟩
    · refine Or.inr ((hlcm.smul hr_pos).congr fun t ht ↦ ?_)
      have hdf : DifferentiableAt ℝ f t :=
        (hsmooth.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
      simp [deriv_const_smul r hdf]

end IsHornBernsteinFunction

/-- Nonnegative constants are Horn–Bernstein functions. -/
theorem isHornBernsteinFunction_const {c : ℝ} (hc : 0 ≤ c) :
    IsHornBernsteinFunction (fun _ ↦ c) :=
  ⟨continuousOn_const, contDiffOn_const, fun _ _ ↦ hc, Or.inl ⟨c, fun _ _ ↦ rfl⟩⟩

/-- The identity function $t \mapsto t$ is a Horn–Bernstein function. -/
theorem isHornBernsteinFunction_id : IsHornBernsteinFunction (fun t ↦ t) := by
  refine ⟨continuousOn_id, contDiffOn_id, fun _ ht ↦ ht, Or.inr ?_⟩
  exact (isLogCompletelyMonotone_const one_pos).congr fun t _ ↦ congrFun deriv_id'' t

/-- The logarithmic function $t \mapsto \log(1 + t)$ is a Horn–Bernstein function. -/
theorem isHornBernsteinFunction_log_one_add :
    IsHornBernsteinFunction (fun t ↦ Real.log (1 + t)) := by
  refine ⟨?_, ?_, fun t ht ↦ Real.log_nonneg (by linarith), Or.inr ?_⟩
  · intro t ht
    exact (((continuous_const.add continuous_id).continuousAt).log
      (by dsimp only [Pi.add_apply, id_eq]; linarith [mem_Ici.mp ht])).continuousWithinAt
  · intro t ht
    exact ((contDiffAt_const.add contDiffAt_id).log
      (by dsimp only [Pi.add_apply, id_eq]; linarith [mem_Ioi.mp ht])).contDiffWithinAt
  · refine (isLogCompletelyMonotone_inv_add_rpow zero_le_one zero_le_one).congr fun t ht ↦ ?_
    have hd : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + t)) t := by
      simpa [Function.comp_def] using
        ((hasDerivAt_id t).const_add 1).log (by dsimp only [id_eq]; linarith [mem_Ioi.mp ht])
    dsimp only
    rw [hd.deriv, Real.rpow_one, one_div, add_comm]

/-! ### Nonvanishing Stieltjes functions are logarithmically completely monotone -/

private lemma stieltjesExtension_mem_slitPlane_of_representsStieltjes {μ : Measure ℝ≥0}
    {a b : ℝ≥0} {f : ℝ → ℝ} (hrep : RepresentsStieltjes μ a b f)
    (hdata : ¬ (a = 0 ∧ b = 0 ∧ μ = 0)) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    stieltjesExtension μ a b z ∈ Complex.slitPlane := by
  have hμ := hrep.integrable_weight
  rcases eq_or_ne (stieltjesExtension μ a b z).im 0 with him0 | him_ne
  · refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    rcases eq_or_ne z.im 0 with hzim0 | hzim_ne
    · have hz_re : 0 < z.re := (Complex.mem_slitPlane_iff.mp hz).resolve_right (not_not.mpr hzim0)
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hzim0)
      have hne_z : stieltjesExtension μ a b z ≠ 0 :=
        (stieltjesExtension_eq_zero_iff hμ hz).not.mpr hdata
      rw [hz_eq, hrep.stieltjesExtension_ofReal hz_re] at hne_z ⊢
      rw [Complex.ofReal_re]
      exact (hrep.nonneg hz_re).lt_of_ne' (Complex.ofReal_ne_zero.mp hne_z)
    · have him_eq := im_stieltjesExtension (a := a) (b := b) (z := z) hμ
      rw [him0, eq_comm, mul_eq_zero, neg_eq_zero, or_iff_right hzim_ne] at him_eq
      have hz0 : Complex.normSq z ≠ 0 := Complex.normSq_eq_zero.not.mpr (slitPlane_ne_zero hz)
      have hnsq_ne : ∀ x : ℝ≥0, Complex.normSq (z + ((x : ℝ) : ℂ)) ≠ 0 := by
        intro x
        rw [Ne, Complex.normSq_eq_zero]
        intro h0
        exact hzim_ne (by simpa using congrArg Complex.im h0)
      have hpos : ∀ x : ℝ≥0, 0 < (Complex.normSq (z + ((x : ℝ) : ℂ)))⁻¹ :=
        fun x ↦ inv_pos.mpr ((Complex.normSq_nonneg _).lt_of_ne' (hnsq_ne x))
      have hint : Integrable (fun x : ℝ≥0 ↦ (Complex.normSq (z + ((x : ℝ) : ℂ)))⁻¹) μ := by
        refine ((integrable_inv_add_of_mem_slitPlane hμ hz).im.const_mul (-z.im⁻¹)).congr
          (ae_of_all _ fun x ↦ ?_)
        simp only [RCLike.im_to_complex, Complex.inv_im, Complex.add_im, Complex.ofReal_im,
          add_zero]
        field_simp
      have hI := integral_nonneg (μ := μ) fun x ↦ (hpos x).le
      have ha_nn : 0 ≤ (a : ℝ) / Complex.normSq z :=
        div_nonneg a.coe_nonneg (Complex.normSq_nonneg z)
      have ha0 : a = 0 := by
        have hdiv0 : (a : ℝ) / Complex.normSq z = 0 := by linarith
        rw [div_eq_zero_iff, or_iff_left hz0] at hdiv0
        exact_mod_cast hdiv0
      have hμ0 : μ = 0 := MeasureTheory.measure_eq_zero_of_integral_eq_zero_of_ae_pos
        (Eventually.of_forall hpos) hint (by linarith)
      subst ha0
      subst hμ0
      have hb_ne : b ≠ 0 := fun hb0 ↦ hdata ⟨rfl, hb0, rfl⟩
      have hb_pos : 0 < (b : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb_ne)
      have hconst : RepresentsStieltjes 0 0 b (fun _ ↦ (b : ℝ)) :=
        representsStieltjes_iff.mpr ⟨by simp, integrable_zero_measure, fun _ _ ↦ by simp⟩
      have heq_const := hconst.eqOn_stieltjesExtension
        (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ rfl) hz
      rw [← heq_const, Complex.ofReal_re]
      exact hb_pos
  · exact Complex.mem_slitPlane_iff.mpr (Or.inr him_ne)

/-- **Every nonvanishing Stieltjes function is logarithmically completely monotone.**
Its slit-plane extension $F$ maps $\mathbb{C} \setminus (-\infty, 0]$ into itself and sends the
open upper half-plane into the closed lower half-plane, so for every $c > 0$ the shifted logarithmic
increment $\psi_c(t) = \log f(c) - \log f(t + c)$ extends to a Pick function on the slit plane and
is therefore a complete Bernstein function. -/
theorem _root_.TauCeti.IsStieltjesFunction.isLogCompletelyMonotone {f : ℝ → ℝ}
    (hf : IsStieltjesFunction f) (hne : ∃ t > 0, f t ≠ 0) : IsLogCompletelyMonotone f := by
  obtain ⟨t₀, ht₀, hft₀⟩ := hne
  obtain ⟨a, b, μ, hrep⟩ := isStieltjesFunction_iff.mp hf
  have hμ := hrep.integrable_weight
  have hdata : ¬ (a = 0 ∧ b = 0 ∧ μ = 0) := by
    intro h0
    have hz0 : stieltjesExtension μ a b t₀ = 0 :=
      (stieltjesExtension_eq_zero_iff hμ (Complex.ofReal_mem_slitPlane.mpr ht₀)).mpr h0
    rw [hrep.stieltjesExtension_ofReal ht₀, Complex.ofReal_eq_zero] at hz0
    exact hft₀ hz0
  have hf_pos : ∀ t : ℝ, 0 < t → 0 < f t := fun t ht ↦ by
    have hnz : stieltjesExtension μ a b t ≠ 0 :=
      (stieltjesExtension_eq_zero_iff hμ (Complex.ofReal_mem_slitPlane.mpr ht)).not.mpr hdata
    rw [hrep.stieltjesExtension_ofReal ht, Ne, Complex.ofReal_eq_zero] at hnz
    exact (hf.nonneg ht).lt_of_ne' hnz
  have hf_cm : IsCompletelyMonotoneOnIoi f := hf.isCompletelyMonotoneOnIoi
  refine ⟨hf_pos, hf_cm.contDiffOn, ?_⟩
  refine isCompletelyMonotoneOnIoi_of_forall_comp_add_const fun c hc ↦ ?_
  let ψ : ℝ → ℝ := fun t ↦ Real.log (f c) - Real.log (f (t + c))
  let G : ℂ → ℂ := fun z ↦
    (Real.log (f c) : ℂ) - Complex.log (stieltjesExtension μ a b (z + (c : ℂ)))
  have hψ_cbf : IsCompleteBernsteinFunction ψ := by
    rw [isCompleteBernsteinFunction_iff_continuousWithinAt_nonneg_exists_analyticOnNhd]
    refine ⟨?_, ?_, G, ?_, ?_, ?_⟩
    · have hf_cont : ContinuousAt f (0 + c) :=
        hf_cm.contDiffOn.continuousOn.continuousAt (isOpen_Ioi.mem_nhds (by simpa using hc))
      have hcomp : ContinuousAt (fun t : ℝ ↦ f (t + c)) 0 :=
        ContinuousAt.comp (g := f) (f := fun t : ℝ ↦ t + c) hf_cont (by fun_prop)
      exact (continuousAt_const.sub (hcomp.log (by simpa using (hf_pos c hc).ne'))
        ).continuousWithinAt
    · intro t ht
      have hshift_anti := (hf_cm.isCompletelyMonotone_comp_add_const hc).antitoneOn
      have hle : f (t + c) ≤ f c := by
        simpa using hshift_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht.le
      exact sub_nonneg.mpr (Real.log_le_log (hf_pos (t + c) (by linarith)) hle)
    · have hG_diff : DifferentiableOn ℂ G Complex.slitPlane := by
        intro z hz
        have hzc : z + (c : ℂ) ∈ Complex.slitPlane := by
          rw [add_comm]
          exact ofReal_add_mem_slitPlane hz hc.le
        have hFzc : stieltjesExtension μ a b (z + (c : ℂ)) ∈ Complex.slitPlane :=
          stieltjesExtension_mem_slitPlane_of_representsStieltjes hrep hdata hzc
        have hF_diff : DifferentiableAt ℂ
            (fun w : ℂ ↦ stieltjesExtension μ a b (w + (c : ℂ))) z :=
          DifferentiableAt.comp (g := stieltjesExtension μ a b) (f := fun w : ℂ ↦ w + (c : ℂ)) z
            (analyticOnNhd_stieltjesExtension (z + (c : ℂ)) hzc).differentiableAt (by fun_prop)
        exact (differentiableAt_const _ |>.sub (hF_diff.clog hFzc)).differentiableWithinAt
      exact hG_diff.analyticOnNhd isOpen_slitPlane
    · intro t ht
      have htc : 0 < t + c := by linarith
      dsimp [G, ψ]
      rw [← Complex.ofReal_add, hrep.stieltjesExtension_ofReal htc,
        ← Complex.ofReal_log (hf_pos (t + c) htc).le, Complex.ofReal_sub]
    · intro z hz
      have hz_im : 0 < z.im := hz
      have hzc_im : 0 < (z + (c : ℂ)).im := by simpa using hz_im
      have hzc : z + (c : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr hzc_im.ne')
      set w := stieltjesExtension μ a b (z + (c : ℂ))
      have hw_slit : w ∈ Complex.slitPlane :=
        stieltjesExtension_mem_slitPlane_of_representsStieltjes hrep hdata hzc
      have hw_im : w.im ≤ 0 := by
        have hmul := im_mul_im_stieltjesExtension_nonpos μ a b (z + (c : ℂ))
        nlinarith
      have harg_nonpos : Complex.arg w ≤ 0 := by
        rcases hw_im.lt_or_eq with hlt | heq
        · exact (Complex.arg_neg_iff.mpr hlt).le
        · have hw_re : 0 < w.re :=
            (Complex.mem_slitPlane_iff.mp hw_slit).resolve_right (not_not.mpr heq)
          have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simpa using heq)
          rw [hw_eq, Complex.arg_ofReal_of_nonneg hw_re.le]
      change 0 ≤ ((Real.log (f c) : ℂ) - Complex.log w).im
      rw [Complex.sub_im, Complex.ofReal_im, Complex.log_im, zero_sub, neg_nonneg]
      exact harg_nonpos
  refine hψ_cbf.isBernsteinFunction.deriv_isCompletelyMonotoneOnIoi.congr fun t ht ↦ ?_
  have htc : 0 < t + c := by linarith [mem_Ioi.mp ht]
  have hdf : HasDerivAt f (deriv f (t + c)) (t + c) :=
    ((hf_cm.contDiffOn.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioi.mem_nhds htc)).hasDerivAt
  have hshift : HasDerivAt (fun u : ℝ ↦ f (u + c)) (deriv f (t + c)) t := by
    simpa [Function.comp_def] using hdf.comp t ((hasDerivAt_id t).add_const c)
  have hdψ : HasDerivAt ψ (-(deriv f (t + c)) / f (t + c)) t :=
    ((hasDerivAt_const t (Real.log (f c))).sub
      (hshift.log (hf_pos (t + c) htc).ne')).congr_deriv (by ring)
  exact hdψ.deriv.symm

/-! ### Right-half-plane zero-freeness of $\mathcal{LCM}$ extensions and $\mathcal{S}_3$ witness -/

private lemma hasDerivAt_complexLaplace {μ : Measure ℝ≥0} {g : ℝ → ℝ}
    (hμ : RepresentsLaplaceOnIoi μ g) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ ↦ ∫ x : ℝ≥0, Complex.exp (-(w * ((x : ℝ) : ℂ))) ∂μ)
      (∫ x : ℝ≥0, -((x : ℝ) : ℂ) * Complex.exp (-(z * ((x : ℝ) : ℂ))) ∂μ) z := by
  let r : ℝ := z.re / 2
  have hr : 0 < r := half_pos hz
  have hball_re : ∀ w ∈ Metric.ball z r, r ≤ w.re := by
    intro w hw
    have hd : ‖w - z‖ < r := by simpa [dist_eq_norm] using hw
    have hre : |w.re - z.re| ≤ ‖w - z‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
    dsimp [r] at hd ⊢
    linarith [(abs_lt.mp (hre.trans_lt hd)).1]
  have hint_w : ∀ w : ℂ, r ≤ w.re →
      Integrable (fun x : ℝ≥0 ↦ Complex.exp (-(w * ((x : ℝ) : ℂ)))) μ := by
    intro w hw
    have hmeas : Measurable (fun x : ℝ≥0 ↦ Complex.exp (-(w * ((x : ℝ) : ℂ)))) := by fun_prop
    refine (hμ.integrable hr).mono' hmeas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hw x.coe_nonneg))
  let bound : ℝ≥0 → ℝ := fun x ↦ (2 / r) * Real.exp (-((r / 2) * (x : ℝ)))
  have hbound_int : Integrable bound μ := (hμ.integrable (half_pos hr)).const_mul (2 / r)
  have hbound_le : ∀ x : ℝ≥0, ∀ w ∈ Metric.ball z r,
      ‖-((x : ℝ) : ℂ) * Complex.exp (-(w * ((x : ℝ) : ℂ)))‖ ≤ bound x := by
    intro x w hw
    have hw_re : r ≤ w.re := hball_re w hw
    have hx : 0 ≤ (x : ℝ) := x.coe_nonneg
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx, Complex.norm_exp,
      Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hle_exp : Real.exp (-(w.re * (x : ℝ))) ≤ Real.exp (-(r * (x : ℝ))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hw_re hx))
    have hx_le : (x : ℝ) ≤ (2 / r) * Real.exp ((r / 2) * (x : ℝ)) := by
      have h1 : (r / 2) * (x : ℝ) ≤ Real.exp ((r / 2) * (x : ℝ)) := by
        linarith [Real.add_one_le_exp ((r / 2) * (x : ℝ))]
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      linarith
    calc (x : ℝ) * Real.exp (-(w.re * (x : ℝ)))
        ≤ ((2 / r) * Real.exp ((r / 2) * (x : ℝ))) * Real.exp (-(r * (x : ℝ))) :=
          mul_le_mul hx_le hle_exp (Real.exp_nonneg _) (by positivity)
      _ = bound x := by
          dsimp [bound]
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hmeasF' : AEStronglyMeasurable
      (fun x : ℝ≥0 ↦ -((x : ℝ) : ℂ) * Complex.exp (-(z * ((x : ℝ) : ℂ)))) μ := by
    have hm : Measurable (fun x : ℝ≥0 ↦ -((x : ℝ) : ℂ) * Complex.exp (-(z * ((x : ℝ) : ℂ)))) := by
      fun_prop
    exact hm.aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (x : ℝ≥0) ↦ Complex.exp (-(w * ((x : ℝ) : ℂ))))
    (F' := fun (w : ℂ) (x : ℝ≥0) ↦ -((x : ℝ) : ℂ) * Complex.exp (-(w * ((x : ℝ) : ℂ))))
    (bound := bound) (μ := μ) (Metric.ball_mem_nhds z hr)
    (eventually_of_mem (Metric.ball_mem_nhds z hr) fun w hw ↦
      (hint_w w (hball_re w hw)).aestronglyMeasurable)
    (hint_w z (by dsimp [r]; linarith)) hmeasF'
    (.of_forall hbound_le) hbound_int (.of_forall fun x w _ ↦ by
      have hlin : HasDerivAt (fun v : ℂ ↦ -(v * ((x : ℝ) : ℂ))) (-((x : ℝ) : ℂ)) w :=
        (((hasDerivAt_id w).mul_const ((x : ℝ) : ℂ)).neg).congr_deriv (by ring)
      exact hlin.cexp.congr_deriv (by ring))).2

/-- Any holomorphic extension of a logarithmically completely monotone function from $(0, \infty)$
to the open right half-plane $\{z \in \mathbb{C} \mid 0 < \mathrm{Re}\, z\}$ is nowhere zero on
$\{z \in \mathbb{C} \mid 0 < \mathrm{Re}\, z\}$. -/
theorem IsLogCompletelyMonotone.ne_zero_of_analyticOnNhd_re_pos {f : ℝ → ℝ}
    (hf : IsLogCompletelyMonotone f) {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re})
    (hFf : ∀ t : ℝ, 0 < t → F t = f t) :
    ∀ z : ℂ, 0 < z.re → F z ≠ 0 := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    simp only [U, mem_ofPred, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  obtain ⟨μ, hμ⟩ :=
    (hausdorff_bernstein_widder_onIoi (fun t ↦ -(deriv f t) / f t)).mp
      hf.neg_deriv_div_isCompletelyMonotoneOnIoi
  let H : ℂ → ℂ := fun z ↦ ∫ x : ℝ≥0, Complex.exp (-(z * ((x : ℝ) : ℂ))) ∂μ
  have hH : AnalyticOnNhd ℂ H U := by
    have hdiff : DifferentiableOn ℂ H U :=
      fun _ hz ↦ (hasDerivAt_complexLaplace hμ hz).differentiableAt.differentiableWithinAt
    exact hdiff.analyticOnNhd hU_open
  have hH_real : ∀ t : ℝ, 0 < t → H t = ((-(deriv f t) / f t : ℝ) : ℂ) := by
    intro t ht
    dsimp [H]
    have h_eq : (-(deriv f t) / f t : ℝ) = ∫ x : ℝ≥0, Real.exp (-(t * (x : ℝ))) ∂μ := by
      rw [hμ.eq_laplaceTransform ht, laplaceTransform_apply]
    rw [h_eq, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_exp]
  have hF_deriv_real : ∀ t : ℝ, 0 < t → deriv F t = ((deriv f t : ℝ) : ℂ) := by
    intro t ht
    have htU : (t : ℂ) ∈ U := by simpa [U] using ht
    have hdF : HasDerivAt (fun u : ℝ ↦ F u) (deriv F t) t :=
      ((hF t htU).differentiableAt.hasDerivAt).comp_ofReal
    have hdf : HasDerivAt (fun u : ℝ ↦ (f u : ℂ)) ((deriv f t : ℝ) : ℂ) t :=
      (((hf.contDiffOn.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds ht)).hasDerivAt).ofReal_comp
    have hcongr : (fun u : ℝ ↦ F u) =ᶠ[𝓝 t] fun u : ℝ ↦ (f u : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu using hFf u hu
    exact (hdF.congr_of_eventuallyEq hcongr.symm).unique hdf
  have hode : EqOn (fun z ↦ deriv F z) (fun z ↦ -(F z * H z)) U := by
    have han_lhs : AnalyticOnNhd ℂ (fun z ↦ deriv F z) U := fun z hz ↦ (hF z hz).deriv
    have han_rhs : AnalyticOnNhd ℂ (fun z ↦ -(F z * H z)) U :=
      fun z hz ↦ ((hF z hz).mul (hH z hz)).neg
    have h1U : (1 : ℂ) ∈ U := by simp [U]
    have htend : Tendsto (fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp h1
      · simp only [mem_compl_iff, mem_singleton_iff, ← Complex.ofReal_one, Complex.ofReal_inj]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    refine han_lhs.eqOn_of_preconnected_of_frequently_eq han_rhs hU_conv.isPreconnected h1U ?_
    refine htend.frequently (Frequently.of_forall fun n ↦ ?_)
    set t : ℝ := 1 + 1 / ((n : ℝ) + 1)
    have ht : 0 < t := by positivity
    rw [hF_deriv_real t ht, hFf t ht, hH_real t ht]
    have hft_ne : (f t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hf.pos ht).ne'
    push_cast
    field_simp [hft_ne]
  intro z₀ hz₀ hFz₀
  have hiter0 : ∀ n : ℕ, iteratedDeriv n F z₀ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · simpa [iteratedDeriv_zero] using hFz₀
      · have heq_nhds : deriv F =ᶠ[𝓝 z₀] fun z ↦ -(F z * H z) :=
          eventually_of_mem (hU_open.mem_nhds hz₀) fun z hz ↦ hode hz
        have hFm : ContDiffAt ℂ (m : WithTop ℕ∞) F z₀ :=
          (hF z₀ hz₀).contDiffAt.of_le (by exact_mod_cast le_top)
        have hHm : ContDiffAt ℂ (m : WithTop ℕ∞) H z₀ :=
          (hH z₀ hz₀).contDiffAt.of_le (by exact_mod_cast le_top)
        rw [iteratedDeriv_succ', heq_nhds.iteratedDeriv_eq m, iteratedDeriv_fun_neg,
          show (fun x ↦ F x * H x) = F * H from rfl, iteratedDeriv_mul hFm hHm]
        rw [neg_eq_zero]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have him : i < m + 1 := Finset.mem_range.mp hi
        rw [ih i him, mul_zero, zero_mul]
  have htop : analyticOrderAt F z₀ = ⊤ := by
    by_contra hne_top
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
    have hnz := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hF z₀ hz₀)).mp hn.symm).2
    exact hnz (hiter0 n)
  have hzero_nhds : F =ᶠ[𝓝 z₀] 0 := analyticOrderAt_eq_top.mp htop
  have htend_z₀ : Tendsto (fun n : ℕ ↦ z₀ + 1 / ((n : ℂ) + 1)) atTop (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1)) atTop (𝓝 0) := by
        have hr := (Complex.continuous_ofReal.tendsto 0).comp
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [Function.comp_def] using hr
      simpa using h0.const_add z₀
    · simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, one_div, inv_eq_zero]
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact_mod_cast this.ne'
  have hfreq0 : ∃ᶠ z in 𝓝[≠] z₀, F z = 0 :=
    htend_z₀.frequently
      ((htend_z₀.eventually (eventually_nhdsWithin_of_eventually_nhds hzero_nhds)).frequently)
  have hF_zero_on := hF.eqOn_zero_of_preconnected_of_frequently_eq_zero
    hU_conv.isPreconnected hz₀ hfreq0
  have h1U : (1 : ℂ) ∈ U := by simp [U]
  have hF1 : F (1 : ℂ) = 0 := hF_zero_on h1U
  have hF1' : ((f 1 : ℝ) : ℂ) = 0 := by simpa using (hFf 1 one_pos).symm.trans hF1
  exact (hf.pos one_pos).ne' (Complex.ofReal_eq_zero.mp hF1')

/-- The explicit function $f(t) = (t + 1)^{-3} + 64 (t + 20)^{-3}$ belongs to $\mathcal{S}_3$ yet
is not logarithmically completely monotone, because its holomorphic extension vanishes at
$z_0 = \frac{6}{13} - \frac{38 \sqrt{3}}{13} \mathrm{i}$ with $\mathrm{Re}\, z_0 = \frac{6}{13} >
0$. -/
private lemma not_isLogCompletelyMonotone_genStieltjesThree_witness :
    IsGenStieltjesFunction 3 (fun t : ℝ ↦ (t + 1)⁻¹ ^ 3 + 64 * (t + 20)⁻¹ ^ 3) ∧
      ¬ IsLogCompletelyMonotone (fun t : ℝ ↦ (t + 1)⁻¹ ^ 3 + 64 * (t + 20)⁻¹ ^ 3) := by
  constructor
  · have h1 : IsGenStieltjesFunction 3 (fun t : ℝ ↦ ((t + 1) ^ (3 : ℝ))⁻¹) :=
      isGenStieltjesFunction_inv_add_rpow (by norm_num) zero_le_one
    have h20 : IsGenStieltjesFunction 3 (fun t : ℝ ↦ ((t + 20) ^ (3 : ℝ))⁻¹) :=
      isGenStieltjesFunction_inv_add_rpow (by norm_num) (by norm_num)
    refine (h1.add (h20.smul (r := 64) (by norm_num))).congr fun t _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hpow3 : ∀ u : ℝ, ((u ^ (3 : ℝ))⁻¹) = u⁻¹ ^ 3 := fun u ↦ by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
    rw [hpow3, hpow3]
  · intro hf
    let F : ℂ → ℂ := fun z ↦ (z + 1)⁻¹ ^ 3 + 64 * (z + 20)⁻¹ ^ 3
    have hF : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re} := by
      intro z hz
      have hz1 : z + 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
        linarith [mem_ofPred.mp hz]
      have hz20 : z + 20 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at this
        linarith [mem_ofPred.mp hz]
      exact (((analyticAt_id.add analyticAt_const).inv hz1).pow 3).add
        (analyticAt_const.mul (((analyticAt_id.add analyticAt_const).inv hz20).pow 3))
    have hFf : ∀ t : ℝ, 0 < t → F t = ((t + 1)⁻¹ ^ 3 + 64 * (t + 20)⁻¹ ^ 3 : ℝ) := by
      intro t _; dsimp [F]; push_cast; rfl
    let s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
    let z₀ : ℂ := (6 / 13 : ℂ) - (38 / 13 : ℂ) * s3 * Complex.I
    have hz₀_re : 0 < z₀.re := by simp [z₀, s3]
    have hs3_sq : s3 ^ 2 = 3 := by
      dsimp [s3]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hrel : z₀ + 20 = (2 + 2 * s3 * Complex.I) * (z₀ + 1) := by
      dsimp [z₀]
      calc (6 / 13 : ℂ) - (38 / 13 : ℂ) * s3 * Complex.I + 20
          = (266 / 13 : ℂ) - (38 / 13 : ℂ) * s3 * Complex.I := by ring
        _ = (38 / 13 : ℂ) * (1 + 3 * 2) - (38 / 13 : ℂ) * s3 * Complex.I := by ring
        _ = (38 / 13 : ℂ) * (1 - s3 ^ 2 * Complex.I ^ 2 * 2) -
              (38 / 13 : ℂ) * s3 * Complex.I := by rw [hs3_sq, Complex.I_sq]; ring
        _ = (2 + 2 * s3 * Complex.I) *
              ((6 / 13 : ℂ) - (38 / 13 : ℂ) * s3 * Complex.I + 1) := by ring
    have hcube : (2 + 2 * s3 * Complex.I) ^ 3 = -64 := by
      calc (2 + 2 * s3 * Complex.I) ^ 3
          = 8 + 24 * s3 * Complex.I + 24 * s3 ^ 2 * Complex.I ^ 2 +
              8 * s3 ^ 2 * s3 * Complex.I ^ 2 * Complex.I := by ring
        _ = -64 := by rw [hs3_sq, Complex.I_sq]; ring
    have hz₀1_ne : z₀ + 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
      linarith
    have hz₀20_ne : z₀ + 20 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at this
      linarith
    have hFz₀ : F z₀ = 0 := by
      dsimp [F]
      rw [inv_pow, inv_pow]
      have hsum : (z₀ + 20) ^ 3 + 64 * (z₀ + 1) ^ 3 = 0 := by
        rw [hrel, mul_pow, hcube]
        ring
      have h1_pow : (z₀ + 1) ^ 3 ≠ 0 := pow_ne_zero 3 hz₀1_ne
      have h20_pow : (z₀ + 20) ^ 3 ≠ 0 := pow_ne_zero 3 hz₀20_ne
      field_simp [h1_pow, h20_pow]
      linear_combination hsum
    exact hf.ne_zero_of_analyticOnNhd_re_pos hF hFf z₀ hz₀_re hFz₀

/-- Strict non-inclusion $\mathcal{S}_3 \not\subseteq \mathcal{LCM}$. -/
theorem exists_isGenStieltjesFunction_three_and_not_isLogCompletelyMonotone :
    ∃ f : ℝ → ℝ, IsGenStieltjesFunction 3 f ∧ ¬ IsLogCompletelyMonotone f :=
  ⟨_, not_isLogCompletelyMonotone_genStieltjesThree_witness⟩

end CompletelyMonotone

end

end
