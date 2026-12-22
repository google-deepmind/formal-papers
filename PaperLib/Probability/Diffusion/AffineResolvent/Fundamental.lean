module

public import PaperLib.Probability.Diffusion.AffineResolvent.Kummer
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fundamental Solutions for the 1D Affine-Coefficient Resolvent ODE

This module constructs the canonical fundamental pair of smooth positive solutions
`ProbabilityTheory.affineEigenUp` ($\psi_\uparrow$) and `ProbabilityTheory.affineEigenDown`
($\psi_\downarrow$) to the $\lambda$-resolvent ordinary differential equation on $(0, \infty)$:
$$\mathcal{L}^0 \psi(u) - \lambda \psi(u)
  := \frac{1}{2} \sigma^2 u^2 \psi''(u) + (a u + c)\psi'(u) - \lambda \psi(u) = 0$$
for arbitrary $a \in \mathbb{R}$, $c \in \mathbb{R}$, $\sigma > 0$, and $\lambda > 0$:

1. **Closed-form fundamental system for all drift signs**:
   for $c = 0$, Euler–Cauchy powers $u^{\rho_+}$ and $u^{\rho_-}$; for $c \neq 0$, explicit
   Beta/Gamma Laplace transforms reducing $\mathcal{L}^0\psi - \lambda\psi = 0$ to Kummer's
   equation via `ProbabilityTheory.kummer_inv_chain_rule`.
2. **$C^2(0, \infty)$ regularity, ODE verification, and positivity**:
   `contDiffOn_and_ode_affineEigenUp`, `contDiffOn_and_ode_affineEigenDown`,
   `affineEigenUp_pos`, `affineEigenDown_pos`, and strict positivity of the asymptotic
   normalization constants `affineUpConst`, `affineDownConst`, and `affineZeroLimitConst`.

## Main declarations

* `ProbabilityTheory.affineEigenUp`, `ProbabilityTheory.affineEigenDown`,
  `ProbabilityTheory.affineWronskian`, `ProbabilityTheory.affineWronskianConst`,
  `ProbabilityTheory.affineUpConst`, `ProbabilityTheory.affineDownConst`,
  `ProbabilityTheory.affineZeroLimitConst`.
* `ProbabilityTheory.contDiffOn_and_ode_affineEigenUp`,
  `ProbabilityTheory.contDiffOn_and_ode_affineEigenDown`,
  `ProbabilityTheory.contDiffOn_affineEigenUp`, `ProbabilityTheory.contDiffOn_affineEigenDown`,
  `ProbabilityTheory.affineDiffOp_affineEigenUp`, `ProbabilityTheory.affineDiffOp_affineEigenDown`.
* `ProbabilityTheory.affineEigenUp_pos`, `ProbabilityTheory.affineEigenDown_pos`,
  `ProbabilityTheory.affineConsts_pos`.
* `ProbabilityTheory.affineEigenUp_zero_drift_witness`.

## References

* Platon Promyslov, *Smoothness of the survival probability in models with a random environment:
  the annuity and mixed cases*, arXiv:2608.06565 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Fundamental system definitions, ODE verification, and positivity -/

section FundamentalSystem

/-- Increasing fundamental solution $\psi_\uparrow(u)$ of $\mathcal{L}^0\psi - \lambda\psi = 0$
on $(0, \infty)$ for all $a, c \in \mathbb{R}$, $\sigma > 0$, $\lambda > 0$. -/
def affineEigenUp (a c σ lam u : ℝ) : ℝ :=
  let p := -affineCharRootNeg a σ lam
  let q := affineCharRootPos a σ lam
  let κ := affineDriftScale c σ
  if c < 0 then u ^ (-p) * kummerGammaNegMom 0 p q (κ / u)
  else if c = 0 then u ^ q
  else u ^ (-p) * kummerGammaPosMom 0 p q (κ / u)

lemma affineEigenUp_def (a c σ lam u : ℝ) :
    affineEigenUp a c σ lam u =
      let p := -affineCharRootNeg a σ lam
      let q := affineCharRootPos a σ lam
      let κ := affineDriftScale c σ
      if c < 0 then u ^ (-p) * kummerGammaNegMom 0 p q (κ / u)
      else if c = 0 then u ^ q
      else u ^ (-p) * kummerGammaPosMom 0 p q (κ / u) := rfl

/-- Decreasing fundamental solution $\psi_\downarrow(u)$ of $\mathcal{L}^0\psi - \lambda\psi = 0$
on $(0, \infty)$ for all $a, c \in \mathbb{R}$, $\sigma > 0$, $\lambda > 0$. -/
def affineEigenDown (a c σ lam u : ℝ) : ℝ :=
  let p := -affineCharRootNeg a σ lam
  let q := affineCharRootPos a σ lam
  let κ := affineDriftScale c σ
  if c < 0 then u ^ (-p) * kummerBetaMom 0 (-1) p q (κ / u)
  else if c = 0 then u ^ (-p)
  else u ^ (-p) * kummerBetaMom 0 1 p q (κ / u)

lemma affineEigenDown_def (a c σ lam u : ℝ) :
    affineEigenDown a c σ lam u =
      let p := -affineCharRootNeg a σ lam
      let q := affineCharRootPos a σ lam
      let κ := affineDriftScale c σ
      if c < 0 then u ^ (-p) * kummerBetaMom 0 (-1) p q (κ / u)
      else if c = 0 then u ^ (-p)
      else u ^ (-p) * kummerBetaMom 0 1 p q (κ / u) := rfl

/-- Evaluation of `affineEigenUp` in the Euler–Cauchy case $c = 0$: $\psi_\uparrow(u) = u^{\rho_+}$.
-/
@[simp, grind =]
theorem affineEigenUp_zero_drift (a σ lam u : ℝ) :
    affineEigenUp a 0 σ lam u = u ^ affineCharRootPos a σ lam := by
  simp [affineEigenUp_def]

/-- Evaluation of `affineEigenDown` in the Euler–Cauchy case $c = 0$:
$\psi_\downarrow(u) = u^{\rho_-}$. -/
@[simp, grind =]
theorem affineEigenDown_zero_drift (a σ lam u : ℝ) :
    affineEigenDown a 0 σ lam u = u ^ affineCharRootNeg a σ lam := by
  simp [affineEigenDown_def]

/-- Wronskian $\mathcal{W}(v) = \psi_1(v)\psi_2'(v) - \psi_1'(v)\psi_2(v)$ of two functions. -/
def affineWronskian (ψ₁ ψ₂ : ℝ → ℝ) (v : ℝ) : ℝ :=
  ψ₁ v * deriv ψ₂ v - deriv ψ₁ v * ψ₂ v

lemma affineWronskian_def (ψ₁ ψ₂ : ℝ → ℝ) :
    affineWronskian ψ₁ ψ₂ = fun v ↦ ψ₁ v * deriv ψ₂ v - deriv ψ₁ v * ψ₂ v := rfl

@[simp, grind =]
lemma affineWronskian_apply (ψ₁ ψ₂ : ℝ → ℝ) (v : ℝ) :
    affineWronskian ψ₁ ψ₂ v = ψ₁ v * deriv ψ₂ v - deriv ψ₁ v * ψ₂ v := rfl

/-- Liouville constant $C_{\mathcal{W}} = \mathcal{W}(1) e^{-2c/\sigma^2}$ in
$\mathcal{W}(v) = C_{\mathcal{W}} v^{-2a/\sigma^2} e^{2c/(\sigma^2 v)}$. -/
def affineWronskianConst (a c σ lam : ℝ) : ℝ :=
  affineWronskian (affineEigenUp a c σ lam) (affineEigenDown a c σ lam) 1 *
    Real.exp (-affineDriftParam c σ)

lemma affineWronskianConst_def (a c σ lam : ℝ) :
    affineWronskianConst a c σ lam =
      affineWronskian (affineEigenUp a c σ lam) (affineEigenDown a c σ lam) 1 *
        Real.exp (-affineDriftParam c σ) := rfl

/-- Small-$u$ prefactor $C_\uparrow = \kappa^{-\rho_+ - 1}\Gamma(\rho_+ + 1)$ for $c \neq 0$. -/
def affineUpConst (a c σ lam : ℝ) : ℝ :=
  affineDriftScale c σ ^ (-affineCharRootPos a σ lam - 1) *
    Real.Gamma (affineCharRootPos a σ lam + 1)

lemma affineUpConst_def (a c σ lam : ℝ) :
    affineUpConst a c σ lam =
      affineDriftScale c σ ^ (-affineCharRootPos a σ lam - 1) *
        Real.Gamma (affineCharRootPos a σ lam + 1) := rfl

/-- Large-$v$ asymptotic constant $C_\downarrow = \int_0^1 s^{p-1}(1-s)^q\,\mathrm{d}s$ for
$c \neq 0$, and $1$ for $c = 0$. -/
def affineDownConst (a c σ lam : ℝ) : ℝ :=
  if c = 0 then 1
  else ∫ s in Ioo (0 : ℝ) 1,
    s ^ (-affineCharRootNeg a σ lam - 1) * (1 - s) ^ affineCharRootPos a σ lam

lemma affineDownConst_def (a c σ lam : ℝ) :
    affineDownConst a c σ lam =
      if c = 0 then 1
      else ∫ s in Ioo (0 : ℝ) 1,
        s ^ (-affineCharRootNeg a σ lam - 1) * (1 - s) ^ affineCharRootPos a σ lam := rfl

/-- Zero-limit constant $\kappa^{\rho_-}\Gamma(-\rho_-)$ giving $\psi_\downarrow(0+)$ for $c < 0$
and $\psi_\uparrow(0+)$ for $c > 0$. -/
def affineZeroLimitConst (a c σ lam : ℝ) : ℝ :=
  affineDriftScale c σ ^ affineCharRootNeg a σ lam *
    Real.Gamma (-affineCharRootNeg a σ lam)

lemma affineZeroLimitConst_def (a c σ lam : ℝ) :
    affineZeroLimitConst a c σ lam =
      affineDriftScale c σ ^ affineCharRootNeg a σ lam *
        Real.Gamma (-affineCharRootNeg a σ lam) := rfl

private lemma contDiffOn_and_ode_of_eqOn {a c σ lam : ℝ} {ψ φ : ℝ → ℝ}
    (hcongr : EqOn ψ φ (Ioi 0))
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0) ∧
      ∀ u ∈ Ioi (0 : ℝ), affineDiffOp a c σ φ u - lam * φ u = 0) :
    ContDiffOn ℝ 2 ψ (Ioi 0) ∧
      ∀ u ∈ Ioi (0 : ℝ), affineDiffOp a c σ ψ u - lam * ψ u = 0 := by
  refine ⟨hφ.1.congr hcongr, fun u hu ↦ ?_⟩
  have hev : ψ =ᶠ[𝓝 u] φ := Filter.mem_of_superset (isOpen_Ioi.mem_nhds hu) hcongr
  have hev_d : deriv ψ =ᶠ[𝓝 u] deriv φ :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds hu) fun v hv ↦
      Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hv) hcongr)
  rw [affineDiffOp_apply, hev.self_of_nhds, hev.deriv_eq, hev_d.deriv_eq]
  simpa [affineDiffOp_apply] using hφ.2 u hu

private lemma contDiffOn_and_ode_pow {a σ lam r : ℝ} (hQ : affineCharPoly a σ lam r = 0) :
    ContDiffOn ℝ 2 (fun u : ℝ ↦ u ^ r) (Ioi 0) ∧
      ∀ u ∈ Ioi (0 : ℝ), affineDiffOp a 0 σ (fun s : ℝ ↦ s ^ r) u - lam * u ^ r = 0 := by
  have hd1 : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ ↦ s ^ r) (r * u ^ (r - 1)) u :=
    fun u hu ↦ hasDerivAt_rpow_const (Or.inl hu.ne')
  have hd2 : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ r * s ^ (r - 1)) (r * (r - 1) * u ^ (r - 2)) u :=
    fun u hu ↦ ((hasDerivAt_rpow_const (Or.inl hu.ne')).const_mul r).congr_deriv (by
      rw [show r - 1 - 1 = r - 2 by ring]; ring)
  have hcd : ContDiffOn ℝ 2 (fun u : ℝ ↦ u ^ r) (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl]
    refine contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi |>.mpr
      ⟨fun u hu ↦ (hd1 u hu).differentiableAt.differentiableWithinAt,
        fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
    rw [show ((1 : ℕ∞) : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 from rfl]
    refine contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi |>.mpr ⟨fun u hu ↦ ?_,
      fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
    · have hev : deriv (fun s : ℝ ↦ s ^ r) =ᶠ[𝓝 u] fun s ↦ r * s ^ (r - 1) :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds hu) fun s hs ↦ (hd1 s hs).deriv
      exact (hev.differentiableAt_iff.mpr (hd2 u hu).differentiableAt).differentiableWithinAt
    · have hc_r : ContinuousOn (fun s : ℝ ↦ r * (r - 1) * s ^ (r - 2)) (Ioi 0) :=
        continuousOn_const.mul
          (continuousOn_id.rpow_const fun (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) ↦ Or.inl hs.ne')
      refine contDiffOn_zero.mpr (hc_r.congr fun s hs ↦ ?_)
      have hev : deriv (fun t : ℝ ↦ t ^ r) =ᶠ[𝓝 s] fun t ↦ r * t ^ (r - 1) :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds hs) fun t ht ↦ (hd1 t ht).deriv
      rw [hev.deriv_eq, (hd2 s hs).deriv]
  refine ⟨hcd, fun u hu ↦ ?_⟩
  have hev_d : deriv (fun s : ℝ ↦ s ^ r) =ᶠ[𝓝 u] fun s ↦ r * s ^ (r - 1) :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds hu) fun s hs ↦ (hd1 s hs).deriv
  rw [affineDiffOp_apply, hev_d.self_of_nhds, hev_d.deriv_eq, (hd2 u hu).deriv]
  have hpow2 : u ^ 2 * u ^ (r - 2) = u ^ r := by
    rw [← rpow_natCast u 2, ← rpow_add hu]; ring_nf
  have hpow1 : u * u ^ (r - 1) = u ^ r := by
    rw [show u * u ^ (r - 1) = u ^ (1 : ℝ) * u ^ (r - 1) by rw [rpow_one], ← rpow_add hu]
    ring_nf
  rw [affineCharPoly_def] at hQ
  calc (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * (r * (r - 1) * u ^ (r - 2)) +
        (a * u + 0) * (r * u ^ (r - 1)) - lam * u ^ r
      = ((1 / 2 : ℝ) * σ ^ 2 * r * (r - 1) + a * r - lam) * u ^ r := by
        linear_combination ((1 / 2 : ℝ) * σ ^ 2 * r * (r - 1)) * hpow2 + (a * r) * hpow1
    _ = 0 := by linear_combination u ^ r * hQ

/-- $C^2(0, \infty)$ smoothness and exact $\mathcal{L}^0\psi_\uparrow - \lambda\psi_\uparrow = 0$
for `affineEigenUp`. -/
theorem contDiffOn_and_ode_affineEigenUp (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) :
    ContDiffOn ℝ 2 (affineEigenUp a c σ lam) (Ioi 0) ∧
      ∀ u ∈ Ioi (0 : ℝ),
        affineDiffOp a c σ (affineEigenUp a c σ lam) u - lam * affineEigenUp a c σ lam u = 0 := by
  have hp : 0 < -affineCharRootNeg a σ lam := neg_pos.mpr (affineCharRootNeg_lt_zero a hσ hlam)
  have hq : 0 < affineCharRootPos a σ lam := affineCharRootPos_pos a hσ hlam
  let p := -affineCharRootNeg a σ lam
  let q := affineCharRootPos a σ lam
  by_cases hc_neg : c < 0
  · have hcore := kummer_inv_chain_rule (a := a) (c := c) (σ := σ) (lam := lam) (ε := -1)
      (w := kummerGammaNegMom 0 p q) (w₁ := fun x ↦ -kummerGammaNegMom 1 p q x)
      (w₂ := kummerGammaNegMom 2 p q)
      hσ hlam hc_neg.ne (by rw [abs_of_neg hc_neg]; ring)
      (fun x hx ↦ hasDerivAt_kummerGammaNegMom 0 (by linarith) hx)
      (fun x hx ↦ ((hasDerivAt_kummerGammaNegMom 1 (by linarith) hx).neg).congr_deriv (neg_neg _))
      (fun x hx ↦
        (hasDerivAt_kummerGammaNegMom 1 (by linarith) hx).neg.continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_kummerGammaNegMom 2 (by linarith) hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        have hode := kummerGammaNegMom_ode (p := p) (q := q) hp hq hx
        dsimp only [p, q] at hode ⊢; linarith)
    exact contDiffOn_and_ode_of_eqOn
      (fun u _ ↦ by simp only [affineEigenUp_def, hc_neg, ↓reduceIte, p, q]) ⟨hcore.1, hcore.2.2⟩
  · by_cases hc0 : c = 0
    · subst hc0
      exact contDiffOn_and_ode_of_eqOn (fun u _ ↦ affineEigenUp_zero_drift a σ lam u)
        (contDiffOn_and_ode_pow (affineCharPoly_rootPos a hσ hlam))
    · have hc_pos : 0 < c := lt_of_le_of_ne (not_lt.mp hc_neg) (Ne.symm hc0)
      have hcore := kummer_inv_chain_rule (a := a) (c := c) (σ := σ) (lam := lam) (ε := 1)
        (w := kummerGammaPosMom 0 p q) (w₁ := fun x ↦ -kummerGammaPosMom 1 p q x)
        (w₂ := kummerGammaPosMom 2 p q)
        hσ hlam hc0 (by rw [abs_of_pos hc_pos, one_mul])
        (fun x hx ↦ hasDerivAt_kummerGammaPosMom 0 hp hx)
        (fun x hx ↦ ((hasDerivAt_kummerGammaPosMom 1 hp hx).neg).congr_deriv (neg_neg _))
        (fun x hx ↦ (hasDerivAt_kummerGammaPosMom 1 hp hx).neg.continuousAt.continuousWithinAt)
        (fun x hx ↦ (hasDerivAt_kummerGammaPosMom 2 hp hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          have hode := kummerGammaPosMom_ode (p := p) (q := q) hp hq hx
          dsimp only [p, q] at hode ⊢; linarith)
      exact contDiffOn_and_ode_of_eqOn
        (fun u _ ↦ by simp only [affineEigenUp_def, hc_neg, hc0, ↓reduceIte, p, q])
        ⟨hcore.1, hcore.2.2⟩

/-- $C^2(0, \infty)$ smoothness and exact
$\mathcal{L}^0\psi_\downarrow - \lambda\psi_\downarrow = 0$ for `affineEigenDown`. -/
theorem contDiffOn_and_ode_affineEigenDown (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) :
    ContDiffOn ℝ 2 (affineEigenDown a c σ lam) (Ioi 0) ∧
      ∀ u ∈ Ioi (0 : ℝ),
        affineDiffOp a c σ (affineEigenDown a c σ lam) u -
          lam * affineEigenDown a c σ lam u = 0 := by
  have hp : 0 < -affineCharRootNeg a σ lam := neg_pos.mpr (affineCharRootNeg_lt_zero a hσ hlam)
  have hq : 0 < affineCharRootPos a σ lam := affineCharRootPos_pos a hσ hlam
  let p := -affineCharRootNeg a σ lam
  let q := affineCharRootPos a σ lam
  by_cases hc_neg : c < 0
  · have hcore := kummer_inv_chain_rule (a := a) (c := c) (σ := σ) (lam := lam) (ε := -1)
      (w := kummerBetaMom 0 (-1) p q) (w₁ := fun x ↦ (-1) * kummerBetaMom 1 (-1) p q x)
      (w₂ := kummerBetaMom 2 (-1) p q)
      hσ hlam hc_neg.ne (by rw [abs_of_neg hc_neg]; ring)
      (fun x _ ↦ hasDerivAt_kummerBetaMom 0 (-1) hp (by linarith) x)
      (fun x _ ↦ ((hasDerivAt_kummerBetaMom 1 (-1) hp (by linarith) x).const_mul (-1)).congr_deriv
        (by ring))
      (fun x _ ↦ ((hasDerivAt_kummerBetaMom 1 (-1) hp (by linarith) x).const_mul
        (-1)).continuousAt.continuousWithinAt)
      (fun x _ ↦
        (hasDerivAt_kummerBetaMom 2 (-1) hp (by linarith) x).continuousAt.continuousWithinAt)
      (fun x _ ↦ by
        have hode := kummerBetaMom_ode (ε := -1) (by norm_num) hp hq (x := x)
        dsimp only [p, q] at hode ⊢; linarith)
    exact contDiffOn_and_ode_of_eqOn
      (fun u _ ↦ by simp only [affineEigenDown_def, hc_neg, ↓reduceIte, p, q]) ⟨hcore.1, hcore.2.2⟩
  · by_cases hc0 : c = 0
    · subst hc0
      exact contDiffOn_and_ode_of_eqOn (fun u _ ↦ affineEigenDown_zero_drift a σ lam u)
        (contDiffOn_and_ode_pow (affineCharPoly_rootNeg a hσ hlam))
    · have hc_pos : 0 < c := lt_of_le_of_ne (not_lt.mp hc_neg) (Ne.symm hc0)
      have hcore := kummer_inv_chain_rule (a := a) (c := c) (σ := σ) (lam := lam) (ε := 1)
        (w := kummerBetaMom 0 1 p q) (w₁ := kummerBetaMom 1 1 p q) (w₂ := kummerBetaMom 2 1 p q)
        hσ hlam hc0 (by rw [abs_of_pos hc_pos, one_mul])
        (fun x _ ↦ (hasDerivAt_kummerBetaMom 0 1 hp (by linarith) x).congr_deriv (one_mul _))
        (fun x _ ↦ (hasDerivAt_kummerBetaMom 1 1 hp (by linarith) x).congr_deriv (one_mul _))
        (fun x _ ↦
          (hasDerivAt_kummerBetaMom 1 1 hp (by linarith) x).continuousAt.continuousWithinAt)
        (fun x _ ↦
          (hasDerivAt_kummerBetaMom 2 1 hp (by linarith) x).continuousAt.continuousWithinAt)
        (fun x _ ↦ by
          have hode := kummerBetaMom_ode (ε := 1) (by norm_num) hp hq (x := x)
          dsimp only [p, q] at hode ⊢; linarith)
      exact contDiffOn_and_ode_of_eqOn
        (fun u _ ↦ by simp only [affineEigenDown_def, hc_neg, hc0, ↓reduceIte, p, q])
        ⟨hcore.1, hcore.2.2⟩

/-- `affineEigenUp` is $C^2$ on $(0, \infty)$. -/
theorem contDiffOn_affineEigenUp (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) :
    ContDiffOn ℝ 2 (affineEigenUp a c σ lam) (Ioi 0) :=
  (contDiffOn_and_ode_affineEigenUp a c σ lam hσ hlam).1

/-- `affineEigenDown` is $C^2$ on $(0, \infty)$. -/
theorem contDiffOn_affineEigenDown (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) :
    ContDiffOn ℝ 2 (affineEigenDown a c σ lam) (Ioi 0) :=
  (contDiffOn_and_ode_affineEigenDown a c σ lam hσ hlam).1

/-- `affineEigenUp` solves $\mathcal{L}^0\psi - \lambda\psi = 0$ on $(0, \infty)$. -/
theorem affineDiffOp_affineEigenUp (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {u : ℝ} (hu : 0 < u) :
    affineDiffOp a c σ (affineEigenUp a c σ lam) u - lam * affineEigenUp a c σ lam u = 0 :=
  (contDiffOn_and_ode_affineEigenUp a c σ lam hσ hlam).2 u hu

/-- `affineEigenDown` solves $\mathcal{L}^0\psi - \lambda\psi = 0$ on $(0, \infty)$. -/
theorem affineDiffOp_affineEigenDown (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {u : ℝ} (hu : 0 < u) :
    affineDiffOp a c σ (affineEigenDown a c σ lam) u - lam * affineEigenDown a c σ lam u = 0 :=
  (contDiffOn_and_ode_affineEigenDown a c σ lam hσ hlam).2 u hu

private lemma setIntegral_pos_of_continuous_pos {s : Set ℝ} {f : ℝ → ℝ}
    (hs_open : IsOpen s) (hs_ne : s.Nonempty) (hf_int : IntegrableOn f s)
    (hf_cont : ContinuousOn f s) (hf_pos : ∀ x ∈ s, 0 < f x) :
    0 < ∫ x in s, f x := by
  obtain ⟨x₀, hx₀⟩ := hs_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hs_open x₀ hx₀
  have hlt : 0 < f x₀ / 2 := half_pos (hf_pos x₀ hx₀)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hf_cont x₀ hx₀ (f x₀ / 2) hlt
  let ε := min r δ / 2
  have hε_pos : 0 < ε := by positivity
  have hε_r : ε < r := by dsimp [ε]; linarith [min_le_left r δ]
  have hε_δ : ε < δ := by dsimp [ε]; linarith [min_le_right r δ]
  have hsub : Icc (x₀ - ε) (x₀ + ε) ⊆ s := fun y hy ↦ hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2])
  have hlow : ∀ y ∈ Icc (x₀ - ε) (x₀ + ε), f x₀ / 2 ≤ f y := fun y hy ↦ by
    have hdist : dist y x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    have h := hδ y (hsub hy) hdist
    rw [Real.dist_eq, abs_lt] at h
    linarith
  have hc_int : IntegrableOn (fun _ : ℝ ↦ f x₀ / 2) (Icc (x₀ - ε) (x₀ + ε)) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hle : ∫ _ in Icc (x₀ - ε) (x₀ + ε), f x₀ / 2 ≤ ∫ y in Icc (x₀ - ε) (x₀ + ε), f y :=
    setIntegral_mono_on hc_int (hf_int.mono_set hsub) measurableSet_Icc hlow
  have hsub_le : ∫ y in Icc (x₀ - ε) (x₀ + ε), f y ≤ ∫ y in s, f y :=
    setIntegral_mono_set hf_int ((ae_restrict_mem hs_open.measurableSet).mono fun y hy ↦
      (hf_pos y hy).le) hsub.eventuallySubset
  have hmass : ∫ _ in Icc (x₀ - ε) (x₀ + ε), f x₀ / 2 = (2 * ε) * (f x₀ / 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), show x₀ + ε - (x₀ - ε) = 2 * ε by ring]
  linarith [hmass, mul_pos (mul_pos two_pos hε_pos) hlt]

private lemma kummerBetaMom_pos (ε : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x : ℝ) :
    0 < kummerBetaMom 0 ε p q x := by
  have hint := integrableOn_kummerBetaMom 0 ε hp (by linarith) x
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (0 : ℕ) * Real.exp (ε * x * s) * s ^ (p - 1) *
      (1 - s) ^ q) (Ioo 0 1) := by
    refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul continuousOn_const
      ((continuous_const.mul continuous_id).rexp).continuousOn)
      (continuousOn_id.rpow_const fun _ hs ↦ Or.inl hs.1.ne'))
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ hs ↦
        Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hs.2]))
  rw [kummerBetaMom_def]
  exact setIntegral_pos_of_continuous_pos isOpen_Ioo ⟨1 / 2, by norm_num, by norm_num⟩
    hint hcont fun s hs ↦ by
      simp only [pow_zero, one_mul]
      exact mul_pos (mul_pos (exp_pos _) (rpow_pos_of_pos hs.1 _))
        (rpow_pos_of_pos (sub_pos.mpr hs.2) _)

/-- `affineEigenUp` is strictly positive on $(0, \infty)$. -/
theorem affineEigenUp_pos (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) {u : ℝ} (hu : 0 < u) :
    0 < affineEigenUp a c σ lam u := by
  have hp : 0 < -affineCharRootNeg a σ lam := neg_pos.mpr (affineCharRootNeg_lt_zero a hσ hlam)
  have hq : 0 < affineCharRootPos a σ lam := affineCharRootPos_pos a hσ hlam
  by_cases hc_neg : c < 0
  · have hκ : 0 < affineDriftScale c σ :=
      div_pos (mul_pos two_pos (abs_pos.mpr hc_neg.ne)) (sq_pos_of_pos hσ)
    have hint := integrableOn_kummerGammaNegMom 0 (p := -affineCharRootNeg a σ lam)
      (q := affineCharRootPos a σ lam) (by linarith) (div_pos hκ hu)
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ (0 : ℕ) *
        Real.exp (-(affineDriftScale c σ / u) * (1 + t)) *
        (1 + t) ^ (-affineCharRootNeg a σ lam - 1) * t ^ affineCharRootPos a σ lam) (Ioi 0) := by
      refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul continuousOn_const
        ((continuous_const.mul (continuous_const.add continuous_id)).rexp).continuousOn)
        ((continuous_const.add continuous_id).continuousOn.rpow_const fun _ ht ↦
          Or.inl (by dsimp only [Pi.add_apply, id_eq]; linarith [mem_Ioi.mp ht])))
        (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne')
    have hpos : 0 < kummerGammaNegMom 0 (-affineCharRootNeg a σ lam)
        (affineCharRootPos a σ lam) (affineDriftScale c σ / u) := by
      rw [kummerGammaNegMom_def]
      exact setIntegral_pos_of_continuous_pos isOpen_Ioi ⟨1, zero_lt_one⟩ hint hcont fun t ht ↦ by
        simp only [pow_zero, one_mul]
        exact mul_pos (mul_pos (exp_pos _) (rpow_pos_of_pos (by linarith [mem_Ioi.mp ht]) _))
          (rpow_pos_of_pos ht _)
    rw [affineEigenUp_def, ite_eq_left_iff.mpr fun h ↦ absurd hc_neg h]
    exact mul_pos (rpow_pos_of_pos hu _) hpos
  · by_cases hc0 : c = 0
    · simp [affineEigenUp_zero_drift, hc0, rpow_pos_of_pos hu]
    · have hc_pos : 0 < c := lt_of_le_of_ne (not_lt.mp hc_neg) (Ne.symm hc0)
      have hκ : 0 < affineDriftScale c σ :=
        div_pos (mul_pos two_pos (abs_pos.mpr hc_pos.ne')) (sq_pos_of_pos hσ)
      have hint := integrableOn_kummerGammaPosMom 0 (q := affineCharRootPos a σ lam)
        hp (div_pos hκ hu)
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (0 : ℕ) *
          Real.exp (-(affineDriftScale c σ / u) * t) *
          t ^ (-affineCharRootNeg a σ lam - 1) * (1 + t) ^ affineCharRootPos a σ lam) (Ioi 0) := by
        refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul continuousOn_const
          ((continuous_const.mul continuous_id).rexp).continuousOn)
          (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne'))
          ((continuous_const.add continuous_id).continuousOn.rpow_const fun _ ht ↦
            Or.inl (by dsimp only [Pi.add_apply, id_eq]; linarith [mem_Ioi.mp ht]))
      have hpos : 0 < kummerGammaPosMom 0 (-affineCharRootNeg a σ lam)
          (affineCharRootPos a σ lam) (affineDriftScale c σ / u) := by
        rw [kummerGammaPosMom_def]
        exact setIntegral_pos_of_continuous_pos isOpen_Ioi ⟨1, zero_lt_one⟩ hint hcont fun t ht ↦ by
          simp only [pow_zero, one_mul]
          exact mul_pos (mul_pos (exp_pos _) (rpow_pos_of_pos ht _))
            (rpow_pos_of_pos (by linarith [mem_Ioi.mp ht]) _)
      rw [affineEigenUp_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hc_neg),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hc0)]
      exact mul_pos (rpow_pos_of_pos hu _) hpos

/-- `affineEigenDown` is strictly positive on $(0, \infty)$. -/
theorem affineEigenDown_pos (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) {u : ℝ} (hu : 0 < u) :
    0 < affineEigenDown a c σ lam u := by
  have hp : 0 < -affineCharRootNeg a σ lam := neg_pos.mpr (affineCharRootNeg_lt_zero a hσ hlam)
  have hq : 0 < affineCharRootPos a σ lam := affineCharRootPos_pos a hσ hlam
  by_cases hc_neg : c < 0
  · rw [affineEigenDown_def, ite_eq_left_iff.mpr fun h ↦ absurd hc_neg h]
    exact mul_pos (rpow_pos_of_pos hu _) (kummerBetaMom_pos (-1) hp hq _)
  · by_cases hc0 : c = 0
    · simp [affineEigenDown_zero_drift, hc0, rpow_pos_of_pos hu]
    · rw [affineEigenDown_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hc_neg),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hc0)]
      exact mul_pos (rpow_pos_of_pos hu _) (kummerBetaMom_pos 1 hp hq _)

/-- Strict positivity of `affineUpConst`, `affineDownConst`, and `affineZeroLimitConst`. -/
theorem affineConsts_pos (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) :
    (c ≠ 0 → 0 < affineUpConst a c σ lam) ∧
      0 < affineDownConst a c σ lam ∧
      (c ≠ 0 → 0 < affineZeroLimitConst a c σ lam) := by
  have hp : 0 < -affineCharRootNeg a σ lam := neg_pos.mpr (affineCharRootNeg_lt_zero a hσ hlam)
  have hq : 0 < affineCharRootPos a σ lam := affineCharRootPos_pos a hσ hlam
  refine ⟨fun hc ↦ ?_, ?_, fun hc ↦ ?_⟩
  · have hκ : 0 < affineDriftScale c σ :=
      div_pos (mul_pos two_pos (abs_pos.mpr hc)) (sq_pos_of_pos hσ)
    rw [affineUpConst_def]
    exact mul_pos (rpow_pos_of_pos hκ _) (Real.Gamma_pos_of_pos (by linarith))
  · by_cases hc0 : c = 0
    · rw [affineDownConst_def, ite_eq_left_iff.mpr fun h ↦ absurd hc0 h]; exact one_pos
    · rw [affineDownConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h hc0]
      simpa [kummerBetaMom_def] using kummerBetaMom_pos 0 hp hq 0
  · have hκ : 0 < affineDriftScale c σ :=
      div_pos (mul_pos two_pos (abs_pos.mpr hc)) (sq_pos_of_pos hσ)
    rw [affineZeroLimitConst_def]
    exact mul_pos (rpow_pos_of_pos hκ _) (Real.Gamma_pos_of_pos hp)

/-- Concrete non-vacuity sanity witness at Euler–Cauchy parameters $a = 1, c = 0, \sigma = 1,
\lambda = 1$, where $\rho_+ = 1$, $\rho_- = -2$, $\psi_\uparrow(2) = 2$, and
$\mathcal{L}^0\psi_\uparrow(2) - \psi_\uparrow(2) = 0$. -/
theorem affineEigenUp_zero_drift_witness :
    affineCharRootPos 1 1 1 = 1 ∧ affineCharRootNeg 1 1 1 = -2 ∧
      affineEigenUp 1 0 1 1 2 = 2 ∧
      affineDiffOp 1 0 1 (affineEigenUp 1 0 1 1) 2 - 1 * affineEigenUp 1 0 1 1 2 = 0 := by
  have hdisc : affineCharDisc 1 1 1 = 9 / 4 := by
    rw [affineCharDisc_def]; norm_num
  have hsqrt : Real.sqrt (affineCharDisc 1 1 1) = 3 / 2 := by
    rw [hdisc, show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpos : affineCharRootPos 1 1 1 = 1 := by
    rw [affineCharRootPos_def, hsqrt]; norm_num
  have hneg : affineCharRootNeg 1 1 1 = -2 := by
    rw [affineCharRootNeg_def, hsqrt]; norm_num
  refine ⟨hpos, hneg, ?_, ?_⟩
  · simp [affineEigenUp_zero_drift, hpos]
  · exact affineDiffOp_affineEigenUp 1 0 1 1 zero_lt_one zero_lt_one (by norm_num)

end FundamentalSystem

end ProbabilityTheory
end
end
