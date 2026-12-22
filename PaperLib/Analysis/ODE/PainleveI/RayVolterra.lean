module

public import PaperLib.Analysis.ODE.PainleveI.LaxPair
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Lax $x$-Transport and Unified 1-Step Ray Volterra Contraction

This module provides two analytical workhorses built on top of
`PaperLib.Analysis.ODE.PainleveI.LaxPair`:

1. **`hasDerivAt_x_lax_defect`** and **`hasDerivAt_x_lax_transport`**: transports the
   $x$-derivative (and in particular the isomonodromic compatibility equation
   $\partial_x \psi = B \psi$) along any complex segment $[\zeta_0, \zeta_1]$ for a
   holomorphic Painlevé I solution $y(x)$ via a weighted $[0, 1]$ Volterra resolvent.
2. **Unified 1-step ray Volterra operator (`mkRayOp2`, `rayVolterraOp`)**: weighted
   integral contraction on `BoundedContinuousFunction (Ici (0 : ℝ)) (ℂ × ℂ)` producing
   subdominant gauge solutions $m(r) \to (0, 1)$ along arbitrary infinite rays, with
   operator-norm bounds and exact ODE/asymptotic lemmas.

## References

* M. Jimbo and T. Miwa, *Monodromy preserving deformation of linear ordinary differential equations
  with rational coefficients. II*, *Physica D* **2** (1981), no. 3, 407–448,
  DOI: 10.1016/0167-2789(81)90021-X.
* A. A. Kapaev, *Quasi-linear Stokes phenomenon for the Painlevé first equation*,
  *J. Phys. A: Math. Gen.* **37** (2004), no. 46, 11149–11167,
  DOI: 10.1088/0305-4470/37/46/005 (MR2101869).
* A. S. Fokas, A. R. Its, A. A. Kapaev, and V. Yu. Novokshenov, *Painlevé Transcendents:
  The Riemann–Hilbert Approach*, Mathematical Surveys and Monographs **128**, AMS,
  Providence, RI, 2006, ISBN 978-0-8218-3651-4 (MR2264522).
-/

public section

namespace PaperLib.Analysis.PainleveI

open Complex Filter MeasureTheory Set
open scoped Topology Interval BoundedContinuousFunction

/-! ### 1. Segment Transport of the Lax $x$-Equation -/

section LaxTransport

private abbrev SegSpace : Type := (Icc (0 : ℝ) 1) →ᵇ (ℂ × ℂ)

private noncomputable def segVolterraOp (L : ℝ) (hL : 0 < L)
    (Afn : ℝ → ℂ × ℂ → ℂ × ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hadd : ∀ s u v, Afn s (u + v) = Afn s u + Afn s v)
    (hsmul : ∀ s (c : ℂ) v, Afn s (c • v) = c • Afn s v)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, ‖Afn s v‖ ≤ C * ‖v‖)
    (hcont : ∀ g : SegSpace,
      ContinuousOn (fun s : ℝ ↦ Real.exp (L * s) • Afn s (g (projIcc (0 : ℝ) 1 zero_le_one s)))
        (Icc (0 : ℝ) 1)) :
    SegSpace →L[ℂ] SegSpace := by
  let funT : SegSpace → Icc (0 : ℝ) 1 → ℂ × ℂ := fun g t ↦
    Real.exp (-L * (t : ℝ)) •
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (L * s) • Afn s (g (projIcc (0 : ℝ) 1 zero_le_one s))
  have hnormT : ∀ (g : SegSpace) (t : Icc (0 : ℝ) 1), ‖funT g t‖ ≤ (C / L) * ‖g‖ := by
    intro g t
    dsimp [funT]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hint_le : ‖∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (L * s) • Afn s (g (projIcc (0 : ℝ) 1 zero_le_one s))‖ ≤
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (L * s) * (C * ‖g‖) := by
      refine intervalIntegral.norm_integral_le_of_norm_le t.property.1 ?_
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).continuousOn.intervalIntegrable)
      filter_upwards with s hs
      have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans t.property.2⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        ((hbd s hs_mem _).trans (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) hC))
        (Real.exp_pos _).le
    have heval : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (L * s) * (C * ‖g‖) =
        (Real.exp (L * (t : ℝ)) - 1) / L * (C * ‖g‖) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ),
          HasDerivAt (fun r ↦ Real.exp (L * r) / L * (C * ‖g‖))
            (Real.exp (L * s) * (C * ‖g‖)) s := fun s _ ↦ by
        have h := (((hasDerivAt_id s).const_mul L).exp.div_const L).mul_const (C * ‖g‖)
        refine h.congr_deriv ?_; dsimp only [id_eq]; field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).continuousOn.intervalIntegrable)]
      simp; ring
    have hexp_c : Real.exp (-L * (t : ℝ)) * Real.exp (L * (t : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (-L * (t : ℝ)) *
          ‖∫ s in (0 : ℝ)..(t : ℝ),
            Real.exp (L * s) • Afn s (g (projIcc (0 : ℝ) 1 zero_le_one s))‖
      _ ≤ Real.exp (-L * (t : ℝ)) * ((Real.exp (L * (t : ℝ)) - 1) / L * (C * ‖g‖)) := by
        rw [← heval]; exact mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
      _ = (1 - Real.exp (-L * (t : ℝ))) * ((C / L) * ‖g‖) := by
        calc Real.exp (-L * (t : ℝ)) * ((Real.exp (L * (t : ℝ)) - 1) / L * (C * ‖g‖))
          _ = (Real.exp (-L * (t : ℝ)) * Real.exp (L * (t : ℝ)) - Real.exp (-L * (t : ℝ))) *
                ((C / L) * ‖g‖) := by ring
          _ = (1 - Real.exp (-L * (t : ℝ))) * ((C / L) * ‖g‖) := by rw [hexp_c]
      _ ≤ 1 * ((C / L) * ‖g‖) := by
        gcongr; linarith [Real.exp_pos (-L * (t : ℝ))]
      _ = (C / L) * ‖g‖ := one_mul _
  have hcontT : ∀ g : SegSpace, Continuous (funT g) := by
    intro g
    have hint_cont : ContinuousOn
        (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t,
          Real.exp (L * s) • Afn s (g (projIcc (0 : ℝ) 1 zero_le_one s)))
        (Icc (0 : ℝ) 1) := by
      have hint01 : IntegrableOn
          (fun s : ℝ ↦ Real.exp (L * s) • Afn s (g (projIcc (0 : ℝ) 1 zero_le_one s)))
          (uIcc (0 : ℝ) 1) volume := by
        rw [uIcc_of_le zero_le_one]
        exact (hcont g).integrableOn_Icc
      have hprim := intervalIntegral.continuousOn_primitive_interval hint01
      simpa [uIcc_of_le zero_le_one] using hprim
    have h1 : Continuous (fun t : Icc (0 : ℝ) 1 ↦ Real.exp (-L * (t : ℝ))) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal)
    exact h1.smul (hint_cont.comp_continuous continuous_subtypeVal fun t ↦ t.property)
  let bcfT : SegSpace → SegSpace := fun g ↦ BoundedContinuousFunction.ofNormedAddCommGroup
    (funT g) (hcontT g) ((C / L) * ‖g‖) (hnormT g)
  let linT : SegSpace →ₗ[ℂ] SegSpace :=
    { toFun := bcfT
      map_add' := fun g₁ g₂ ↦ by
        have heq : ∀ t, funT (g₁ + g₂) t = funT g₁ t + funT g₂ t := fun t ↦ by
          have ht_sub : uIcc (0 : ℝ) (t : ℝ) ⊆ Icc (0 : ℝ) 1 := by
            rw [uIcc_of_le t.property.1]
            exact Icc_subset_Icc le_rfl t.property.2
          have h1 := ((hcont g₁).mono ht_sub).intervalIntegrable (μ := volume)
          have h2 := ((hcont g₂).mono ht_sub).intervalIntegrable (μ := volume)
          dsimp [funT]
          rw [← smul_add, ← intervalIntegral.integral_add h1 h2]
          congr 2; funext s; rw [FunLike.coe_add, Pi.add_apply, hadd, smul_add]
        ext t
        · exact congrArg Prod.fst (heq t)
        · exact congrArg Prod.snd (heq t)
      map_smul' := fun c g ↦ by
        have heq : ∀ t, funT (c • g) t = c • funT g t := fun t ↦ by
          dsimp [funT]
          have hsm : ∀ s, Real.exp (L * s) • Afn s ((c • g) (projIcc (0 : ℝ) 1 zero_le_one s)) =
              c • (Real.exp (L * s) • Afn s (g (projIcc (0 : ℝ) 1 zero_le_one s))) := fun s ↦ by
            rw [FunLike.coe_smul, Pi.smul_apply, hsmul, smul_comm]
          simp_rw [hsm]
          rw [intervalIntegral.integral_smul, smul_comm]
        ext t
        · exact congrArg Prod.fst (heq t)
        · exact congrArg Prod.snd (heq t) }
  exact linT.mkContinuous (C / L)
    (fun g ↦ (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t ↦ hnormT g t)

private lemma segVolterraOp_norm_le {L : ℝ} {hL : 0 < L}
    {Afn : ℝ → ℂ × ℂ → ℂ × ℂ} {C : ℝ} {hC : 0 ≤ C}
    {hadd : ∀ s u v, Afn s (u + v) = Afn s u + Afn s v}
    {hsmul : ∀ s (c : ℂ) v, Afn s (c • v) = c • Afn s v}
    {hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, ‖Afn s v‖ ≤ C * ‖v‖}
    {hcont : ∀ g : SegSpace,
      ContinuousOn (fun s : ℝ ↦ Real.exp (L * s) • Afn s (g (projIcc (0 : ℝ) 1 zero_le_one s)))
        (Icc (0 : ℝ) 1)} :
    ‖segVolterraOp L hL Afn C hC hadd hsmul hbd hcont‖ ≤ C / L := by
  dsimp [segVolterraOp]
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

private lemma segVolterraOp_apply {L : ℝ} {hL : 0 < L}
    {Afn : ℝ → ℂ × ℂ → ℂ × ℂ} {C : ℝ} {hC : 0 ≤ C}
    {hadd : ∀ s u v, Afn s (u + v) = Afn s u + Afn s v}
    {hsmul : ∀ s (c : ℂ) v, Afn s (c • v) = c • Afn s v}
    {hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, ‖Afn s v‖ ≤ C * ‖v‖}
    {hcont : ∀ g : SegSpace,
      ContinuousOn (fun s : ℝ ↦ Real.exp (L * s) • Afn s (g (projIcc (0 : ℝ) 1 zero_le_one s)))
        (Icc (0 : ℝ) 1)}
    (g : SegSpace) (t : Icc (0 : ℝ) 1) :
    segVolterraOp L hL Afn C hC hadd hsmul hbd hcont g t =
      Real.exp (-L * (t : ℝ)) •
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (L * s) • Afn s (g (projIcc (0 : ℝ) 1 zero_le_one s)) :=
  rfl

private lemma continuousOn_seg_laxA (L : ℝ) (ζ₀ δ x yv ypv : ℂ) (g : SegSpace) :
    ContinuousOn
      (fun s : ℝ ↦ Real.exp (L * s) •
        (δ • laxA x yv ypv (ζ₀ + (s : ℂ) * δ) (g (projIcc (0 : ℝ) 1 zero_le_one s))))
      (Icc (0 : ℝ) 1) := by
  have hg : Continuous (fun s : ℝ ↦ g (projIcc (0 : ℝ) 1 zero_le_one s)) :=
    g.continuous.comp continuous_projIcc
  have hγc : Continuous (fun s : ℝ ↦ ζ₀ + (s : ℂ) * δ) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hA : Continuous (fun s : ℝ ↦
      laxA x yv ypv (ζ₀ + (s : ℂ) * δ) (g (projIcc (0 : ℝ) 1 zero_le_one s))) := by
    have heq : (fun s : ℝ ↦
          laxA x yv ypv (ζ₀ + (s : ℂ) * δ) (g (projIcc (0 : ℝ) 1 zero_le_one s))) =
        fun s ↦ (ypv * (g (projIcc (0 : ℝ) 1 zero_le_one s)).1 +
          (2 * (ζ₀ + (s : ℂ) * δ) ^ 2 + 2 * yv * (ζ₀ + (s : ℂ) * δ) + 2 * yv ^ 2 - x) *
            (g (projIcc (0 : ℝ) 1 zero_le_one s)).2,
          2 * ((ζ₀ + (s : ℂ) * δ) - yv) * (g (projIcc (0 : ℝ) 1 zero_le_one s)).1 -
            ypv * (g (projIcc (0 : ℝ) 1 zero_le_one s)).2) := by
      funext s; exact laxA_def x yv ypv (ζ₀ + (s : ℂ) * δ) (g (projIcc (0 : ℝ) 1 zero_le_one s))
    rw [heq]
    exact Continuous.prodMk
      ((continuous_const.mul (continuous_fst.comp hg)).add
        (((((continuous_const.mul (hγc.pow 2)).add (continuous_const.mul hγc)).add
          continuous_const).sub continuous_const).mul (continuous_snd.comp hg)))
      (((continuous_const.mul (hγc.sub continuous_const)).mul (continuous_fst.comp hg)).sub
        (continuous_const.mul (continuous_snd.comp hg)))
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    ((continuous_const (y := δ)).smul hA)).continuousOn

private lemma continuousOn_seg_laxDAx (L : ℝ) (ζ₀ δ yv ypv yppv : ℂ) (g : SegSpace) :
    ContinuousOn
      (fun s : ℝ ↦ Real.exp (L * s) •
        (δ • laxDAx yv ypv yppv (ζ₀ + (s : ℂ) * δ) (g (projIcc (0 : ℝ) 1 zero_le_one s))))
      (Icc (0 : ℝ) 1) := by
  have hg : Continuous (fun s : ℝ ↦ g (projIcc (0 : ℝ) 1 zero_le_one s)) :=
    g.continuous.comp continuous_projIcc
  have hγc : Continuous (fun s : ℝ ↦ ζ₀ + (s : ℂ) * δ) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hD : Continuous (fun s : ℝ ↦
      laxDAx yv ypv yppv (ζ₀ + (s : ℂ) * δ) (g (projIcc (0 : ℝ) 1 zero_le_one s))) := by
    have heq : (fun s : ℝ ↦
          laxDAx yv ypv yppv (ζ₀ + (s : ℂ) * δ) (g (projIcc (0 : ℝ) 1 zero_le_one s))) =
        fun s ↦ (yppv * (g (projIcc (0 : ℝ) 1 zero_le_one s)).1 +
          (2 * ypv * (ζ₀ + (s : ℂ) * δ) + 4 * yv * ypv - 1) *
            (g (projIcc (0 : ℝ) 1 zero_le_one s)).2,
          -2 * ypv * (g (projIcc (0 : ℝ) 1 zero_le_one s)).1 -
            yppv * (g (projIcc (0 : ℝ) 1 zero_le_one s)).2) := by
      funext s
      exact laxDAx_def yv ypv yppv (ζ₀ + (s : ℂ) * δ) (g (projIcc (0 : ℝ) 1 zero_le_one s))
    rw [heq]
    exact Continuous.prodMk
      ((continuous_const.mul (continuous_fst.comp hg)).add
        ((((continuous_const.mul hγc).add continuous_const).sub continuous_const).mul
          (continuous_snd.comp hg)))
      ((continuous_const.mul (continuous_fst.comp hg)).sub
        (continuous_const.mul (continuous_snd.comp hg)))
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    ((continuous_const (y := δ)).smul hD)).continuousOn

/-- Transport of the $x$-derivative defect $\partial_x \psi - B \psi$ along any complex
segment $[\zeta_0, \zeta_1]$ for a holomorphic Painlevé I solution $y(x)$: the defect
evolves by the $\zeta$-Lax flow `laxFlow`. -/
theorem hasDerivAt_x_lax_defect {y : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hy : IsComplexPainleveIOn y U) {x₀ : ℂ} (hx₀ : x₀ ∈ U)
    (ζ₀ ζ₁ : ℂ) (v₀ : ℂ × ℂ) (ψ : ℂ → ℂ → ℂ × ℂ)
    (hψ_ode : ∀ᶠ x in 𝓝 x₀, ∀ ζ : ℂ,
      HasDerivAt (fun w ↦ ψ w x) (laxA x (y x) (deriv y x) ζ (ψ ζ x)) ζ)
    (hψ_x₀ : HasDerivAt (fun x ↦ ψ ζ₀ x) v₀ x₀) :
    HasDerivAt (fun x ↦ ψ ζ₁ x)
      (laxB (y x₀) ζ₁ (ψ ζ₁ x₀) +
        laxFlow x₀ (y x₀) (deriv y x₀) ζ₀ (v₀ - laxB (y x₀) ζ₀ (ψ ζ₀ x₀)) ζ₁) x₀ := by
  let γ : ℝ → ℂ := fun t ↦ ζ₀ + (t : ℂ) * (ζ₁ - ζ₀)
  let δ : ℂ := ζ₁ - ζ₀
  let R : ℝ := ‖ζ₀‖ + ‖δ‖
  have hR_nn : 0 ≤ R := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hy_d1 : HasDerivAt y (deriv y x₀) x₀ :=
    (hy.differentiableOn.differentiableAt (hU.mem_nhds hx₀)).hasDerivAt
  have hy_d2 : HasDerivAt (deriv y) (6 * (y x₀) ^ 2 - x₀) x₀ := by
    have h := ((hy.differentiableOn.deriv hU).differentiableAt (hU.mem_nhds hx₀)).hasDerivAt
    rwa [hy.deriv_deriv_eq hx₀] at h
  let M : ℝ := ‖δ‖ * laxABound (‖x₀‖ + 1) (‖y x₀‖ + 1) (‖deriv y x₀‖ + 1) R + 1
  have hM_pos : 0 < M := by
    have hlb := laxABound_pos (add_nonneg (norm_nonneg x₀) zero_le_one)
      (add_nonneg (norm_nonneg (y x₀)) zero_le_one)
      (add_nonneg (norm_nonneg (deriv y x₀)) zero_le_one) hR_nn
    have : 0 ≤ ‖δ‖ * laxABound (‖x₀‖ + 1) (‖y x₀‖ + 1) (‖deriv y x₀‖ + 1) R :=
      mul_nonneg (norm_nonneg δ) hlb.le
    dsimp [M]; linarith
  let L : ℝ := 2 * M
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hγ_le : ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ ≤ R := fun s hs ↦ by
    calc ‖ζ₀ + (s : ℂ) * δ‖ ≤ ‖ζ₀‖ + ‖(s : ℂ) * δ‖ := norm_add_le _ _
      _ = ‖ζ₀‖ + s * ‖δ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      _ ≤ ‖ζ₀‖ + 1 * ‖δ‖ := by gcongr; exact hs.2
      _ = R := by dsimp [R]; ring
  let P : ℂ → (SegSpace →L[ℂ] SegSpace) := fun x ↦
    segVolterraOp L hL_pos (fun s v ↦ δ • laxA x (y x) (deriv y x) (γ s) v)
      (‖δ‖ * laxABound ‖x‖ ‖y x‖ ‖deriv y x‖ R)
      (mul_nonneg (norm_nonneg _)
        (laxABound_pos (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hR_nn).le)
      (fun s u v ↦ by rw [laxA_add, smul_add])
      (fun s c v ↦ by rw [laxA_smul, smul_comm])
      (fun s hs v ↦ by
        rw [norm_smul]
        have hA_R : ‖deriv y x‖ + 2 * ‖γ s‖ ^ 2 + 2 * ‖y x‖ * ‖γ s‖ + 2 * ‖y x‖ ^ 2 + ‖x‖ +
            2 * ‖γ s‖ + 2 * ‖y x‖ ≤ laxABound ‖x‖ ‖y x‖ ‖deriv y x‖ R := by
          rw [laxABound_def]
          have : ‖γ s‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hγ_le s hs) 2
          nlinarith [norm_nonneg (y x), hγ_le s hs]
        calc ‖δ‖ * ‖laxA x (y x) (deriv y x) (γ s) v‖
          _ ≤ ‖δ‖ * (laxABound ‖x‖ ‖y x‖ ‖deriv y x‖ R * ‖v‖) := by
            gcongr
            exact (norm_laxA_le _ _ _ _ _).trans (mul_le_mul_of_nonneg_right hA_R (norm_nonneg _))
          _ = ‖δ‖ * laxABound ‖x‖ ‖y x‖ ‖deriv y x‖ R * ‖v‖ := by ring)
      (continuousOn_seg_laxA L ζ₀ δ x (y x) (deriv y x))
  have hP_norm : ∀ x : ℂ, ‖P x‖ ≤ (‖δ‖ * laxABound ‖x‖ ‖y x‖ ‖deriv y x‖ R) / L :=
    fun x ↦ segVolterraOp_norm_le
  have hP_apply : ∀ (x : ℂ) (g : SegSpace) (t : Icc (0 : ℝ) 1),
      P x g t = Real.exp (-L * (t : ℝ)) •
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (L * s) •
          (δ • laxA x (y x) (deriv y x) (γ s) (g (projIcc (0 : ℝ) 1 zero_le_one s))) :=
    fun x g t ↦ segVolterraOp_apply g t
  let ypp₀ : ℂ := 6 * (y x₀) ^ 2 - x₀
  let C' : ℝ := ‖δ‖ * (‖ypp₀‖ + 2 * ‖deriv y x₀‖ * R + 4 * ‖y x₀‖ * ‖deriv y x₀‖ + 1 +
    2 * ‖deriv y x₀‖) + 1
  have hC'_nn : 0 ≤ C' := by dsimp [C']; positivity
  let P' : SegSpace →L[ℂ] SegSpace :=
    segVolterraOp L hL_pos (fun s v ↦ δ • laxDAx (y x₀) (deriv y x₀) ypp₀ (γ s) v) C' hC'_nn
      (fun s u v ↦ by ext <;> simp [laxDAx_def] <;> ring)
      (fun s c v ↦ by ext <;> simp [laxDAx_def] <;> ring)
      (fun s hs v ↦ by
        rw [norm_smul]
        have hD_le : ‖laxDAx (y x₀) (deriv y x₀) ypp₀ (γ s) v‖ ≤
            (‖ypp₀‖ + 2 * ‖deriv y x₀‖ * R + 4 * ‖y x₀‖ * ‖deriv y x₀‖ + 1 + 2 * ‖deriv y x₀‖) *
              ‖v‖ := by
          rw [laxDAx_def, Prod.norm_def]; apply max_le
          · have hp : ‖2 * deriv y x₀ * γ s + 4 * y x₀ * deriv y x₀ - 1‖ ≤
                2 * ‖deriv y x₀‖ * R + 4 * ‖y x₀‖ * ‖deriv y x₀‖ + 1 := by
              calc ‖2 * deriv y x₀ * γ s + 4 * y x₀ * deriv y x₀ - 1‖
                _ ≤ ‖2 * deriv y x₀ * γ s + 4 * y x₀ * deriv y x₀‖ + 1 := by
                  simpa using norm_sub_le (2 * deriv y x₀ * γ s + 4 * y x₀ * deriv y x₀) 1
                _ ≤ ‖2 * deriv y x₀ * γ s‖ + ‖4 * y x₀ * deriv y x₀‖ + 1 := by
                  gcongr; exact norm_add_le _ _
                _ = 2 * ‖deriv y x₀‖ * ‖γ s‖ + 4 * ‖y x₀‖ * ‖deriv y x₀‖ + 1 := by simp
                _ ≤ 2 * ‖deriv y x₀‖ * R + 4 * ‖y x₀‖ * ‖deriv y x₀‖ + 1 := by
                  gcongr; exact hγ_le s hs
            calc ‖ypp₀ * v.1 + (2 * deriv y x₀ * γ s + 4 * y x₀ * deriv y x₀ - 1) * v.2‖
              _ ≤ ‖ypp₀‖ * ‖v.1‖ + ‖2 * deriv y x₀ * γ s + 4 * y x₀ * deriv y x₀ - 1‖ * ‖v.2‖ :=
                (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
              _ ≤ ‖ypp₀‖ * ‖v‖ + (2 * ‖deriv y x₀‖ * R + 4 * ‖y x₀‖ * ‖deriv y x₀‖ + 1) * ‖v‖ := by
                gcongr
                · exact norm_fst_le v
                · exact norm_snd_le v
              _ ≤ _ := by nlinarith [norm_nonneg v, norm_nonneg (deriv y x₀)]
          · calc ‖-2 * deriv y x₀ * v.1 - ypp₀ * v.2‖
              _ ≤ ‖-2 * deriv y x₀ * v.1‖ + ‖ypp₀ * v.2‖ := norm_sub_le _ _
              _ = 2 * ‖deriv y x₀‖ * ‖v.1‖ + ‖ypp₀‖ * ‖v.2‖ := by simp
              _ ≤ 2 * ‖deriv y x₀‖ * ‖v‖ + ‖ypp₀‖ * ‖v‖ := by
                gcongr
                · exact norm_fst_le v
                · exact norm_snd_le v
              _ ≤ _ := by
                have h0 : 0 ≤ 2 * ‖deriv y x₀‖ * R + 4 * ‖y x₀‖ * ‖deriv y x₀‖ + 1 := by positivity
                nlinarith [norm_nonneg v]
        calc ‖δ‖ * ‖laxDAx (y x₀) (deriv y x₀) ypp₀ (γ s) v‖
          _ ≤ ‖δ‖ * ((‖ypp₀‖ + 2 * ‖deriv y x₀‖ * R + 4 * ‖y x₀‖ * ‖deriv y x₀‖ + 1 +
                2 * ‖deriv y x₀‖) * ‖v‖) := by gcongr
          _ ≤ C' * ‖v‖ := by dsimp [C']; nlinarith [norm_nonneg v])
      (continuousOn_seg_laxDAx L ζ₀ δ (y x₀) (deriv y x₀) ypp₀)
  have hP'_apply : ∀ (g : SegSpace) (t : Icc (0 : ℝ) 1),
      P' g t = Real.exp (-L * (t : ℝ)) •
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (L * s) •
          (δ • laxDAx (y x₀) (deriv y x₀) ypp₀ (γ s) (g (projIcc (0 : ℝ) 1 zero_le_one s))) :=
    fun g t ↦ segVolterraOp_apply g t
  have hP_deriv : HasDerivAt P P' x₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hcoeff_y := (hasDerivAt_iff_isLittleO_nhds_zero.mp hy_d1).bound
    have hcoeff_yp := (hasDerivAt_iff_isLittleO_nhds_zero.mp hy_d2).bound
    have hcoeff_y2 : HasDerivAt (fun x ↦ (y x) ^ 2) (2 * y x₀ * deriv y x₀) x₀ := by
      have h := hy_d1.pow 2
      refine h.congr_deriv ?_; ring
    have hcoeff_y2o := (hasDerivAt_iff_isLittleO_nhds_zero.mp hcoeff_y2).bound
    let ε : ℝ := c * L / (4 * (‖δ‖ * (R + 2) + 1))
    have hε : 0 < ε := by dsimp [ε]; positivity
    filter_upwards [hcoeff_y hε, hcoeff_yp hε, hcoeff_y2o hε] with h hy1o hy2o hy2sqo
    rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
    intro g
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro t
    have hdiff_pt : (P (x₀ + h) - P x₀ - h • P') g t =
        Real.exp (-L * (t : ℝ)) •
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (L * s) •
            (δ • (laxA (x₀ + h) (y (x₀ + h)) (deriv y (x₀ + h)) (γ s)
                    (g (projIcc (0 : ℝ) 1 zero_le_one s)) -
                  laxA x₀ (y x₀) (deriv y x₀) (γ s) (g (projIcc (0 : ℝ) 1 zero_le_one s)) -
                  h • laxDAx (y x₀) (deriv y x₀) ypp₀ (γ s)
                    (g (projIcc (0 : ℝ) 1 zero_le_one s)))) := by
      simp only [sub_apply, smul_apply, hP_apply, hP'_apply]
      have ht_sub : uIcc (0 : ℝ) (t : ℝ) ⊆ Icc (0 : ℝ) 1 := by
        rw [uIcc_of_le t.property.1]
        exact Icc_subset_Icc le_rfl t.property.2
      have h1 := ((continuousOn_seg_laxA L ζ₀ δ (x₀ + h) (y (x₀ + h)) (deriv y (x₀ + h)) g).mono
        ht_sub).intervalIntegrable (μ := volume)
      have h2 := ((continuousOn_seg_laxA L ζ₀ δ x₀ (y x₀) (deriv y x₀) g).mono
        ht_sub).intervalIntegrable (μ := volume)
      have h3 := ((continuousOn_seg_laxDAx L ζ₀ δ (y x₀) (deriv y x₀) ypp₀ g).mono
        ht_sub).intervalIntegrable (μ := volume)
      have h3' : IntervalIntegrable (fun s : ℝ ↦
          h • Real.exp (L * s) • δ • laxDAx (y x₀) (deriv y x₀) ypp₀ (γ s)
            (g (projIcc (0 : ℝ) 1 zero_le_one s)))
          volume 0 (t : ℝ) := h3.smul h
      rw [smul_comm h (Real.exp (-L * (t : ℝ))), ← smul_sub, ← smul_sub,
        ← intervalIntegral.integral_smul h, ← intervalIntegral.integral_sub h1 h2,
        ← intervalIntegral.integral_sub (h1.sub h2) h3']
      congr 2; funext s; dsimp only [γ, δ]
      rw [smul_comm h (Real.exp (L * s)), ← smul_sub, ← smul_sub,
        ← smul_sub, smul_comm h (ζ₁ - ζ₀), ← smul_sub]
    rw [hdiff_pt, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hpt_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : ℂ × ℂ,
        ‖δ • (laxA (x₀ + h) (y (x₀ + h)) (deriv y (x₀ + h)) (γ s) v -
              laxA x₀ (y x₀) (deriv y x₀) (γ s) v -
              h • laxDAx (y x₀) (deriv y x₀) ypp₀ (γ s) v)‖ ≤ (c * L * ‖h‖) * ‖v‖ := by
      intro s hs v
      let r1 : ℂ := deriv y (x₀ + h) - deriv y x₀ - h * ypp₀
      let r2 : ℂ := y (x₀ + h) - y x₀ - h * deriv y x₀
      let r3 : ℂ := (y (x₀ + h)) ^ 2 - (y x₀) ^ 2 - h * (2 * y x₀ * deriv y x₀)
      have hr1 : ‖r1‖ ≤ ε * ‖h‖ := by simpa [r1, ypp₀, smul_eq_mul] using hy2o
      have hr2 : ‖r2‖ ≤ ε * ‖h‖ := by simpa [r2, smul_eq_mul] using hy1o
      have hr3 : ‖r3‖ ≤ ε * ‖h‖ := by simpa [r3, smul_eq_mul] using hy2sqo
      have halg : laxA (x₀ + h) (y (x₀ + h)) (deriv y (x₀ + h)) (γ s) v -
            laxA x₀ (y x₀) (deriv y x₀) (γ s) v -
            h • laxDAx (y x₀) (deriv y x₀) ypp₀ (γ s) v =
          (r1 * v.1 + (2 * γ s * r2 + 2 * r3) * v.2, -2 * r2 * v.1 - r1 * v.2) := by
        ext <;> simp [laxA_def, laxDAx_def, r1, r2, r3] <;> ring
      rw [halg, norm_smul]
      have hvec : ‖(r1 * v.1 + (2 * γ s * r2 + 2 * r3) * v.2, -2 * r2 * v.1 - r1 * v.2)‖ ≤
          (2 * R + 3) * (ε * ‖h‖) * ‖v‖ := by
        rw [Prod.norm_def]; apply max_le
        · calc ‖r1 * v.1 + (2 * γ s * r2 + 2 * r3) * v.2‖
            _ ≤ ‖r1‖ * ‖v.1‖ + (2 * ‖γ s‖ * ‖r2‖ + 2 * ‖r3‖) * ‖v.2‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul]
              gcongr
              calc ‖2 * γ s * r2 + 2 * r3‖ ≤ ‖2 * γ s * r2‖ + ‖2 * r3‖ := norm_add_le _ _
                _ = 2 * ‖γ s‖ * ‖r2‖ + 2 * ‖r3‖ := by simp
            _ ≤ (ε * ‖h‖) * ‖v‖ + (2 * R * (ε * ‖h‖) + 2 * (ε * ‖h‖)) * ‖v‖ := by
              gcongr
              · exact norm_fst_le v
              · exact hγ_le s hs
              · exact norm_snd_le v
            _ = (2 * R + 3) * (ε * ‖h‖) * ‖v‖ := by ring
        · calc ‖-2 * r2 * v.1 - r1 * v.2‖
            _ ≤ ‖-2 * r2 * v.1‖ + ‖r1 * v.2‖ := norm_sub_le _ _
            _ = 2 * ‖r2‖ * ‖v.1‖ + ‖r1‖ * ‖v.2‖ := by simp
            _ ≤ 2 * (ε * ‖h‖) * ‖v‖ + (ε * ‖h‖) * ‖v‖ := by
              gcongr
              · exact norm_fst_le v
              · exact norm_snd_le v
            _ ≤ (2 * R + 3) * (ε * ‖h‖) * ‖v‖ := by
              have : 0 ≤ 2 * R * (ε * ‖h‖) * ‖v‖ := by positivity
              linarith
      calc ‖δ‖ * ‖(r1 * v.1 + (2 * γ s * r2 + 2 * r3) * v.2, -2 * r2 * v.1 - r1 * v.2)‖
        _ ≤ ‖δ‖ * ((2 * R + 3) * (ε * ‖h‖) * ‖v‖) := by gcongr
        _ ≤ (c * L * ‖h‖) * ‖v‖ := by
          have hcoef : ‖δ‖ * (2 * R + 3) * ε ≤ c * L := by
            dsimp [ε]
            have hden_pos : 0 < 4 * (‖δ‖ * (R + 2) + 1) := by positivity
            have hle : ‖δ‖ * (2 * R + 3) ≤ 4 * (‖δ‖ * (R + 2) + 1) := by
              nlinarith [norm_nonneg δ]
            calc ‖δ‖ * (2 * R + 3) * (c * L / (4 * (‖δ‖ * (R + 2) + 1)))
              _ = (c * L) * (‖δ‖ * (2 * R + 3) / (4 * (‖δ‖ * (R + 2) + 1))) := by ring
              _ ≤ (c * L) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden_pos).mpr hle)
                (by positivity)
              _ = c * L := mul_one _
          calc ‖δ‖ * ((2 * R + 3) * (ε * ‖h‖) * ‖v‖)
            _ = (‖δ‖ * (2 * R + 3) * ε) * (‖h‖ * ‖v‖) := by ring
            _ ≤ (c * L) * (‖h‖ * ‖v‖) := mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = (c * L * ‖h‖) * ‖v‖ := by ring
    have hint_le : ‖∫ s in (0 : ℝ)..(t : ℝ), Real.exp (L * s) •
          (δ • (laxA (x₀ + h) (y (x₀ + h)) (deriv y (x₀ + h)) (γ s)
                  (g (projIcc (0 : ℝ) 1 zero_le_one s)) -
                laxA x₀ (y x₀) (deriv y x₀) (γ s) (g (projIcc (0 : ℝ) 1 zero_le_one s)) -
                h • laxDAx (y x₀) (deriv y x₀) ypp₀ (γ s)
                  (g (projIcc (0 : ℝ) 1 zero_le_one s))))‖ ≤
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (L * s) * (c * L * ‖h‖ * ‖g‖) := by
      refine intervalIntegral.norm_integral_le_of_norm_le t.property.1 ?_
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).continuousOn.intervalIntegrable)
      filter_upwards with s hs
      have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans t.property.2⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        ((hpt_bd s hs_mem _).trans
          (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (by positivity)))
        (Real.exp_pos _).le
    have heval : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (L * s) * (c * L * ‖h‖ * ‖g‖) =
        (Real.exp (L * (t : ℝ)) - 1) * (c * ‖h‖ * ‖g‖) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ),
          HasDerivAt (fun r ↦ Real.exp (L * r) * (c * ‖h‖ * ‖g‖))
            (Real.exp (L * s) * (c * L * ‖h‖ * ‖g‖)) s := fun s _ ↦ by
        have h' := (((hasDerivAt_id s).const_mul L).exp).mul_const (c * ‖h‖ * ‖g‖)
        refine h'.congr_deriv ?_; dsimp only [id_eq]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).continuousOn.intervalIntegrable)]
      simp; ring
    have hexp_c : Real.exp (-L * (t : ℝ)) * Real.exp (L * (t : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (-L * (t : ℝ)) * ‖∫ s in (0 : ℝ)..(t : ℝ), _‖
      _ ≤ Real.exp (-L * (t : ℝ)) * ((Real.exp (L * (t : ℝ)) - 1) * (c * ‖h‖ * ‖g‖)) := by
        rw [← heval]; exact mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
      _ = (1 - Real.exp (-L * (t : ℝ))) * (c * ‖h‖ * ‖g‖) := by
        calc Real.exp (-L * (t : ℝ)) * ((Real.exp (L * (t : ℝ)) - 1) * (c * ‖h‖ * ‖g‖))
          _ = (Real.exp (-L * (t : ℝ)) * Real.exp (L * (t : ℝ)) - Real.exp (-L * (t : ℝ))) *
                (c * ‖h‖ * ‖g‖) := by ring
          _ = (1 - Real.exp (-L * (t : ℝ))) * (c * ‖h‖ * ‖g‖) := by rw [hexp_c]
      _ ≤ 1 * (c * ‖h‖ * ‖g‖) := by gcongr; linarith [Real.exp_pos (-L * (t : ℝ))]
      _ = c * ‖h‖ * ‖g‖ := one_mul _
  have hP_half : ∀ᶠ x in 𝓝 x₀, ‖P x‖ ≤ 1 / 2 := by
    have hx_near : ∀ᶠ x in 𝓝 x₀, ‖x‖ ≤ ‖x₀‖ + 1 :=
      (continuousAt_id.norm).eventually (Iic_mem_nhds (show ‖id x₀‖ < ‖x₀‖ + 1 by simp))
    have hy_near : ∀ᶠ x in 𝓝 x₀, ‖y x‖ ≤ ‖y x₀‖ + 1 :=
      (hy_d1.continuousAt.norm).eventually (Iic_mem_nhds (by linarith))
    have hyp_near : ∀ᶠ x in 𝓝 x₀, ‖deriv y x‖ ≤ ‖deriv y x₀‖ + 1 :=
      (hy_d2.continuousAt.norm).eventually (Iic_mem_nhds (by linarith))
    filter_upwards [hx_near, hy_near, hyp_near] with x hx hy1 hy2
    have hbd_le : laxABound ‖x‖ ‖y x‖ ‖deriv y x‖ R ≤
        laxABound (‖x₀‖ + 1) (‖y x₀‖ + 1) (‖deriv y x₀‖ + 1) R := by
      rw [laxABound_def, laxABound_def]
      have hsq : ‖y x‖ ^ 2 ≤ (‖y x₀‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy1 2
      nlinarith [norm_nonneg (y x)]
    calc ‖P x‖ ≤ (‖δ‖ * laxABound ‖x‖ ‖y x‖ ‖deriv y x‖ R) / L := hP_norm x
      _ ≤ M / (2 * M) := by
        dsimp [L]; gcongr; dsimp [M]; nlinarith [norm_nonneg δ]
      _ = 1 / 2 := by field_simp
  let mkConst : (ℂ × ℂ) →L[ℂ] SegSpace :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ BoundedContinuousFunction.ofNormedAddCommGroup
          (fun t : Icc (0 : ℝ) 1 ↦ Real.exp (-L * (t : ℝ)) • v)
          ((Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal)).smul
            continuous_const)
          ‖v‖ (fun t ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            have h1 : Real.exp (-L * (t : ℝ)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [t.property.1])
            exact mul_le_of_le_one_left (norm_nonneg v) h1)
        map_add' := fun u v ↦ by
          ext t
          · exact congrArg Prod.fst (smul_add (Real.exp (-L * (t : ℝ))) u v)
          · exact congrArg Prod.snd (smul_add (Real.exp (-L * (t : ℝ))) u v)
        map_smul' := fun c v ↦ by
          ext t
          · exact congrArg Prod.fst (smul_comm (Real.exp (-L * (t : ℝ))) c v)
          · exact congrArg Prod.snd (smul_comm (Real.exp (-L * (t : ℝ))) c v) }
      1 (fun v ↦ by
        rw [one_mul]
        exact (BoundedContinuousFunction.norm_le (norm_nonneg v)).mpr fun t ↦ by
          dsimp
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          have h1 : Real.exp (-L * (t : ℝ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [t.property.1])
          exact mul_le_of_le_one_left (norm_nonneg v) h1)
  let g₀ : ℂ → SegSpace := fun x ↦ mkConst (ψ ζ₀ x)
  have hg₀_d : HasDerivAt g₀ (mkConst v₀) x₀ :=
    mkConst.hasFDerivAt.comp_hasDerivAt x₀ hψ_x₀
  let g : ℂ → SegSpace := fun x ↦
    if h : ‖P x‖ ≤ 1 / 2 then linResolvent (P x) h (g₀ x) else 0
  have hg_eq : ∀ᶠ x in 𝓝 x₀, g x = g₀ x + P x (g x) := by
    filter_upwards [hP_half] with x hx
    simp only [g, hx, ↓reduceDIte]
    exact linResolvent_eq (P x) hx (g₀ x)
  have hg_matches : ∀ᶠ x in 𝓝 x₀, ∀ t : Icc (0 : ℝ) 1,
      g x t = Real.exp (-L * (t : ℝ)) • ψ (γ (t : ℝ)) x := by
    filter_upwards [hP_half, hψ_ode] with x hx hode
    have hψ_cont : Continuous (fun t : ℝ ↦ ψ (γ t) x) :=
      (continuous_iff_continuousAt.mpr fun w ↦ (hode w).continuousAt).comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont.continuousOn
    let gψ : SegSpace := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : Icc (0 : ℝ) 1 ↦ Real.exp (-L * (t : ℝ)) • ψ (γ (t : ℝ)) x)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal)).smul
        (hψ_cont.comp continuous_subtypeVal))
      (max B 0) (fun t ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h1 : Real.exp (-L * (t : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [t.property.1])
        exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans ((hB t t.property).trans
            (le_max_left _ _)))
    have hgψ_fix : gψ = g₀ x + P x gψ := by
      have hpt : ∀ t : Icc (0 : ℝ) 1, gψ t = (g₀ x + P x gψ) t := by
        intro t
        rw [FunLike.coe_add, Pi.add_apply, hP_apply]
        change Real.exp (-L * (t : ℝ)) • ψ (γ (t : ℝ)) x =
          Real.exp (-L * (t : ℝ)) • ψ ζ₀ x +
            Real.exp (-L * (t : ℝ)) • ∫ s in (0 : ℝ)..(t : ℝ),
              Real.exp (L * s) •
                (δ • laxA x (y x) (deriv y x) (γ s) (gψ (projIcc (0 : ℝ) 1 zero_le_one s)))
        rw [← smul_add]
        congr 1
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ ↦ ψ (γ s) x)
          (f' := fun s : ℝ ↦ δ • laxA x (y x) (deriv y x) (γ s) (ψ (γ s) x))
          (a := (0 : ℝ)) (b := (t : ℝ))
          (fun s _ ↦ by
            have hγd : HasDerivAt γ δ s := by
              simpa [γ, δ] using
                ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const δ).const_add ζ₀
            have hcomp := ((hode (γ s)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hγd
            simpa [Function.comp_def, smul_eq_mul] using hcomp)
          (((continuousOn_seg_laxA L ζ₀ δ x (y x) (deriv y x) gψ).congr fun s hs ↦ by
            have hcl : (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) = s :=
              congrArg Subtype.val (projIcc_of_mem zero_le_one hs)
            symm
            change Real.exp (L * s) • (δ • laxA x (y x) (deriv y x) (γ s)
              (Real.exp (-L * (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) •
                ψ (γ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) x)) = _
            rw [hcl, ← Complex.coe_smul (Real.exp (-L * s)), laxA_smul, smul_comm δ,
              Complex.coe_smul, smul_smul, ← Real.exp_add]
            have : L * s + -L * s = 0 := by ring
            rw [this, Real.exp_zero, one_smul]).mono (by
              rw [uIcc_of_le t.property.1]
              exact Icc_subset_Icc le_rfl t.property.2)).intervalIntegrable
        have hγ0 : γ 0 = ζ₀ := by simp [γ]
        rw [hγ0] at hftc
        have hint_eq : ∫ s in (0 : ℝ)..(t : ℝ),
              Real.exp (L * s) •
                (δ • laxA x (y x) (deriv y x) (γ s) (gψ (projIcc (0 : ℝ) 1 zero_le_one s))) =
            ∫ s in (0 : ℝ)..(t : ℝ), δ • laxA x (y x) (deriv y x) (γ s) (ψ (γ s) x) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le t.property.1] at hs
          have hcl : (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) = s :=
            congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hs.1, hs.2.trans t.property.2⟩)
          change Real.exp (L * s) • (δ • laxA x (y x) (deriv y x) (γ s)
            (Real.exp (-L * (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) •
              ψ (γ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) x)) = _
          rw [hcl, ← Complex.coe_smul (Real.exp (-L * s)), laxA_smul, smul_comm δ,
            Complex.coe_smul, smul_smul, ← Real.exp_add]
          have : L * s + -L * s = 0 := by ring
          rw [this, Real.exp_zero, one_smul]
        rw [hint_eq, hftc]; abel
      ext t
      · exact congrArg Prod.fst (hpt t)
      · exact congrArg Prod.snd (hpt t)
    have huniq : gψ = g x := by
      simp only [g, hx, ↓reduceDIte]
      exact linResolvent_unique (P x) hx (g₀ x) gψ hgψ_fix
    intro t; exact congrFun (congrArg DFunLike.coe huniq.symm) t
  have hg_d : HasDerivAt g
      (linResolvent (P x₀) hP_half.self_of_nhds (mkConst v₀ + P' (g x₀))) x₀ :=
    hasDerivAt_linResolvent hP_half hP_half.self_of_nhds hP_deriv hg₀_d g hg_eq
  let v : SegSpace := linResolvent (P x₀) hP_half.self_of_nhds (mkConst v₀ + P' (g x₀))
  have hv_fix : v = mkConst v₀ + P' (g x₀) + P x₀ v :=
    linResolvent_eq (P x₀) hP_half.self_of_nhds _
  let u : ℝ → ℂ × ℂ := fun t ↦ Real.exp (L * t) • v (projIcc (0 : ℝ) 1 zero_le_one t)
  let d₀ : ℂ × ℂ := v₀ - laxB (y x₀) ζ₀ (ψ ζ₀ x₀)
  let b : ℝ → ℂ × ℂ := fun t ↦
    laxB (y x₀) (γ t) (ψ (γ t) x₀) + laxFlow x₀ (y x₀) (deriv y x₀) ζ₀ d₀ (γ t)
  have hode_x₀ := hψ_ode.self_of_nhds
  have hg_x₀ := hg_matches.self_of_nhds
  have hu_int : ∀ t ∈ Icc (0 : ℝ) 1, u t = v₀ + ∫ s in (0 : ℝ)..t,
      (δ • laxDAx (y x₀) (deriv y x₀) ypp₀ (γ s) (ψ (γ s) x₀) +
       δ • laxA x₀ (y x₀) (deriv y x₀) (γ s) (u s)) := by
    intro t ht
    let t' : Icc (0 : ℝ) 1 := ⟨t, ht⟩
    have hv_t := congrFun (congrArg DFunLike.coe hv_fix) t'
    rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_add, Pi.add_apply, hP'_apply, hP_apply] at hv_t
    have hu_t : u t = Real.exp (L * t) • v t' := by
      dsimp [u, t']
      rw [projIcc_of_mem zero_le_one ht]
    rw [hu_t, hv_t]
    have hmk_t : mkConst v₀ t' = Real.exp (-L * t) • v₀ := rfl
    rw [hmk_t]
    change Real.exp (L * t) • ((Real.exp (-L * t) • v₀ +
        Real.exp (-L * t) • ∫ s in (0 : ℝ)..t, Real.exp (L * s) •
          (δ • laxDAx (y x₀) (deriv y x₀) ypp₀ (γ s)
            (g x₀ (projIcc (0 : ℝ) 1 zero_le_one s)))) +
        Real.exp (-L * t) • ∫ s in (0 : ℝ)..t, Real.exp (L * s) •
          (δ • laxA x₀ (y x₀) (deriv y x₀) (γ s) (v (projIcc (0 : ℝ) 1 zero_le_one s)))) = _
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, ← Real.exp_add]
    have hexp0 : L * t + -L * t = 0 := by ring
    rw [hexp0, Real.exp_zero, one_smul, one_smul, one_smul, add_assoc]
    congr 1
    have h1_int := ((continuousOn_seg_laxDAx L ζ₀ δ (y x₀) (deriv y x₀) ypp₀ (g x₀)).mono
      (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
      (μ := volume)
    have h2_int := ((continuousOn_seg_laxA L ζ₀ δ x₀ (y x₀) (deriv y x₀) v).mono
      (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
      (μ := volume)
    dsimp only [γ, δ]
    dsimp only [δ] at h1_int h2_int
    rw [← intervalIntegral.integral_add h1_int h2_int]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    have hg_s : g x₀ (projIcc (0 : ℝ) 1 zero_le_one s) = Real.exp (-L * s) • ψ (γ s) x₀ := by
      rw [projIcc_of_mem zero_le_one hs_mem]; exact hg_x₀ ⟨s, hs_mem⟩
    rw [hg_s]
    have hlaxDAx_smul : ∀ (r : ℝ) (w : ℂ × ℂ),
        laxDAx (y x₀) (deriv y x₀) ypp₀ (γ s) (r • w) =
          r • laxDAx (y x₀) (deriv y x₀) ypp₀ (γ s) w := fun r w ↦ by
      rw [← Complex.coe_smul r, ← Complex.coe_smul r]
      ext <;> simp [laxDAx_def] <;> ring
    rw [hlaxDAx_smul, smul_comm δ (Real.exp (-L * s)), smul_smul, ← Real.exp_add]
    have hexp_s : L * s + -L * s = 0 := by ring
    rw [hexp_s, Real.exp_zero, one_smul]
    congr 1
    dsimp [u]
    rw [← Complex.coe_smul (Real.exp (L * s)), ← Complex.coe_smul (Real.exp (L * s)),
      laxA_smul, smul_comm]
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (v.continuous.comp continuous_projIcc)).continuousOn
  have hγc : Continuous γ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hψ_cont₀ : Continuous (fun s : ℝ ↦ ψ (γ s) x₀) :=
    (continuous_iff_continuousAt.mpr fun w ↦ (hode_x₀ w).continuousAt).comp hγc
  have hflow_cont : Continuous (fun s : ℝ ↦ laxFlow x₀ (y x₀) (deriv y x₀) ζ₀ d₀ (γ s)) :=
    (continuous_iff_continuousAt.mpr fun w ↦ (hasDerivAt_laxFlow _ _ _ _ _ w).continuousAt).comp hγc
  have hb_cont : ContinuousOn b (Icc (0 : ℝ) 1) := by
    have hB : Continuous (fun s : ℝ ↦ laxB (y x₀) (γ s) (ψ (γ s) x₀)) := by
      have heq : (fun s : ℝ ↦ laxB (y x₀) (γ s) (ψ (γ s) x₀)) =
          fun s ↦ (-(γ s + 2 * y x₀) * (ψ (γ s) x₀).2, -(ψ (γ s) x₀).1) := by
        funext s; exact laxB_def (y x₀) (γ s) (ψ (γ s) x₀)
      rw [heq]
      exact Continuous.prodMk
        (((hγc.add continuous_const).neg).mul (continuous_snd.comp hψ_cont₀))
        (continuous_fst.comp hψ_cont₀).neg
    exact (hB.add hflow_cont).continuousOn
  have hzero_seg : ∀ t ∈ Icc (0 : ℝ) 1, u t - b t = 0 := by
    refine lax_ode_unique_segment (x := x₀) (y := y x₀) (yp := deriv y x₀)
      (ζ₀ := ζ₀) (ζ₁ := ζ₁) (u := fun t ↦ u t - b t) (v := fun _ ↦ 0)
      (hu_cont.sub hb_cont) continuousOn_const
      (fun t ht ↦ ?_)
      (fun t _ ↦ by simpa [laxA_zero] using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℂ × ℂ))
      (by
        have h0 := hu_int 0 (left_mem_Icc.mpr zero_le_one)
        simp only [intervalIntegral.integral_same, add_zero] at h0
        have hb0 : b 0 = v₀ := by
          dsimp [b, d₀]
          have hγ0 : γ 0 = ζ₀ := by simp [γ]
          rw [hγ0, laxFlow_eval_self]; abel
        rw [h0, hb0, sub_self])
    have hu_d : HasDerivWithinAt u
        (δ • laxDAx (y x₀) (deriv y x₀) ypp₀ (γ t) (ψ (γ t) x₀) +
         δ • laxA x₀ (y x₀) (deriv y x₀) (γ t) (u t)) (Icc (0 : ℝ) 1) t := by
      have hu_c : Continuous u :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
          (v.continuous.comp continuous_projIcc)
      have hint_c : Continuous (fun s : ℝ ↦
          δ • laxDAx (y x₀) (deriv y x₀) ypp₀ (γ s) (ψ (γ s) x₀) +
          δ • laxA x₀ (y x₀) (deriv y x₀) (γ s) (u s)) := by
        have hD : Continuous (fun s : ℝ ↦ laxDAx (y x₀) (deriv y x₀) ypp₀ (γ s) (ψ (γ s) x₀)) := by
          have heq : (fun s : ℝ ↦ laxDAx (y x₀) (deriv y x₀) ypp₀ (γ s) (ψ (γ s) x₀)) =
              fun s ↦ (ypp₀ * (ψ (γ s) x₀).1 +
                (2 * deriv y x₀ * γ s + 4 * y x₀ * deriv y x₀ - 1) * (ψ (γ s) x₀).2,
                -2 * deriv y x₀ * (ψ (γ s) x₀).1 - ypp₀ * (ψ (γ s) x₀).2) := by
            funext s; exact laxDAx_def (y x₀) (deriv y x₀) ypp₀ (γ s) (ψ (γ s) x₀)
          rw [heq]
          exact Continuous.prodMk
            ((continuous_const.mul (continuous_fst.comp hψ_cont₀)).add
              ((((continuous_const.mul hγc).add continuous_const).sub continuous_const).mul
                (continuous_snd.comp hψ_cont₀)))
            ((continuous_const.mul (continuous_fst.comp hψ_cont₀)).sub
              (continuous_const.mul (continuous_snd.comp hψ_cont₀)))
        have hA : Continuous (fun s : ℝ ↦ laxA x₀ (y x₀) (deriv y x₀) (γ s) (u s)) := by
          have heq : (fun s : ℝ ↦ laxA x₀ (y x₀) (deriv y x₀) (γ s) (u s)) =
              fun s ↦ (deriv y x₀ * (u s).1 +
                (2 * (γ s) ^ 2 + 2 * y x₀ * γ s + 2 * (y x₀) ^ 2 - x₀) * (u s).2,
                2 * (γ s - y x₀) * (u s).1 - deriv y x₀ * (u s).2) := by
            funext s; exact laxA_def x₀ (y x₀) (deriv y x₀) (γ s) (u s)
          rw [heq]
          exact Continuous.prodMk
            ((continuous_const.mul (continuous_fst.comp hu_c)).add
              (((((continuous_const.mul (hγc.pow 2)).add
                (continuous_const.mul hγc)).add
                continuous_const).sub continuous_const).mul
                (continuous_snd.comp hu_c)))
            (((continuous_const.mul (hγc.sub continuous_const)).mul
              (continuous_fst.comp hu_c)).sub
              (continuous_const.mul (continuous_snd.comp hu_c)))
        exact ((continuous_const (y := δ)).smul hD).add ((continuous_const (y := δ)).smul hA)
      have hftc := (intervalIntegral.integral_hasDerivAt_right
        (hint_c.intervalIntegrable 0 t)
        (hint_c.stronglyMeasurableAtFilter volume (𝓝 t))
        hint_c.continuousAt).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
      exact (hftc.const_add v₀).congr hu_int (hu_int t ht)
    have hγd : HasDerivAt γ δ t := by
      simpa [γ, δ] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const δ).const_add ζ₀
    have hb_d : HasDerivAt b
        (δ • (laxDBl (ψ (γ t) x₀) +
          laxB (y x₀) (γ t) (laxA x₀ (y x₀) (deriv y x₀) (γ t) (ψ (γ t) x₀))) +
         δ • laxA x₀ (y x₀) (deriv y x₀) (γ t) (laxFlow x₀ (y x₀) (deriv y x₀) ζ₀ d₀ (γ t))) t := by
      have hψd : HasDerivAt (fun s : ℝ ↦ ψ (γ s) x₀)
          (δ • laxA x₀ (y x₀) (deriv y x₀) (γ t) (ψ (γ t) x₀)) t := by
        have hcomp := ((hode_x₀ (γ t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγd
        simpa [Function.comp_def, smul_eq_mul] using hcomp
      have hB_d : HasDerivAt (fun s : ℝ ↦ laxB (y x₀) (γ s) (ψ (γ s) x₀))
          (δ • (laxDBl (ψ (γ t) x₀) +
            laxB (y x₀) (γ t) (laxA x₀ (y x₀) (deriv y x₀) (γ t) (ψ (γ t) x₀)))) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ -(γ s + 2 * y x₀) * (ψ (γ s) x₀).2)
            (-δ * (ψ (γ t) x₀).2 + -(γ t + 2 * y x₀) *
              (δ * (laxA x₀ (y x₀) (deriv y x₀) (γ t) (ψ (γ t) x₀)).2)) t :=
          ((hγd.add_const (2 * y x₀)).neg).mul
            ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hψd)
        have h2 : HasDerivAt (fun s : ℝ ↦ -(ψ (γ s) x₀).1)
            (-(δ * (laxA x₀ (y x₀) (deriv y x₀) (γ t) (ψ (γ t) x₀)).1)) t :=
          ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hψd).neg
        have heq : (fun s : ℝ ↦ laxB (y x₀) (γ s) (ψ (γ s) x₀)) =
            fun s ↦ (-(γ s + 2 * y x₀) * (ψ (γ s) x₀).2, -(ψ (γ s) x₀).1) := by
          funext s; exact laxB_def (y x₀) (γ s) (ψ (γ s) x₀)
        rw [heq]
        rw [hasDerivAt_iff_hasFDerivAt]
        have hfd := h1.hasFDerivAt.prodMk h2.hasFDerivAt
        have hlin : (ContinuousLinearMap.toSpanSingleton ℝ
            (-δ * (ψ (γ t) x₀).2 + -(γ t + 2 * y x₀) *
              (δ * (laxA x₀ (y x₀) (deriv y x₀) (γ t) (ψ (γ t) x₀)).2))).prod
            (ContinuousLinearMap.toSpanSingleton ℝ
              (-(δ * (laxA x₀ (y x₀) (deriv y x₀) (γ t) (ψ (γ t) x₀)).1))) =
            ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (δ • (laxDBl (ψ (γ t) x₀) +
                laxB (y x₀) (γ t) (laxA x₀ (y x₀) (deriv y x₀) (γ t) (ψ (γ t) x₀)))) := by
          ext1; ext
          · simp [laxDBl_def, laxB_def]; ring
          · simp [laxDBl_def, laxB_def]
        rwa [hlin] at hfd
      have hfl_d : HasDerivAt (fun s : ℝ ↦ laxFlow x₀ (y x₀) (deriv y x₀) ζ₀ d₀ (γ s))
          (δ • laxA x₀ (y x₀) (deriv y x₀) (γ t)
            (laxFlow x₀ (y x₀) (deriv y x₀) ζ₀ d₀ (γ t))) t := by
        have hcomp :=
          ((hasDerivAt_laxFlow x₀ (y x₀) (deriv y x₀) ζ₀ d₀ (γ t)).hasFDerivAt.restrictScalars
            ℝ).comp_hasDerivAt t hγd
        simpa [Function.comp_def, smul_eq_mul] using hcomp
      exact hB_d.add hfl_d
    refine (hu_d.sub hb_d.hasDerivWithinAt).congr_deriv ?_
    have hzc := lax_zero_curvature (x := x₀) (y := y x₀) (yp := deriv y x₀) (ypp := ypp₀)
      rfl (γ t) (ψ (γ t) x₀)
    have hzc' := congrArg (fun w ↦ δ • w) hzc
    simp only [smul_add, smul_sub, smul_zero] at hzc'
    rw [laxA_sub, smul_sub]
    dsimp [b]
    rw [laxA_add, smul_add, smul_add]
    calc δ • laxDAx (y x₀) (deriv y x₀) ypp₀ (γ t) (ψ (γ t) x₀) +
          δ • laxA x₀ (y x₀) (deriv y x₀) (γ t) (u t) -
          (δ • laxDBl (ψ (γ t) x₀) +
           δ • laxB (y x₀) (γ t) (laxA x₀ (y x₀) (deriv y x₀) (γ t) (ψ (γ t) x₀)) +
           δ • laxA x₀ (y x₀) (deriv y x₀) (γ t)
             (laxFlow x₀ (y x₀) (deriv y x₀) ζ₀ d₀ (γ t)))
      _ = δ • laxA x₀ (y x₀) (deriv y x₀) (γ t) (u t) -
            (δ • laxA x₀ (y x₀) (deriv y x₀) (γ t) (laxB (y x₀) (γ t) (ψ (γ t) x₀)) +
             δ • laxA x₀ (y x₀) (deriv y x₀) (γ t)
               (laxFlow x₀ (y x₀) (deriv y x₀) ζ₀ d₀ (γ t))) +
            (δ • laxDAx (y x₀) (deriv y x₀) ypp₀ (γ t) (ψ (γ t) x₀) -
             δ • laxDBl (ψ (γ t) x₀) +
             δ • laxA x₀ (y x₀) (deriv y x₀) (γ t) (laxB (y x₀) (γ t) (ψ (γ t) x₀)) -
             δ • laxB (y x₀) (γ t) (laxA x₀ (y x₀) (deriv y x₀) (γ t) (ψ (γ t) x₀))) := by abel
      _ = δ • laxA x₀ (y x₀) (deriv y x₀) (γ t) (u t) -
            (δ • laxA x₀ (y x₀) (deriv y x₀) (γ t) (laxB (y x₀) (γ t) (ψ (γ t) x₀)) +
             δ • laxA x₀ (y x₀) (deriv y x₀) (γ t)
               (laxFlow x₀ (y x₀) (deriv y x₀) ζ₀ d₀ (γ t))) := by rw [hzc', add_zero]
  let eval1 : SegSpace →L[ℂ] (ℂ × ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ Real.exp L • f ⟨1, right_mem_Icc.mpr zero_le_one⟩
        map_add' := fun f₁ f₂ ↦ by
          rw [FunLike.coe_add, Pi.add_apply, smul_add]
        map_smul' := fun c f ↦ by
          rw [FunLike.coe_smul, Pi.smul_apply, smul_comm]; rfl }
      (Real.exp L) (fun f ↦ by
        dsimp
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (Real.exp_pos _).le)
  have h1_deriv : HasDerivAt (fun x ↦ eval1 (g x)) (eval1 v) x₀ :=
    eval1.hasFDerivAt.comp_hasDerivAt x₀ hg_d
  have hev1 : (fun x ↦ ψ ζ₁ x) =ᶠ[𝓝 x₀] fun x ↦ eval1 (g x) := by
    filter_upwards [hg_matches] with x hx
    have h := hx ⟨1, right_mem_Icc.mpr zero_le_one⟩
    change ψ ζ₁ x = Real.exp L • g x ⟨1, right_mem_Icc.mpr zero_le_one⟩
    rw [h, smul_smul, ← Real.exp_add]
    have h1 : L + -L * (1 : ℝ) = 0 := by ring
    have hγ1 : γ 1 = ζ₁ := by simp [γ]
    rw [h1, Real.exp_zero, one_smul, hγ1]
  have hval1 : eval1 v = laxB (y x₀) ζ₁ (ψ ζ₁ x₀) +
      laxFlow x₀ (y x₀) (deriv y x₀) ζ₀ d₀ ζ₁ := by
    have hsub := sub_eq_zero.mp (hzero_seg 1 (right_mem_Icc.mpr zero_le_one))
    have hγ1 : γ 1 = ζ₁ := by simp [γ]
    have hst1 : projIcc (0 : ℝ) 1 zero_le_one 1 = ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
      projIcc_right zero_le_one
    change Real.exp L • v ⟨1, right_mem_Icc.mpr zero_le_one⟩ = _
    dsimp [u, b] at hsub
    rw [hst1, mul_one, hγ1] at hsub
    exact hsub
  rw [← hval1]
  exact h1_deriv.congr_of_eventuallyEq hev1

/-- Transport of the Lax compatibility relation $\partial_x \psi = B \psi$ along any complex
segment $[\zeta_0, \zeta_1]$ for a holomorphic Painlevé I solution $y(x)$. -/
theorem hasDerivAt_x_lax_transport {y : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hy : IsComplexPainleveIOn y U) {x₀ : ℂ} (hx₀ : x₀ ∈ U)
    (ζ₀ ζ₁ : ℂ) (ψ : ℂ → ℂ → ℂ × ℂ)
    (hψ_ode : ∀ᶠ x in 𝓝 x₀, ∀ ζ : ℂ,
      HasDerivAt (fun w ↦ ψ w x) (laxA x (y x) (deriv y x) ζ (ψ ζ x)) ζ)
    (hψ_x₀ : HasDerivAt (fun x ↦ ψ ζ₀ x) (laxB (y x₀) ζ₀ (ψ ζ₀ x₀)) x₀) :
    HasDerivAt (fun x ↦ ψ ζ₁ x) (laxB (y x₀) ζ₁ (ψ ζ₁ x₀)) x₀ := by
  have h := hasDerivAt_x_lax_defect hU hy hx₀ ζ₀ ζ₁ (laxB (y x₀) ζ₀ (ψ ζ₀ x₀)) ψ hψ_ode hψ_x₀
  rw [sub_self] at h
  have hzero : laxFlow x₀ (y x₀) (deriv y x₀) ζ₀ 0 ζ₁ = 0 := by
    have h0 := laxFlow_unique (x := x₀) (y := y x₀) (yp := deriv y x₀) (ζ₀ := ζ₀)
      (v₀ := 0) (ψ := fun _ ↦ 0) rfl
      (fun ζ ↦ by simpa [laxA_zero] using hasDerivAt_const ζ (0 : ℂ × ℂ))
    exact congrFun h0.symm ζ₁
  simpa [hzero] using h

end LaxTransport

/-! ### 2. Unified 1-Step Ray Volterra Contraction -/

section RayVolterraOp

/-- Banach space of bounded continuous $\mathbb{C}^2$-valued functions on $[0, \infty)$. -/
abbrev RaySpace : Type := (Ici (0 : ℝ)) →ᵇ (ℂ × ℂ)

/-- Constant boundary vector $(0, 1) \in \mathrm{RaySpace}$. -/
noncomputable def rayConstOne : RaySpace :=
  BoundedContinuousFunction.const (Ici (0 : ℝ)) ((0 : ℂ), (1 : ℂ))

lemma rayConstOne_apply (r : Ici (0 : ℝ)) : rayConstOne r = (0, 1) := by rfl

lemma norm_rayConstOne : ‖rayConstOne‖ = 1 := by
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le zero_le_one).mpr fun r ↦ by
      rw [rayConstOne_apply, Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one]
  · have h := rayConstOne.norm_coe_le_norm ⟨0, le_rfl⟩
    rw [rayConstOne_apply, Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one] at h
    exact h

/-- Clamp a real number $s$ into $[0, \infty)$. -/
def clampNonneg (s : ℝ) : Ici (0 : ℝ) := ⟨max 0 s, le_max_left 0 s⟩

lemma clampNonneg_coe_of_nonneg {s : ℝ} (hs : 0 ≤ s) : (clampNonneg s : ℝ) = s :=
  max_eq_right hs

@[fun_prop] lemma continuous_clampNonneg : Continuous clampNonneg :=
  Continuous.subtype_mk (continuous_const.max continuous_id) _

/-- Tail integral $\int_r^\infty f(s)\,ds \to 0$ as $r \to \infty$ for $f \in L^1(0, \infty)$. -/
lemma tendsto_integral_Ioi_atTop_zero {f : ℝ → ℂ} (_hf : IntegrableOn f (Ioi (0 : ℝ))) :
    Tendsto (fun r : ℝ ↦ ∫ s in Ioi r, f s) atTop (𝓝 0) :=
  MeasureTheory.tendsto_integral_Ioi_zero tendsto_id

/-- General 2-term separated ray integral operator on `RaySpace`:
$$(T g)_1(r) = -\int_r^\infty (a_1(r) f_1(s) + a_2(r) f_2(s)) g_2(s)\,ds, \qquad
  (T g)_2(r) = -\int_r^\infty h(s) g_1(s)\,ds.$$
Used both for the Lax Volterra operator `rayVolterraOp` ($a_2 = f_2 = 0$) and for its
$x$-derivative operator $K'_{x_0}$ in the proof of isomonodromy. -/
noncomputable def mkRayOp2
    (a₁ a₂ f₁ f₂ h : ℝ → ℂ)
    (ha₁ : ContinuousOn a₁ (Ici 0)) (ha₂ : ContinuousOn a₂ (Ici 0))
    (hf₁c : ContinuousOn f₁ (Ici 0)) (hf₂c : ContinuousOn f₂ (Ici 0))
    (hhc : ContinuousOn h (Ici 0))
    (hf₁ : IntegrableOn f₁ (Ioi 0)) (hf₂ : IntegrableOn f₂ (Ioi 0))
    (hh : IntegrableOn h (Ioi 0))
    (C₁ C₂ : ℝ) (hC₁_nn : 0 ≤ C₁) (_hC₂_nn : 0 ≤ C₂)
    (hC₁ : ∀ r ≥ 0, ∫ s in Ioi r, ‖a₁ r * f₁ s + a₂ r * f₂ s‖ ≤ C₁)
    (hC₂ : ∫ s in Ioi (0 : ℝ), ‖h s‖ ≤ C₂) :
    RaySpace →L[ℂ] RaySpace := by
  have hg_cont : ∀ g : RaySpace, Continuous (fun s : ℝ ↦ g (clampNonneg s)) :=
    fun g ↦ g.continuous.comp continuous_clampNonneg
  have hg_bd : ∀ (g : RaySpace) (s : ℝ), ‖g (clampNonneg s)‖ ≤ ‖g‖ :=
    fun g s ↦ g.norm_coe_le_norm (clampNonneg s)
  have hint_prod : ∀ {F : ℝ → ℂ} (hFc : ContinuousOn F (Ici 0)) (hF : IntegrableOn F (Ioi 0))
      (φ : ℝ → ℂ) (hφc : Continuous φ) {M : ℝ} (hM : ∀ s, ‖φ s‖ ≤ M),
      IntegrableOn (fun s : ℝ ↦ F s * φ s) (Ioi 0) := by
    intro F hFc hF φ hφc M hM
    refine (hF.norm.mul_const M).mono'
      ((hFc.mono Ioi_subset_Ici_self).mul hφc.continuousOn |>.aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM s) (norm_nonneg _)
  have h1_int : ∀ g : RaySpace,
      IntegrableOn (fun s : ℝ ↦ f₁ s * (g (clampNonneg s)).2) (Ioi 0) := fun g ↦
    hint_prod hf₁c hf₁ (fun s ↦ (g (clampNonneg s)).2) (continuous_snd.comp (hg_cont g))
      (fun s ↦ (norm_snd_le _).trans (hg_bd g s))
  have h2_int : ∀ g : RaySpace,
      IntegrableOn (fun s : ℝ ↦ f₂ s * (g (clampNonneg s)).2) (Ioi 0) := fun g ↦
    hint_prod hf₂c hf₂ (fun s ↦ (g (clampNonneg s)).2) (continuous_snd.comp (hg_cont g))
      (fun s ↦ (norm_snd_le _).trans (hg_bd g s))
  have hh_int : ∀ g : RaySpace,
      IntegrableOn (fun s : ℝ ↦ h s * (g (clampNonneg s)).1) (Ioi 0) := fun g ↦
    hint_prod hhc hh (fun s ↦ (g (clampNonneg s)).1) (continuous_fst.comp (hg_cont g))
      (fun s ↦ (norm_fst_le _).trans (hg_bd g s))
  have hraw_eq1 : ∀ (g : RaySpace) (r : ℝ), 0 ≤ r →
      -(a₁ r * (∫ s in Ioi r, f₁ s * (g (clampNonneg s)).2) +
          a₂ r * (∫ s in Ioi r, f₂ s * (g (clampNonneg s)).2)) =
      -∫ s in Ioi r, (a₁ r * f₁ s + a₂ r * f₂ s) * (g (clampNonneg s)).2 := by
    intro g r hr
    congr 1
    have hi1 := (h1_int g).mono_set (Ioi_subset_Ioi hr)
    have hi2 := (h2_int g).mono_set (Ioi_subset_Ioi hr)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi1.const_mul _) (hi2.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_; ring
  have hpt_bound : ∀ (g : RaySpace) (r : Ici (0 : ℝ)),
      ‖(-(a₁ r * (∫ s in Ioi (r : ℝ), f₁ s * (g (clampNonneg s)).2) +
            a₂ r * (∫ s in Ioi (r : ℝ), f₂ s * (g (clampNonneg s)).2)),
        -∫ s in Ioi (r : ℝ), h s * (g (clampNonneg s)).1)‖ ≤ max C₁ C₂ * ‖g‖ := by
    intro g r
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [hraw_eq1 g r r.property, norm_neg]
      have hint_ker : IntegrableOn (fun s : ℝ ↦ ‖a₁ r * f₁ s + a₂ r * f₂ s‖) (Ioi (r : ℝ)) := by
        have hi1 := (hf₁.mono_set (Ioi_subset_Ioi r.property)).const_mul (a₁ r)
        have hi2 := (hf₂.mono_set (Ioi_subset_Ioi r.property)).const_mul (a₂ r)
        exact (hi1.add hi2).norm
      calc ‖∫ s in Ioi (r : ℝ), (a₁ r * f₁ s + a₂ r * f₂ s) * (g (clampNonneg s)).2‖
        _ ≤ ∫ s in Ioi (r : ℝ), ‖(a₁ r * f₁ s + a₂ r * f₂ s) * (g (clampNonneg s)).2‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioi (r : ℝ), ‖a₁ r * f₁ s + a₂ r * f₂ s‖ * ‖g‖ := by
          refine setIntegral_mono_on ?_ (hint_ker.mul_const ‖g‖) measurableSet_Ioi fun s _ ↦ ?_
          · have hi1 := ((h1_int g).mono_set (Ioi_subset_Ioi r.property)).const_mul (a₁ r)
            have hi2 := ((h2_int g).mono_set (Ioi_subset_Ioi r.property)).const_mul (a₂ r)
            exact (IntegrableOn.congr_fun (hi1.add hi2)
              (fun s _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi).norm
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_left ((norm_snd_le _).trans (hg_bd g s)) (norm_nonneg _)
        _ = (∫ s in Ioi (r : ℝ), ‖a₁ r * f₁ s + a₂ r * f₂ s‖) * ‖g‖ := integral_mul_const _ _
        _ ≤ C₁ * ‖g‖ := mul_le_mul_of_nonneg_right (hC₁ r r.property) (norm_nonneg _)
        _ ≤ max C₁ C₂ * ‖g‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · rw [norm_neg]
      calc ‖∫ s in Ioi (r : ℝ), h s * (g (clampNonneg s)).1‖
        _ ≤ ∫ s in Ioi (r : ℝ), ‖h s * (g (clampNonneg s)).1‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioi (r : ℝ), ‖h s‖ * ‖g‖ := by
          refine setIntegral_mono_on ((hh_int g).mono_set (Ioi_subset_Ioi r.property)).norm
            ((hh.mono_set (Ioi_subset_Ioi r.property)).norm.mul_const ‖g‖)
            measurableSet_Ioi fun s _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (hg_bd g s)) (norm_nonneg _)
        _ = (∫ s in Ioi (r : ℝ), ‖h s‖) * ‖g‖ := integral_mul_const _ _
        _ ≤ (∫ s in Ioi (0 : ℝ), ‖h s‖) * ‖g‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact setIntegral_mono_set hh.norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (ae_of_all _ fun _ hx ↦ Ioi_subset_Ioi r.property hx)
        _ ≤ C₂ * ‖g‖ := mul_le_mul_of_nonneg_right hC₂ (norm_nonneg _)
        _ ≤ max C₁ C₂ * ‖g‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  let toBCF : RaySpace → RaySpace := fun g ↦
    BoundedContinuousFunction.mkOfBound
      ⟨fun r : Ici (0 : ℝ) ↦
          (-(a₁ r * (∫ s in Ioi (r : ℝ), f₁ s * (g (clampNonneg s)).2) +
              a₂ r * (∫ s in Ioi (r : ℝ), f₂ s * (g (clampNonneg s)).2)),
           -∫ s in Ioi (r : ℝ), h s * (g (clampNonneg s)).1),
        by
          have hc1 : Continuous (fun r : Ici (0 : ℝ) ↦
              ∫ s in Ioi (r : ℝ), f₁ s * (g (clampNonneg s)).2) :=
            (h1_int g).continuousOn_Ici_primitive_Ioi.comp_continuous
              continuous_subtypeVal fun r ↦ r.property
          have hc2 : Continuous (fun r : Ici (0 : ℝ) ↦
              ∫ s in Ioi (r : ℝ), f₂ s * (g (clampNonneg s)).2) :=
            (h2_int g).continuousOn_Ici_primitive_Ioi.comp_continuous
              continuous_subtypeVal fun r ↦ r.property
          have hch : Continuous (fun r : Ici (0 : ℝ) ↦
              ∫ s in Ioi (r : ℝ), h s * (g (clampNonneg s)).1) :=
            (hh_int g).continuousOn_Ici_primitive_Ioi.comp_continuous
              continuous_subtypeVal fun r ↦ r.property
          have ha1' : Continuous (fun r : Ici (0 : ℝ) ↦ a₁ r) :=
            ha₁.comp_continuous continuous_subtypeVal fun r ↦ r.property
          have ha2' : Continuous (fun r : Ici (0 : ℝ) ↦ a₂ r) :=
            ha₂.comp_continuous continuous_subtypeVal fun r ↦ r.property
          exact ((ha1'.mul hc1).add (ha2'.mul hc2)).neg.prodMk hch.neg⟩
      (2 * max C₁ C₂ * ‖g‖)
      (fun r₁ r₂ ↦ by
        rw [dist_eq_norm]
        calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
          _ ≤ max C₁ C₂ * ‖g‖ + max C₁ C₂ * ‖g‖ := add_le_add (hpt_bound g r₁) (hpt_bound g r₂)
          _ = 2 * max C₁ C₂ * ‖g‖ := by ring)
  refine LinearMap.mkContinuous
    { toFun := toBCF
      map_add' := fun g₁ g₂ ↦ by
        ext r
        · change -(a₁ r * (∫ s in Ioi (r : ℝ), f₁ s * ((g₁ + g₂) (clampNonneg s)).2) +
              a₂ r * (∫ s in Ioi (r : ℝ), f₂ s * ((g₁ + g₂) (clampNonneg s)).2)) =
            -(a₁ r * (∫ s in Ioi (r : ℝ), f₁ s * (g₁ (clampNonneg s)).2) +
              a₂ r * (∫ s in Ioi (r : ℝ), f₂ s * (g₁ (clampNonneg s)).2)) +
            -(a₁ r * (∫ s in Ioi (r : ℝ), f₁ s * (g₂ (clampNonneg s)).2) +
              a₂ r * (∫ s in Ioi (r : ℝ), f₂ s * (g₂ (clampNonneg s)).2))
          have hs1 : ∫ s in Ioi (r : ℝ), f₁ s * ((g₁ + g₂) (clampNonneg s)).2 =
              (∫ s in Ioi (r : ℝ), f₁ s * (g₁ (clampNonneg s)).2) +
              (∫ s in Ioi (r : ℝ), f₁ s * (g₂ (clampNonneg s)).2) := by
            rw [← integral_add ((h1_int g₁).mono_set (Ioi_subset_Ioi r.property))
              ((h1_int g₂).mono_set (Ioi_subset_Ioi r.property))]
            refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
            simp [mul_add]
          have hs2 : ∫ s in Ioi (r : ℝ), f₂ s * ((g₁ + g₂) (clampNonneg s)).2 =
              (∫ s in Ioi (r : ℝ), f₂ s * (g₁ (clampNonneg s)).2) +
              (∫ s in Ioi (r : ℝ), f₂ s * (g₂ (clampNonneg s)).2) := by
            rw [← integral_add ((h2_int g₁).mono_set (Ioi_subset_Ioi r.property))
              ((h2_int g₂).mono_set (Ioi_subset_Ioi r.property))]
            refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
            simp [mul_add]
          rw [hs1, hs2]; ring
        · change -∫ s in Ioi (r : ℝ), h s * ((g₁ + g₂) (clampNonneg s)).1 =
            (-∫ s in Ioi (r : ℝ), h s * (g₁ (clampNonneg s)).1) +
            (-∫ s in Ioi (r : ℝ), h s * (g₂ (clampNonneg s)).1)
          have hsh : ∫ s in Ioi (r : ℝ), h s * ((g₁ + g₂) (clampNonneg s)).1 =
              (∫ s in Ioi (r : ℝ), h s * (g₁ (clampNonneg s)).1) +
              (∫ s in Ioi (r : ℝ), h s * (g₂ (clampNonneg s)).1) := by
            rw [← integral_add ((hh_int g₁).mono_set (Ioi_subset_Ioi r.property))
              ((hh_int g₂).mono_set (Ioi_subset_Ioi r.property))]
            refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
            simp [mul_add]
          rw [hsh]; ring
      map_smul' := fun c g ↦ by
        ext r
        · change -(a₁ r * (∫ s in Ioi (r : ℝ), f₁ s * ((c • g) (clampNonneg s)).2) +
              a₂ r * (∫ s in Ioi (r : ℝ), f₂ s * ((c • g) (clampNonneg s)).2)) =
            c * -(a₁ r * (∫ s in Ioi (r : ℝ), f₁ s * (g (clampNonneg s)).2) +
              a₂ r * (∫ s in Ioi (r : ℝ), f₂ s * (g (clampNonneg s)).2))
          have hs1 : ∫ s in Ioi (r : ℝ), f₁ s * ((c • g) (clampNonneg s)).2 =
              c * ∫ s in Ioi (r : ℝ), f₁ s * (g (clampNonneg s)).2 := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
            simp only [FunLike.coe_smul, Pi.smul_apply, Prod.smul_snd, smul_eq_mul]; ring
          have hs2 : ∫ s in Ioi (r : ℝ), f₂ s * ((c • g) (clampNonneg s)).2 =
              c * ∫ s in Ioi (r : ℝ), f₂ s * (g (clampNonneg s)).2 := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
            simp only [FunLike.coe_smul, Pi.smul_apply, Prod.smul_snd, smul_eq_mul]; ring
          rw [hs1, hs2]; ring
        · change -∫ s in Ioi (r : ℝ), h s * ((c • g) (clampNonneg s)).1 =
            c * -∫ s in Ioi (r : ℝ), h s * (g (clampNonneg s)).1
          have hsh : ∫ s in Ioi (r : ℝ), h s * ((c • g) (clampNonneg s)).1 =
              c * ∫ s in Ioi (r : ℝ), h s * (g (clampNonneg s)).1 := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
            simp only [FunLike.coe_smul, Pi.smul_apply, Prod.smul_fst, smul_eq_mul]; ring
          rw [hsh]; ring }
    (max C₁ C₂)
    (fun g ↦ (BoundedContinuousFunction.norm_le (by positivity)).mpr fun r ↦ hpt_bound g r)

lemma norm_mkRayOp2_le
    {a₁ a₂ f₁ f₂ h : ℝ → ℂ}
    {ha₁ : ContinuousOn a₁ (Ici 0)} {ha₂ : ContinuousOn a₂ (Ici 0)}
    {hf₁c : ContinuousOn f₁ (Ici 0)} {hf₂c : ContinuousOn f₂ (Ici 0)}
    {hhc : ContinuousOn h (Ici 0)}
    {hf₁ : IntegrableOn f₁ (Ioi 0)} {hf₂ : IntegrableOn f₂ (Ioi 0)}
    {hh : IntegrableOn h (Ioi 0)}
    {C₁ C₂ : ℝ} {hC₁_nn : 0 ≤ C₁} {hC₂_nn : 0 ≤ C₂}
    {hC₁ : ∀ r ≥ 0, ∫ s in Ioi r, ‖a₁ r * f₁ s + a₂ r * f₂ s‖ ≤ C₁}
    {hC₂ : ∫ s in Ioi (0 : ℝ), ‖h s‖ ≤ C₂} :
    ‖mkRayOp2 a₁ a₂ f₁ f₂ h ha₁ ha₂ hf₁c hf₂c hhc hf₁ hf₂ hh C₁ C₂ hC₁_nn hC₂_nn hC₁ hC₂‖ ≤
      max C₁ C₂ := by
  dsimp [mkRayOp2]
  exact LinearMap.mkContinuous_norm_le _ (le_trans hC₁_nn (le_max_left _ _)) _

lemma mkRayOp2_apply_fst_split
    {a₁ a₂ f₁ f₂ h : ℝ → ℂ}
    {ha₁ : ContinuousOn a₁ (Ici 0)} {ha₂ : ContinuousOn a₂ (Ici 0)}
    {hf₁c : ContinuousOn f₁ (Ici 0)} {hf₂c : ContinuousOn f₂ (Ici 0)}
    {hhc : ContinuousOn h (Ici 0)}
    {hf₁ : IntegrableOn f₁ (Ioi 0)} {hf₂ : IntegrableOn f₂ (Ioi 0)}
    {hh : IntegrableOn h (Ioi 0)}
    {C₁ C₂ : ℝ} {hC₁_nn : 0 ≤ C₁} {hC₂_nn : 0 ≤ C₂}
    {hC₁ : ∀ r ≥ 0, ∫ s in Ioi r, ‖a₁ r * f₁ s + a₂ r * f₂ s‖ ≤ C₁}
    {hC₂ : ∫ s in Ioi (0 : ℝ), ‖h s‖ ≤ C₂}
    (g : RaySpace) (r : Ici (0 : ℝ)) :
    (mkRayOp2 a₁ a₂ f₁ f₂ h ha₁ ha₂ hf₁c hf₂c hhc hf₁ hf₂ hh C₁ C₂ hC₁_nn hC₂_nn hC₁ hC₂ g r).1 =
      -(a₁ r * (∫ s in Ioi (r : ℝ), f₁ s * (g (clampNonneg s)).2) +
        a₂ r * (∫ s in Ioi (r : ℝ), f₂ s * (g (clampNonneg s)).2)) := by
  rfl

lemma mkRayOp2_apply_snd
    {a₁ a₂ f₁ f₂ h : ℝ → ℂ}
    {ha₁ : ContinuousOn a₁ (Ici 0)} {ha₂ : ContinuousOn a₂ (Ici 0)}
    {hf₁c : ContinuousOn f₁ (Ici 0)} {hf₂c : ContinuousOn f₂ (Ici 0)}
    {hhc : ContinuousOn h (Ici 0)}
    {hf₁ : IntegrableOn f₁ (Ioi 0)} {hf₂ : IntegrableOn f₂ (Ioi 0)}
    {hh : IntegrableOn h (Ioi 0)}
    {C₁ C₂ : ℝ} {hC₁_nn : 0 ≤ C₁} {hC₂_nn : 0 ≤ C₂}
    {hC₁ : ∀ r ≥ 0, ∫ s in Ioi r, ‖a₁ r * f₁ s + a₂ r * f₂ s‖ ≤ C₁}
    {hC₂ : ∫ s in Ioi (0 : ℝ), ‖h s‖ ≤ C₂}
    (g : RaySpace) (r : Ici (0 : ℝ)) :
    (mkRayOp2 a₁ a₂ f₁ f₂ h ha₁ ha₂ hf₁c hf₂c hhc hf₁ hf₂ hh C₁ C₂ hC₁_nn hC₂_nn hC₁ hC₂ g r).2 =
      -∫ s in Ioi (r : ℝ), h s * (g (clampNonneg s)).1 := by
  rfl

/-- Unified weighted 1-step ray Volterra operator on `RaySpace`:
$$(K g)_1(r) = -w(r) \int_r^\infty e^{2(\varphi(r) - \varphi(s))} q_1(s) g_2(s)\,ds, \qquad
  (K g)_2(r) = -\int_r^\infty w(s)^{-1} q_2(s) g_1(s)\,ds.$$ -/
noncomputable def rayVolterraOp
    (w : ℝ → ℝ) (φ q₁ q₂ : ℝ → ℂ)
    (hw_cont : ContinuousOn w (Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    (hφ_cont : ContinuousOn φ (Ici 0))
    (hq₁_cont : ContinuousOn q₁ (Ici 0)) (hq₂_cont : ContinuousOn q₂ (Ici 0))
    (hf₁ : IntegrableOn (fun s : ℝ ↦ Complex.exp (-2 * φ s) * q₁ s) (Ioi 0))
    (hh : IntegrableOn (fun s : ℝ ↦ (w s : ℂ)⁻¹ * q₂ s) (Ioi 0))
    (C₁ C₂ : ℝ) (hC₁_nn : 0 ≤ C₁) (hC₂_nn : 0 ≤ C₂)
    (hC₁ : ∀ r ≥ 0,
      w r * ∫ s in Ioi r, Real.exp (2 * ((φ r).re - (φ s).re)) * ‖q₁ s‖ ≤ C₁)
    (hC₂ : ∫ s in Ioi (0 : ℝ), (w s)⁻¹ * ‖q₂ s‖ ≤ C₂) :
    RaySpace →L[ℂ] RaySpace :=
  mkRayOp2
    (fun r ↦ (w r : ℂ) * Complex.exp (2 * φ r)) (fun _ ↦ 0)
    (fun s ↦ Complex.exp (-2 * φ s) * q₁ s) (fun _ ↦ 0)
    (fun s ↦ (w s : ℂ)⁻¹ * q₂ s)
    ((Complex.continuous_ofReal.comp_continuousOn hw_cont).mul
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ_cont)))
    continuousOn_const
    ((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ_cont)).mul hq₁_cont)
    continuousOn_const
    (((Complex.continuous_ofReal.comp_continuousOn hw_cont).inv₀
      fun r hr ↦ by dsimp; exact_mod_cast (hw_pos r hr).ne').mul hq₂_cont)
    hf₁ integrableOn_zero hh C₁ C₂ hC₁_nn hC₂_nn
    (fun r hr ↦ by
      have heq : ∫ s in Ioi r, ‖(w r : ℂ) * Complex.exp (2 * φ r) *
            (Complex.exp (-2 * φ s) * q₁ s) + 0 * 0‖ =
          w r * ∫ s in Ioi r, Real.exp (2 * ((φ r).re - (φ s).re)) * ‖q₁ s‖ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        rw [mul_zero, add_zero, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (hw_pos r hr), Complex.norm_exp, Complex.norm_exp]
        have hre1 : (2 * φ r).re = 2 * (φ r).re := by simp
        have hre2 : (-2 * φ s).re = -2 * (φ s).re := by simp
        rw [hre1, hre2, mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add]
        have hexp : 2 * (φ r).re + -2 * (φ s).re = 2 * ((φ r).re - (φ s).re) := by ring
        rw [hexp]
      rw [heq]; exact hC₁ r hr)
    (by
      have heq : ∫ s in Ioi (0 : ℝ), ‖(w s : ℂ)⁻¹ * q₂ s‖ =
          ∫ s in Ioi (0 : ℝ), (w s)⁻¹ * ‖q₂ s‖ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hw_pos s (le_of_lt hs))]
      rw [heq]; exact hC₂)

lemma norm_rayVolterraOp_le
    {w : ℝ → ℝ} {φ q₁ q₂ : ℝ → ℂ}
    {hw_cont : ContinuousOn w (Ici 0)} {hw_pos : ∀ r ≥ 0, 0 < w r}
    {hφ_cont : ContinuousOn φ (Ici 0)}
    {hq₁_cont : ContinuousOn q₁ (Ici 0)} {hq₂_cont : ContinuousOn q₂ (Ici 0)}
    {hf₁ : IntegrableOn (fun s : ℝ ↦ Complex.exp (-2 * φ s) * q₁ s) (Ioi 0)}
    {hh : IntegrableOn (fun s : ℝ ↦ (w s : ℂ)⁻¹ * q₂ s) (Ioi 0)}
    {C₁ C₂ : ℝ} {hC₁_nn : 0 ≤ C₁} {hC₂_nn : 0 ≤ C₂}
    {hC₁ : ∀ r ≥ 0,
      w r * ∫ s in Ioi r, Real.exp (2 * ((φ r).re - (φ s).re)) * ‖q₁ s‖ ≤ C₁}
    {hC₂ : ∫ s in Ioi (0 : ℝ), (w s)⁻¹ * ‖q₂ s‖ ≤ C₂} :
    ‖rayVolterraOp w φ q₁ q₂ hw_cont hw_pos hφ_cont hq₁_cont hq₂_cont hf₁ hh
        C₁ C₂ hC₁_nn hC₂_nn hC₁ hC₂‖ ≤ max C₁ C₂ :=
  norm_mkRayOp2_le

lemma rayVolterraOp_apply_fst
    {w : ℝ → ℝ} {φ q₁ q₂ : ℝ → ℂ}
    {hw_cont : ContinuousOn w (Ici 0)} {hw_pos : ∀ r ≥ 0, 0 < w r}
    {hφ_cont : ContinuousOn φ (Ici 0)}
    {hq₁_cont : ContinuousOn q₁ (Ici 0)} {hq₂_cont : ContinuousOn q₂ (Ici 0)}
    {hf₁ : IntegrableOn (fun s : ℝ ↦ Complex.exp (-2 * φ s) * q₁ s) (Ioi 0)}
    {hh : IntegrableOn (fun s : ℝ ↦ (w s : ℂ)⁻¹ * q₂ s) (Ioi 0)}
    {C₁ C₂ : ℝ} {hC₁_nn : 0 ≤ C₁} {hC₂_nn : 0 ≤ C₂}
    {hC₁ : ∀ r ≥ 0,
      w r * ∫ s in Ioi r, Real.exp (2 * ((φ r).re - (φ s).re)) * ‖q₁ s‖ ≤ C₁}
    {hC₂ : ∫ s in Ioi (0 : ℝ), (w s)⁻¹ * ‖q₂ s‖ ≤ C₂}
    (g : RaySpace) (r : Ici (0 : ℝ)) :
    (rayVolterraOp w φ q₁ q₂ hw_cont hw_pos hφ_cont hq₁_cont hq₂_cont hf₁ hh
        C₁ C₂ hC₁_nn hC₂_nn hC₁ hC₂ g r).1 =
      -((w r : ℂ) * Complex.exp (2 * φ r) *
        ∫ s in Ioi (r : ℝ), Complex.exp (-2 * φ s) * q₁ s * (g (clampNonneg s)).2) := by
  dsimp [rayVolterraOp]
  rw [mkRayOp2_apply_fst_split]
  simp

lemma rayVolterraOp_apply_snd
    {w : ℝ → ℝ} {φ q₁ q₂ : ℝ → ℂ}
    {hw_cont : ContinuousOn w (Ici 0)} {hw_pos : ∀ r ≥ 0, 0 < w r}
    {hφ_cont : ContinuousOn φ (Ici 0)}
    {hq₁_cont : ContinuousOn q₁ (Ici 0)} {hq₂_cont : ContinuousOn q₂ (Ici 0)}
    {hf₁ : IntegrableOn (fun s : ℝ ↦ Complex.exp (-2 * φ s) * q₁ s) (Ioi 0)}
    {hh : IntegrableOn (fun s : ℝ ↦ (w s : ℂ)⁻¹ * q₂ s) (Ioi 0)}
    {C₁ C₂ : ℝ} {hC₁_nn : 0 ≤ C₁} {hC₂_nn : 0 ≤ C₂}
    {hC₁ : ∀ r ≥ 0,
      w r * ∫ s in Ioi r, Real.exp (2 * ((φ r).re - (φ s).re)) * ‖q₁ s‖ ≤ C₁}
    {hC₂ : ∫ s in Ioi (0 : ℝ), (w s)⁻¹ * ‖q₂ s‖ ≤ C₂}
    (g : RaySpace) (r : Ici (0 : ℝ)) :
    (rayVolterraOp w φ q₁ q₂ hw_cont hw_pos hφ_cont hq₁_cont hq₂_cont hf₁ hh
        C₁ C₂ hC₁_nn hC₂_nn hC₁ hC₂ g r).2 =
      -∫ s in Ioi (r : ℝ), (w s : ℂ)⁻¹ * q₂ s * (g (clampNonneg s)).1 :=
  mkRayOp2_apply_snd g r

/-- First-component ODE for the unweighted fixed point $m_1(r) = w(r)^{-1} g_1(r)$,
$m_2(r) = g_2(r)$ of $g = (0, 1) + K g$: $m_1'(r) = 2 \varphi'(r) m_1(r) + q_1(r) m_2(r)$
for all $r > 0$. -/
lemma rayVolterra_hasDerivAt_fst
    {w : ℝ → ℝ} {φ q₁ q₂ : ℝ → ℂ}
    {hw_cont : ContinuousOn w (Ici 0)} {hw_pos : ∀ r ≥ 0, 0 < w r}
    {hφ_cont : ContinuousOn φ (Ici 0)}
    {hq₁_cont : ContinuousOn q₁ (Ici 0)} {hq₂_cont : ContinuousOn q₂ (Ici 0)}
    {hf₁ : IntegrableOn (fun s : ℝ ↦ Complex.exp (-2 * φ s) * q₁ s) (Ioi 0)}
    {hh : IntegrableOn (fun s : ℝ ↦ (w s : ℂ)⁻¹ * q₂ s) (Ioi 0)}
    {C₁ C₂ : ℝ} {hC₁_nn : 0 ≤ C₁} {hC₂_nn : 0 ≤ C₂}
    {hC₁ : ∀ r ≥ 0,
      w r * ∫ s in Ioi r, Real.exp (2 * ((φ r).re - (φ s).re)) * ‖q₁ s‖ ≤ C₁}
    {hC₂ : ∫ s in Ioi (0 : ℝ), (w s)⁻¹ * ‖q₂ s‖ ≤ C₂}
    {g : RaySpace}
    (hg : g = rayConstOne + rayVolterraOp w φ q₁ q₂ hw_cont hw_pos hφ_cont hq₁_cont hq₂_cont
      hf₁ hh C₁ C₂ hC₁_nn hC₂_nn hC₁ hC₂ g)
    {r : ℝ} (hr : 0 < r) {φ' : ℂ} (hφ' : HasDerivAt φ φ' r) :
    let m₁ : ℝ → ℂ := fun t ↦ (w t : ℂ)⁻¹ * (g (clampNonneg t)).1
    let m₂ : ℝ → ℂ := fun t ↦ (g (clampNonneg t)).2
    HasDerivAt m₁ (2 * φ' * m₁ r + q₁ r * m₂ r) r := by
  intro m₁ m₂
  let F : ℝ → ℂ := fun s ↦ Complex.exp (-2 * φ s) * q₁ s * (g (clampNonneg s)).2
  have hFc : ContinuousOn F (Ici 0) :=
    ((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ_cont)).mul hq₁_cont).mul
      (continuous_snd.comp (g.continuous.comp continuous_clampNonneg)).continuousOn
  have hF_int : IntegrableOn F (Ioi 0) := by
    refine (hf₁.norm.mul_const ‖g‖).mono'
      ((hFc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_snd_le _).trans (g.norm_coe_le_norm _)) (norm_nonneg _)
  have hm1_eq : ∀ t ≥ 0, m₁ t = -(Complex.exp (2 * φ t) * ∫ s in Ioi t, F s) := by
    intro t ht
    have hgt := congrArg (fun f : RaySpace ↦ (f (clampNonneg t)).1) hg
    have hcl : (clampNonneg t : ℝ) = t := clampNonneg_coe_of_nonneg ht
    simp only [FunLike.coe_add, Pi.add_apply, Prod.fst_add,
      rayConstOne_apply, zero_add] at hgt
    rw [rayVolterraOp_apply_fst, hcl] at hgt
    dsimp [m₁]
    rw [hgt]
    have hwne : (w t : ℂ) ≠ 0 := by exact_mod_cast (hw_pos t ht).ne'
    have hinv : (w t : ℂ)⁻¹ * (w t : ℂ) = 1 := inv_mul_cancel₀ hwne
    calc (w t : ℂ)⁻¹ * -((w t : ℂ) * Complex.exp (2 * φ t) * ∫ s in Ioi t, F s)
      _ = -(((w t : ℂ)⁻¹ * (w t : ℂ)) * (Complex.exp (2 * φ t) * ∫ s in Ioi t, F s)) := by ring
      _ = -(Complex.exp (2 * φ t) * ∫ s in Ioi t, F s) := by rw [hinv, one_mul]
  have hd_int : HasDerivAt (fun t ↦ ∫ s in Ioi t, F s) (-F r) r :=
    hF_int.hasDerivAt_integral_Ioi (hFc.continuousAt (Ici_mem_nhds hr)) hr
  have hd_exp : HasDerivAt (fun t ↦ Complex.exp (2 * φ t)) (Complex.exp (2 * φ r) * (2 * φ')) r :=
    (hφ'.const_mul 2).cexp
  have hd_prod : HasDerivAt (fun t ↦ -(Complex.exp (2 * φ t) * ∫ s in Ioi t, F s))
      (2 * φ' * m₁ r + q₁ r * m₂ r) r := by
    refine (hd_exp.mul hd_int).neg.congr_deriv ?_
    rw [hm1_eq r hr.le]
    have hexp_c : Complex.exp (2 * φ r) * Complex.exp (-2 * φ r) = 1 := by
      rw [← Complex.exp_add]; have : 2 * φ r + -2 * φ r = 0 := by ring
      rw [this, Complex.exp_zero]
    dsimp [F, m₂]
    linear_combination q₁ r * (g (clampNonneg r)).2 * hexp_c
  refine hd_prod.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact hm1_eq t ht.le

/-- Second-component ODE for the unweighted fixed point: $m_2'(r) = q_2(r) m_1(r)$ for $r > 0$. -/
lemma rayVolterra_hasDerivAt_snd
    {w : ℝ → ℝ} {φ q₁ q₂ : ℝ → ℂ}
    {hw_cont : ContinuousOn w (Ici 0)} {hw_pos : ∀ r ≥ 0, 0 < w r}
    {hφ_cont : ContinuousOn φ (Ici 0)}
    {hq₁_cont : ContinuousOn q₁ (Ici 0)} {hq₂_cont : ContinuousOn q₂ (Ici 0)}
    {hf₁ : IntegrableOn (fun s : ℝ ↦ Complex.exp (-2 * φ s) * q₁ s) (Ioi 0)}
    {hh : IntegrableOn (fun s : ℝ ↦ (w s : ℂ)⁻¹ * q₂ s) (Ioi 0)}
    {C₁ C₂ : ℝ} {hC₁_nn : 0 ≤ C₁} {hC₂_nn : 0 ≤ C₂}
    {hC₁ : ∀ r ≥ 0,
      w r * ∫ s in Ioi r, Real.exp (2 * ((φ r).re - (φ s).re)) * ‖q₁ s‖ ≤ C₁}
    {hC₂ : ∫ s in Ioi (0 : ℝ), (w s)⁻¹ * ‖q₂ s‖ ≤ C₂}
    {g : RaySpace}
    (hg : g = rayConstOne + rayVolterraOp w φ q₁ q₂ hw_cont hw_pos hφ_cont hq₁_cont hq₂_cont
      hf₁ hh C₁ C₂ hC₁_nn hC₂_nn hC₁ hC₂ g)
    {r : ℝ} (hr : 0 < r) :
    let m₁ : ℝ → ℂ := fun t ↦ (w t : ℂ)⁻¹ * (g (clampNonneg t)).1
    let m₂ : ℝ → ℂ := fun t ↦ (g (clampNonneg t)).2
    HasDerivAt m₂ (q₂ r * m₁ r) r := by
  intro m₁ m₂
  let H : ℝ → ℂ := fun s ↦ (w s : ℂ)⁻¹ * q₂ s * (g (clampNonneg s)).1
  have hHc : ContinuousOn H (Ici 0) :=
    (((Complex.continuous_ofReal.comp_continuousOn hw_cont).inv₀
      fun s hs ↦ by dsimp; exact_mod_cast (hw_pos s hs).ne').mul hq₂_cont).mul
      (continuous_fst.comp (g.continuous.comp continuous_clampNonneg)).continuousOn
  have hH_int : IntegrableOn H (Ioi 0) := by
    refine (hh.norm.mul_const ‖g‖).mono'
      ((hHc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (g.norm_coe_le_norm _)) (norm_nonneg _)
  have hm2_eq : ∀ t ≥ 0, m₂ t = 1 - ∫ s in Ioi t, H s := by
    intro t ht
    have hgt := congrArg (fun f : RaySpace ↦ (f (clampNonneg t)).2) hg
    have hcl : (clampNonneg t : ℝ) = t := clampNonneg_coe_of_nonneg ht
    simp only [FunLike.coe_add, Pi.add_apply, Prod.snd_add, rayConstOne_apply] at hgt
    rw [rayVolterraOp_apply_snd, hcl] at hgt
    dsimp [m₂]; rw [hgt]; ring
  have hd : HasDerivAt (fun t ↦ 1 - ∫ s in Ioi t, H s) (q₂ r * m₁ r) r := by
    have h1 := (hasDerivAt_const r (1 : ℂ)).sub
      (hH_int.hasDerivAt_integral_Ioi (hHc.continuousAt (Ici_mem_nhds hr)) hr)
    refine h1.congr_deriv ?_
    dsimp [H, m₁]; ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact hm2_eq t ht.le

/-- Asymptotic limit $m_1(r) \to 0$ as $r \to \infty$ whenever $w(r) \to +\infty$. -/
lemma rayVolterra_tendsto_fst {w : ℝ → ℝ} (hw_pos : ∀ r ≥ 0, 0 < w r)
    (hw_top : Tendsto w atTop atTop) (g : RaySpace) :
    Tendsto (fun r : ℝ ↦ (w r : ℂ)⁻¹ * (g (clampNonneg r)).1) atTop (𝓝 0) := by
  have hinv : Tendsto (fun r : ℝ ↦ (w r)⁻¹ * ‖g‖) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hw_top).mul_const ‖g‖
  refine squeeze_zero_norm' ?_ hinv
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw_pos r hr)]
  exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (g.norm_coe_le_norm _))
    (inv_pos.mpr (hw_pos r hr)).le

/-- Asymptotic limit $m_2(r) \to 1$ as $r \to \infty$. -/
lemma rayVolterra_tendsto_snd
    {w : ℝ → ℝ} {φ q₁ q₂ : ℝ → ℂ}
    {hw_cont : ContinuousOn w (Ici 0)} {hw_pos : ∀ r ≥ 0, 0 < w r}
    {hφ_cont : ContinuousOn φ (Ici 0)}
    {hq₁_cont : ContinuousOn q₁ (Ici 0)} {hq₂_cont : ContinuousOn q₂ (Ici 0)}
    {hf₁ : IntegrableOn (fun s : ℝ ↦ Complex.exp (-2 * φ s) * q₁ s) (Ioi 0)}
    {hh : IntegrableOn (fun s : ℝ ↦ (w s : ℂ)⁻¹ * q₂ s) (Ioi 0)}
    {C₁ C₂ : ℝ} {hC₁_nn : 0 ≤ C₁} {hC₂_nn : 0 ≤ C₂}
    {hC₁ : ∀ r ≥ 0,
      w r * ∫ s in Ioi r, Real.exp (2 * ((φ r).re - (φ s).re)) * ‖q₁ s‖ ≤ C₁}
    {hC₂ : ∫ s in Ioi (0 : ℝ), (w s)⁻¹ * ‖q₂ s‖ ≤ C₂}
    {g : RaySpace}
    (hg : g = rayConstOne + rayVolterraOp w φ q₁ q₂ hw_cont hw_pos hφ_cont hq₁_cont hq₂_cont
      hf₁ hh C₁ C₂ hC₁_nn hC₂_nn hC₁ hC₂ g) :
    Tendsto (fun r : ℝ ↦ (g (clampNonneg r)).2) atTop (𝓝 1) := by
  let H : ℝ → ℂ := fun s ↦ (w s : ℂ)⁻¹ * q₂ s * (g (clampNonneg s)).1
  have hlim : Tendsto (fun r : ℝ ↦ (1 : ℂ) - ∫ s in Ioi r, H s) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub
      (MeasureTheory.tendsto_integral_Ioi_zero tendsto_id)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hgt := congrArg (fun f : RaySpace ↦ (f (clampNonneg t)).2) hg
  have hcl : (clampNonneg t : ℝ) = t := clampNonneg_coe_of_nonneg ht
  simp only [FunLike.coe_add, Pi.add_apply, Prod.snd_add, rayConstOne_apply] at hgt
  rw [rayVolterraOp_apply_snd, hcl] at hgt
  rw [hgt]; ring

end RayVolterraOp

end PaperLib.Analysis.PainleveI

end
