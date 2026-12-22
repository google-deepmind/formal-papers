module

public import PaperLib.Analysis.PDE.JauslinKreissMoser.Basic
public import PaperLib.Analysis.PDE.JauslinKreissMoser.HilbertMetric
public import PaperLib.Analysis.PDE.JauslinKreissMoser.ParabolicSmoothing

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine

/-!
# Periodic Cole–Hopf Propagator and Floquet Eigenfunction Synthesis

Complete Cole–Hopf existence and uniqueness synthesis (under standard Lean axioms) for
$\mathbb{Z}^2$-periodic forced viscous Burgers solutions:

1. **Time-one linear Cole–Hopf propagator**: `PDE.periodicColeHopfPropagator`, obtained from
   `PDE.periodicSchrodingerEvolution` in Galilean coordinates
   $(\tau, y) = (\varepsilon t, x - c t)$, with continuity, periodicity, linearity, and explicit
   two-sided positivity bounds `PDE.periodicColeHopfPropagator_pos_bounds`.
2. **Principal Floquet–Cole–Hopf potential**: `PDE.exists_periodic_coleHopf_potential`, combining
   Birkhoff's projective contraction theorem (`PDE.exists_periodic_pos_eigenfunction`) with Duhamel
   restart and interior parabolic smoothing (`PDE.contDiffOn_periodicSchrodingerEvolution`) to build
   a smooth strictly positive $\mathbb{Z}^2$-periodic eigenpotential $\psi(x, t)$ solving
   $\partial_t \psi + c \partial_x \psi - \varepsilon \partial_{xx} \psi +
   \frac{F}{2\varepsilon} \psi = (-\log \rho)\,\psi$.
3. **Forward and reverse Cole–Hopf equivalence**:
   `PDE.exists_unique_periodic_viscousBurgers_via_coleHopf`, establishing global existence,
   $C^\infty(\mathbb{R}^2)$ regularity, and uniqueness among all classical $\mathbb{Z}^2$-periodic
   solutions with spatial mean $c$.

## Main declarations

* `PDE.periodicColeHopfPropagator`, `PDE.continuous_periodicColeHopfPropagator`,
  `PDE.periodic_periodicColeHopfPropagator`.
* `PDE.periodicColeHopfPropagator_add`, `PDE.periodicColeHopfPropagator_smul`,
  `PDE.periodicColeHopfPropagator_pos_bounds`.
* `PDE.exists_periodic_coleHopf_potential`.
* `PDE.exists_unique_periodic_viscousBurgers_via_coleHopf`.

## References

* Quansen Jiu, Yuhan Cao, *Periodic Solutions to the Steady Viscous Burgers Equation: A
  Constructive Example*, arXiv:2608.05677 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE

open Filter MeasureTheory Set Topology TauCeti.PDE
open scoped ContDiff Interval NNReal

/-! ### Galilean potential and time-one periodic Cole–Hopf propagator -/

section Propagator

private lemma periodic_fract_eq {g : ℝ → ℝ} (hg : Function.Periodic g 1) (y : ℝ) :
    g (Int.fract y) = g y := by
  have h1 := hg.int_mul ⌊y⌋ (Int.fract y)
  rw [mul_one, Int.fract_add_floor] at h1
  exact h1.symm

private lemma periodic_slab_exists_bound {V : ℝ → ℝ → ℝ} (hV_cont : Continuous (Function.uncurry V))
    (hV_per : ∀ τ : ℝ, Function.Periodic (V τ) 1) (a b : ℝ) :
    ∃ B ≥ 0, ∀ τ ∈ Icc a b, ∀ y : ℝ, |V τ y| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    ).exists_bound_of_continuousOn hV_cont.continuousOn
  refine ⟨max B 0, le_max_right B 0, fun τ hτ y ↦ ?_⟩
  have hy : Int.fract y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
  rw [← periodic_fract_eq (hV_per τ) y, ← Real.norm_eq_abs]
  exact (hB (τ, Int.fract y) ⟨hτ, hy⟩).trans (le_max_left B 0)

private def galileanPotential (ε : ℝ) (F : ℝ → ℝ → ℝ) (c : ℝ) : ℝ → ℝ → ℝ :=
  fun τ y ↦ F (y + (c / ε) * τ) (τ / ε) / (2 * ε ^ 2)

private lemma contDiff_galileanPotential {ε : ℝ} {F : ℝ → ℝ → ℝ}
    (hF_smooth : ContDiff ℝ ∞ (Function.uncurry F)) (c : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (galileanPotential ε F c)) := by
  have hmap : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.2 + (c / ε) * p.1, p.1 / ε)) :=
    (contDiff_snd.add (contDiff_const.mul contDiff_fst)).prodMk (contDiff_fst.div_const ε)
  exact (hF_smooth.comp hmap).div_const (2 * ε ^ 2)

private lemma periodic_galileanPotential {ε : ℝ} {F : ℝ → ℝ → ℝ}
    (hFx_per : ∀ t : ℝ, Function.Periodic (fun x ↦ F x t) 1) (c τ : ℝ) :
    Function.Periodic (galileanPotential ε F c τ) 1 := fun y ↦ by
  dsimp only [galileanPotential]
  have harg : (y + 1) + (c / ε) * τ = (y + (c / ε) * τ) + 1 := by ring
  have hp : F ((y + (c / ε) * τ) + 1) (τ / ε) = F (y + (c / ε) * τ) (τ / ε) :=
    hFx_per (τ / ε) (y + (c / ε) * τ)
  rw [harg, hp]

private lemma galileanPotential_twisted_shift {ε : ℝ} (hε : 0 < ε) {F : ℝ → ℝ → ℝ}
    (hFt_per : ∀ x : ℝ, Function.Periodic (fun t ↦ F x t) 1) (c τ y : ℝ) :
    galileanPotential ε F c (ε + τ) (y - c) = galileanPotential ε F c τ y := by
  dsimp only [galileanPotential]
  have hx : (y - c) + (c / ε) * (ε + τ) = y + (c / ε) * τ := by
    field_simp [hε.ne']
    ring
  have ht : (ε + τ) / ε = τ / ε + 1 := by
    field_simp [hε.ne']
    ring
  have hp : F (y + (c / ε) * τ) (τ / ε + 1) = F (y + (c / ε) * τ) (τ / ε) :=
    hFt_per (y + (c / ε) * τ) (τ / ε)
  rw [hx, ht, hp]

/-- **Time-one periodic Cole–Hopf linear propagator** $(P g)(x) = \tilde{v}_g(\varepsilon, x - c)$
associated with viscosity $\varepsilon > 0$, potential $F$, and spatial mean $c$. -/
def periodicColeHopfPropagator (ε : ℝ) (F : ℝ → ℝ → ℝ) (c : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  periodicSchrodingerEvolution (galileanPotential ε F c) g ε (x - c)

/-- Continuity preservation of `PDE.periodicColeHopfPropagator` on
$C_{\mathrm{per}}(\mathbb{R})$. -/
theorem continuous_periodicColeHopfPropagator {ε : ℝ} {F : ℝ → ℝ → ℝ}
    (hF_smooth : ContDiff ℝ ∞ (Function.uncurry F))
    (hFx_per : ∀ t : ℝ, Function.Periodic (fun x ↦ F x t) 1)
    (c : ℝ) {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) :
    Continuous (periodicColeHopfPropagator ε F c g) := by
  have hV_cont := (contDiff_galileanPotential (ε := ε) hF_smooth c).continuous
  have hV_per := periodic_galileanPotential (ε := ε) hFx_per c
  have hu_cont := continuous_periodicSchrodingerEvolution hV_cont hV_per hg_cont hg_per
  exact (hu_cont.comp (continuous_const.prodMk (continuous_id.sub continuous_const))).congr
    fun _ ↦ rfl

/-- Spatial $1$-periodicity preservation of `PDE.periodicColeHopfPropagator`. -/
theorem periodic_periodicColeHopfPropagator {ε : ℝ} {F : ℝ → ℝ → ℝ}
    (hF_smooth : ContDiff ℝ ∞ (Function.uncurry F))
    (hFx_per : ∀ t : ℝ, Function.Periodic (fun x ↦ F x t) 1)
    (c : ℝ) {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) :
    Function.Periodic (periodicColeHopfPropagator ε F c g) 1 := fun x ↦ by
  have hV_cont := (contDiff_galileanPotential (ε := ε) hF_smooth c).continuous
  have hV_per := periodic_galileanPotential (ε := ε) hFx_per c
  dsimp only [periodicColeHopfPropagator]
  have harg : (x + 1) - c = (x - c) + 1 := by ring
  rw [harg, periodic_periodicSchrodingerEvolution hV_cont hV_per hg_cont hg_per ε (x - c)]

/-- Additivity of `PDE.periodicColeHopfPropagator` on $C_{\mathrm{per}}(\mathbb{R})$. -/
theorem periodicColeHopfPropagator_add {ε : ℝ} {F : ℝ → ℝ → ℝ}
    (hF_smooth : ContDiff ℝ ∞ (Function.uncurry F))
    (hFx_per : ∀ t : ℝ, Function.Periodic (fun x ↦ F x t) 1)
    (c : ℝ) {g₁ g₂ : ℝ → ℝ}
    (hg₁_cont : Continuous g₁) (hg₁_per : Function.Periodic g₁ 1)
    (hg₂_cont : Continuous g₂) (hg₂_per : Function.Periodic g₂ 1) :
    periodicColeHopfPropagator ε F c (g₁ + g₂) =
      periodicColeHopfPropagator ε F c g₁ + periodicColeHopfPropagator ε F c g₂ := by
  have hV_cont := (contDiff_galileanPotential (ε := ε) hF_smooth c).continuous
  have hV_per := periodic_galileanPotential (ε := ε) hFx_per c
  ext x
  simp only [periodicColeHopfPropagator, Pi.add_apply,
    periodicSchrodingerEvolution_add hV_cont hV_per hg₁_cont hg₁_per hg₂_cont hg₂_per]

/-- Scalar homogeneity of `PDE.periodicColeHopfPropagator` on $C_{\mathrm{per}}(\mathbb{R})$. -/
theorem periodicColeHopfPropagator_smul {ε : ℝ} {F : ℝ → ℝ → ℝ}
    (hF_smooth : ContDiff ℝ ∞ (Function.uncurry F))
    (hFx_per : ∀ t : ℝ, Function.Periodic (fun x ↦ F x t) 1)
    (c a : ℝ) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) :
    periodicColeHopfPropagator ε F c (a • g) = a • periodicColeHopfPropagator ε F c g := by
  have hV_cont := (contDiff_galileanPotential (ε := ε) hF_smooth c).continuous
  have hV_per := periodic_galileanPotential (ε := ε) hFx_per c
  ext x
  simp only [periodicColeHopfPropagator, Pi.smul_apply,
    periodicSchrodingerEvolution_smul a hV_cont hV_per hg_cont hg_per]

/-- **Uniform two-sided positivity bounds for `PDE.periodicColeHopfPropagator`:** there exist
constants $0 < m_0 \le M_0$ depending only on $(\varepsilon, F, c)$ such that for every nonnegative
$g \in C_{\mathrm{per}}(\mathbb{R})$ and every $x \in \mathbb{R}$,
$m_0 \int_0^1 g \le (P g)(x) \le M_0 \int_0^1 g$. -/
theorem periodicColeHopfPropagator_pos_bounds {ε : ℝ} (hε : 0 < ε) {F : ℝ → ℝ → ℝ}
    (hF_smooth : ContDiff ℝ ∞ (Function.uncurry F))
    (hFx_per : ∀ t : ℝ, Function.Periodic (fun x ↦ F x t) 1) (c : ℝ) :
    ∃ m₀ M₀ : ℝ, 0 < m₀ ∧ m₀ ≤ M₀ ∧
      ∀ g : ℝ → ℝ, Continuous g → Function.Periodic g 1 → (∀ x : ℝ, 0 ≤ g x) →
        ∀ x : ℝ,
          m₀ * (∫ z in (0 : ℝ)..1, g z) ≤ periodicColeHopfPropagator ε F c g x ∧
            periodicColeHopfPropagator ε F c g x ≤ M₀ * (∫ z in (0 : ℝ)..1, g z) := by
  have hV_smooth := contDiff_galileanPotential (ε := ε) hF_smooth c
  have hV_per := periodic_galileanPotential (ε := ε) hFx_per c
  obtain ⟨B, hB_nn, hB⟩ := periodic_slab_exists_bound hV_smooth.continuous hV_per 0 ε
  set m₀ : ℝ := Real.exp (-B * ε) * (Real.sqrt (4 * Real.pi * ε))⁻¹ * Real.exp (-1 / (4 * ε))
  set M₀ : ℝ := Real.exp (B * ε) * Real.sqrt 2 * Real.exp (1 / (4 * ε))
  have hm₀_pos : 0 < m₀ := by positivity
  have hmM_le : m₀ ≤ M₀ := by
    have h1 := periodicSchrodingerEvolution_pos_bounds hV_smooth hV_per
      (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ rfl) (fun _ ↦ zero_le_one)
      hε hB_nn hB 0
    have hint1 : (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
    rw [hint1, mul_one, mul_one] at h1
    exact h1.1.trans h1.2
  refine ⟨m₀, M₀, hm₀_pos, hmM_le, fun g hg_cont hg_per hg_nn x ↦ ?_⟩
  exact periodicSchrodingerEvolution_pos_bounds hV_smooth hV_per hg_cont hg_per hg_nn
    hε hB_nn hB (x - c)

end Propagator

/-! ### Principal Floquet eigenfunction and smooth $\mathbb{Z}^2$-periodic Cole–Hopf potential -/

section FloquetPotential

private lemma heatCauchyPotential_sub_const (h : ℝ → ℝ) (σ c y : ℝ) :
    TauCeti.heatCauchyPotential h σ (y - c) =
      TauCeti.heatCauchyPotential (fun z ↦ h (z - c)) σ y := by
  simp only [TauCeti.heatCauchyPotential_def, smul_eq_mul]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have harg : y - c - Real.sqrt σ * z = (y - Real.sqrt σ * z) - c := by ring
  rw [harg]

private lemma heatDuhamelPotential_sub_const (H : ℝ → ℝ → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (c y : ℝ) :
    TauCeti.heatDuhamelPotential H σ (y - c) =
      TauCeti.heatDuhamelPotential (fun s z ↦ H s (z - c)) σ y := by
  rw [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hσ,
    TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hσ]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  exact heatCauchyPotential_sub_const (H s) (σ - s) c y

private lemma fderiv_apply_prod_of_differentiableAt {U : ℝ × ℝ → ℝ} {τ y : ℝ}
    (hU : DifferentiableAt ℝ U (τ, y)) (a b : ℝ) :
    fderiv ℝ U (τ, y) (a, b) =
      a * deriv (fun s ↦ U (s, y)) τ + b * deriv (fun z ↦ U (τ, z)) y := by
  have hd_emb1 : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, 0) τ :=
    (hasDerivAt_id' τ).prodMk (hasDerivAt_const τ y)
  have hd_emb2 : HasDerivAt (fun z : ℝ ↦ (τ, z)) (0, 1) y :=
    (hasDerivAt_const y τ).prodMk (hasDerivAt_id' y)
  have hd1 : HasDerivAt (fun s ↦ U (s, y)) (fderiv ℝ U (τ, y) (1, 0)) τ :=
    hU.hasFDerivAt.comp_hasDerivAt τ hd_emb1
  have hd2 : HasDerivAt (fun z ↦ U (τ, z)) (fderiv ℝ U (τ, y) (0, 1)) y :=
    hU.hasFDerivAt.comp_hasDerivAt y hd_emb2
  have hsplit : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hd1.deriv, ← hd2.deriv]

/-- **Existence of a smooth strictly positive $\mathbb{Z}^2$-periodic Floquet–Cole–Hopf potential**
$\psi \in C^\infty(\mathbb{R}^2)$ together with principal multiplier $\rho > 0$ and uniqueness of
positive eigenfunctions of `PDE.periodicColeHopfPropagator`. -/
theorem exists_periodic_coleHopf_potential {ε : ℝ} (hε : 0 < ε) {F : ℝ → ℝ → ℝ}
    (hF_smooth : ContDiff ℝ ∞ (Function.uncurry F))
    (hFx_per : ∀ t : ℝ, Function.Periodic (fun x ↦ F x t) 1)
    (hFt_per : ∀ x : ℝ, Function.Periodic (fun t ↦ F x t) 1) (c : ℝ) :
    ∃ (ρ : ℝ) (ψ : ℝ → ℝ → ℝ),
      0 < ρ ∧
      ContDiff ℝ ∞ (Function.uncurry ψ) ∧
      (∀ x t : ℝ, 0 < ψ x t) ∧
      (∀ t : ℝ, Function.Periodic (fun x ↦ ψ x t) 1) ∧
      (∀ x : ℝ, Function.Periodic (fun t ↦ ψ x t) 1) ∧
      (∫ x in (0 : ℝ)..1, ψ x 0) = 1 ∧
      (∀ x t : ℝ, 0 ≤ t →
        periodicSchrodingerEvolution
          (fun τ y ↦ F (y + (c / ε) * τ) (τ / ε) / (2 * ε ^ 2)) (fun z ↦ ψ z 0)
          (ε * t) (x - c * t) = Real.exp (Real.log ρ * t) * ψ x t) ∧
      (∀ x t : ℝ,
        deriv (fun s ↦ ψ x s) t + c * deriv (fun y ↦ ψ y t) x -
          ε * deriv (deriv (fun y ↦ ψ y t)) x + (F x t / (2 * ε)) * ψ x t =
          (-Real.log ρ) * ψ x t) ∧
      (∀ (g : ℝ → ℝ) (μ : ℝ),
        Continuous g → Function.Periodic g 1 → (∀ x : ℝ, 0 < g x) → 0 < μ →
          periodicColeHopfPropagator ε F c g = μ • g →
          μ = ρ ∧ g = (∫ x in (0 : ℝ)..1, g x) • fun x ↦ ψ x 0) := by
  have hV_smooth := contDiff_galileanPotential (ε := ε) hF_smooth c
  have hV_cont := hV_smooth.continuous
  have hV_per := periodic_galileanPotential (ε := ε) hFx_per c
  obtain ⟨m₀, M₀, hm₀_pos, hmM_le, hP_bounds⟩ :=
    periodicColeHopfPropagator_pos_bounds hε hF_smooth hFx_per c
  obtain ⟨ρ, ψ₀, hρ_lo, _, hψ₀_cont, hψ₀_per, hψ₀_pos, hψ₀_int, heig, heig_uniq⟩ :=
    exists_periodic_pos_eigenfunction (P := periodicColeHopfPropagator ε F c) hm₀_pos hmM_le
      (fun g hg hp ↦ continuous_periodicColeHopfPropagator hF_smooth hFx_per c hg hp)
      (fun g hg hp ↦ periodic_periodicColeHopfPropagator hF_smooth hFx_per c hg hp)
      (fun g₁ g₂ hc₁ hp₁ hc₂ hp₂ ↦
        periodicColeHopfPropagator_add hF_smooth hFx_per c hc₁ hp₁ hc₂ hp₂)
      (fun a g hc hp ↦
        periodicColeHopfPropagator_smul hF_smooth hFx_per c a hc hp)
      (fun g hc hp hnn x ↦ hP_bounds g hc hp hnn x)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hm₀_pos hρ_lo
  set u₀ := periodicSchrodingerEvolution (galileanPotential ε F c) ψ₀
  have hu₀_cont : Continuous (Function.uncurry u₀) :=
    continuous_periodicSchrodingerEvolution hV_cont hV_per hψ₀_cont hψ₀_per
  have hu₀_per : ∀ τ : ℝ, Function.Periodic (u₀ τ) 1 :=
    periodic_periodicSchrodingerEvolution hV_cont hV_per hψ₀_cont hψ₀_per
  have hu₀_smooth_on : ContDiffOn ℝ ∞ (Function.uncurry u₀) (Ioi (0 : ℝ) ×ˢ univ) :=
    contDiffOn_periodicSchrodingerEvolution hV_smooth hV_per hψ₀_cont hψ₀_per
  obtain ⟨hu₀_cd_space, -⟩ :=
    contDiff_spatial_periodicSchrodingerEvolution hV_smooth hV_per hψ₀_cont hψ₀_per
  have hu₀_pos : ∀ {τ : ℝ}, 0 ≤ τ → ∀ y : ℝ, 0 < u₀ τ y := by
    intro τ hτ y
    rcases hτ.eq_or_lt with rfl | hτ_pos
    · dsimp only [u₀]
      rw [periodicSchrodingerEvolution_of_nonpos hV_cont hV_per hψ₀_cont hψ₀_per le_rfl y]
      exact hψ₀_pos y
    · obtain ⟨Bτ, hBτ_nn, hBτ⟩ := periodic_slab_exists_bound hV_cont hV_per 0 τ
      have hb := (periodicSchrodingerEvolution_pos_bounds hV_smooth hV_per hψ₀_cont hψ₀_per
        (fun z ↦ (hψ₀_pos z).le) hτ_pos hBτ_nn hBτ y).1
      rw [hψ₀_int, mul_one] at hb
      exact lt_of_lt_of_le (by positivity) hb
  have hu₀_floquet : ∀ {τ : ℝ}, 0 ≤ τ → ∀ y : ℝ, u₀ (ε + τ) (y - c) = ρ * u₀ τ y := by
    intro τ hτ y
    let v : ℝ → ℝ → ℝ := fun σ z ↦ u₀ (ε + σ) (z - c)
    have hv_cont : Continuous (Function.uncurry v) :=
      (hu₀_cont.comp ((continuous_const.add continuous_fst).prodMk
        (continuous_snd.sub continuous_const))).congr fun _ ↦ rfl
    have hv_per : ∀ σ ∈ Icc (0 : ℝ) τ, Function.Periodic (v σ) 1 := fun σ _ z ↦ by
      dsimp only [v]
      have harg : (z + 1) - c = (z - c) + 1 := by ring
      rw [harg, hu₀_per (ε + σ) (z - c)]
    have hρψ₀_cont : Continuous (ρ • ψ₀) := hψ₀_cont.const_smul ρ
    have hρψ₀_per : Function.Periodic (ρ • ψ₀) 1 := fun z ↦ by simp [hψ₀_per z]
    have hv_duh : ∀ σ ∈ Icc (0 : ℝ) τ, ∀ z : ℝ,
        v σ z = TauCeti.heatCauchyPotential (ρ • ψ₀) σ z -
          TauCeti.heatDuhamelPotential
            (fun s w ↦ galileanPotential ε F c s w * v s w) σ z := by
      intro σ hσ z
      dsimp only [v, u₀]
      rw [periodicSchrodingerEvolution_restart hV_cont hV_per hψ₀_cont hψ₀_per hε.le hσ.1 (z - c),
        heatCauchyPotential_sub_const _ σ c z, heatDuhamelPotential_sub_const _ hσ.1 c z]
      have hinit_eq : (fun w ↦ u₀ ε (w - c)) = ρ • ψ₀ := heig
      have hduh_fn : (fun s w ↦ galileanPotential ε F c (ε + s) (w - c) *
          u₀ (ε + s) (w - c)) =
          fun s w ↦ galileanPotential ε F c s w * v s w := by
        ext s w
        rw [galileanPotential_twisted_shift hε hFt_per c s w]
      dsimp only [u₀] at hinit_eq hduh_fn
      rw [hinit_eq, hduh_fn]
    have heq := periodicSchrodingerEvolution_eq_of_duhamel hV_cont hV_per hρψ₀_cont hρψ₀_per
      hτ hv_cont.continuousOn hv_per hv_duh τ ⟨hτ, le_rfl⟩ y
    rw [periodicSchrodingerEvolution_smul ρ hV_cont hV_per hψ₀_cont hψ₀_per] at heq
    exact heq
  let ψ_plus : ℝ → ℝ → ℝ := fun x t ↦
    Real.exp (-Real.log ρ * t) * u₀ (ε * t) (x - c * t)
  have hψ_plus_step : ∀ x : ℝ, ∀ {t : ℝ}, 0 ≤ t → ψ_plus x (t + 1) = ψ_plus x t := by
    intro x t ht
    dsimp only [ψ_plus]
    have h1 : ε * (t + 1) = ε + ε * t := by ring
    have h2 : x - c * (t + 1) = (x - c * t) - c := by ring
    have hexp : Real.exp (-Real.log ρ * (t + 1)) * ρ = Real.exp (-Real.log ρ * t) := by
      have hsplit : -Real.log ρ * (t + 1) = -Real.log ρ * t + (-Real.log ρ) := by ring
      rw [hsplit, Real.exp_add, Real.exp_neg, Real.exp_log hρ_pos, mul_assoc,
        inv_mul_cancel₀ hρ_pos.ne', mul_one]
    rw [h1, h2, hu₀_floquet (mul_nonneg hε.le ht) (x - c * t), ← mul_assoc, hexp]
  have hψ_plus_nat : ∀ x : ℝ, ∀ {t : ℝ}, 0 ≤ t → ∀ k : ℕ,
      ψ_plus x (t + (k : ℝ)) = ψ_plus x t := by
    intro x t ht k
    induction k with
    | zero => simp
    | succ k ih =>
      have hcast : t + ((k + 1 : ℕ) : ℝ) = (t + (k : ℝ)) + 1 := by push_cast; ring
      rw [hcast, hψ_plus_step x (by positivity), ih]
  let ψ : ℝ → ℝ → ℝ := fun x t ↦ ψ_plus x (1 + Int.fract t)
  have hfract_pos : ∀ t : ℝ, 0 < 1 + Int.fract t := fun t ↦ by linarith [Int.fract_nonneg t]
  have hψ_pos : ∀ x t : ℝ, 0 < ψ x t := fun x t ↦
    mul_pos (Real.exp_pos _) (hu₀_pos (mul_pos hε (hfract_pos t)).le _)
  have hψ_x_per : ∀ t : ℝ, Function.Periodic (fun x ↦ ψ x t) 1 := fun t x ↦ by
    dsimp only [ψ, ψ_plus]
    have harg : (x + 1) - c * (1 + Int.fract t) = (x - c * (1 + Int.fract t)) + 1 := by ring
    rw [harg, hu₀_per _ _]
  have hψ_t_per : ∀ x : ℝ, Function.Periodic (fun t ↦ ψ x t) 1 := fun x t ↦ by
    dsimp only [ψ]
    rw [Int.fract_add_one]
  have hψ_eq_plus : ∀ x : ℝ, ∀ {t : ℝ}, 0 ≤ t → ψ x t = ψ_plus x t := by
    intro x t ht
    have hfl_nn : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht
    set k : ℕ := ⌊t⌋.toNat
    have hk_int : (k : ℤ) = ⌊t⌋ := Int.toNat_of_nonneg hfl_nn
    have ht_decomp : t = Int.fract t + (k : ℝ) := by
      have h1 := Int.fract_add_floor t
      rw [← hk_int] at h1
      exact_mod_cast h1.symm
    calc ψ x t
        = ψ_plus x (Int.fract t + ((1 : ℕ) : ℝ)) := by
            dsimp only [ψ]; congr 1; push_cast; ring
      _ = ψ_plus x (Int.fract t) := hψ_plus_nat x (Int.fract_nonneg t) 1
      _ = ψ_plus x (Int.fract t + (k : ℝ)) := (hψ_plus_nat x (Int.fract_nonneg t) k).symm
      _ = ψ_plus x t := by rw [← ht_decomp]
  have hψ_win_eq : ∀ (t₀ : ℝ),
      let N : ℕ := ⌊|t₀|⌋₊ + 2
      ∀ x : ℝ, ∀ t ∈ Ioo (t₀ - 1) (t₀ + 1),
        0 < t + (N : ℝ) ∧ ψ x t = ψ_plus x (t + (N : ℝ)) := by
    intro t₀ N x t ht
    have hN_gt : |t₀| + 1 < (N : ℝ) := by
      dsimp [N]
      push_cast
      linarith [Nat.lt_floor_add_one |t₀|]
    have htN_pos : 0 < t + (N : ℝ) := by
      linarith [ht.1, neg_abs_le t₀, hN_gt]
    refine ⟨htN_pos, ?_⟩
    have hperN := (hψ_t_per x).nat_mul N t
    rw [mul_one] at hperN
    rw [← hperN, hψ_eq_plus x htN_pos.le]
  have hψ_smooth : ContDiff ℝ ∞ (Function.uncurry ψ) := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨x₀, t₀⟩
    set N : ℕ := ⌊|t₀|⌋₊ + 2
    have hwin := hψ_win_eq t₀
    dsimp only at hwin
    have ht₀N_pos : 0 < t₀ + (N : ℝ) := (hwin x₀ t₀ ⟨by linarith, by linarith⟩).1
    let g_loc : ℝ × ℝ → ℝ := fun p ↦ ψ_plus p.1 (p.2 + (N : ℝ))
    have hg_loc_cd : ContDiffAt ℝ ∞ g_loc (x₀, t₀) := by
      let coord_map : ℝ × ℝ → ℝ × ℝ :=
        fun p ↦ (ε * (p.2 + (N : ℝ)), p.1 - c * (p.2 + (N : ℝ)))
      have hcoord_cd : ContDiff ℝ ∞ coord_map :=
        (contDiff_const.mul (contDiff_snd.add contDiff_const)).prodMk
          (contDiff_fst.sub (contDiff_const.mul (contDiff_snd.add contDiff_const)))
      have hmem_Ω : coord_map (x₀, t₀) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
        ⟨mul_pos hε ht₀N_pos, trivial⟩
      have hu₀_at : ContDiffAt ℝ ∞ (Function.uncurry u₀) (coord_map (x₀, t₀)) :=
        hu₀_smooth_on.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem_Ω)
      have hexp_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.exp (-Real.log ρ * (p.2 + (N : ℝ)))) :=
        Real.contDiff_exp.comp (contDiff_const.mul (contDiff_snd.add contDiff_const))
      exact hexp_cd.contDiffAt.mul (hu₀_at.comp (x₀, t₀) hcoord_cd.contDiffAt)
    refine hg_loc_cd.congr_of_eventuallyEq ?_
    have hnhds : (univ : Set ℝ) ×ˢ Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝 (x₀, t₀) :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ⟨by linarith, by linarith⟩⟩
    filter_upwards [hnhds] with p hp
    exact (hwin p.1 p.2 hp.2).2
  have hψ_at_zero : ∀ x : ℝ, ψ x 0 = ψ₀ x := fun x ↦ by
    rw [hψ_eq_plus x le_rfl]
    dsimp only [ψ_plus, u₀]
    simp [periodicSchrodingerEvolution_of_nonpos hV_cont hV_per hψ₀_cont hψ₀_per le_rfl]
  have hψ_plus_pde : ∀ x : ℝ, ∀ {s : ℝ}, 0 < s →
      deriv (fun r ↦ ψ_plus x r) s + c * deriv (fun y ↦ ψ_plus y s) x -
        ε * deriv (deriv (fun y ↦ ψ_plus y s)) x + (F x s / (2 * ε)) * ψ_plus x s =
        (-Real.log ρ) * ψ_plus x s := by
    intro x s hs
    set τ := ε * s
    set y := x - c * s
    have hτ_pos : 0 < τ := mul_pos hε hs
    have hmem_τy : (τ, y) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := ⟨hτ_pos, trivial⟩
    have hU_diff : DifferentiableAt ℝ (Function.uncurry u₀) (τ, y) :=
      (hu₀_smooth_on.contDiffAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem_τy)).differentiableAt (by simp)
    have hd_curve : HasDerivAt (fun r : ℝ ↦ (ε * r, x - c * r)) (ε, -c) s :=
      (((hasDerivAt_id' s).const_mul ε).congr_deriv (mul_one _)).prodMk
        (((hasDerivAt_const s x).sub (((hasDerivAt_id' s).const_mul c).congr_deriv
          (mul_one _))).congr_deriv (by ring))
    have hd_w : HasDerivAt (fun r ↦ u₀ (ε * r) (x - c * r))
        (ε * deriv (fun σ ↦ u₀ σ y) τ - c * deriv (u₀ τ) y) s := by
      have h1 := hU_diff.hasFDerivAt.comp_hasDerivAt s hd_curve
      rw [fderiv_apply_prod_of_differentiableAt hU_diff ε (-c)] at h1
      exact h1.congr_deriv (by dsimp only [Function.uncurry]; ring)
    have hd_exp : HasDerivAt (fun r ↦ Real.exp (-Real.log ρ * r))
        (-Real.log ρ * Real.exp (-Real.log ρ * s)) s :=
      (((hasDerivAt_id' s).const_mul (-Real.log ρ)).exp).congr_deriv (by ring)
    have hd_t : deriv (fun r ↦ ψ_plus x r) s =
        -Real.log ρ * ψ_plus x s +
          Real.exp (-Real.log ρ * s) * (ε * deriv (fun σ ↦ u₀ σ y) τ - c * deriv (u₀ τ) y) := by
      have hp : HasDerivAt (fun r ↦ ψ_plus x r)
          (-Real.log ρ * Real.exp (-Real.log ρ * s) * u₀ (ε * s) (x - c * s) +
            Real.exp (-Real.log ρ * s) * (ε * deriv (fun σ ↦ u₀ σ y) τ - c * deriv (u₀ τ) y)) s :=
        hd_exp.mul hd_w
      rw [hp.deriv]
      dsimp only [ψ_plus]
      ring
    have hd_x1_fn : deriv (fun w ↦ ψ_plus w s) =
        fun z ↦ Real.exp (-Real.log ρ * s) * deriv (u₀ τ) (z - c * s) := by
      ext z
      dsimp only [ψ_plus]
      rw [deriv_const_mul_field, deriv_comp_sub_const]
    have hd_x1 : deriv (fun w ↦ ψ_plus w s) x =
        Real.exp (-Real.log ρ * s) * deriv (u₀ τ) y := congrFun hd_x1_fn x
    have hd_x2 : deriv (deriv (fun w ↦ ψ_plus w s)) x =
        Real.exp (-Real.log ρ * s) * deriv (deriv (u₀ τ)) y := by
      rw [hd_x1_fn, deriv_const_mul_field, deriv_comp_sub_const]
    have hd_u₀_τ : deriv (fun σ ↦ u₀ σ y) τ =
        deriv (deriv (u₀ τ)) y - galileanPotential ε F c τ y * u₀ τ y :=
      (hasDerivAt_periodicSchrodingerEvolution hV_smooth hV_per hψ₀_cont hψ₀_per hτ_pos y).deriv
    have hV_eval : ε * galileanPotential ε F c τ y = F x s / (2 * ε) := by
      dsimp only [galileanPotential, τ, y]
      have hx_id : (x - c * s) + (c / ε) * (ε * s) = x := by field_simp [hε.ne']; ring
      have hs_id : (ε * s) / ε = s := by field_simp [hε.ne']
      rw [hx_id, hs_id]
      field_simp [hε.ne']
    rw [hd_t, hd_x1, hd_x2, hd_u₀_τ]
    dsimp only [ψ_plus, τ, y] at hV_eval ⊢
    calc -Real.log ρ * (Real.exp (-Real.log ρ * s) * u₀ (ε * s) (x - c * s)) +
          Real.exp (-Real.log ρ * s) *
            (ε * (deriv (deriv (u₀ (ε * s))) (x - c * s) -
              galileanPotential ε F c (ε * s) (x - c * s) * u₀ (ε * s) (x - c * s)) -
              c * deriv (u₀ (ε * s)) (x - c * s)) +
          c * (Real.exp (-Real.log ρ * s) * deriv (u₀ (ε * s)) (x - c * s)) -
          ε * (Real.exp (-Real.log ρ * s) * deriv (deriv (u₀ (ε * s))) (x - c * s)) +
          F x s / (2 * ε) * (Real.exp (-Real.log ρ * s) * u₀ (ε * s) (x - c * s))
        = -Real.log ρ * (Real.exp (-Real.log ρ * s) * u₀ (ε * s) (x - c * s)) +
            (F x s / (2 * ε) - ε * galileanPotential ε F c (ε * s) (x - c * s)) *
              (Real.exp (-Real.log ρ * s) * u₀ (ε * s) (x - c * s)) := by ring
      _ = (-Real.log ρ) * (Real.exp (-Real.log ρ * s) * u₀ (ε * s) (x - c * s)) := by
            rw [hV_eval]; ring
  have hψ_pde : ∀ x t : ℝ,
      deriv (fun s ↦ ψ x s) t + c * deriv (fun y ↦ ψ y t) x -
        ε * deriv (deriv (fun y ↦ ψ y t)) x + (F x t / (2 * ε)) * ψ x t =
        (-Real.log ρ) * ψ x t := by
    intro x₀ t₀
    set N : ℕ := ⌊|t₀|⌋₊ + 2
    set s₀ : ℝ := t₀ + (N : ℝ)
    have hwin := hψ_win_eq t₀
    dsimp only at hwin
    have hs₀_pos : 0 < s₀ := (hwin x₀ t₀ ⟨by linarith, by linarith⟩).1
    have hshift_t : (fun t ↦ ψ x₀ (t + (N : ℝ))) = fun t ↦ ψ x₀ t := by
      ext t
      have hp := (hψ_t_per x₀).nat_mul N t
      rwa [mul_one] at hp
    have hdt_shift : deriv (fun s ↦ ψ x₀ s) t₀ = deriv (fun s ↦ ψ x₀ s) s₀ := by
      have hc := deriv_comp_add_const (fun s ↦ ψ x₀ s) (N : ℝ) t₀
      rwa [hshift_t] at hc
    have hdt_plus : deriv (fun s ↦ ψ x₀ s) s₀ = deriv (fun s ↦ ψ_plus x₀ s) s₀ := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioi_mem_nhds hs₀_pos] with s hs
      exact hψ_eq_plus x₀ hs.le
    have hslice_s₀ : (fun y ↦ ψ y t₀) = fun y ↦ ψ_plus y s₀ := by
      ext y
      exact (hwin y t₀ ⟨by linarith, by linarith⟩).2
    have hF_shift : F x₀ t₀ = F x₀ s₀ := by
      have hp := (hFt_per x₀).nat_mul N t₀
      rw [mul_one] at hp
      exact hp.symm
    have hval_s₀ : ψ x₀ t₀ = ψ_plus x₀ s₀ := congrFun hslice_s₀ x₀
    rw [hdt_shift, hdt_plus, hslice_s₀, hF_shift, hval_s₀]
    exact hψ_plus_pde x₀ hs₀_pos
  refine ⟨ρ, ψ, hρ_pos, hψ_smooth, hψ_pos, hψ_x_per, hψ_t_per, ?_, ?_, hψ_pde, ?_⟩
  · simp_rw [hψ_at_zero]
    exact hψ₀_int
  · intro x t ht
    have hψ0_eq : (fun z ↦ ψ z 0) = ψ₀ := funext hψ_at_zero
    rw [hψ0_eq, hψ_eq_plus x ht]
    dsimp only [ψ_plus, u₀]
    have hexp_cancel : Real.exp (Real.log ρ * t) * Real.exp (-Real.log ρ * t) = 1 := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring) |>.trans Real.exp_zero
    rw [← mul_assoc, hexp_cancel, one_mul]
    rfl
  · intro g μ hg_cont hg_per hg_pos hμ_pos hg_eig
    have hψ0_eq : (fun x ↦ ψ x 0) = ψ₀ := funext hψ_at_zero
    rw [hψ0_eq]
    exact heig_uniq g μ hg_cont hg_per hg_pos hμ_pos hg_eig

end FloquetPotential

/-! ### Forward and reverse Cole–Hopf transformation and uniqueness -/

section ColeHopfSynthesis

private lemma deriv_deriv_swap_of_contDiff_uncurry {L : ℝ → ℝ → ℝ}
    (hL : ContDiff ℝ ∞ (Function.uncurry L)) (x t : ℝ) :
    deriv (fun y ↦ deriv (fun s ↦ L y s) t) x =
      deriv (fun s ↦ deriv (fun y ↦ L y s) x) t := by
  set U := Function.uncurry L
  have hU_fderiv_cd : ContDiff ℝ ∞ (fderiv ℝ U) :=
    contDiffOn_univ.mp ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_univ).mp hL.contDiffOn).2
  have hU_fderiv_diff : Differentiable ℝ (fderiv ℝ U) := hU_fderiv_cd.differentiable (by simp)
  have hdx_eq : ∀ y s : ℝ, deriv (fun z ↦ L z s) y = fderiv ℝ U (y, s) (1, 0) := fun y s ↦ by
    have hd_emb : HasDerivAt (fun z : ℝ ↦ (z, s)) (1, 0) y :=
      (hasDerivAt_id' y).prodMk (hasDerivAt_const y s)
    exact ((hL.differentiable (by simp) (y, s)).hasFDerivAt.comp_hasDerivAt y hd_emb).deriv
  have hdt_eq : ∀ y s : ℝ, deriv (fun r ↦ L y r) s = fderiv ℝ U (y, s) (0, 1) := fun y s ↦ by
    have hd_emb : HasDerivAt (fun r : ℝ ↦ (y, r)) (0, 1) s :=
      (hasDerivAt_const s y).prodMk (hasDerivAt_id' s)
    exact ((hL.differentiable (by simp) (y, s)).hasFDerivAt.comp_hasDerivAt s hd_emb).deriv
  have hd_xt : HasDerivAt (fun y ↦ fderiv ℝ U (y, t) (0, 1))
      (fderiv ℝ (fderiv ℝ U) (x, t) (1, 0) (0, 1)) x := by
    have hd_emb : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x t)
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt x
      ((hU_fderiv_diff (x, t)).hasFDerivAt.comp_hasDerivAt x hd_emb)
  have hd_tx : HasDerivAt (fun s ↦ fderiv ℝ U (x, s) (1, 0))
      (fderiv ℝ (fderiv ℝ U) (x, t) (0, 1) (1, 0)) t := by
    have hd_emb : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t
      ((hU_fderiv_diff (x, t)).hasFDerivAt.comp_hasDerivAt t hd_emb)
  have hsymm : fderiv ℝ (fderiv ℝ U) (x, t) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ U) (x, t) (0, 1) (1, 0) :=
    (hL.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  simp_rw [hdt_eq, hdx_eq]
  rw [hd_xt.deriv, hd_tx.deriv, hsymm]

private lemma contDiff_partial_fst {W : ℝ → ℝ → ℝ}
    (hW : ContDiff ℝ ∞ (Function.uncurry W)) :
    ContDiff ℝ ∞ (Function.uncurry fun x t ↦ deriv (fun y ↦ W y t) x) := by
  have hfderiv_cd : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry W)) :=
    contDiffOn_univ.mp ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_univ).mp hW.contDiffOn).2
  have heq : (Function.uncurry fun x t ↦ deriv (fun y ↦ W y t) x) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry W) p (1, 0) := by
    ext ⟨x, t⟩
    have hd_emb : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x t)
    exact ((hW.differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt x hd_emb).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfderiv_cd

private lemma contDiff_partial_snd {W : ℝ → ℝ → ℝ}
    (hW : ContDiff ℝ ∞ (Function.uncurry W)) :
    ContDiff ℝ ∞ (Function.uncurry fun x t ↦ deriv (fun s ↦ W x s) t) := by
  have hfderiv_cd : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry W)) :=
    contDiffOn_univ.mp ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_univ).mp hW.contDiffOn).2
  have heq : (Function.uncurry fun x t ↦ deriv (fun s ↦ W x s) t) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry W) p (0, 1) := by
    ext ⟨x, t⟩
    have hd_emb : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
    exact ((hW.differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt t hd_emb).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hfderiv_cd

private lemma hasFDerivAt_univ_of_partial_derivs {G g₁ g₂ : ℝ × ℝ → ℝ} (p₀ : ℝ × ℝ)
    (hd₁ : ∀ p : ℝ × ℝ, HasDerivAt (fun x ↦ G (x, p.2)) (g₁ p) p.1)
    (hg₁_cont : Continuous g₁)
    (hd₂ : HasDerivAt (fun t ↦ G (p₀.1, t)) (g₂ p₀) p₀.2) :
    HasFDerivAt G
      (g₁ p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
  set L : ℝ × ℝ →L[ℝ] ℝ :=
    g₁ p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro r hr
  have hr2 : 0 < r / 2 := half_pos hr
  obtain ⟨δ₁, hδ₁_pos, hball_1⟩ :=
    Metric.mem_nhds_iff.mp (hg₁_cont.continuousAt (Metric.ball_mem_nhds (g₁ p₀) hr2))
  have h2_little := hasDerivAt_iff_isLittleO_nhds_zero.mp hd₂
  rw [Asymptotics.isLittleO_iff] at h2_little
  obtain ⟨δ₂, hδ₂_pos, hball_2⟩ := Metric.mem_nhds_iff.mp (h2_little hr2)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (lt_min hδ₁_pos hδ₂_pos)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_lt1 : ‖h‖ < δ₁ := hh.trans_le (min_le_left _ _)
  have hh_lt2 : ‖h‖ < δ₂ := hh.trans_le (min_le_right _ _)
  have hh1_le : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
  have hh2_le : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
  let φ : ℝ → ℝ := fun x ↦ G (x, p₀.2 + h.2) - g₁ p₀ * (x - p₀.1)
  have hseg_in : ∀ x ∈ uIcc p₀.1 (p₀.1 + h.1),
      (x, p₀.2 + h.2) ∈ Metric.ball p₀ δ₁ := by
    intro x hx
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · have hx_le : |x - p₀.1| ≤ |h.1| := by
        rcases le_total p₀.1 (p₀.1 + h.1) with hle | hge
        · rw [uIcc_of_le hle] at hx
          rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg (by linarith)]
          linarith [hx.2]
        · rw [uIcc_of_ge hge] at hx
          rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonpos (by linarith)]
          linarith [hx.1]
      have hh1_abs : |h.1| < δ₁ := by simpa [Real.norm_eq_abs] using hh1_le.trans_lt hh_lt1
      rw [Real.dist_eq]
      exact hx_le.trans_lt hh1_abs
    · simpa [Real.dist_eq, Real.norm_eq_abs] using hh2_le.trans_lt hh_lt1
  have hφ_deriv : ∀ x ∈ uIcc p₀.1 (p₀.1 + h.1),
      HasDerivWithinAt φ (g₁ (x, p₀.2 + h.2) - g₁ p₀) (uIcc p₀.1 (p₀.1 + h.1)) x := by
    intro x _
    have hdG := hd₁ (x, p₀.2 + h.2)
    have hd_lin : HasDerivAt (fun z ↦ g₁ p₀ * (z - p₀.1)) (g₁ p₀) x :=
      (((hasDerivAt_id' x).sub_const p₀.1).const_mul (g₁ p₀)).congr_deriv (mul_one _)
    exact (hdG.sub hd_lin).hasDerivWithinAt
  have hφ_bd : ∀ x ∈ uIcc p₀.1 (p₀.1 + h.1),
      ‖g₁ (x, p₀.2 + h.2) - g₁ p₀‖ ≤ r / 2 := by
    intro x hx
    have hmem_c : g₁ (x, p₀.2 + h.2) ∈ Metric.ball (g₁ p₀) (r / 2) := hball_1 (hseg_in x hx)
    rw [Metric.mem_ball, dist_eq_norm] at hmem_c
    exact hmem_c.le
  have hA_le : ‖φ (p₀.1 + h.1) - φ p₀.1‖ ≤ (r / 2) * ‖h‖ := by
    have hmvt := (convex_uIcc p₀.1 (p₀.1 + h.1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hφ_deriv hφ_bd left_mem_uIcc right_mem_uIcc
    rw [add_sub_cancel_left] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left hh1_le hr2.le)
  have hB_le : ‖G (p₀.1, p₀.2 + h.2) - G (p₀.1, p₀.2) - h.2 • g₂ p₀‖ ≤ (r / 2) * ‖h‖ := by
    have hh2_ball : h.2 ∈ Metric.ball (0 : ℝ) δ₂ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hh2_le.trans_lt hh_lt2
    exact (hball_2 hh2_ball).trans (mul_le_mul_of_nonneg_left hh2_le hr2.le)
  have hsplit : G (p₀ + h) - G p₀ - L h =
      (φ (p₀.1 + h.1) - φ p₀.1) +
        (G (p₀.1, p₀.2 + h.2) - G (p₀.1, p₀.2) - h.2 • g₂ p₀) := by
    have hp₀_add : p₀ + h = (p₀.1 + h.1, p₀.2 + h.2) := rfl
    rw [hp₀_add]
    simp only [φ, L, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  rw [hsplit]
  calc ‖(φ (p₀.1 + h.1) - φ p₀.1) +
        (G (p₀.1, p₀.2 + h.2) - G (p₀.1, p₀.2) - h.2 • g₂ p₀)‖
      ≤ ‖φ (p₀.1 + h.1) - φ p₀.1‖ +
          ‖G (p₀.1, p₀.2 + h.2) - G (p₀.1, p₀.2) - h.2 • g₂ p₀‖ := norm_add_le _ _
    _ ≤ (r / 2) * ‖h‖ + (r / 2) * ‖h‖ := add_le_add hA_le hB_le
    _ = r * ‖h‖ := by ring

/-- **Global existence, $C^\infty$ smoothness, and uniqueness** of $\mathbb{Z}^2$-periodic
classical forced viscous Burgers solutions via the Cole–Hopf transformation and Birkhoff's
projective contraction eigenfunction theorem. -/
theorem exists_unique_periodic_viscousBurgers_via_coleHopf
    (ε : ℝ) (hε : 0 < ε) (F : ℝ → ℝ → ℝ)
    (hF_smooth : ContDiff ℝ ∞ (Function.uncurry F))
    (hFx_per : ∀ t : ℝ, Function.Periodic (fun x ↦ F x t) 1)
    (hFt_per : ∀ x : ℝ, Function.Periodic (fun t ↦ F x t) 1)
    (c : ℝ) :
    ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      IsPeriodicViscousBurgersSol ε F c u ∧
      ∀ u' : ℝ → ℝ → ℝ, IsPeriodicViscousBurgersSol ε F c u' → u' = u := by
  obtain ⟨ρ, ψ, hρ_pos, hψ_smooth, hψ_pos, hψ_x_per, hψ_t_per, _, hψ_evol, hψ_pde, heig_uniq⟩ :=
    exists_periodic_coleHopf_potential hε hF_smooth hFx_per hFt_per c
  let L : ℝ → ℝ → ℝ := fun x t ↦ Real.log (ψ x t)
  have hL_smooth : ContDiff ℝ ∞ (Function.uncurry L) :=
    contDiff_iff_contDiffAt.mpr fun ⟨x, t⟩ ↦
      ((Real.contDiffAt_log.mpr (hψ_pos x t).ne').comp (x, t)
        hψ_smooth.contDiffAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  let Lx : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun y ↦ L y t) x
  have hLx_smooth : ContDiff ℝ ∞ (Function.uncurry Lx) := contDiff_partial_fst hL_smooth
  let u : ℝ → ℝ → ℝ := fun x t ↦ c - 2 * ε * Lx x t
  have hu_smooth : ContDiff ℝ ∞ (Function.uncurry u) :=
    contDiff_const.sub (contDiff_const.mul hLx_smooth)
  have hLx_eq_div : ∀ x t : ℝ, Lx x t = deriv (fun y ↦ ψ y t) x / ψ x t := fun x t ↦ by
    have hdψ : DifferentiableAt ℝ (fun y ↦ ψ y t) x :=
      ((hψ_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) x
    exact deriv.log hdψ (hψ_pos x t).ne'
  have hLt_eq_div : ∀ x t : ℝ, deriv (fun s ↦ L x s) t = deriv (fun s ↦ ψ x s) t / ψ x t :=
    fun x t ↦ by
      have hdψ : DifferentiableAt ℝ (fun s ↦ ψ x s) t :=
        ((hψ_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) t
      exact deriv.log hdψ (hψ_pos x t).ne'
  have hLxx_id : ∀ x t : ℝ,
      deriv (deriv (fun y ↦ ψ y t)) x / ψ x t =
        deriv (fun y ↦ Lx y t) x + (Lx x t) ^ 2 := by
    intro x t
    have hψ_slice : ContDiff ℝ ∞ (fun y ↦ ψ y t) :=
      hψ_smooth.comp (contDiff_id.prodMk contDiff_const)
    have hd1 : DifferentiableAt ℝ (fun y ↦ ψ y t) x :=
      (hψ_slice.differentiable (by simp)) x
    have hd2 : DifferentiableAt ℝ (deriv (fun y ↦ ψ y t)) x :=
      ((contDiff_partial_fst hψ_smooth).comp (contDiff_id.prodMk contDiff_const)
        |>.differentiable (by simp)) x
    have hLx_fn : (fun y ↦ Lx y t) = fun y ↦ deriv (fun z ↦ ψ z t) y / ψ y t :=
      funext fun y ↦ hLx_eq_div y t
    have hquot : HasDerivAt (fun y ↦ deriv (fun z ↦ ψ z t) y / ψ y t)
        ((deriv (deriv (fun y ↦ ψ y t)) x * ψ x t -
          deriv (fun y ↦ ψ y t) x * deriv (fun y ↦ ψ y t) x) / (ψ x t) ^ 2) x :=
      hd2.hasDerivAt.div hd1.hasDerivAt (hψ_pos x t).ne'
    have hdLx : deriv (fun y ↦ Lx y t) x =
        (deriv (deriv (fun y ↦ ψ y t)) x * ψ x t -
          (deriv (fun y ↦ ψ y t) x) ^ 2) / (ψ x t) ^ 2 := by
      rw [hLx_fn, hquot.deriv]
      ring
    rw [hdLx, hLx_eq_div x t]
    have hne : ψ x t ≠ 0 := (hψ_pos x t).ne'
    field_simp [hne]
    ring
  have hLt_formula : ∀ x t : ℝ,
      deriv (fun s ↦ L x s) t =
        -Real.log ρ - c * Lx x t + ε * deriv (fun y ↦ Lx y t) x +
          ε * (Lx x t) ^ 2 - F x t / (2 * ε) := by
    intro x t
    have hpde := hψ_pde x t
    have hne : ψ x t ≠ 0 := (hψ_pos x t).ne'
    have hdiv : deriv (fun s ↦ ψ x s) t / ψ x t =
        (-Real.log ρ) - c * (deriv (fun y ↦ ψ y t) x / ψ x t) +
          ε * (deriv (deriv (fun y ↦ ψ y t)) x / ψ x t) - F x t / (2 * ε) := by
      field_simp [hne, hε.ne'] at hpde ⊢
      linarith
    rw [hLt_eq_div x t, hdiv, ← hLx_eq_div x t, hLxx_id x t]
    ring
  have hu_sol : IsPeriodicViscousBurgersSol ε F c u := by
    have hu_x_per : ∀ t : ℝ, Function.Periodic (fun x ↦ u x t) 1 := fun t x ↦ by
      have hL_per : Function.Periodic (fun y ↦ L y t) 1 := fun y ↦ by simp [L, hψ_x_per t y]
      have hshift : (fun y ↦ L (y + 1) t) = fun y ↦ L y t := funext hL_per
      have hLx_per : Lx (x + 1) t = Lx x t := by
        simpa [Lx, hshift] using (deriv_comp_add_const (fun y ↦ L y t) 1 x).symm
      simp [u, hLx_per]
    have hu_t_per : ∀ x : ℝ, Function.Periodic (fun t ↦ u x t) 1 := fun x t ↦ by
      have hL_s : (fun y ↦ L y (t + 1)) = fun y ↦ L y t :=
        funext fun y ↦ by simp [L, hψ_t_per y t]
      simp only [u, Lx, hL_s]
    have hux_smooth := contDiff_partial_fst hu_smooth
    have huxx_smooth := contDiff_partial_fst hux_smooth
    have hut_smooth := contDiff_partial_snd hu_smooth
    rw [isPeriodicViscousBurgersSol_iff]
    refine ⟨hε, hu_x_per, hu_t_per, hu_smooth.continuous, hux_smooth.continuous,
      huxx_smooth.continuous, hut_smooth.continuous, ?_, ?_, ?_⟩
    · intro x t
      refine ⟨((hu_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) x,
        ((hux_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) x,
        ((hu_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) t⟩
    · intro x t
      have hLx_slice : ContDiff ℝ ∞ (fun y ↦ Lx y t) :=
        hLx_smooth.comp (contDiff_id.prodMk contDiff_const)
      have hLxx_slice : ContDiff ℝ ∞ (deriv (fun y ↦ Lx y t)) :=
        (contDiff_partial_fst hLx_smooth).comp (contDiff_id.prodMk contDiff_const)
      have hF_slice : ContDiff ℝ ∞ (fun y ↦ F y t) :=
        hF_smooth.comp (contDiff_id.prodMk contDiff_const)
      have hux_fn : deriv (fun z ↦ u z t) =
          fun y ↦ -2 * ε * deriv (fun z ↦ Lx z t) y := by
        ext y
        have hd : HasDerivAt (fun z ↦ c - 2 * ε * Lx z t) (-2 * ε * deriv (fun z ↦ Lx z t) y) y :=
          ((hasDerivAt_const y c).sub
            (((hLx_slice.differentiable (by simp)) y).hasDerivAt.const_mul (2 * ε))).congr_deriv
            (by ring)
        exact hd.deriv
      have hux : deriv (fun z ↦ u z t) x = -2 * ε * deriv (fun z ↦ Lx z t) x := congrFun hux_fn x
      have huxx : deriv (deriv (fun z ↦ u z t)) x =
          -2 * ε * deriv (deriv (fun z ↦ Lx z t)) x := by
        rw [hux_fn, deriv_const_mul_field]
      have hut : deriv (fun s ↦ u x s) t = -2 * ε * deriv (fun s ↦ Lx x s) t := by
        have hLx_t_diff : DifferentiableAt ℝ (fun s ↦ Lx x s) t :=
          ((hLx_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) t
        have hd : HasDerivAt (fun s ↦ c - 2 * ε * Lx x s)
            (-2 * ε * deriv (fun s ↦ Lx x s) t) t :=
          ((hasDerivAt_const t c).sub (hLx_t_diff.hasDerivAt.const_mul (2 * ε))).congr_deriv
            (by ring)
        exact hd.deriv
      have hswap : deriv (fun s ↦ Lx x s) t = deriv (fun y ↦ deriv (fun s ↦ L y s) t) x :=
        (deriv_deriv_swap_of_contDiff_uncurry hL_smooth x t).symm
      have hd_rhs : HasDerivAt
          (fun y ↦ -Real.log ρ - c * Lx y t + ε * deriv (fun z ↦ Lx z t) y +
            ε * (Lx y t) ^ 2 - F y t / (2 * ε))
          (-c * deriv (fun z ↦ Lx z t) x + ε * deriv (deriv (fun z ↦ Lx z t)) x +
            2 * ε * Lx x t * deriv (fun z ↦ Lx z t) x -
              deriv (fun y ↦ F y t) x / (2 * ε)) x := by
        have hd1 := (hLx_slice.differentiable (by simp) x).hasDerivAt
        have hd2 := (hLxx_slice.differentiable (by simp) x).hasDerivAt
        have hdF := (hF_slice.differentiable (by simp) x).hasDerivAt
        exact (((((hasDerivAt_const x (-Real.log ρ)).sub (hd1.const_mul c)).add
          (hd2.const_mul ε)).add ((hd1.pow 2).const_mul ε)).sub (hdF.div_const (2 * ε)))
          |>.congr_deriv (by ring)
      have hLt_fn : (fun y ↦ deriv (fun s ↦ L y s) t) =
          fun y ↦ -Real.log ρ - c * Lx y t + ε * deriv (fun z ↦ Lx z t) y +
            ε * (Lx y t) ^ 2 - F y t / (2 * ε) :=
        funext fun y ↦ hLt_formula y t
      have hxt_val : deriv (fun y ↦ deriv (fun s ↦ L y s) t) x =
          -c * deriv (fun z ↦ Lx z t) x + ε * deriv (deriv (fun z ↦ Lx z t)) x +
            2 * ε * Lx x t * deriv (fun z ↦ Lx z t) x -
              deriv (fun y ↦ F y t) x / (2 * ε) := by
        rw [hLt_fn]
        exact hd_rhs.deriv
      rw [viscousBurgersResidual_apply, hut, hswap, hxt_val, hux, huxx]
      dsimp only [u]
      field_simp [hε.ne']
      ring
    · intro t
      have hprim : ∀ y : ℝ, HasDerivAt (fun z ↦ c * z - 2 * ε * L z t) (u y t) y := fun y ↦ by
        have hdL : HasDerivAt (fun z ↦ L z t) (Lx y t) y :=
          (((hL_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp))
            y).hasDerivAt
        exact (((hasDerivAt_id' y).const_mul c).sub (hdL.const_mul (2 * ε))).congr_deriv
          (by dsimp [u]; ring)
      have hu_slice_cont : Continuous (fun y ↦ u y t) :=
        hu_smooth.continuous.comp (continuous_id.prodMk continuous_const)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hprim y)
        (hu_slice_cont.intervalIntegrable 0 1)]
      have hL10 : L 1 t = L 0 t := congrArg Real.log (by simpa using hψ_x_per t 0)
      rw [hL10]
      ring
  refine ⟨u, hu_smooth, hu_sol, fun u' hu' ↦ ?_⟩
  let Φ' : ℝ → ℝ → ℝ := fun x t ↦ ∫ y in (0 : ℝ)..x, (u' y t - c)
  have hu'_slice_cont : ∀ t : ℝ, Continuous (fun y ↦ u' y t) := fun t ↦
    hu'.continuous_uncurry.comp (continuous_id.prodMk continuous_const)
  have hΦ'_x_per : ∀ t : ℝ, Function.Periodic (fun x ↦ Φ' x t) 1 := fun t x ↦ by
    dsimp only [Φ']
    have hi1 : IntervalIntegrable (fun y ↦ u' y t - c) volume 0 x :=
      ((hu'_slice_cont t).sub continuous_const).intervalIntegrable 0 x
    have hi2 : IntervalIntegrable (fun y ↦ u' y t - c) volume x (x + 1) :=
      ((hu'_slice_cont t).sub continuous_const).intervalIntegrable x (x + 1)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hper_sub : Function.Periodic (fun y ↦ u' y t - c) 1 := fun y ↦ by
      simp [hu'.periodic_space t y]
    have hunit : ∫ y in x..(x + 1), (u' y t - c) = 0 := by
      have h1 := hper_sub.intervalIntegral_add_eq x 0
      rw [zero_add] at h1
      rw [h1, intervalIntegral.integral_sub ((hu'_slice_cont t).intervalIntegrable 0 1)
        intervalIntegrable_const, hu'.integral_eq t, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hunit, add_zero]
  have hΦ'_t_per : ∀ x : ℝ, Function.Periodic (fun t ↦ Φ' x t) 1 := fun x t ↦ by
    dsimp only [Φ']
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp [hu'.periodic_time y t]
  have hΦ'_dx : ∀ x t : ℝ, HasDerivAt (fun z ↦ Φ' z t) (u' x t - c) x := fun x t ↦
    intervalIntegral.integral_hasDerivAt_right
      (((hu'_slice_cont t).sub continuous_const).intervalIntegrable 0 x)
      (((hu'_slice_cont t).sub continuous_const).stronglyMeasurableAtFilter volume (𝓝 x))
      (((hu'_slice_cont t).sub continuous_const).continuousAt)
  let α : ℝ → ℝ := fun t ↦
    ε * deriv (fun y ↦ u' y t) 0 - (1 / 2 : ℝ) * (u' 0 t) ^ 2 + F 0 t
  have hα_cont : Continuous α :=
    ((continuous_const.mul (hu'.continuous_deriv_space.comp
      (continuous_const.prodMk continuous_id))).sub
      (continuous_const.mul ((hu'.continuous_uncurry.comp
        (continuous_const.prodMk continuous_id)).pow 2))).add
      (hF_smooth.continuous.comp (continuous_const.prodMk continuous_id))
  have hΦ'_dt : ∀ x t : ℝ, HasDerivAt (fun s ↦ Φ' x s)
      (ε * deriv (fun y ↦ u' y t) x - (1 / 2 : ℝ) * (u' x t) ^ 2 + F x t - α t) t := by
    intro x t₀
    let K : Set ℝ := Metric.closedBall t₀ 1
    have hK_nhds : K ∈ 𝓝 t₀ := Metric.closedBall_mem_nhds t₀ zero_lt_one
    obtain ⟨B, hB⟩ := ((isCompact_uIcc (a := (0 : ℝ)) (b := x)).prod
      (isCompact_closedBall t₀ 1)).exists_bound_of_continuousOn
      hu'.continuous_deriv_time.continuousOn
    have hmeas1 : ∀ᶠ t in 𝓝 t₀,
        AEStronglyMeasurable (fun y ↦ u' y t - c) (volume.restrict (uIoc (0 : ℝ) x)) :=
      Eventually.of_forall fun t ↦ ((hu'_slice_cont t).sub continuous_const).aestronglyMeasurable
    have hint1 : IntervalIntegrable (fun y ↦ u' y t₀ - c) volume 0 x :=
      ((hu'_slice_cont t₀).sub continuous_const).intervalIntegrable 0 x
    have hmeas2 : AEStronglyMeasurable (fun y ↦ deriv (fun s ↦ u' y s) t₀)
        (volume.restrict (uIoc (0 : ℝ) x)) :=
      (hu'.continuous_deriv_time.comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    have hbound : ∀ᵐ y ∂volume, y ∈ uIoc (0 : ℝ) x →
        ∀ t ∈ K, ‖deriv (fun s ↦ u' y s) t‖ ≤ max B 0 :=
      ae_of_all _ fun y hy t ht ↦
        (hB (y, t) ⟨uIoc_subset_uIcc hy, ht⟩).trans (le_max_left _ _)
    have hdiff : ∀ᵐ y ∂volume, y ∈ uIoc (0 : ℝ) x →
        ∀ t ∈ K, HasDerivAt (fun s ↦ u' y s - c) (deriv (fun s ↦ u' y s) t) t :=
      ae_of_all _ fun y _ t _ ↦ ((hu'.differentiableAt y t).2.2.hasDerivAt.sub_const c)
    obtain ⟨_, hd_int⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hK_nhds hmeas1 hint1 hmeas2 hbound intervalIntegrable_const hdiff
    have hint_val : (∫ y in (0 : ℝ)..x, deriv (fun s ↦ u' y s) t₀) =
        (ε * deriv (fun y ↦ u' y t₀) x - (1 / 2 : ℝ) * (u' x t₀) ^ 2 + F x t₀) - α t₀ := by
      let H : ℝ → ℝ := fun y ↦
        ε * deriv (fun z ↦ u' z t₀) y - (1 / 2 : ℝ) * (u' y t₀) ^ 2 + F y t₀
      have hH_deriv : ∀ y : ℝ, HasDerivAt H (deriv (fun s ↦ u' y s) t₀) y := fun y ↦ by
        have hd_u : HasDerivAt (fun z ↦ u' z t₀) (deriv (fun z ↦ u' z t₀) y) y :=
          (hu'.differentiableAt y t₀).1.hasDerivAt
        have hd_ux : HasDerivAt (deriv (fun z ↦ u' z t₀)) (deriv (deriv (fun z ↦ u' z t₀)) y) y :=
          (hu'.differentiableAt y t₀).2.1.hasDerivAt
        have hd_F : HasDerivAt (fun z ↦ F z t₀) (deriv (fun z ↦ F z t₀) y) y :=
          (((hF_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp))
            y).hasDerivAt
        have hpde := hu'.pde_eq y t₀
        rw [viscousBurgersResidual_apply] at hpde
        exact (((hd_ux.const_mul ε).sub ((hd_u.pow 2).const_mul (1 / 2 : ℝ))).add hd_F)
          |>.congr_deriv (by linarith)
      have hdt_cont : Continuous (fun y ↦ deriv (fun s ↦ u' y s) t₀) :=
        hu'.continuous_deriv_time.comp (continuous_id.prodMk continuous_const)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hH_deriv y)
        (hdt_cont.intervalIntegrable 0 x)
    exact hd_int.congr_deriv hint_val
  have hΦ'_fderiv : ∀ x t : ℝ, HasFDerivAt (Function.uncurry Φ')
      ((u' x t - c) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (ε * deriv (fun y ↦ u' y t) x - (1 / 2 : ℝ) * (u' x t) ^ 2 + F x t - α t) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (x, t) := fun x t ↦
    hasFDerivAt_univ_of_partial_derivs
      (G := Function.uncurry Φ')
      (g₁ := fun p ↦ u' p.1 p.2 - c)
      (g₂ := fun p ↦
        ε * deriv (fun y ↦ u' y p.2) p.1 - (1 / 2 : ℝ) * (u' p.1 p.2) ^ 2 + F p.1 p.2 - α p.2)
      (x, t)
      (fun p ↦ hΦ'_dx p.1 p.2)
      ((hu'.continuous_uncurry.sub continuous_const).congr fun _ ↦ rfl)
      (hΦ'_dt x t)
  let γ : ℝ → ℝ := fun t ↦ (α t + (1 / 2 : ℝ) * c ^ 2) / (2 * ε)
  have hγ_cont : Continuous γ := (hα_cont.add continuous_const).div_const (2 * ε)
  let Γ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, γ s
  have hΓ_deriv : ∀ t : ℝ, HasDerivAt Γ (γ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hγ_cont.intervalIntegrable 0 t)
      (hγ_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hγ_cont.continuousAt
  let wt : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-Γ t - Φ' x t / (2 * ε))
  have hwt_pos : ∀ x t : ℝ, 0 < wt x t := fun _ _ ↦ Real.exp_pos _
  have hΦ'_cont : Continuous (Function.uncurry Φ') :=
    Differentiable.continuous fun p ↦ (hΦ'_fderiv p.1 p.2).differentiableAt
  have hΓ_cont : Continuous Γ :=
    Differentiable.continuous fun t ↦ (hΓ_deriv t).differentiableAt
  have hwt_cont : Continuous (Function.uncurry wt) :=
    Real.continuous_exp.comp
      ((continuous_neg.comp (hΓ_cont.comp continuous_snd)).sub (hΦ'_cont.div_const (2 * ε)))
  have hwt_x_per : ∀ t : ℝ, Function.Periodic (fun x ↦ wt x t) 1 := fun t x ↦ by
    simp [wt, hΦ'_x_per t x]
  let v' : ℝ → ℝ → ℝ := fun τ y ↦ wt (y + (c / ε) * τ) (τ / ε)
  have hv'_cont : Continuous (Function.uncurry v') := by
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.2 + (c / ε) * p.1, p.1 / ε)) :=
      (continuous_snd.add (continuous_const.mul continuous_fst)).prodMk
        (continuous_fst.div_const ε)
    exact hwt_cont.comp hmap
  have hv'_per : ∀ τ : ℝ, Function.Periodic (v' τ) 1 := fun τ y ↦ by
    dsimp only [v']
    have harg : (y + 1) + (c / ε) * τ = (y + (c / ε) * τ) + 1 := by ring
    rw [harg]
    exact hwt_x_per (τ / ε) (y + (c / ε) * τ)
  have hwt_dx : ∀ x t : ℝ,
      HasDerivAt (fun z ↦ wt z t) (-(u' x t - c) / (2 * ε) * wt x t) x := fun x t ↦ by
    have h1 := ((hasDerivAt_const x (-Γ t)).sub ((hΦ'_dx x t).div_const (2 * ε))).exp
    exact h1.congr_deriv (by dsimp [wt]; ring)
  have hv'_dx : ∀ τ y : ℝ,
      HasDerivAt (v' τ) (-(u' (y + (c / ε) * τ) (τ / ε) - c) / (2 * ε) * v' τ y) y :=
    fun τ y ↦ by
      have hsh : HasDerivAt (fun z : ℝ ↦ z + (c / ε) * τ) 1 y :=
        (hasDerivAt_id' y).add_const _
      have h1 := (hwt_dx (y + (c / ε) * τ) (τ / ε)).comp y hsh
      change HasDerivAt (v' τ) _ y at h1
      exact h1.congr_deriv (by dsimp [v']; ring)
  have hv'_dxx : ∀ τ y : ℝ,
      HasDerivAt (deriv (v' τ))
        ((-deriv (fun z ↦ u' z (τ / ε)) (y + (c / ε) * τ) / (2 * ε) +
          ((u' (y + (c / ε) * τ) (τ / ε) - c) / (2 * ε)) ^ 2) * v' τ y) y := by
    intro τ y
    have hfn : deriv (v' τ) =
        fun z ↦ -(u' (z + (c / ε) * τ) (τ / ε) - c) / (2 * ε) * v' τ z :=
      funext fun z ↦ (hv'_dx τ z).deriv
    rw [hfn]
    have hsh : HasDerivAt (fun z : ℝ ↦ z + (c / ε) * τ) 1 y :=
      (hasDerivAt_id' y).add_const _
    have hdu : HasDerivAt (fun z ↦ -(u' (z + (c / ε) * τ) (τ / ε) - c) / (2 * ε))
        (-deriv (fun w ↦ u' w (τ / ε)) (y + (c / ε) * τ) / (2 * ε)) y :=
      (((((hu'.differentiableAt (y + (c / ε) * τ) (τ / ε)).1.hasDerivAt.comp y hsh).sub_const
        c).neg).div_const (2 * ε)).congr_deriv (by ring)
    exact (hdu.mul (hv'_dx τ y)).congr_deriv (by ring)
  have hv'_cd2 : ∀ τ : ℝ, ContDiff ℝ 2 (v' τ) := fun τ ↦ by
    have hd1 : Differentiable ℝ (v' τ) := fun y ↦ (hv'_dx τ y).differentiableAt
    have hd2 : Differentiable ℝ (deriv (v' τ)) := fun y ↦ (hv'_dxx τ y).differentiableAt
    have hc2 : Continuous (deriv (deriv (v' τ))) := by
      have hfn : deriv (deriv (v' τ)) = fun y ↦
          (-deriv (fun z ↦ u' z (τ / ε)) (y + (c / ε) * τ) / (2 * ε) +
            ((u' (y + (c / ε) * τ) (τ / ε) - c) / (2 * ε)) ^ 2) * v' τ y :=
        funext fun y ↦ (hv'_dxx τ y).deriv
      rw [hfn]
      have hc_ux : Continuous (fun y : ℝ ↦ deriv (fun z ↦ u' z (τ / ε)) (y + (c / ε) * τ)) :=
        hu'.continuous_deriv_space.comp
          ((continuous_id.add continuous_const).prodMk continuous_const)
      have hc_u : Continuous (fun y : ℝ ↦ u' (y + (c / ε) * τ) (τ / ε)) :=
        hu'.continuous_uncurry.comp
          ((continuous_id.add continuous_const).prodMk continuous_const)
      have hc_v : Continuous (v' τ) :=
        hv'_cont.comp (continuous_const.prodMk continuous_id)
      exact (((hc_ux.neg.div_const (2 * ε)).add
        (((hc_u.sub continuous_const).div_const (2 * ε)).pow 2)).mul hc_v)
    have hcd1 : ContDiff ℝ 1 (deriv (v' τ)) := contDiff_one_iff_deriv.mpr ⟨hd2, hc2⟩
    have hcd2 : ContDiff ℝ (1 + 1 : ℕ∞ω) (v' τ) :=
      contDiff_succ_iff_deriv.mpr ⟨hd1, by simp, hcd1⟩
    exact hcd2
  have hv'_dt : ∀ τ y : ℝ,
      HasDerivAt (fun s ↦ v' s y)
        (deriv (deriv (v' τ)) y - galileanPotential ε F c τ y * v' τ y) τ := by
    intro τ y
    set x := y + (c / ε) * τ
    set t := τ / ε
    have hd_curve : HasDerivAt (fun s : ℝ ↦ (y + (c / ε) * s, s / ε)) (c / ε, 1 / ε) τ :=
      ((hasDerivAt_const τ y).add (((hasDerivAt_id' τ).const_mul (c / ε)).congr_deriv
        (mul_one _)) |>.congr_deriv (by ring)).prodMk
        ((hasDerivAt_id' τ).div_const ε)
    have hd_Φ : HasDerivAt (fun s ↦ Φ' (y + (c / ε) * s) (s / ε))
        ((u' x t - c) * (c / ε) +
          (ε * deriv (fun z ↦ u' z t) x - (1 / 2 : ℝ) * (u' x t) ^ 2 + F x t - α t) *
            (1 / ε)) τ := by
      have h1 := (hΦ'_fderiv x t).comp_hasDerivAt τ hd_curve
      exact h1.congr_deriv (by
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul])
    have hd_Γ := (hΓ_deriv t).comp τ ((hasDerivAt_id' τ).div_const ε)
    change HasDerivAt (fun s ↦ Γ (s / ε)) (γ t * (1 / ε)) τ at hd_Γ
    have hd_arg : HasDerivAt (fun s ↦ -Γ (s / ε) - Φ' (y + (c / ε) * s) (s / ε) / (2 * ε))
        (-(γ t * (1 / ε)) -
          ((u' x t - c) * (c / ε) +
            (ε * deriv (fun z ↦ u' z t) x - (1 / 2 : ℝ) * (u' x t) ^ 2 + F x t - α t) *
              (1 / ε)) / (2 * ε)) τ :=
      (hd_Γ.neg).sub (hd_Φ.div_const (2 * ε))
    have hd_exp : HasDerivAt (fun s ↦ v' s y)
        (Real.exp (-Γ (τ / ε) - Φ' (y + (c / ε) * τ) (τ / ε) / (2 * ε)) *
          (-(γ t * (1 / ε)) -
            ((u' x t - c) * (c / ε) +
              (ε * deriv (fun z ↦ u' z t) x - (1 / 2 : ℝ) * (u' x t) ^ 2 + F x t - α t) *
                (1 / ε)) / (2 * ε))) τ :=
      hd_arg.exp
    refine hd_exp.congr_deriv ?_
    rw [(hv'_dxx τ y).deriv]
    change wt x t *
        (-(γ t * (1 / ε)) -
          ((u' x t - c) * (c / ε) +
            (ε * deriv (fun z ↦ u' z t) x - (1 / 2 : ℝ) * (u' x t) ^ 2 + F x t - α t) *
              (1 / ε)) / (2 * ε)) =
      (-deriv (fun z ↦ u' z t) x / (2 * ε) + ((u' x t - c) / (2 * ε)) ^ 2) * wt x t -
        (F x t / (2 * ε ^ 2)) * wt x t
    dsimp only [γ]
    field_simp [hε.ne']
    ring
  let g' : ℝ → ℝ := fun x ↦ wt x 0
  have hg'_cont : Continuous g' :=
    hwt_cont.comp (continuous_id.prodMk continuous_const)
  have hg'_per : Function.Periodic g' 1 := hwt_x_per 0
  have hg'_pos : ∀ x : ℝ, 0 < g' x := fun x ↦ hwt_pos x 0
  have hV_smooth := contDiff_galileanPotential (ε := ε) hF_smooth c
  have hV_cont := hV_smooth.continuous
  have hV_per := periodic_galileanPotential (ε := ε) hFx_per c
  set ug' := periodicSchrodingerEvolution (galileanPotential ε F c) g'
  have hug'_cont : Continuous (Function.uncurry ug') :=
    continuous_periodicSchrodingerEvolution hV_cont hV_per hg'_cont hg'_per
  have hug'_per : ∀ τ : ℝ, Function.Periodic (ug' τ) 1 :=
    periodic_periodicSchrodingerEvolution hV_cont hV_per hg'_cont hg'_per
  obtain ⟨hug'_cd_space, -⟩ :=
    contDiff_spatial_periodicSchrodingerEvolution hV_smooth hV_per hg'_cont hg'_per
  obtain ⟨BV, _, hBV⟩ := periodic_slab_exists_bound hV_cont hV_per 0 ε
  obtain ⟨Bv', _, hBv'⟩ := periodic_slab_exists_bound hv'_cont hv'_per 0 ε
  obtain ⟨Bug', _, hBug'⟩ := periodic_slab_exists_bound hug'_cont hug'_per 0 ε
  have hv'_eq_ug' : ∀ τ ∈ Icc (0 : ℝ) ε, ∀ y : ℝ, v' τ y = ug' τ y := by
    refine TauCeti.PDE.eq_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_eq_of_eq_initial
      (a := fun _ _ ↦ 1) (b := fun _ _ ↦ 0) (c := fun τ z ↦ -galileanPotential ε F c τ z)
      (Lam := 1) (β := 0) (γ := BV) (u := v') (v := ug')
      (fun _ _ _ ↦ zero_le_one)
      (fun _ _ z ↦ by nlinarith [sq_nonneg z])
      (fun _ _ z ↦ by simp)
      (fun τ hτ z ↦ by linarith [(abs_le.mp (hBV τ (Ioo_subset_Icc_self hτ) z)).1])
      hv'_cont.continuousOn hug'_cont.continuousOn
      (isBounded_iff_forall_norm_le.mpr ⟨Bv' + Bug', ?_⟩)
      (fun τ _ z ↦ (hv'_cd2 τ).contDiffAt)
      (fun τ hτ z ↦ ((hug'_cd_space τ hτ.1).of_le (by simp)).contDiffAt)
      (fun τ _ z ↦ (hv'_dt τ z).differentiableAt)
      (fun τ hτ z ↦ (hasDerivAt_periodicSchrodingerEvolution hV_smooth hV_per hg'_cont hg'_per
        hτ.1 z).differentiableAt)
      (fun τ hτ z ↦ ?_)
      (fun z ↦ ?_)
    · rintro _ ⟨⟨τ, z⟩, ⟨hτ, -⟩, rfl⟩
      rw [Real.norm_eq_abs]
      simp only [Function.uncurry, Pi.sub_apply]
      exact (abs_sub _ _).trans (add_le_add (hBv' τ hτ z) (hBug' τ hτ z))
    · rw [(hv'_dt τ z).deriv,
        (hasDerivAt_periodicSchrodingerEvolution hV_smooth hV_per hg'_cont hg'_per hτ.1 z).deriv]
      ring
    · change wt (z + (c / ε) * 0) (0 / ε) =
        periodicSchrodingerEvolution (galileanPotential ε F c) g' 0 z
      rw [periodicSchrodingerEvolution_of_nonpos hV_cont hV_per hg'_cont hg'_per le_rfl z]
      simp [g']
  have hg'_eig : periodicColeHopfPropagator ε F c g' = Real.exp (-Γ 1) • g' := by
    ext x
    have hε_mem : ε ∈ Icc (0 : ℝ) ε := ⟨hε.le, le_rfl⟩
    have h1 := (hv'_eq_ug' ε hε_mem (x - c)).symm
    change periodicColeHopfPropagator ε F c g' x = v' ε (x - c) at h1
    rw [h1]
    dsimp only [v', g', wt, Pi.smul_apply, smul_eq_mul]
    have hx_id : (x - c) + (c / ε) * ε = x := by field_simp [hε.ne']; ring
    have ht_id : ε / ε = 1 := div_self hε.ne'
    have hΦ10 : Φ' x 1 = Φ' x 0 := by simpa using hΦ'_t_per x 0
    have hΓ0 : Γ 0 = 0 := by simp [Γ]
    rw [hx_id, ht_id, hΦ10, hΓ0, neg_zero, zero_sub, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  set lam : ℝ := ∫ x in (0 : ℝ)..1, g' x
  have hg'_prop : g' = lam • fun x ↦ ψ x 0 :=
    (heig_uniq g' (Real.exp (-Γ 1)) hg'_cont hg'_per hg'_pos (Real.exp_pos _) hg'_eig).2
  have hψ0_cont : Continuous (fun x ↦ ψ x 0) :=
    hψ_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hwt_eq_ψ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
      wt x t = (lam * Real.exp (Real.log ρ * t)) * ψ x t := by
    intro t ht x
    have hτ_mem : ε * t ∈ Icc (0 : ℝ) ε :=
      ⟨mul_nonneg hε.le ht.1, mul_le_of_le_one_right hε.le ht.2⟩
    have hv_val : v' (ε * t) (x - c * t) = wt x t := by
      dsimp only [v']
      have hx_id : (x - c * t) + (c / ε) * (ε * t) = x := by field_simp [hε.ne']; ring
      have ht_id : (ε * t) / ε = t := by field_simp [hε.ne']
      rw [hx_id, ht_id]
    rw [← hv_val, hv'_eq_ug' (ε * t) hτ_mem (x - c * t)]
    dsimp only [ug']
    rw [hg'_prop,
      periodicSchrodingerEvolution_smul lam hV_cont hV_per hψ0_cont (hψ_x_per 0)]
    have hevol_t : periodicSchrodingerEvolution (galileanPotential ε F c)
        (fun z ↦ ψ z 0) (ε * t) (x - c * t) = Real.exp (Real.log ρ * t) * ψ x t :=
      hψ_evol x t ht.1
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, hevol_t]
    ring
  have hu'_eq_u_Icc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, u' x t = u x t := by
    intro t ht x
    have hfn_wt : (fun z ↦ wt z t) = fun z ↦ (lam * Real.exp (Real.log ρ * t)) * ψ z t :=
      funext fun z ↦ hwt_eq_ψ t ht z
    have hd_lhs : deriv (fun z ↦ wt z t) x = -(u' x t - c) / (2 * ε) * wt x t :=
      (hwt_dx x t).deriv
    have hd_rhs : deriv (fun z ↦ wt z t) x =
        (lam * Real.exp (Real.log ρ * t)) * deriv (fun z ↦ ψ z t) x := by
      rw [hfn_wt, deriv_const_mul_field]
    have hscale_ne : lam * Real.exp (Real.log ρ * t) ≠ 0 := by
      intro hzero
      have hpos := hwt_pos x t
      rw [hwt_eq_ψ t ht x, hzero, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    have hquot_eq : -(u' x t - c) / (2 * ε) = Lx x t := by
      rw [hLx_eq_div x t]
      have heq_d : -(u' x t - c) / (2 * ε) * ((lam * Real.exp (Real.log ρ * t)) * ψ x t) =
          (lam * Real.exp (Real.log ρ * t)) * deriv (fun z ↦ ψ z t) x := by
        rw [← hwt_eq_ψ t ht x, ← hd_lhs, hd_rhs]
      have h1 : (lam * Real.exp (Real.log ρ * t)) * (-(u' x t - c) / (2 * ε) * ψ x t) =
          (lam * Real.exp (Real.log ρ * t)) * deriv (fun z ↦ ψ z t) x := by
        calc (lam * Real.exp (Real.log ρ * t)) * (-(u' x t - c) / (2 * ε) * ψ x t)
            = -(u' x t - c) / (2 * ε) * ((lam * Real.exp (Real.log ρ * t)) * ψ x t) := by ring
          _ = (lam * Real.exp (Real.log ρ * t)) * deriv (fun z ↦ ψ z t) x := heq_d
      have h2 : -(u' x t - c) / (2 * ε) * ψ x t = deriv (fun z ↦ ψ z t) x :=
        mul_left_cancel₀ hscale_ne h1
      rw [← h2, mul_div_cancel_right₀ _ (hψ_pos x t).ne']
    dsimp only [u]
    rw [← hquot_eq]
    field_simp [hε.ne']
    ring
  ext x t
  have hfr_mem : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  rw [← periodic_fract_eq (hu'.periodic_time x) t,
    ← periodic_fract_eq (hu_sol.periodic_time x) t]
  exact hu'_eq_u_Icc (Int.fract t) hfr_mem x

end ColeHopfSynthesis

end PDE
