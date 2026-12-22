module

public import PaperLib.Analysis.PDE.JauslinKreissMoser.PeriodicHeatKernel

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.PDE.HeatKernel.BoundedContinuous

/-!
# Global Periodic Duhamel Evolution and Semigroup Restart Law

Global mild-solution theory (under standard Lean axioms) on $\mathbb{R}$ for the one-dimensional
linear Schrödinger-heat equation
$$\partial_\tau u(\tau, y) = \partial_{yy} u(\tau, y) - V(\tau, y) u(\tau, y)$$
with continuous spatially $1$-periodic potential $V$ and continuous $1$-periodic initial datum $g$:

1. **Global $1$-periodic Duhamel mild evolution**: `PDE.periodicSchrodingerEvolution`, constructed
   via weighted Banach contraction on closed slabs and glued coherently across all nonnegative
   times.
2. **Continuity, periodicity, uniqueness, and linearity**:
   `PDE.continuous_periodicSchrodingerEvolution`, `PDE.periodic_periodicSchrodingerEvolution`,
   `PDE.periodicSchrodingerEvolution_duhamel`, `PDE.periodicSchrodingerEvolution_eq_of_duhamel`,
   `PDE.periodicSchrodingerEvolution_add`, and `PDE.periodicSchrodingerEvolution_smul`.
3. **Semigroup restart identity**: `PDE.periodicSchrodingerEvolution_restart`, identifying the
   time-shifted trajectory $\sigma \mapsto u(\delta + \sigma, \cdot)$ with the Duhamel evolution
   started from $u(\delta, \cdot)$ under the shifted potential $s \mapsto V(\delta + s, \cdot)$.

## Main declarations

* `PDE.periodicSchrodingerEvolution`, `PDE.periodicSchrodingerEvolution_of_nonpos`,
  `PDE.periodicSchrodingerEvolution_zero`.
* `PDE.continuous_periodicSchrodingerEvolution`, `PDE.periodic_periodicSchrodingerEvolution`.
* `PDE.periodicSchrodingerEvolution_duhamel`, `PDE.periodicSchrodingerEvolution_eq_of_duhamel`.
* `PDE.periodicSchrodingerEvolution_add`, `PDE.periodicSchrodingerEvolution_smul`.
* `PDE.periodicSchrodingerEvolution_restart`.

## References

* Quansen Jiu, Yuhan Cao, *Periodic Solutions to the Steady Viscous Burgers Equation: A
  Constructive Example*, arXiv:2608.05677 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff Convolution Interval NNReal

/-! ### Global $1$-periodic Duhamel mild evolution and restart law -/

section DuhamelEvolution

private lemma periodic_fract_eq {g : ℝ → ℝ} (hg : Function.Periodic g 1) (y : ℝ) :
    g (Int.fract y) = g y := by
  have h1 := hg.int_mul ⌊y⌋ (Int.fract y)
  rw [mul_one, Int.fract_add_floor] at h1
  exact h1.symm

private lemma periodic_exists_bound {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g 1) :
    ∃ M ≥ 0, ∀ y : ℝ, |g y| ≤ M := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨max B 0, le_max_right B 0, fun y ↦ ?_⟩
  have hmem : Int.fract y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
  rw [← periodic_fract_eq hg_per y, ← Real.norm_eq_abs]
  exact (hB (Int.fract y) hmem).trans (le_max_left B 0)

private lemma periodic_slab_exists_bound {V : ℝ → ℝ → ℝ} (hV_cont : Continuous (Function.uncurry V))
    (hV_per : ∀ τ : ℝ, Function.Periodic (V τ) 1) (a b : ℝ) :
    ∃ B ≥ 0, ∀ τ ∈ Icc a b, ∀ y : ℝ, |V τ y| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    ).exists_bound_of_continuousOn hV_cont.continuousOn
  refine ⟨max B 0, le_max_right B 0, fun τ hτ y ↦ ?_⟩
  have hy : Int.fract y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
  rw [← periodic_fract_eq (hV_per τ) y, ← Real.norm_eq_abs]
  exact (hB (τ, Int.fract y) ⟨hτ, hy⟩).trans (le_max_left B 0)

private lemma periodic_heatCauchyPotential {g : ℝ → ℝ} (hg : Function.Periodic g 1) (τ : ℝ) :
    Function.Periodic (TauCeti.heatCauchyPotential g τ) 1 := fun y ↦ by
  simp only [TauCeti.heatCauchyPotential_def, smul_eq_mul]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have harg : y + 1 - Real.sqrt τ * z = (y - Real.sqrt τ * z) + 1 := by ring
  rw [harg, hg]

private lemma periodic_heatDuhamelPotential {f : ℝ → ℝ → ℝ}
    (hf_per : ∀ s : ℝ, Function.Periodic (f s) 1) (τ : ℝ) (hτ : 0 ≤ τ) :
    Function.Periodic (TauCeti.heatDuhamelPotential f τ) 1 := fun y ↦ by
  rw [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hτ,
    TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hτ]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  exact periodic_heatCauchyPotential (hf_per s) (τ - s) y

private def IsPeriodicSchrodingerData (V : ℝ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  Continuous (Function.uncurry V) ∧
    (∀ τ : ℝ, Function.Periodic (V τ) 1) ∧
    Continuous g ∧
    Function.Periodic g 1

private def SlabPeriodicSet (T : ℝ) : Set (Icc (0 : ℝ) T × ℝ →ᵇ ℝ) :=
  {w | ∀ (τ : Icc (0 : ℝ) T) (y : ℝ), w (τ, y + 1) = w (τ, y)}

private lemma isClosed_slabPeriodicSet (T : ℝ) : IsClosed (SlabPeriodicSet T) := by
  have heq : SlabPeriodicSet T =
      ⋂ (τ : Icc (0 : ℝ) T) (y : ℝ),
        {w : Icc (0 : ℝ) T × ℝ →ᵇ ℝ | w (τ, y + 1) = w (τ, y)} := by
    ext w
    simp [SlabPeriodicSet]
  rw [heq]
  exact isClosed_iInter fun τ ↦ isClosed_iInter fun y ↦
    isClosed_eq (BoundedContinuousFunction.evalCLM ℝ (τ, y + 1)).continuous
      (BoundedContinuousFunction.evalCLM ℝ (τ, y)).continuous

private theorem exists_slabDuhamelSolution {V : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hd : IsPeriodicSchrodingerData V g) (N : ℕ) :
    ∃ u : Icc (0 : ℝ) ((N : ℝ) + 1) × ℝ → ℝ,
      Continuous u ∧
      (∀ (τ : Icc (0 : ℝ) ((N : ℝ) + 1)) (y : ℝ), u (τ, y + 1) = u (τ, y)) ∧
      (∀ (τ : Icc (0 : ℝ) ((N : ℝ) + 1)) (y : ℝ),
        u (τ, y) = TauCeti.heatCauchyPotential g (τ : ℝ) y -
          TauCeti.heatDuhamelPotential
            (fun s z ↦ V (projIcc (0 : ℝ) ((N : ℝ) + 1) (by positivity) s : ℝ) z *
              u (projIcc (0 : ℝ) ((N : ℝ) + 1) (by positivity) s, z)) (τ : ℝ) y) ∧
      ∀ v : Icc (0 : ℝ) ((N : ℝ) + 1) × ℝ → ℝ,
        Continuous v →
        (∀ (τ : Icc (0 : ℝ) ((N : ℝ) + 1)) (y : ℝ), v (τ, y + 1) = v (τ, y)) →
        (∀ (τ : Icc (0 : ℝ) ((N : ℝ) + 1)) (y : ℝ),
          v (τ, y) = TauCeti.heatCauchyPotential g (τ : ℝ) y -
            TauCeti.heatDuhamelPotential
              (fun s z ↦ V (projIcc (0 : ℝ) ((N : ℝ) + 1) (by positivity) s : ℝ) z *
                v (projIcc (0 : ℝ) ((N : ℝ) + 1) (by positivity) s, z)) (τ : ℝ) y) →
        v = u := by
  rcases hd with ⟨hV_cont, hV_per, hg_cont, hg_per⟩
  set T : ℝ := (N : ℝ) + 1
  have hT : 0 < T := by positivity
  obtain ⟨B, hB_nn, hB⟩ := periodic_slab_exists_bound hV_cont hV_per 0 T
  obtain ⟨Mg, hMg_nn, hMg⟩ := periodic_exists_bound hg_cont hg_per
  set lam : ℝ := 2 * B + 1
  have hlam_pos : 0 < lam := by positivity
  let cl : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
  let fw : (Icc (0 : ℝ) T × ℝ →ᵇ ℝ) → ℝ → ℝ → ℝ := fun w s z ↦
    Real.exp (lam * (cl s : ℝ)) * V (cl s : ℝ) z * w (cl s, z)
  have hfw_cont : ∀ w : Icc (0 : ℝ) T × ℝ →ᵇ ℝ, Continuous (Function.uncurry (fw w)) := fun w ↦ by
    have hcl : Continuous fun p : ℝ × ℝ ↦ (cl p.1 : ℝ) :=
      continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)
    exact ((Real.continuous_exp.comp (continuous_const.mul hcl)).mul
      (hV_cont.comp (hcl.prodMk continuous_snd))).mul
      (w.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd))
  have hfw_bd : ∀ (w : Icc (0 : ℝ) T × ℝ →ᵇ ℝ) (s z : ℝ),
      |fw w s z| ≤ Real.exp (lam * T) * B * ‖w‖ := fun w s z ↦ by
    have hsT : (cl s : ℝ) ≤ T := (cl s).property.2
    have hexp : Real.exp (lam * (cl s : ℝ)) ≤ Real.exp (lam * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsT hlam_pos.le)
    simp only [fw, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hwz : |w (cl s, z)| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using w.norm_coe_le_norm (cl s, z)
    exact mul_le_mul (mul_le_mul hexp (hB _ (cl s).property z) (abs_nonneg _) (Real.exp_pos _).le)
      hwz (abs_nonneg _) (by positivity)
  let Φ_raw : (Icc (0 : ℝ) T × ℝ →ᵇ ℝ) → Icc (0 : ℝ) T × ℝ → ℝ := fun w p ↦
    Real.exp (-lam * (p.1 : ℝ)) *
      (TauCeti.heatCauchyPotential g (p.1 : ℝ) p.2 -
        TauCeti.heatDuhamelPotential (fw w) (p.1 : ℝ) p.2)
  have hΦ_cont : ∀ w, Continuous (Φ_raw w) := fun w ↦ by
    have hc1 : Continuous fun p : Icc (0 : ℝ) T × ℝ ↦
        TauCeti.heatCauchyPotential g (p.1 : ℝ) p.2 :=
      (TauCeti.continuous_heatCauchyPotential hg_cont
        (fun y ↦ by simpa [Real.norm_eq_abs] using hMg y)).comp
        ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
    have hc2 : Continuous fun p : Icc (0 : ℝ) T × ℝ ↦
        TauCeti.heatDuhamelPotential (fw w) (p.1 : ℝ) p.2 :=
      (continuousOn_heatDuhamelPotential (hfw_cont w) (hfw_bd w)).comp_continuous
        ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
        fun p ↦ ⟨p.1.property.1, trivial⟩
    exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_subtypeVal.comp continuous_fst))).mul (hc1.sub hc2)
  have hΦ_bd : ∀ (w : Icc (0 : ℝ) T × ℝ →ᵇ ℝ) (p : Icc (0 : ℝ) T × ℝ),
      ‖Φ_raw w p‖ ≤ Mg + Real.exp (lam * T) * B * ‖w‖ * T := fun w p ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (-lam * (p.1 : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [p.1.property.1, hlam_pos])
    have hb1 : |TauCeti.heatCauchyPotential g (p.1 : ℝ) p.2| ≤ Mg := by
      rw [← Real.norm_eq_abs]
      exact TauCeti.norm_heatCauchyPotential_le
        (fun y ↦ by rw [Real.norm_eq_abs]; exact hMg y) (p.1 : ℝ) p.2
    have hb2 : |TauCeti.heatDuhamelPotential (fw w) (p.1 : ℝ) p.2| ≤
        Real.exp (lam * T) * B * ‖w‖ * T := by
      have h1 : |TauCeti.heatDuhamelPotential (fw w) (p.1 : ℝ) p.2| ≤
          (Real.exp (lam * T) * B * ‖w‖) * (p.1 : ℝ) := by
        rw [← Real.norm_eq_abs]
        exact TauCeti.norm_heatDuhamelPotential_le p.1.property.1
          (ae_of_all _ fun s ↦ ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs]
            exact hfw_bd w s z) p.2
      exact h1.trans (mul_le_mul_of_nonneg_left p.1.property.2 (by positivity))
    calc Real.exp (-lam * (p.1 : ℝ)) *
          |TauCeti.heatCauchyPotential g (p.1 : ℝ) p.2 -
            TauCeti.heatDuhamelPotential (fw w) (p.1 : ℝ) p.2|
        ≤ 1 * (Mg + Real.exp (lam * T) * B * ‖w‖ * T) :=
          mul_le_mul hexp1 ((abs_sub _ _).trans (add_le_add hb1 hb2)) (abs_nonneg _) zero_le_one
      _ = Mg + Real.exp (lam * T) * B * ‖w‖ * T := one_mul _
  let hclosed : IsClosed (SlabPeriodicSet T) := isClosed_slabPeriodicSet T
  have hcomplete : CompleteSpace ↥(SlabPeriodicSet T) := hclosed.completeSpace_coe
  have hnonempty : Nonempty ↥(SlabPeriodicSet T) := ⟨⟨0, fun _ _ ↦ rfl⟩⟩
  let Φ : ↥(SlabPeriodicSet T) → ↥(SlabPeriodicSet T) := fun w ↦
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (Φ_raw w.val) (hΦ_cont w.val)
      (Mg + Real.exp (lam * T) * B * ‖w.val‖ * T) (hΦ_bd w.val), fun τ y ↦ by
      change Φ_raw w.val (τ, y + 1) = Φ_raw w.val (τ, y)
      have hfw_per : ∀ s : ℝ, Function.Periodic (fw w.val s) 1 := fun s z ↦ by
        simp [fw, hV_per (cl s : ℝ) z, w.property (cl s) z]
      dsimp only [Φ_raw]
      rw [periodic_heatCauchyPotential hg_per (τ : ℝ) y,
        periodic_heatDuhamelPotential hfw_per (τ : ℝ) τ.property.1 y]⟩
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun w₁ w₂ ↦ ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_
    have hdiff_eq : (Φ w₁).val p - (Φ w₂).val p =
        -Real.exp (-lam * (p.1 : ℝ)) *
          TauCeti.heatDuhamelPotential (fw (w₁.val - w₂.val)) (p.1 : ℝ) p.2 := by
      change Φ_raw w₁.val p - Φ_raw w₂.val p = _
      dsimp only [Φ_raw]
      have hfw_sub : fw w₂.val + fw (w₁.val - w₂.val) = fw w₁.val := by
        ext s z
        simp only [Pi.add_apply, fw, sub_apply]
        ring
      have hadd := TauCeti.heatDuhamelPotential_add
        (hfw_cont w₂.val).stronglyMeasurable
        (ae_of_all _ fun s ↦ ae_of_all _ fun z ↦
          by rw [Real.norm_eq_abs]; exact hfw_bd w₂.val s z)
        (hfw_cont (w₁.val - w₂.val)).stronglyMeasurable
        (ae_of_all _ fun s ↦ ae_of_all _ fun z ↦
          by rw [Real.norm_eq_abs]; exact hfw_bd (w₁.val - w₂.val) s z)
        p.1.property.1 p.2
      rw [hfw_sub] at hadd
      rw [hadd]
      ring
    rw [sub_apply, hdiff_eq, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (Real.exp_pos _)]
    rcases p.1.property.1.eq_or_lt with hτ0 | hτ_pos
    · have h0 : (p.1 : ℝ) = 0 := hτ0.symm
      rw [h0]
      simp [dist_nonneg]
    have hduh_le : |TauCeti.heatDuhamelPotential (fw (w₁.val - w₂.val)) (p.1 : ℝ) p.2| ≤
        ∫ s in (0 : ℝ)..(p.1 : ℝ), Real.exp (lam * s) * B * ‖w₁.val - w₂.val‖ := by
      rw [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hτ_pos.le]
      refine (intervalIntegral.abs_integral_le_integral_abs hτ_pos.le).trans ?_
      refine intervalIntegral.integral_mono_on hτ_pos.le
        ((TauCeti.intervalIntegrable_heatDuhamelPotential_integrand
          (hfw_cont (w₁.val - w₂.val)).stronglyMeasurable
          (fun r _ z ↦ by simpa [Real.norm_eq_abs] using hfw_bd (w₁.val - w₂.val) r z)
          ⟨hτ_pos.le, le_rfl⟩ (p.1 : ℝ) p.2).abs)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).mul continuous_const |>.intervalIntegrable 0 (p.1 : ℝ))
        fun s hs ↦ ?_
      have hs_cl : (cl s : ℝ) = s := by
        simp [cl, projIcc_of_mem hT.le ⟨hs.1, hs.2.trans p.1.property.2⟩]
      have hpt : ∀ z : ℝ, ‖fw (w₁.val - w₂.val) s z‖ ≤
          Real.exp (lam * s) * B * ‖w₁.val - w₂.val‖ := by
        intro z
        rw [Real.norm_eq_abs]
        simp only [fw, abs_mul, abs_of_pos (Real.exp_pos _), hs_cl]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hB s ⟨hs.1, hs.2.trans p.1.property.2⟩ z) (Real.exp_pos _).le)
          (by simpa [Real.norm_eq_abs] using (w₁.val - w₂.val).norm_coe_le_norm (cl s, z))
          (abs_nonneg _) (by positivity)
      simpa [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le hpt ((p.1 : ℝ) - s) p.2
    have hint_exp : (∫ s in (0 : ℝ)..(p.1 : ℝ), Real.exp (lam * s) * B * ‖w₁.val - w₂.val‖) =
        ((Real.exp (lam * (p.1 : ℝ)) - 1) / lam) * B * ‖w₁.val - w₂.val‖ := by
      have hd : ∀ s : ℝ, HasDerivAt
          (fun r ↦ (Real.exp (lam * r) / lam) * B * ‖w₁.val - w₂.val‖)
          (Real.exp (lam * s) * B * ‖w₁.val - w₂.val‖) s := fun s ↦ by
        have h1 := (((hasDerivAt_id s).const_mul lam).exp.div_const lam).mul_const B
          |>.mul_const ‖w₁.val - w₂.val‖
        exact h1.congr_deriv (by dsimp only [id]; field_simp [hlam_pos.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).mul continuous_const).intervalIntegrable 0 (p.1 : ℝ))]
      simp only [mul_zero, Real.exp_zero]
      ring
    rw [hint_exp] at hduh_le
    have hprod_le : Real.exp (-lam * (p.1 : ℝ)) *
        (((Real.exp (lam * (p.1 : ℝ)) - 1) / lam) * B * ‖w₁.val - w₂.val‖) ≤
        (1 / 2 : ℝ) * ‖w₁.val - w₂.val‖ := by
      have hexp_prod : Real.exp (-lam * (p.1 : ℝ)) * Real.exp (lam * (p.1 : ℝ)) = 1 := by
        rw [← Real.exp_add]
        simp
      have h1 : Real.exp (-lam * (p.1 : ℝ)) * (Real.exp (lam * (p.1 : ℝ)) - 1) ≤ 1 := by
        nlinarith [Real.exp_pos (-lam * (p.1 : ℝ)), hexp_prod]
      have h2 : B / lam ≤ 1 / 2 := by
        dsimp [lam]
        rw [div_le_div_iff₀ hlam_pos zero_lt_two]
        linarith
      calc Real.exp (-lam * (p.1 : ℝ)) *
            (((Real.exp (lam * (p.1 : ℝ)) - 1) / lam) * B * ‖w₁.val - w₂.val‖)
          = (Real.exp (-lam * (p.1 : ℝ)) * (Real.exp (lam * (p.1 : ℝ)) - 1)) *
              (B / lam) * ‖w₁.val - w₂.val‖ := by ring
        _ ≤ 1 * (1 / 2) * ‖w₁.val - w₂.val‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h1 h2 (div_nonneg hB_nn hlam_pos.le) zero_le_one) (norm_nonneg _)
        _ = (1 / 2 : ℝ) * ‖w₁.val - w₂.val‖ := by ring
    calc Real.exp (-lam * (p.1 : ℝ)) *
          |TauCeti.heatDuhamelPotential (fw (w₁.val - w₂.val)) (p.1 : ℝ) p.2|
        ≤ Real.exp (-lam * (p.1 : ℝ)) *
            (((Real.exp (lam * (p.1 : ℝ)) - 1) / lam) * B * ‖w₁.val - w₂.val‖) :=
          mul_le_mul_of_nonneg_left hduh_le (Real.exp_pos _).le
      _ ≤ (1 / 2 : ℝ) * ‖w₁.val - w₂.val‖ := hprod_le
      _ = ↑(1 / 2 : ℝ≥0) * dist w₁ w₂ := by simp [Subtype.dist_eq, dist_eq_norm]
  let w_fp : ↥(SlabPeriodicSet T) :=
    @ContractingWith.fixedPoint _ _ (1 / 2) Φ hcontract hnonempty hcomplete
  have hw_fp : Φ w_fp = w_fp :=
    @ContractingWith.fixedPoint_isFixedPt _ _ (1 / 2) Φ hcontract hnonempty hcomplete
  let u : Icc (0 : ℝ) T × ℝ → ℝ := fun p ↦ Real.exp (lam * (p.1 : ℝ)) * w_fp.val p
  have hu_cont : Continuous u :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtypeVal.comp continuous_fst))).mul w_fp.val.continuous
  have hu_per : ∀ (τ : Icc (0 : ℝ) T) (y : ℝ), u (τ, y + 1) = u (τ, y) := fun τ y ↦ by
    simp [u, w_fp.property τ y]
  have hfw_u : fw w_fp.val = fun s z ↦ V (cl s : ℝ) z * u (cl s, z) := by
    ext s z
    simp only [fw, u]
    ring
  have hu_duh : ∀ (τ : Icc (0 : ℝ) T) (y : ℝ),
      u (τ, y) = TauCeti.heatCauchyPotential g (τ : ℝ) y -
        TauCeti.heatDuhamelPotential (fun s z ↦ V (cl s : ℝ) z * u (cl s, z)) (τ : ℝ) y := by
    intro τ y
    have hpt : (Φ w_fp).val (τ, y) = w_fp.val (τ, y) :=
      congrFun (congrArg (fun q : ↥(SlabPeriodicSet T) ↦ (q.val : Icc (0 : ℝ) T × ℝ → ℝ)) hw_fp)
        (τ, y)
    change Φ_raw w_fp.val (τ, y) = w_fp.val (τ, y) at hpt
    dsimp only [Φ_raw] at hpt
    rw [hfw_u] at hpt
    change Real.exp (lam * (τ : ℝ)) * w_fp.val (τ, y) = _
    rw [← hpt, ← mul_assoc, ← Real.exp_add]
    simp
  refine ⟨u, hu_cont, hu_per, hu_duh, ?_⟩
  intro v hv_cont hv_per hv_duh
  obtain ⟨Mv, _, hMv⟩ : ∃ Mv ≥ 0, ∀ p : Icc (0 : ℝ) T × ℝ, |v p| ≤ Mv := by
    let v_unb : ℝ × ℝ → ℝ := fun q ↦ v (projIcc 0 T hT.le q.1, q.2)
    have hv_unb_cont : Continuous v_unb :=
      hv_cont.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)
    obtain ⟨Bv, hBv⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      ).exists_bound_of_continuousOn (hv_unb_cont.continuousOn (s := Icc 0 T ×ˢ Icc 0 1))
    refine ⟨max Bv 0, le_max_right Bv 0, fun ⟨τ, y⟩ ↦ ?_⟩
    have hv_per' : Function.Periodic (fun z ↦ v (τ, z)) 1 := hv_per τ
    have hy : Int.fract y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
    rw [← periodic_fract_eq hv_per' y]
    have hval : v_unb (τ.val, Int.fract y) = v (τ, Int.fract y) := by
      simp [v_unb, projIcc_of_mem hT.le τ.property]
    rw [← hval, ← Real.norm_eq_abs]
    exact (hBv (τ.val, Int.fract y) ⟨τ.property, hy⟩).trans (le_max_left _ _)
  let wv_raw : Icc (0 : ℝ) T × ℝ → ℝ := fun p ↦ Real.exp (-lam * (p.1 : ℝ)) * v p
  have hwv_cont : Continuous wv_raw :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtypeVal.comp continuous_fst))).mul hv_cont
  have hwv_bd : ∀ p : Icc (0 : ℝ) T × ℝ, ‖wv_raw p‖ ≤ Mv := fun p ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (-lam * (p.1 : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [p.1.property.1, hlam_pos])
    exact (mul_le_mul hexp1 (hMv p) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  let wv : ↥(SlabPeriodicSet T) :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup wv_raw hwv_cont Mv hwv_bd,
      fun τ y ↦ by change wv_raw (τ, y + 1) = wv_raw (τ, y); simp [wv_raw, hv_per τ y]⟩
  have hfw_v : fw wv.val = fun s z ↦ V (cl s : ℝ) z * v (cl s, z) := by
    ext s z
    change Real.exp (lam * (cl s : ℝ)) * V (cl s : ℝ) z * wv_raw (cl s, z) = _
    dsimp only [wv_raw]
    have hexp_cancel : Real.exp (lam * (cl s : ℝ)) * Real.exp (-lam * (cl s : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (lam * (cl s : ℝ)) * V (cl s : ℝ) z *
          (Real.exp (-lam * (cl s : ℝ)) * v (cl s, z))
        = (Real.exp (lam * (cl s : ℝ)) * Real.exp (-lam * (cl s : ℝ))) *
            (V (cl s : ℝ) z * v (cl s, z)) := by ring
      _ = V (cl s : ℝ) z * v (cl s, z) := by rw [hexp_cancel, one_mul]
  have hwv_fixed : Φ wv = wv := by
    apply Subtype.ext
    ext ⟨τ, y⟩
    change Φ_raw wv.val (τ, y) = wv_raw (τ, y)
    dsimp only [Φ_raw, wv_raw]
    rw [hfw_v, ← hv_duh τ y]
  have hwv_eq : wv = w_fp :=
    @ContractingWith.fixedPoint_unique _ _ (1 / 2) Φ hcontract hnonempty hcomplete wv hwv_fixed
  ext ⟨τ, y⟩
  have hpt : wv.val (τ, y) = w_fp.val (τ, y) :=
    congrFun (congrArg (fun q : ↥(SlabPeriodicSet T) ↦ (q.val : Icc (0 : ℝ) T × ℝ → ℝ)) hwv_eq)
      (τ, y)
  change Real.exp (-lam * (τ : ℝ)) * v (τ, y) = w_fp.val (τ, y) at hpt
  dsimp only [u]
  rw [← hpt, ← mul_assoc, ← Real.exp_add]
  simp

private def slabDuhamelSolution {V : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hd : IsPeriodicSchrodingerData V g) (N : ℕ) :
    {u : Icc (0 : ℝ) ((N : ℝ) + 1) × ℝ → ℝ //
      Continuous u ∧
      (∀ (τ : Icc (0 : ℝ) ((N : ℝ) + 1)) (y : ℝ), u (τ, y + 1) = u (τ, y)) ∧
      (∀ (τ : Icc (0 : ℝ) ((N : ℝ) + 1)) (y : ℝ),
        u (τ, y) = TauCeti.heatCauchyPotential g (τ : ℝ) y -
          TauCeti.heatDuhamelPotential
            (fun s z ↦ V (projIcc (0 : ℝ) ((N : ℝ) + 1) (by positivity) s : ℝ) z *
              u (projIcc (0 : ℝ) ((N : ℝ) + 1) (by positivity) s, z)) (τ : ℝ) y) ∧
      ∀ v : Icc (0 : ℝ) ((N : ℝ) + 1) × ℝ → ℝ,
        Continuous v →
        (∀ (τ : Icc (0 : ℝ) ((N : ℝ) + 1)) (y : ℝ), v (τ, y + 1) = v (τ, y)) →
        (∀ (τ : Icc (0 : ℝ) ((N : ℝ) + 1)) (y : ℝ),
          v (τ, y) = TauCeti.heatCauchyPotential g (τ : ℝ) y -
            TauCeti.heatDuhamelPotential
              (fun s z ↦ V (projIcc (0 : ℝ) ((N : ℝ) + 1) (by positivity) s : ℝ) z *
                v (projIcc (0 : ℝ) ((N : ℝ) + 1) (by positivity) s, z)) (τ : ℝ) y) →
        v = u} :=
  ⟨(exists_slabDuhamelSolution hd N).choose, (exists_slabDuhamelSolution hd N).choose_spec⟩

private lemma slabDuhamelSolution_compat {V : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hd : IsPeriodicSchrodingerData V g) {M N : ℕ} (hMN : M ≤ N)
    (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) ((M : ℝ) + 1)) (y : ℝ) :
    (slabDuhamelSolution hd N).val
        (⟨τ, ⟨hτ.1, hτ.2.trans (by exact_mod_cast Nat.succ_le_succ hMN)⟩⟩, y) =
      (slabDuhamelSolution hd M).val (⟨τ, hτ⟩, y) := by
  have hle_real : (M : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hMN
  let emb : Icc (0 : ℝ) ((M : ℝ) + 1) → Icc (0 : ℝ) ((N : ℝ) + 1) :=
    fun s ↦ ⟨s.val, ⟨s.property.1, s.property.2.trans hle_real⟩⟩
  let v : Icc (0 : ℝ) ((M : ℝ) + 1) × ℝ → ℝ := fun p ↦ (slabDuhamelSolution hd N).val (emb p.1, p.2)
  have hv_cont : Continuous v :=
    (slabDuhamelSolution hd N).property.1.comp
      ((Continuous.subtype_mk (continuous_subtypeVal.comp continuous_fst) _).prodMk
        continuous_snd)
  have hv_per : ∀ (s : Icc (0 : ℝ) ((M : ℝ) + 1)) (z : ℝ), v (s, z + 1) = v (s, z) :=
    fun s z ↦ (slabDuhamelSolution hd N).property.2.1 (emb s) z
  have hv_duh : ∀ (s : Icc (0 : ℝ) ((M : ℝ) + 1)) (z : ℝ),
      v (s, z) = TauCeti.heatCauchyPotential g (s : ℝ) z -
        TauCeti.heatDuhamelPotential
          (fun r w ↦ V (projIcc (0 : ℝ) ((M : ℝ) + 1) (by positivity) r : ℝ) w *
            v (projIcc (0 : ℝ) ((M : ℝ) + 1) (by positivity) r, w)) (s : ℝ) z := by
    intro s z
    have hN := (slabDuhamelSolution hd N).property.2.2.1 (emb s) z
    change v (s, z) = _ at hN
    rw [hN]
    dsimp only [emb]
    congr 1
    rw [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential s.property.1,
      TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential s.property.1]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le s.property.1] at hr
    have hrM : r ∈ Icc (0 : ℝ) ((M : ℝ) + 1) := ⟨hr.1, hr.2.trans s.property.2⟩
    have hrN : r ∈ Icc (0 : ℝ) ((N : ℝ) + 1) := ⟨hr.1, hrM.2.trans hle_real⟩
    have hfn : (fun w ↦ V (projIcc (0 : ℝ) ((N : ℝ) + 1) (by positivity) r : ℝ) w *
        (slabDuhamelSolution hd N).val (projIcc (0 : ℝ) ((N : ℝ) + 1) (by positivity) r, w)) =
        fun w ↦ V (projIcc (0 : ℝ) ((M : ℝ) + 1) (by positivity) r : ℝ) w *
          v (projIcc (0 : ℝ) ((M : ℝ) + 1) (by positivity) r, w) := by
      ext w
      simp [v, emb, projIcc_of_mem _ hrM, projIcc_of_mem _ hrN]
    rw [hfn]
  have hv_eq := (slabDuhamelSolution hd M).property.2.2.2 v hv_cont hv_per hv_duh
  exact congrFun hv_eq (⟨τ, hτ⟩, y)

/-- **Global $1$-periodic Duhamel mild evolution** `periodicSchrodingerEvolution V g` for
$\partial_\tau u = \partial_{yy} u - V(\tau, y) u$ with initial datum $g$ at $\tau = 0$ (extended
by $g$ for $\tau \le 0$ and totalized to $0$ outside continuous $1$-periodic data). -/
def periodicSchrodingerEvolution (V : ℝ → ℝ → ℝ) (g : ℝ → ℝ) : ℝ → ℝ → ℝ := by
  classical
  exact
    if hd : IsPeriodicSchrodingerData V g then
      fun τ y ↦
        if hτ : 0 ≤ τ then
          (slabDuhamelSolution hd ⌊τ⌋₊).val
            (⟨τ, ⟨hτ, (Nat.lt_floor_add_one τ).le⟩⟩, y)
        else g y
    else fun _ _ ↦ 0

private lemma periodicSchrodingerEvolution_eq_slab {V : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hd : IsPeriodicSchrodingerData V g) (N : ℕ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) ((N : ℝ) + 1)) (y : ℝ) :
    periodicSchrodingerEvolution V g τ y = (slabDuhamelSolution hd N).val (⟨τ, hτ⟩, y) := by
  classical
  simp only [periodicSchrodingerEvolution, hd, ↓reduceDIte, hτ.1]
  rcases le_total ⌊τ⌋₊ N with hle | hge
  · exact (slabDuhamelSolution_compat hd hle τ ⟨hτ.1, (Nat.lt_floor_add_one τ).le⟩ y).symm
  · exact slabDuhamelSolution_compat hd hge τ hτ y

/-- For $\tau \le 0$, `PDE.periodicSchrodingerEvolution V g τ y = g y` whenever $V$ and $g$ are
continuous and spatially $1$-periodic. -/
theorem periodicSchrodingerEvolution_of_nonpos {V : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hV_cont : Continuous (Function.uncurry V)) (hV_per : ∀ τ : ℝ, Function.Periodic (V τ) 1)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g 1)
    {τ : ℝ} (hτ : τ ≤ 0) (y : ℝ) :
    periodicSchrodingerEvolution V g τ y = g y := by
  classical
  have hd : IsPeriodicSchrodingerData V g := ⟨hV_cont, hV_per, hg_cont, hg_per⟩
  rcases hτ.lt_or_eq with hlt | rfl
  · simp [periodicSchrodingerEvolution, hd, not_le.mpr hlt]
  · rw [periodicSchrodingerEvolution_eq_slab hd 0 ⟨le_rfl, by positivity⟩ y]
    have h0 := (slabDuhamelSolution hd 0).property.2.2.1 ⟨0, ⟨le_rfl, by positivity⟩⟩ y
    simpa using h0

/-- Initial trace at $\tau = 0$: `PDE.periodicSchrodingerEvolution V g 0 = g`. -/
theorem periodicSchrodingerEvolution_zero {V : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hV_cont : Continuous (Function.uncurry V)) (hV_per : ∀ τ : ℝ, Function.Periodic (V τ) 1)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) :
    periodicSchrodingerEvolution V g 0 = g :=
  funext <| periodicSchrodingerEvolution_of_nonpos hV_cont hV_per hg_cont hg_per le_rfl

/-- Global joint continuity of `(τ, y) ↦ PDE.periodicSchrodingerEvolution V g τ y` on
$\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_periodicSchrodingerEvolution {V : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hV_cont : Continuous (Function.uncurry V)) (hV_per : ∀ τ : ℝ, Function.Periodic (V τ) 1)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) :
    Continuous (Function.uncurry (periodicSchrodingerEvolution V g)) := by
  have hd : IsPeriodicSchrodingerData V g := ⟨hV_cont, hV_per, hg_cont, hg_per⟩
  have hneg : ContinuousOn (Function.uncurry (periodicSchrodingerEvolution V g))
      {p : ℝ × ℝ | p.1 ≤ 0} :=
    (hg_cont.comp continuous_snd).continuousOn.congr fun p hp ↦
      periodicSchrodingerEvolution_of_nonpos hV_cont hV_per hg_cont hg_per hp p.2
  have hpos : ContinuousOn (Function.uncurry (periodicSchrodingerEvolution V g))
      {p : ℝ × ℝ | 0 ≤ p.1} := by
    intro p₀ hp₀
    set N : ℕ := ⌊p₀.1⌋₊ + 1
    have hp₀_lt : p₀.1 < (N : ℝ) + 1 := by
      dsimp [N]
      push_cast
      linarith [Nat.lt_floor_add_one p₀.1]
    have hslab_cont : Continuous fun p : ℝ × ℝ ↦
        (slabDuhamelSolution hd N).val (projIcc (0 : ℝ) ((N : ℝ) + 1) (by positivity) p.1, p.2) :=
      (slabDuhamelSolution hd N).property.1.comp
        ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)
    refine hslab_cont.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · have hmem : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ (N : ℝ) + 1} ∈
          𝓝[{p : ℝ × ℝ | 0 ≤ p.1}] p₀ := by
        change {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 ≤ (N : ℝ) + 1} ∈
          𝓝[{p : ℝ × ℝ | 0 ≤ p.1}] p₀
        refine inter_mem (self_mem_nhdsWithin (s := {p : ℝ × ℝ | 0 ≤ p.1})) ?_
        exact nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually (Iic_mem_nhds hp₀_lt))
      filter_upwards [hmem] with p hp
      simp only [Function.uncurry, projIcc_of_mem _ ⟨hp.1, hp.2⟩]
      exact periodicSchrodingerEvolution_eq_slab hd N ⟨hp.1, hp.2⟩ p.2
    · simp only [Function.uncurry, projIcc_of_mem _ ⟨hp₀, hp₀_lt.le⟩]
      exact periodicSchrodingerEvolution_eq_slab hd N ⟨hp₀, hp₀_lt.le⟩ p₀.2
  rw [← continuousOn_univ]
  have huniv : (univ : Set (ℝ × ℝ)) = {p : ℝ × ℝ | p.1 ≤ 0} ∪ {p : ℝ × ℝ | 0 ≤ p.1} := by
    ext p
    simp [le_total]
  rw [huniv]
  exact hneg.union_of_isClosed hpos (isClosed_le continuous_fst continuous_const)
    (isClosed_le continuous_const continuous_fst)

/-- Spatial $1$-periodicity of `PDE.periodicSchrodingerEvolution V g τ` for every
$\tau \in \mathbb{R}$. -/
theorem periodic_periodicSchrodingerEvolution {V : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hV_cont : Continuous (Function.uncurry V)) (hV_per : ∀ τ : ℝ, Function.Periodic (V τ) 1)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) (τ : ℝ) :
    Function.Periodic (periodicSchrodingerEvolution V g τ) 1 := by
  have hd : IsPeriodicSchrodingerData V g := ⟨hV_cont, hV_per, hg_cont, hg_per⟩
  intro y
  rcases le_or_gt τ 0 with hτ | hτ
  · rw [periodicSchrodingerEvolution_of_nonpos hV_cont hV_per hg_cont hg_per hτ,
      periodicSchrodingerEvolution_of_nonpos hV_cont hV_per hg_cont hg_per hτ, hg_per y]
  · rw [periodicSchrodingerEvolution_eq_slab hd ⌊τ⌋₊ ⟨hτ.le, (Nat.lt_floor_add_one τ).le⟩,
      periodicSchrodingerEvolution_eq_slab hd ⌊τ⌋₊ ⟨hτ.le, (Nat.lt_floor_add_one τ).le⟩]
    exact (slabDuhamelSolution hd ⌊τ⌋₊).property.2.1 _ y

/-- **Global Duhamel integral equation:** for every $\tau \ge 0$ and $y \in \mathbb{R}$,
`u = periodicSchrodingerEvolution V g` satisfies
`u τ y = heatCauchyPotential g τ y - heatDuhamelPotential (V * u) τ y`. -/
theorem periodicSchrodingerEvolution_duhamel {V : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hV_cont : Continuous (Function.uncurry V)) (hV_per : ∀ τ : ℝ, Function.Periodic (V τ) 1)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g 1)
    {τ : ℝ} (hτ : 0 ≤ τ) (y : ℝ) :
    periodicSchrodingerEvolution V g τ y =
      TauCeti.heatCauchyPotential g τ y -
        TauCeti.heatDuhamelPotential
          (fun s z ↦ V s z * periodicSchrodingerEvolution V g s z) τ y := by
  have hd : IsPeriodicSchrodingerData V g := ⟨hV_cont, hV_per, hg_cont, hg_per⟩
  set N : ℕ := ⌊τ⌋₊
  have hτ_mem : τ ∈ Icc (0 : ℝ) ((N : ℝ) + 1) := ⟨hτ, (Nat.lt_floor_add_one τ).le⟩
  rw [periodicSchrodingerEvolution_eq_slab hd N hτ_mem y,
    (slabDuhamelSolution hd N).property.2.2.1 ⟨τ, hτ_mem⟩ y]
  dsimp only
  congr 1
  rw [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hτ,
    TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hτ]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hτ] at hs
  have hs_mem : s ∈ Icc (0 : ℝ) ((N : ℝ) + 1) := ⟨hs.1, hs.2.trans hτ_mem.2⟩
  have hfn : (fun z ↦ V (projIcc (0 : ℝ) ((N : ℝ) + 1) (by positivity) s : ℝ) z *
      (slabDuhamelSolution hd N).val (projIcc (0 : ℝ) ((N : ℝ) + 1) (by positivity) s, z)) =
      fun z ↦ V s z * periodicSchrodingerEvolution V g s z := by
    ext z
    simp only [projIcc_of_mem _ hs_mem]
    rw [periodicSchrodingerEvolution_eq_slab hd N hs_mem z]
  rw [hfn]

/-- **Uniqueness of $1$-periodic Duhamel mild solutions:** if $v$ is jointly continuous on
$[0, T] \times \mathbb{R}$, $1$-periodic in space on $[0, T]$, and satisfies the Duhamel integral
equation on $[0, T] \times \mathbb{R}$, then $v$ agrees with
`PDE.periodicSchrodingerEvolution V g` throughout $[0, T] \times \mathbb{R}$. -/
theorem periodicSchrodingerEvolution_eq_of_duhamel {V : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hV_cont : Continuous (Function.uncurry V)) (hV_per : ∀ τ : ℝ, Function.Periodic (V τ) 1)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g 1)
    {T : ℝ} (hT : 0 ≤ T) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hv_per : ∀ τ ∈ Icc (0 : ℝ) T, Function.Periodic (v τ) 1)
    (hv_duh : ∀ τ ∈ Icc (0 : ℝ) T, ∀ y : ℝ,
      v τ y = TauCeti.heatCauchyPotential g τ y -
        TauCeti.heatDuhamelPotential (fun s z ↦ V s z * v s z) τ y) :
    ∀ τ ∈ Icc (0 : ℝ) T, ∀ y : ℝ, v τ y = periodicSchrodingerEvolution V g τ y := by
  intro τ₀ hτ₀ y₀
  rcases hT.eq_or_lt with rfl | hT_pos
  · have h0 : τ₀ = 0 := le_antisymm hτ₀.2 hτ₀.1
    subst h0
    have hv0 := hv_duh 0 ⟨le_rfl, le_rfl⟩ y₀
    simpa [periodicSchrodingerEvolution_of_nonpos hV_cont hV_per hg_cont hg_per le_rfl] using hv0
  · set u := periodicSchrodingerEvolution V g
    let d : ℝ → ℝ → ℝ := fun τ y ↦ v τ y - u τ y
    have hu_cont : Continuous (Function.uncurry u) :=
      continuous_periodicSchrodingerEvolution hV_cont hV_per hg_cont hg_per
    have hd_cont : ContinuousOn (Function.uncurry d) (Icc 0 T ×ˢ univ) :=
      hv_cont.sub hu_cont.continuousOn
    have hd_per : ∀ τ ∈ Icc (0 : ℝ) T, Function.Periodic (d τ) 1 := fun τ hτ y ↦ by
      simp [d, u, hv_per τ hτ y,
        periodic_periodicSchrodingerEvolution hV_cont hV_per hg_cont hg_per τ y]
    obtain ⟨B, hB_nn, hB⟩ := periodic_slab_exists_bound hV_cont hV_per 0 T
    set lam : ℝ := 2 * B + 1
    have hlam_pos : 0 < lam := by positivity
    let w : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-lam * p.1) * |d p.1 p.2|
    have hw_cont : ContinuousOn w (Icc 0 T ×ˢ Icc 0 1) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul
        (hd_cont.abs.mono (prod_mono Subset.rfl (subset_univ _)))
    obtain ⟨⟨τ_m, y_m⟩, hmem_m, hmax_m⟩ :=
      ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_isMaxOn
        ⟨(0, 0), ⟨⟨le_rfl, hT_pos.le⟩, ⟨le_rfl, zero_le_one⟩⟩⟩ hw_cont
    have hw_all : ∀ τ ∈ Icc (0 : ℝ) T, ∀ y : ℝ, w (τ, y) ≤ w (τ_m, y_m) := fun τ hτ y ↦ by
      have hy : Int.fract y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
      have heq_y : w (τ, Int.fract y) = w (τ, y) := by
        simp [w, periodic_fract_eq (hd_per τ hτ) y]
      rw [← heq_y]
      exact hmax_m ⟨hτ, hy⟩
    set M_w : ℝ := w (τ_m, y_m)
    have hMw_nn : 0 ≤ M_w := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    have hMw_half : M_w ≤ (1 / 2 : ℝ) * M_w := by
      have hτm_nn : 0 ≤ τ_m := hmem_m.1.1
      rcases hτm_nn.eq_or_lt with h0 | hpos
      · have hτm0 : τ_m = 0 := h0.symm
        subst hτm0
        have hd0 : d 0 y_m = 0 := by
          simp [d, u, hv_duh 0 ⟨le_rfl, hT_pos.le⟩ y_m,
            periodicSchrodingerEvolution_of_nonpos hV_cont hV_per hg_cont hg_per le_rfl y_m]
        have hMw0 : M_w = 0 := by simp [M_w, w, hd0]
        linarith
      · let cl : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT_pos.le
        let vc : ℝ → ℝ → ℝ := fun s z ↦ v (cl s : ℝ) z
        have hvc_cont : Continuous (Function.uncurry vc) := by
          let map_cl : ℝ × ℝ → ℝ × ℝ := fun p ↦ ((cl p.1 : ℝ), p.2)
          have hmap_cl : Continuous map_cl :=
            (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)).prodMk
              continuous_snd
          rw [← continuousOn_univ]
          exact (hv_cont.comp hmap_cl.continuousOn fun p _ ↦ ⟨(cl p.1).property, trivial⟩).congr
            fun _ _ ↦ rfl
        have hduh_vc : TauCeti.heatDuhamelPotential (fun s z ↦ V s z * v s z) τ_m y_m =
            TauCeti.heatDuhamelPotential (fun s z ↦ V s z * vc s z) τ_m y_m := by
          rw [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hpos.le,
            TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hpos.le]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hpos.le] at hs
          have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans hmem_m.1.2⟩
          have hfn : (fun z ↦ V s z * v s z) = fun z ↦ V s z * vc s z :=
            funext fun z ↦ by simp [vc, cl, projIcc_of_mem hT_pos.le hsT]
          rw [hfn]
        obtain ⟨Bu, _, hBu⟩ := periodic_slab_exists_bound hu_cont
          (periodic_periodicSchrodingerEvolution hV_cont hV_per hg_cont hg_per) 0 T
        obtain ⟨Bvc, _, hBvc⟩ := periodic_slab_exists_bound hvc_cont
          (fun s ↦ hv_per (cl s : ℝ) (cl s).property) 0 T
        have hd_eq : d τ_m y_m =
            -TauCeti.heatDuhamelPotential (fun s z ↦ V s z * (vc s z - u s z)) τ_m y_m := by
          dsimp only [d, u]
          rw [hv_duh τ_m hmem_m.1 y_m,
            periodicSchrodingerEvolution_duhamel hV_cont hV_per hg_cont hg_per hpos.le y_m,
            hduh_vc]
          have hsum : (fun s z ↦ V s z * u s z) + (fun s z ↦ V s z * (vc s z - u s z)) =
              fun s z ↦ V s z * vc s z := by
            ext s z; simp only [Pi.add_apply]; ring
          have hadd := TauCeti.heatDuhamelPotential_add (t := τ_m)
            (f := fun s z ↦ V s z * u s z)
            (g := fun s z ↦ V s z * (vc s z - u s z))
            (M := B * Bu) (N := B * (Bvc + Bu))
            (hV_cont.mul hu_cont).stronglyMeasurable
            ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hB s ⟨hs.1.le, hs.2.le.trans hmem_m.1.2⟩ z)
                (hBu s ⟨hs.1.le, hs.2.le.trans hmem_m.1.2⟩ z) (abs_nonneg _) hB_nn)
            (hV_cont.mul (hvc_cont.sub hu_cont)).stronglyMeasurable
            ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hB s ⟨hs.1.le, hs.2.le.trans hmem_m.1.2⟩ z)
                ((abs_sub _ _).trans (add_le_add
                  (hBvc s ⟨hs.1.le, hs.2.le.trans hmem_m.1.2⟩ z)
                  (hBu s ⟨hs.1.le, hs.2.le.trans hmem_m.1.2⟩ z))) (abs_nonneg _) hB_nn)
            hpos.le y_m
          rw [hsum] at hadd
          linarith
        have hduh_bd : |d τ_m y_m| ≤ ∫ s in (0 : ℝ)..τ_m, Real.exp (lam * s) * B * M_w := by
          rw [hd_eq, abs_neg,
            TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hpos.le]
          refine (intervalIntegral.abs_integral_le_integral_abs hpos.le).trans ?_
          let cl_m : ℝ → Icc (0 : ℝ) τ_m := projIcc 0 τ_m hpos.le
          let f_sub : ℝ → ℝ → ℝ := fun s z ↦
            V (cl_m s : ℝ) z * (vc (cl_m s : ℝ) z - u (cl_m s : ℝ) z)
          have hf_sub_cont : Continuous (Function.uncurry f_sub) := by
            have hclm : Continuous fun p : ℝ × ℝ ↦ ((cl_m p.1 : ℝ), p.2) :=
              (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)).prodMk
                continuous_snd
            exact (hV_cont.comp hclm).mul ((hvc_cont.sub hu_cont).comp hclm)
          have hcongr : ∫ s in (0 : ℝ)..τ_m,
              |TauCeti.heatCauchyPotential (fun z ↦ V s z * (vc s z - u s z)) (τ_m - s) y_m| =
              ∫ s in (0 : ℝ)..τ_m,
                |TauCeti.heatCauchyPotential (f_sub s) (τ_m - s) y_m| := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [uIcc_of_le hpos.le] at hs
            have hfn : (fun z ↦ V s z * (vc s z - u s z)) = f_sub s :=
              funext fun z ↦ by simp [f_sub, cl_m, projIcc_of_mem hpos.le hs]
            rw [hfn]
          rw [hcongr]
          refine intervalIntegral.integral_mono_on hpos.le
            ((TauCeti.intervalIntegrable_heatDuhamelPotential_integrand
              hf_sub_cont.stronglyMeasurable
              (fun r _ z ↦ by
                have hrT : (cl_m r : ℝ) ∈ Icc (0 : ℝ) T :=
                  ⟨(cl_m r).property.1, (cl_m r).property.2.trans hmem_m.1.2⟩
                rw [Real.norm_eq_abs]
                dsimp only [f_sub]
                rw [abs_mul]
                exact mul_le_mul (hB _ hrT z)
                  ((abs_sub _ _).trans (add_le_add (hBvc _ hrT z) (hBu _ hrT z)))
                  (abs_nonneg _) hB_nn)
              ⟨hpos.le, le_rfl⟩ τ_m y_m).abs)
            ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
              continuous_const).mul continuous_const).intervalIntegrable 0 τ_m)
            fun s hs ↦ ?_
          have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans hmem_m.1.2⟩
          have hpt : ∀ z : ℝ, ‖f_sub s z‖ ≤ Real.exp (lam * s) * B * M_w := fun z ↦ by
            rw [Real.norm_eq_abs]
            dsimp only [f_sub]
            simp only [cl_m, projIcc_of_mem hpos.le hs, vc, cl, projIcc_of_mem hT_pos.le hsT,
              abs_mul]
            have hdz : |d s z| ≤ Real.exp (lam * s) * M_w := by
              have hwz := hw_all s hsT z
              dsimp only [w] at hwz
              have h1 := mul_le_mul_of_nonneg_left hwz (Real.exp_pos (lam * s)).le
              have hexp_c : Real.exp (lam * s) * Real.exp (-lam * s) = 1 := by
                rw [← Real.exp_add]; simp
              calc |d s z| = (Real.exp (lam * s) * Real.exp (-lam * s)) * |d s z| := by
                      rw [hexp_c, one_mul]
                _ = Real.exp (lam * s) * (Real.exp (-lam * s) * |d s z|) := by ring
                _ ≤ Real.exp (lam * s) * M_w := h1
            calc |V s z| * |v s z - u s z|
                ≤ B * (Real.exp (lam * s) * M_w) :=
                  mul_le_mul (hB s hsT z) hdz (abs_nonneg _) hB_nn
              _ = Real.exp (lam * s) * B * M_w := by ring
          simpa [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le hpt (τ_m - s) y_m
        have hint_exp : (∫ s in (0 : ℝ)..τ_m, Real.exp (lam * s) * B * M_w) =
            ((Real.exp (lam * τ_m) - 1) / lam) * B * M_w := by
          have hd_int : ∀ s : ℝ, HasDerivAt
              (fun r ↦ (Real.exp (lam * r) / lam) * B * M_w)
              (Real.exp (lam * s) * B * M_w) s := fun s ↦ by
            have h1 := (((hasDerivAt_id s).const_mul lam).exp.div_const lam).mul_const B
              |>.mul_const M_w
            exact h1.congr_deriv (by dsimp only [id]; field_simp [hlam_pos.ne'])
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd_int s)
            ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
              continuous_const).mul continuous_const).intervalIntegrable 0 τ_m)]
          simp only [mul_zero, Real.exp_zero]
          ring
        rw [hint_exp] at hduh_bd
        have hexp_prod : Real.exp (-lam * τ_m) * Real.exp (lam * τ_m) = 1 := by
          rw [← Real.exp_add]; simp
        have h1 : Real.exp (-lam * τ_m) * (Real.exp (lam * τ_m) - 1) ≤ 1 := by
          nlinarith [Real.exp_pos (-lam * τ_m), hexp_prod]
        have h2 : B / lam ≤ 1 / 2 := by
          dsimp [lam]; rw [div_le_div_iff₀ hlam_pos zero_lt_two]; linarith
        calc M_w = Real.exp (-lam * τ_m) * |d τ_m y_m| := rfl
          _ ≤ Real.exp (-lam * τ_m) * (((Real.exp (lam * τ_m) - 1) / lam) * B * M_w) :=
              mul_le_mul_of_nonneg_left hduh_bd (Real.exp_pos _).le
          _ = (Real.exp (-lam * τ_m) * (Real.exp (lam * τ_m) - 1)) * (B / lam) * M_w := by ring
          _ ≤ 1 * (1 / 2) * M_w :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul h1 h2 (div_nonneg hB_nn hlam_pos.le) zero_le_one) hMw_nn
          _ = (1 / 2 : ℝ) * M_w := by ring
    have hMw_zero : M_w = 0 := by linarith
    have hw0 : w (τ₀, y₀) ≤ 0 := (hw_all τ₀ hτ₀ y₀).trans hMw_zero.le
    have habs0 : |d τ₀ y₀| ≤ 0 := by
      have hexp_pos := Real.exp_pos (-lam * τ₀)
      nlinarith [hw0, abs_nonneg (d τ₀ y₀)]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp habs0)

/-- Additivity of `PDE.periodicSchrodingerEvolution V` in continuous $1$-periodic initial data. -/
theorem periodicSchrodingerEvolution_add {V : ℝ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ}
    (hV_cont : Continuous (Function.uncurry V)) (hV_per : ∀ τ : ℝ, Function.Periodic (V τ) 1)
    (hg₁_cont : Continuous g₁) (hg₁_per : Function.Periodic g₁ 1)
    (hg₂_cont : Continuous g₂) (hg₂_per : Function.Periodic g₂ 1) :
    periodicSchrodingerEvolution V (g₁ + g₂) =
      periodicSchrodingerEvolution V g₁ + periodicSchrodingerEvolution V g₂ := by
  ext τ y
  rcases le_or_gt τ 0 with hτ | hτ
  · simp [periodicSchrodingerEvolution_of_nonpos hV_cont hV_per (hg₁_cont.add hg₂_cont)
      (fun z ↦ by simp [hg₁_per z, hg₂_per z]) hτ,
      periodicSchrodingerEvolution_of_nonpos hV_cont hV_per hg₁_cont hg₁_per hτ,
      periodicSchrodingerEvolution_of_nonpos hV_cont hV_per hg₂_cont hg₂_per hτ]
  · symm
    refine periodicSchrodingerEvolution_eq_of_duhamel hV_cont hV_per
      (hg₁_cont.add hg₂_cont) (fun z ↦ by simp [hg₁_per z, hg₂_per z]) hτ.le
      (v := periodicSchrodingerEvolution V g₁ + periodicSchrodingerEvolution V g₂)
      ((continuous_periodicSchrodingerEvolution hV_cont hV_per hg₁_cont hg₁_per).add
        (continuous_periodicSchrodingerEvolution hV_cont hV_per hg₂_cont hg₂_per)).continuousOn
      (fun s _ z ↦ by
        simp [periodic_periodicSchrodingerEvolution hV_cont hV_per hg₁_cont hg₁_per s z,
          periodic_periodicSchrodingerEvolution hV_cont hV_per hg₂_cont hg₂_per s z])
      (fun s hs z ↦ ?_) τ ⟨hτ.le, le_rfl⟩ y
    obtain ⟨M₁, _, hM₁⟩ := periodic_exists_bound hg₁_cont hg₁_per
    obtain ⟨M₂, _, hM₂⟩ := periodic_exists_bound hg₂_cont hg₂_per
    obtain ⟨BV, hBV_nn, hBV⟩ := periodic_slab_exists_bound hV_cont hV_per 0 τ
    obtain ⟨Bu₁, _, hBu₁⟩ := periodic_slab_exists_bound
      (continuous_periodicSchrodingerEvolution hV_cont hV_per hg₁_cont hg₁_per)
      (periodic_periodicSchrodingerEvolution hV_cont hV_per hg₁_cont hg₁_per) 0 τ
    obtain ⟨Bu₂, _, hBu₂⟩ := periodic_slab_exists_bound
      (continuous_periodicSchrodingerEvolution hV_cont hV_per hg₂_cont hg₂_per)
      (periodic_periodicSchrodingerEvolution hV_cont hV_per hg₂_cont hg₂_per) 0 τ
    simp only [Pi.add_apply]
    rw [periodicSchrodingerEvolution_duhamel hV_cont hV_per hg₁_cont hg₁_per hs.1 z,
      periodicSchrodingerEvolution_duhamel hV_cont hV_per hg₂_cont hg₂_per hs.1 z,
      TauCeti.heatCauchyPotential_add hg₁_cont (fun w ↦ by simpa [Real.norm_eq_abs] using hM₁ w)
        hg₂_cont (fun w ↦ by simpa [Real.norm_eq_abs] using hM₂ w) s z]
    have hsum : (fun r w ↦ V r w * (periodicSchrodingerEvolution V g₁ r w +
          periodicSchrodingerEvolution V g₂ r w)) =
        (fun r w ↦ V r w * periodicSchrodingerEvolution V g₁ r w) +
          fun r w ↦ V r w * periodicSchrodingerEvolution V g₂ r w := by
      ext r w; simp only [Pi.add_apply]; ring
    rw [hsum, TauCeti.heatDuhamelPotential_add
      (hV_cont.mul (continuous_periodicSchrodingerEvolution hV_cont hV_per hg₁_cont
        hg₁_per)).stronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hBV r ⟨hr.1.le, hr.2.le.trans hs.2⟩ w)
          (hBu₁ r ⟨hr.1.le, hr.2.le.trans hs.2⟩ w) (abs_nonneg _) hBV_nn)
      (hV_cont.mul (continuous_periodicSchrodingerEvolution hV_cont hV_per hg₂_cont
        hg₂_per)).stronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hBV r ⟨hr.1.le, hr.2.le.trans hs.2⟩ w)
          (hBu₂ r ⟨hr.1.le, hr.2.le.trans hs.2⟩ w) (abs_nonneg _) hBV_nn)
      hs.1 z]
    ring

/-- Scalar homogeneity of `PDE.periodicSchrodingerEvolution V` in continuous $1$-periodic initial
data. -/
theorem periodicSchrodingerEvolution_smul {V : ℝ → ℝ → ℝ} (c : ℝ) {g : ℝ → ℝ}
    (hV_cont : Continuous (Function.uncurry V)) (hV_per : ∀ τ : ℝ, Function.Periodic (V τ) 1)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) :
    periodicSchrodingerEvolution V (c • g) = c • periodicSchrodingerEvolution V g := by
  have hcg_per : Function.Periodic (c • g) 1 := fun z ↦ by simp [hg_per z]
  ext τ y
  rcases le_or_gt τ 0 with hτ | hτ
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [periodicSchrodingerEvolution_of_nonpos hV_cont hV_per (hg_cont.const_smul c) hcg_per hτ,
      periodicSchrodingerEvolution_of_nonpos hV_cont hV_per hg_cont hg_per hτ,
      Pi.smul_apply, smul_eq_mul]
  · symm
    refine periodicSchrodingerEvolution_eq_of_duhamel hV_cont hV_per
      (hg_cont.const_smul c) hcg_per hτ.le
      (v := c • periodicSchrodingerEvolution V g)
      (continuous_const.mul
        (continuous_periodicSchrodingerEvolution hV_cont hV_per hg_cont hg_per)).continuousOn
      (fun s _ z ↦ by
        simp [periodic_periodicSchrodingerEvolution hV_cont hV_per hg_cont hg_per s z])
      (fun s hs z ↦ ?_) τ ⟨hτ.le, le_rfl⟩ y
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [periodicSchrodingerEvolution_duhamel hV_cont hV_per hg_cont hg_per hs.1 z,
      TauCeti.heatCauchyPotential_smul c g s z, smul_eq_mul]
    have hsmul : (fun r w ↦ V r w * (c * periodicSchrodingerEvolution V g r w)) =
        c • fun r w ↦ V r w * periodicSchrodingerEvolution V g r w := by
      ext r w; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsmul, TauCeti.heatDuhamelPotential_smul, smul_eq_mul]
    ring

/-- **Semigroup / Duhamel restart identity:** for all $\delta \ge 0$, $\sigma \ge 0$, and
$y \in \mathbb{R}$, evolving from $\tau = 0$ to $\delta + \sigma$ agrees with restarting the
Duhamel integral equation from `periodicSchrodingerEvolution V g δ` with time-shifted potential
$s \mapsto V(\delta + s, \cdot)$. -/
theorem periodicSchrodingerEvolution_restart {V : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hV_cont : Continuous (Function.uncurry V)) (hV_per : ∀ τ : ℝ, Function.Periodic (V τ) 1)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g 1)
    {δ σ : ℝ} (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (y : ℝ) :
    periodicSchrodingerEvolution V g (δ + σ) y =
      TauCeti.heatCauchyPotential (periodicSchrodingerEvolution V g δ) σ y -
        TauCeti.heatDuhamelPotential
          (fun s z ↦ V (δ + s) z * periodicSchrodingerEvolution V g (δ + s) z) σ y := by
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · simp
  set u := periodicSchrodingerEvolution V g
  let f : ℝ → ℝ → ℝ := fun s z ↦ V s z * u s z
  have hu_cont : Continuous (Function.uncurry u) :=
    continuous_periodicSchrodingerEvolution hV_cont hV_per hg_cont hg_per
  have hf_cont : Continuous (Function.uncurry f) := hV_cont.mul hu_cont
  have hf_per : ∀ s : ℝ, Function.Periodic (f s) 1 := fun s z ↦ by
    simp [f, u, hV_per s z,
      periodic_periodicSchrodingerEvolution hV_cont hV_per hg_cont hg_per s z]
  obtain ⟨Mg, _, hMg⟩ := periodic_exists_bound hg_cont hg_per
  obtain ⟨Mf, hMf_nn, hMf⟩ := periodic_slab_exists_bound hf_cont hf_per 0 (δ + σ)
  let g_BCF : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hg_cont Mg fun z ↦ by
    simpa [Real.norm_eq_abs] using hMg z
  have hcauchy_add : TauCeti.heatCauchyPotential g (δ + σ) y =
      TauCeti.heatCauchyPotential (TauCeti.heatCauchyPotential g δ) σ y := by
    have h1 := congrArg (fun L : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) ↦ L g_BCF y)
      (TauCeti.heatCauchyPotentialBCF_add (E := ℝ) (F := ℝ) hσ hδ)
    simp only [ContinuousLinearMap.comp_apply, TauCeti.heatCauchyPotentialBCF_apply] at h1
    have hg_coe : (g_BCF : ℝ → ℝ) = g := rfl
    have hδ_coe : (TauCeti.heatCauchyPotentialBCF δ g_BCF : ℝ → ℝ) =
        TauCeti.heatCauchyPotential g δ :=
      funext fun z ↦ TauCeti.heatCauchyPotentialBCF_apply δ g_BCF z
    rw [add_comm σ δ, hg_coe, hδ_coe] at h1
    exact h1
  have hduh_split : TauCeti.heatDuhamelPotential f (δ + σ) y =
      TauCeti.heatCauchyPotential (TauCeti.heatDuhamelPotential f δ) σ y +
        TauCeti.heatDuhamelPotential (fun s z ↦ f (δ + s) z) σ y := by
    rw [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential (add_nonneg hδ hσ)]
    have hMf_norm : ∀ r ∈ Icc (0 : ℝ) (δ + σ), ∀ z : ℝ, ‖f r z‖ ≤ Mf :=
      fun r hr z ↦ by simpa [Real.norm_eq_abs] using hMf r hr z
    have hi1 : IntervalIntegrable
        (fun s ↦ TauCeti.heatCauchyPotential (f s) (δ + σ - s) y) volume 0 δ :=
      TauCeti.intervalIntegrable_heatDuhamelPotential_integrand hf_cont.stronglyMeasurable
        hMf_norm ⟨hδ, le_add_of_nonneg_right hσ⟩ (δ + σ) y
    have hi2 : IntervalIntegrable
        (fun s ↦ TauCeti.heatCauchyPotential (f s) (δ + σ - s) y) volume δ (δ + σ) := by
      have hfull := TauCeti.intervalIntegrable_heatDuhamelPotential_integrand
        hf_cont.stronglyMeasurable hMf_norm ⟨add_nonneg hδ hσ, le_rfl⟩ (δ + σ) y
      have hsub_set : uIcc δ (δ + σ) ⊆ uIcc 0 (δ + σ) := by
        rw [uIcc_of_le (le_add_of_nonneg_right hσ), uIcc_of_le (add_nonneg hδ hσ)]
        exact Icc_subset_Icc_left hδ
      exact hfull.mono_set hsub_set
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    congr 1
    · rcases hδ.eq_or_lt with rfl | hδ_pos
      · simp [TauCeti.heatCauchyPotential_def]
      rw [TauCeti.heatCauchyPotential_eq_convolution _ hσ_pos, MeasureTheory.convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hinner_eq : ∀ z : ℝ, TauCeti.heatKernel σ z * TauCeti.heatDuhamelPotential f δ (y - z) =
          ∫ s in (0 : ℝ)..δ, TauCeti.heatKernel σ z *
            TauCeti.heatCauchyPotential (f s) (δ - s) (y - z) := fun z ↦ by
        rw [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hδ,
          intervalIntegral.integral_const_mul]
      simp_rw [hinner_eq, intervalIntegral.integral_of_le hδ]
      have hprod_int : Integrable (fun p : ℝ × ℝ ↦
          TauCeti.heatKernel σ p.1 * TauCeti.heatCauchyPotential (f p.2) (δ - p.2) (y - p.1))
          (volume.prod (volume.restrict (Ioc (0 : ℝ) δ))) := by
        have hconst_int : Integrable (fun _ : ℝ ↦ Mf) (volume.restrict (Ioc (0 : ℝ) δ)) :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have hdom : Integrable (fun p : ℝ × ℝ ↦ TauCeti.heatKernel σ p.1 * Mf)
            (volume.prod (volume.restrict (Ioc (0 : ℝ) δ))) :=
          (TauCeti.integrable_heatKernel (E := ℝ) hσ_pos).mul_prod hconst_int
        have hmeas_cp : StronglyMeasurable fun p : ℝ × ℝ ↦
            TauCeti.heatCauchyPotential (f p.2) (δ - p.2) (y - p.1) := by
          simp only [TauCeti.heatCauchyPotential_def, smul_eq_mul]
          have hm : StronglyMeasurable fun q : (ℝ × ℝ) × ℝ ↦
              TauCeti.heatKernel 1 q.2 * f q.1.2 (y - q.1.1 - Real.sqrt (δ - q.1.2) * q.2) :=
            ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.comp continuous_snd |>.mul
              (hf_cont.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦
                (q.1.2, y - q.1.1 - Real.sqrt (δ - q.1.2) * q.2)))).stronglyMeasurable
          exact hm.integral_prod_right' (ν := volume)
        refine hdom.mono'
          (((TauCeti.contDiff_heatKernel (k := 0) σ).continuous.comp continuous_fst
            |>.stronglyMeasurable.mul hmeas_cp).aestronglyMeasurable) ?_
        have hae_s : ∀ᵐ p : ℝ × ℝ ∂volume.prod (volume.restrict (Ioc (0 : ℝ) δ)),
            p.2 ∈ Ioc (0 : ℝ) δ :=
          MeasureTheory.QuasiMeasurePreserving.ae
            MeasureTheory.Measure.quasiMeasurePreserving_snd
            (ae_restrict_mem measurableSet_Ioc)
        filter_upwards [hae_s] with p hp
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hσ_pos p.1)]
        have hcp_le : |TauCeti.heatCauchyPotential (f p.2) (δ - p.2) (y - p.1)| ≤ Mf := by
          rw [← Real.norm_eq_abs]
          exact TauCeti.norm_heatCauchyPotential_le
            (hMf_norm p.2 ⟨hp.1.le, hp.2.trans (le_add_of_nonneg_right hσ)⟩) (δ - p.2) (y - p.1)
        exact mul_le_mul_of_nonneg_left hcp_le (TauCeti.heatKernel_pos hσ_pos p.1).le
      rw [MeasureTheory.integral_integral_swap hprod_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      let fs_BCF : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (f s)
        (hf_cont.comp (continuous_const.prodMk continuous_id)) Mf
        (hMf_norm s ⟨hs.1.le, hs.2.trans (le_add_of_nonneg_right hσ)⟩)
      have hsem := congrArg (fun L : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) ↦ L fs_BCF y)
        (TauCeti.heatCauchyPotentialBCF_add (E := ℝ) (F := ℝ) hσ (sub_nonneg.mpr hs.2))
      simp only [ContinuousLinearMap.comp_apply, TauCeti.heatCauchyPotentialBCF_apply] at hsem
      have hfs_coe : (fs_BCF : ℝ → ℝ) = f s := rfl
      have hconv_step : (∫ z : ℝ, TauCeti.heatKernel σ z *
          TauCeti.heatCauchyPotential (f s) (δ - s) (y - z)) =
          TauCeti.heatCauchyPotential
            (TauCeti.heatCauchyPotentialBCF (δ - s) fs_BCF) σ y := by
        rw [TauCeti.heatCauchyPotential_eq_convolution _ hσ_pos, MeasureTheory.convolution_def]
        have hinner_coe : (TauCeti.heatCauchyPotentialBCF (δ - s) fs_BCF : ℝ → ℝ) =
            TauCeti.heatCauchyPotential (f s) (δ - s) :=
          funext fun z ↦ by rw [TauCeti.heatCauchyPotentialBCF_apply, hfs_coe]
        rw [hinner_coe]
        rfl
      rw [hconv_step]
      have hadd_arg : σ + (δ - s) = δ + σ - s := by ring
      rw [← hadd_arg, ← hfs_coe]
      exact hsem
    · rw [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hσ]
      have hsub := intervalIntegral.integral_comp_add_left
        (fun r ↦ TauCeti.heatCauchyPotential (f r) (δ + σ - r) y) δ (a := (0 : ℝ)) (b := σ)
      simp only [add_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have harg : δ + σ - (δ + s) = σ - s := by ring
      rw [harg]
  dsimp only [u]
  rw [periodicSchrodingerEvolution_duhamel hV_cont hV_per hg_cont hg_per (add_nonneg hδ hσ) y,
    hcauchy_add, hduh_split]
  obtain ⟨Mu_duh, _, hMu_duh⟩ : ∃ M ≥ 0, ∀ z : ℝ, |TauCeti.heatDuhamelPotential f δ z| ≤ M := by
    refine ⟨Mf * δ, mul_nonneg hMf_nn hδ, fun z ↦ ?_⟩
    rw [← Real.norm_eq_abs]
    exact TauCeti.norm_heatDuhamelPotential_le hδ
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs]
        exact hMf s ⟨hs.1.le, hs.2.le.trans (le_add_of_nonneg_right hσ)⟩ w)
      z
  have hduh_δ_cont : Continuous (TauCeti.heatDuhamelPotential f δ) := by
    let fc : ℝ → ℝ → ℝ := fun s z ↦ f (projIcc 0 (δ + σ) (add_nonneg hδ hσ) s : ℝ) z
    have hfc_cont : Continuous (Function.uncurry fc) := by
      have hmap : Continuous fun p : ℝ × ℝ ↦
          ((projIcc 0 (δ + σ) (add_nonneg hδ hσ) p.1 : ℝ), p.2) :=
        (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
      exact (hf_cont.comp hmap).congr fun _ ↦ rfl
    have hc := (continuousOn_heatDuhamelPotential hfc_cont
      (fun s z ↦ hMf _ (projIcc 0 (δ + σ) (add_nonneg hδ hσ) s).property z)).comp_continuous
      (continuous_const.prodMk continuous_id) fun z ↦ ⟨hδ, trivial⟩
    have heq : TauCeti.heatDuhamelPotential f δ = TauCeti.heatDuhamelPotential fc δ := by
      ext z
      rw [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hδ,
        TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hδ]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hδ] at hs
      have hfs : fc s = f s := funext fun w ↦ by
        simp [fc, projIcc_of_mem _ ⟨hs.1, hs.2.trans (le_add_of_nonneg_right hσ)⟩]
      rw [hfs]
    exact heq ▸ hc
  have hu_δ_eq : TauCeti.heatCauchyPotential g δ = u δ + TauCeti.heatDuhamelPotential f δ := by
    ext z
    simp only [Pi.add_apply, u, f]
    linarith [periodicSchrodingerEvolution_duhamel hV_cont hV_per hg_cont hg_per hδ z]
  have huδ_cont : Continuous (u δ) :=
    (hu_cont.comp (continuous_const.prodMk continuous_id)).congr fun _ ↦ rfl
  obtain ⟨Mu_δ, _, hMu_δ⟩ := periodic_exists_bound huδ_cont
    (periodic_periodicSchrodingerEvolution hV_cont hV_per hg_cont hg_per δ)
  rw [hu_δ_eq, TauCeti.heatCauchyPotential_add huδ_cont
    (fun z ↦ by rw [Real.norm_eq_abs]; exact hMu_δ z)
    hduh_δ_cont (fun z ↦ by rw [Real.norm_eq_abs]; exact hMu_duh z) σ y]
  dsimp only [u, f]
  ring

end DuhamelEvolution

end PDE
