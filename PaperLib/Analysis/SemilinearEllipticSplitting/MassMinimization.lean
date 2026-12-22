module

public import PaperLib.Analysis.SemilinearEllipticSplitting.LionsEstimate
public import PaperLib.Analysis.SemilinearEllipticSplitting.GroundState.Defs

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import PaperLib.Analysis.Sobolev.Duality.Basic
import PaperLib.MeasureTheory.Function.BrezisLieb
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Mass-Constrained Minimization for the Autonomous Focusing NLS

Existence of mass-constrained energy minimizers for $E_\infty(u) = \frac{1}{2} \|\nabla u\|_{L^2}^2
- \frac{1}{p} \int_{\mathbb{R}^N} |u|^p \, dx$ on the $L^2$-mass sphere $S_\rho(\mathbb{R}^N)$ in
the mass-subcritical regime $2 < p < 2 + 4/N$.

## Main declarations

* `TauCeti.exists_autonomousEnergy_coercive`: coercivity of $E_\infty$ on $S_\rho(\mathbb{R}^N)$.
* `TauCeti.bddBelow_autonomousEnergy_massSphere`: lower boundedness on $S_\rho(\mathbb{R}^N)$.
* `TauCeti.sInf_autonomousEnergy_massSphere_neg`: strict negativity $I(\rho) < 0$.
* `TauCeti.sInf_autonomousEnergy_massSphere_scaling`: exact scaling law for $I(\rho)$.
* `TauCeti.sInf_autonomousEnergy_strict_subadd`: strict subadditivity $I(\rho) < I(a) + I(b)$.
* `TauCeti.exists_massSphere_minimizer`: attainment of $I(\rho)$ on $S_\rho(\mathbb{R}^N)$.
-/

public section
noncomputable section

namespace TauCeti

open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Part 1: Coercivity, negative infimum, rescaling, and strict subadditivity -/

section CoercivityAndSubadditivity

private lemma norm_value_le_norm_w1p0 {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    ‖W1p.value (u : H¹(⊤Ω[N]))‖ ≤ ‖u‖ := by
  have hsq : ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [W1p0.norm_sq_eq]
    linarith [sq_nonneg ‖W1p.gradient (u : H¹(⊤Ω[N]))‖]
  nlinarith [norm_nonneg (W1p.value (u : H¹(⊤Ω[N]))), norm_nonneg u]

private lemma norm_gradient_le_norm_w1p0 {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ≤ ‖u‖ := by
  have hsq : ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [W1p0.norm_sq_eq]
    linarith [sq_nonneg ‖W1p.value (u : H¹(⊤Ω[N]))‖]
  nlinarith [norm_nonneg (W1p.gradient (u : H¹(⊤Ω[N]))), norm_nonneg u]

private lemma young_coercive_real {α A : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hA : 0 ≤ A) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ g : ℝ, 0 ≤ g → A * g ^ α ≤ (1 / 4 : ℝ) * g ^ 2 + C₀ := by
  have h2α : 0 < 2 - α := sub_pos.mpr hα2
  have hr : 0 < 2 / α := div_pos zero_lt_two hα0
  have hs : 0 < 2 / (2 - α) := div_pos zero_lt_two h2α
  have hconj : (2 / α).HolderConjugate (2 / (2 - α)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hα0).mpr hα2, ?_⟩
    field_simp [hα0.ne', h2α.ne']
    ring
  have hbase : 0 < (1 / (4 * (1 / (2 / α))) : ℝ) := by positivity
  refine ⟨(A / (1 / (4 * (1 / (2 / α)))) ^ (1 / (2 / α))) ^ (2 / (2 - α)) / (2 / (2 - α)),
    by positivity, fun g hg ↦ ?_⟩
  have hδ : 0 < (1 / (4 * (1 / (2 / α))) : ℝ) ^ (1 / (2 / α)) :=
    Real.rpow_pos_of_pos hbase _
  have hy := Real.young_inequality_of_nonneg
    (a := (1 / (4 * (1 / (2 / α)))) ^ (1 / (2 / α)) * g ^ α)
    (b := A / (1 / (4 * (1 / (2 / α)))) ^ (1 / (2 / α)))
    (mul_nonneg hδ.le (Real.rpow_nonneg hg α)) (div_nonneg hA hδ.le) hconj
  have hprod : ((1 / (4 * (1 / (2 / α)))) ^ (1 / (2 / α)) * g ^ α) *
      (A / (1 / (4 * (1 / (2 / α)))) ^ (1 / (2 / α))) = A * g ^ α := by
    field_simp [hδ.ne']
  have hδr : ((1 / (4 * (1 / (2 / α))) : ℝ) ^ (1 / (2 / α))) ^ (2 / α) / (2 / α) = 1 / 4 := by
    rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hr.ne', Real.rpow_one]
    field_simp [hr.ne']
  have hgr : (g ^ α) ^ (2 / α) = g ^ 2 := by
    rw [← Real.rpow_mul hg, mul_div_cancel₀ 2 hα0.ne',
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hfirst : ((1 / (4 * (1 / (2 / α)))) ^ (1 / (2 / α)) * g ^ α) ^ (2 / α) / (2 / α) =
      (1 / 4 : ℝ) * g ^ 2 := by
    rw [Real.mul_rpow hδ.le (Real.rpow_nonneg hg α), hgr, mul_div_right_comm, hδr]
  rw [hprod, hfirst] at hy
  exact hy

/-- Coercivity of $E_\infty$ on $S_\rho(\mathbb{R}^N)$: there exists a constant $C_0(\rho) \ge 0$
such that $\frac{1}{4} \|\nabla u\|_{L^2}^2 - C_0 \le E_\infty(u)$ for every $u \in
S_\rho(\mathbb{R}^N)$. -/
theorem exists_autonomousEnergy_coercive {N : ℕ} {p ρ : ℝ}
    (hp : IsMassSubcritical N p) (hρ : 0 < ρ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ u : H₀¹(⊤Ω[N]), u ∈ massSphere ⊤Ω[N] ρ →
      (1 / 4 : ℝ) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 - C₀ ≤ autonomousEnergy ⊤Ω[N] p u := by
  obtain ⟨hN, hp2, _⟩ := isMassSubcritical_iff.mp hp
  have hp0 : 0 < p := zero_lt_two.trans hp2
  have hα0 : 0 < (N : ℝ) * (p - 2) / 2 := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have : 0 < p - 2 := sub_pos.mpr hp2
    positivity
  have hα2 : (N : ℝ) * (p - 2) / 2 < 2 := by
    have h4 := hp.four_sub_dim_mul_sub_two_pos
    linarith
  obtain ⟨C, hC, hgn⟩ := exists_gagliardoNirenberg_massSubcritical hp
  have hA : 0 ≤ (1 / p) * C * ρ ^ (p - (N : ℝ) * (p - 2) / 2) := by positivity
  obtain ⟨C₀, hC₀, hyoung⟩ := young_coercive_real hα0 hα2 hA
  refine ⟨C₀, hC₀, fun u hu ↦ ?_⟩
  rw [autonomousEnergy_def]
  simp only [Opens.coe_top, setIntegral_univ]
  have hgn_u := hgn u
  rw [mem_massSphere_iff.mp hu] at hgn_u
  have hterm : (1 / p) * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p ≤
      ((1 / p) * C * ρ ^ (p - (N : ℝ) * (p - 2) / 2)) *
        ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ ((N : ℝ) * (p - 2) / 2) := by
    calc (1 / p) * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p
        ≤ (1 / p) * (C * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ ((N : ℝ) * (p - 2) / 2) *
            ρ ^ (p - (N : ℝ) * (p - 2) / 2)) :=
          mul_le_mul_of_nonneg_left hgn_u (by positivity)
      _ = ((1 / p) * C * ρ ^ (p - (N : ℝ) * (p - 2) / 2)) *
            ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ ((N : ℝ) * (p - 2) / 2) := by ring
  linarith [hyoung ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ (norm_nonneg _)]

/-- Lower boundedness of `autonomousEnergy ⊤Ω[N] p` on the mass sphere $S_\rho(\mathbb{R}^N)$. -/
theorem bddBelow_autonomousEnergy_massSphere {N : ℕ} {p ρ : ℝ}
    (hp : IsMassSubcritical N p) (hρ : 0 < ρ) :
    BddBelow (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) := by
  obtain ⟨C₀, _, hcoerc⟩ := exists_autonomousEnergy_coercive hp hρ
  refine ⟨-C₀, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  linarith [hcoerc u hu, sq_nonneg ‖W1p.gradient (u : H¹(⊤Ω[N]))‖]

private lemma fiber_energy_neg_aux {α A B t : ℝ} (ht : 0 < t) (hA : 0 ≤ A) (hB : 0 < B)
    (hpow : t ^ (2 - α) = B / (2 * (A + 1))) :
    t ^ 2 * A - t ^ α * B < 0 := by
  have h1 : t ^ α * t ^ (2 - α) = t ^ 2 := by
    rw [← Real.rpow_add ht, add_sub_cancel, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hfac : t ^ 2 * A - t ^ α * B = t ^ α * (A * (B / (2 * (A + 1))) - B) := by
    rw [← h1, hpow]; ring
  rw [hfac]
  refine mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ht α) ?_
  have hdiv : A / (A + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hmul : A * (B / (2 * (A + 1))) = (A / (A + 1)) * (B / 2) := by
    field_simp [show A + 1 ≠ 0 by linarith]
  nlinarith

private lemma exists_fiber_energy_neg {α A B : ℝ} (hα2 : α < 2) (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ t : ℝ, 0 < t ∧ t ^ 2 * A - t ^ α * B < 0 := by
  have h2α : 0 < 2 - α := sub_pos.mpr hα2
  have hbase : 0 < B / (2 * (A + 1)) := by positivity
  refine ⟨(B / (2 * (A + 1))) ^ (1 / (2 - α)), Real.rpow_pos_of_pos hbase _, ?_⟩
  refine fiber_energy_neg_aux (Real.rpow_pos_of_pos hbase _) hA hB ?_
  rw [← Real.rpow_mul hbase.le, one_div_mul_cancel h2α.ne', Real.rpow_one]

/-- Strict negativity of the mass-constrained infimum $\inf_{S_\rho(\mathbb{R}^N)} E_\infty < 0$. -/
theorem sInf_autonomousEnergy_massSphere_neg {N : ℕ} {p ρ : ℝ}
    (hp : IsMassSubcritical N p) (hρ : 0 < ρ) :
    sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) < 0 := by
  obtain ⟨_, hp2, _⟩ := isMassSubcritical_iff.mp hp
  have hp0 : 0 < p := zero_lt_two.trans hp2
  obtain ⟨u, hu⟩ := exists_mem_massSphere (Omega := ⊤Ω[N]) ⟨0, trivial⟩ hρ
  have hint_pos : 0 < ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by
    have hge : 0 ≤ ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    refine lt_of_le_of_ne hge fun h0 ↦ ?_
    have hae : (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        (integrable_abs_rpow_value_of_isMassSubcritical hp u)).mp h0.symm
    have hval0 : W1p.value (u : H¹(⊤Ω[N])) = 0 := by
      refine Lp.ext ?_
      have hz : (0 : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))) =ᵐ[volume] 0 := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
      simp only [Opens.coe_top, Measure.restrict_univ]
      filter_upwards [hae, hz] with x hx hzx
      have habs : |W1p.value (u : H¹(⊤Ω[N])) x| = 0 :=
        (Real.rpow_eq_zero (abs_nonneg _) hp0.ne').mp hx
      rw [abs_eq_zero.mp habs, hzx, Pi.zero_apply]
    have hnorm : ‖W1p.value (u : H¹(⊤Ω[N]))‖ = ρ := mem_massSphere_iff.mp hu
    rw [hval0, norm_zero] at hnorm
    linarith
  have hα2 : (N : ℝ) * (p - 2) / 2 < 2 := by
    have h4 := hp.four_sub_dim_mul_sub_two_pos
    linarith
  obtain ⟨t, ht, hneg⟩ := exists_fiber_energy_neg hα2
    (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2)
    (by positivity : 0 < (1 / p) * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p)
  have hmem : W1p0.fiberDilateUniv t ht u ∈ massSphere ⊤Ω[N] ρ :=
    (fiberDilateUniv_mem_massSphere_iff t ht).mpr hu
  have heneg : autonomousEnergy ⊤Ω[N] p (W1p0.fiberDilateUniv t ht u) < 0 := by
    rw [autonomousEnergy_fiberDilateUniv t ht p u]
    linarith
  exact lt_of_le_of_lt
    (csInf_le (bddBelow_autonomousEnergy_massSphere hp hρ) ⟨_, hmem, rfl⟩) heneg

private lemma rescaledGroundState_of_pos_m {N : ℕ} (p : ℝ) (w : H₀¹(⊤Ω[N])) {k : ℝ}
    (hk : 0 < k) :
    rescaledGroundState p w k =
      (k ^ (massSubcriticalScaleExp N p / (p - 2))) •
        W1p0.dilateUniv (N := N) (k ^ (massSubcriticalScaleExp N p / 2))
          (Real.rpow_pos_of_pos hk _) w :=
  (rescaledGroundState_def p w k).trans (dite_eq_left hk)

private lemma massSubcritical_scale_eq_m {N : ℕ} {p : ℝ} (hp : IsMassSubcritical N p) :
    massSubcriticalScaleExp N p = 2 * (p - 2) / (4 - (N : ℝ) * (p - 2)) ∧
      massSubcriticalScaleExp N p / (p - 2) = 2 / (4 - (N : ℝ) * (p - 2)) ∧
      4 - (N : ℝ) * (p - 2) ≠ 0 := by
  have hp' := isMassSubcritical_iff.mp hp
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp'.2.1).ne'
  have hden : 4 - (N : ℝ) * (p - 2) ≠ 0 := hp.four_sub_dim_mul_sub_two_pos.ne'
  have hs := massSubcriticalScaleExp_eq_div hp'.1 p
  refine ⟨hs, ?_, hden⟩
  rw [hs, div_div, mul_comm (4 - (N : ℝ) * (p - 2)) (p - 2), ← div_div,
    mul_div_cancel_right₀ _ hp2]

private lemma rpow_scale_l2_m {N : ℕ} {p k : ℝ} (hp : IsMassSubcritical N p) (hk : 0 < k) :
    k ^ (massSubcriticalScaleExp N p / (p - 2)) *
      (k ^ (massSubcriticalScaleExp N p / 2)) ^ (-(N : ℝ) / 2) = √k := by
  rw [← Real.rpow_mul hk.le, ← Real.rpow_add hk, Real.sqrt_eq_rpow]
  congr 1
  obtain ⟨hs, hsp, hden⟩ := massSubcritical_scale_eq_m hp
  rw [hsp, hs]
  field_simp [hden]
  ring

private lemma rpow_scale_grad_sq_m {N : ℕ} {p k : ℝ} (hp : IsMassSubcritical N p) (hk : 0 < k) :
    (k ^ (massSubcriticalScaleExp N p / (p - 2)) *
      (k ^ (massSubcriticalScaleExp N p / 2)) ^ (1 - (N : ℝ) / 2)) ^ 2 =
      k ^ (1 + massSubcriticalScaleExp N p) := by
  rw [← Real.rpow_mul hk.le, ← Real.rpow_add hk, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hk.le]
  congr 1
  obtain ⟨hs, hsp, hden⟩ := massSubcritical_scale_eq_m hp
  rw [hsp, hs]
  push_cast
  field_simp [hden]
  ring

private lemma rpow_scale_pot_m {N : ℕ} {p k : ℝ} (hp : IsMassSubcritical N p) (hk : 0 < k) :
    (k ^ (massSubcriticalScaleExp N p / (p - 2))) ^ p *
      (k ^ (massSubcriticalScaleExp N p / 2)) ^ (-(N : ℝ)) =
      k ^ (1 + massSubcriticalScaleExp N p) := by
  rw [← Real.rpow_mul hk.le, ← Real.rpow_mul hk.le, ← Real.rpow_add hk]
  congr 1
  obtain ⟨hs, hsp, hden⟩ := massSubcritical_scale_eq_m hp
  rw [hsp, hs]
  field_simp [hden]
  ring

private lemma norm_value_rescaled_mass {N : ℕ} {p k : ℝ} (hp : IsMassSubcritical N p)
    (hk : 0 < k) (u : H₀¹(⊤Ω[N])) :
    ‖W1p.value (rescaledGroundState p u k : H¹(⊤Ω[N]))‖ =
      √k * ‖W1p.value (u : H¹(⊤Ω[N]))‖ := by
  let c : ℝ := k ^ (massSubcriticalScaleExp N p / (p - 2))
  let t : ℝ := k ^ (massSubcriticalScaleExp N p / 2)
  have ht : 0 < t := Real.rpow_pos_of_pos hk _
  let v : H₀¹(⊤Ω[N]) := W1p0.dilateUniv (N := N) t ht u
  have hval : W1p.value (rescaledGroundState p u k : H¹(⊤Ω[N])) =
      c • W1p.value (v : H¹(⊤Ω[N])) := by
    rw [rescaledGroundState_of_pos_m p u hk]
    exact (W1p.value (mu := volume) (Omega := ⊤Ω[N]) (p := 2)).map_smul c (v : H¹(⊤Ω[N]))
  rw [hval, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hk.le _)]
  calc c * ‖W1p.value (v : H¹(⊤Ω[N]))‖
      = c * (t ^ (-(N : ℝ) / 2) * ‖W1p.value (u : H¹(⊤Ω[N]))‖) :=
        congrArg (c * ·) (W1p0.norm_value_dilateUniv (N := N) t ht u)
    _ = (c * t ^ (-(N : ℝ) / 2)) * ‖W1p.value (u : H¹(⊤Ω[N]))‖ := (mul_assoc _ _ _).symm
    _ = √k * ‖W1p.value (u : H¹(⊤Ω[N]))‖ := congrArg (· * _) (rpow_scale_l2_m hp hk)

private lemma norm_gradient_rescaled_mass_sq {N : ℕ} {p k : ℝ} (hp : IsMassSubcritical N p)
    (hk : 0 < k) (u : H₀¹(⊤Ω[N])) :
    ‖W1p.gradient (rescaledGroundState p u k : H¹(⊤Ω[N]))‖ ^ 2 =
      k ^ (1 + massSubcriticalScaleExp N p) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 := by
  let c : ℝ := k ^ (massSubcriticalScaleExp N p / (p - 2))
  let t : ℝ := k ^ (massSubcriticalScaleExp N p / 2)
  have ht : 0 < t := Real.rpow_pos_of_pos hk _
  let v : H₀¹(⊤Ω[N]) := W1p0.dilateUniv (N := N) t ht u
  have hgrad : W1p.gradient (rescaledGroundState p u k : H¹(⊤Ω[N])) =
      c • W1p.gradient (v : H¹(⊤Ω[N])) := by
    rw [rescaledGroundState_of_pos_m p u hk]
    exact (W1p.gradient (mu := volume) (Omega := ⊤Ω[N]) (p := 2)).map_smul c (v : H¹(⊤Ω[N]))
  rw [hgrad, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hk.le _)]
  have hng : ‖W1p.gradient (v : H¹(⊤Ω[N]))‖ =
      t ^ (1 - (N : ℝ) / 2) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ :=
    W1p0.norm_gradient_dilateUniv (N := N) t ht u
  calc (c * ‖W1p.gradient (v : H¹(⊤Ω[N]))‖) ^ 2
      = ((c * t ^ (1 - (N : ℝ) / 2)) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖) ^ 2 := by
        rw [hng, mul_assoc]
    _ = (c * t ^ (1 - (N : ℝ) / 2)) ^ 2 * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 := mul_pow _ _ 2
    _ = k ^ (1 + massSubcriticalScaleExp N p) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 :=
        congrArg (· * _) (rpow_scale_grad_sq_m hp hk)

private lemma integral_abs_rpow_smul_dilate_m {N : ℕ} {c t p : ℝ} (hc : 0 < c) (ht : 0 < t)
    {f g : ℝ^[N] → ℝ} (hae : f =ᵐ[volume] fun x ↦ c * g (t • x)) :
    (∫ x : ℝ^[N], |f x| ^ p) = c ^ p * t ^ (-(N : ℝ)) * ∫ x : ℝ^[N], |g x| ^ p := by
  have heq : (fun x : ℝ^[N] ↦ |f x| ^ p) =ᵐ[volume] fun x ↦ c ^ p * |g (t • x)| ^ p :=
    hae.mono fun x hx ↦ by
      dsimp only
      rw [hx, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
  rw [integral_congr_ae heq, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun x ↦ |g x| ^ p) t (hR := ht.le),
    finrank_euclideanSpace_fin, smul_eq_mul, Real.rpow_neg ht.le, Real.rpow_natCast, ← mul_assoc]

private lemma autonomousEnergy_rescaled_mass {N : ℕ} {p k : ℝ} (hp : IsMassSubcritical N p)
    (hk : 0 < k) (u : H₀¹(⊤Ω[N])) :
    autonomousEnergy ⊤Ω[N] p (rescaledGroundState p u k) =
      k ^ (1 + massSubcriticalScaleExp N p) * autonomousEnergy ⊤Ω[N] p u := by
  have hpot : (∫ x in (⊤Ω[N] : Set ℝ^[N]),
        |W1p.value (rescaledGroundState p u k : H¹(⊤Ω[N])) x| ^ p) =
      k ^ (1 + massSubcriticalScaleExp N p) *
        ∫ x in (⊤Ω[N] : Set ℝ^[N]), |W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by
    simp only [Opens.coe_top, setIntegral_univ]
    rw [integral_abs_rpow_smul_dilate_m (Real.rpow_pos_of_pos hk _) (Real.rpow_pos_of_pos hk _)
      (value_rescaledGroundState_ae p u hk), rpow_scale_pot_m hp hk]
  rw [autonomousEnergy_def, autonomousEnergy_def, norm_gradient_rescaled_mass_sq hp hk u, hpot]
  ring

/-- Exact scaling law for the mass-constrained infimum:
$\inf_{S_\sigma(\mathbb{R}^N)} E_\infty = (\sigma^2 / \rho^2)^{1 + s(N, p)}
\inf_{S_\rho(\mathbb{R}^N)} E_\infty$ for all $\rho, \sigma > 0$. -/
theorem sInf_autonomousEnergy_massSphere_scaling {N : ℕ} {p ρ σ : ℝ}
    (hp : IsMassSubcritical N p) (hρ : 0 < ρ) (hσ : 0 < σ) :
    sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] σ) =
      (σ ^ 2 / ρ ^ 2) ^ (1 + massSubcriticalScaleExp N p) *
        sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) := by
  have hk : 0 < σ ^ 2 / ρ ^ 2 := by positivity
  have hsqrtk : √(σ ^ 2 / ρ ^ 2) * ρ = σ := by
    rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le, Real.sqrt_sq hρ.le,
      div_mul_cancel₀ _ hρ.ne']
  have hsqrtkinv : √(σ ^ 2 / ρ ^ 2)⁻¹ * σ = ρ := by
    calc √(σ ^ 2 / ρ ^ 2)⁻¹ * σ
        = (√(σ ^ 2 / ρ ^ 2))⁻¹ * (√(σ ^ 2 / ρ ^ 2) * ρ) := by rw [Real.sqrt_inv, hsqrtk]
      _ = ((√(σ ^ 2 / ρ ^ 2))⁻¹ * √(σ ^ 2 / ρ ^ 2)) * ρ := (mul_assoc _ _ _).symm
      _ = ρ := by rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hk).ne', one_mul]
  have hfac_pos : 0 < (σ ^ 2 / ρ ^ 2) ^ (1 + massSubcriticalScaleExp N p) :=
    Real.rpow_pos_of_pos hk _
  have hne_ρ : (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ).Nonempty := by
    obtain ⟨u, hu⟩ := exists_mem_massSphere (Omega := ⊤Ω[N]) ⟨0, trivial⟩ hρ
    exact ⟨_, u, hu, rfl⟩
  have hne_σ : (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] σ).Nonempty := by
    obtain ⟨u, hu⟩ := exists_mem_massSphere (Omega := ⊤Ω[N]) ⟨0, trivial⟩ hσ
    exact ⟨_, u, hu, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hfac_pos]
    refine le_csInf hne_ρ ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [div_le_iff₀' hfac_pos, ← autonomousEnergy_rescaled_mass hp hk u]
    have hmem : rescaledGroundState p u (σ ^ 2 / ρ ^ 2) ∈ massSphere ⊤Ω[N] σ := by
      rw [mem_massSphere_iff, norm_value_rescaled_mass hp hk u, mem_massSphere_iff.mp hu, hsqrtk]
    exact csInf_le (bddBelow_autonomousEnergy_massSphere hp hσ) ⟨_, hmem, rfl⟩
  · refine le_csInf hne_σ ?_
    rintro _ ⟨v, hv, rfl⟩
    have hmem : rescaledGroundState p v (σ ^ 2 / ρ ^ 2)⁻¹ ∈ massSphere ⊤Ω[N] ρ := by
      rw [mem_massSphere_iff, norm_value_rescaled_mass hp (inv_pos.mpr hk) v,
        mem_massSphere_iff.mp hv, hsqrtkinv]
    have hle := csInf_le (bddBelow_autonomousEnergy_massSphere hp hρ) ⟨_, hmem, rfl⟩
    rw [autonomousEnergy_rescaled_mass hp (inv_pos.mpr hk) v, Real.inv_rpow hk.le] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hfac_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hfac_pos.ne', one_mul] at hmul

/-- Strict subadditivity of the mass-constrained infimum: whenever $a, b > 0$ and
$a^2 + b^2 = \rho^2$, one has $I(\rho) < I(a) + I(b)$. -/
theorem sInf_autonomousEnergy_strict_subadd {N : ℕ} {p a b ρ : ℝ}
    (hp : IsMassSubcritical N p) (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ)
    (hsum : a ^ 2 + b ^ 2 = ρ ^ 2) :
    sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) <
      sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] a) +
        sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] b) := by
  rw [sInf_autonomousEnergy_massSphere_scaling hp hρ ha,
    sInf_autonomousEnergy_massSphere_scaling hp hρ hb]
  have hs : 0 < massSubcriticalScaleExp N p := hp.massSubcriticalScaleExp_pos
  have ht₁_pos : 0 < a ^ 2 / ρ ^ 2 := by positivity
  have ht₂_pos : 0 < b ^ 2 / ρ ^ 2 := by positivity
  have ht_sum : a ^ 2 / ρ ^ 2 + b ^ 2 / ρ ^ 2 = 1 := by
    rw [← add_div, hsum, div_self (pow_pos hρ 2).ne']
  have h1 : (a ^ 2 / ρ ^ 2) ^ (1 + massSubcriticalScaleExp N p) < a ^ 2 / ρ ^ 2 := by
    simpa [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt ht₁_pos (by linarith) (by linarith :
        1 < 1 + massSubcriticalScaleExp N p)
  have h2 : (b ^ 2 / ρ ^ 2) ^ (1 + massSubcriticalScaleExp N p) < b ^ 2 / ρ ^ 2 := by
    simpa [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt ht₂_pos (by linarith) (by linarith :
        1 < 1 + massSubcriticalScaleExp N p)
  have hneg := sInf_autonomousEnergy_massSphere_neg hp hρ
  nlinarith

end CoercivityAndSubadditivity

/-! ### Part 2: Weak convergence, local compactness, and existence of a minimizer -/

section MinimizerExistence

private lemma value_sub_ae {N : ℕ} (u v : H₀¹(⊤Ω[N])) :
    (fun x : ℝ^[N] ↦ W1p.value (u : H¹(⊤Ω[N])) x - W1p.value (v : H¹(⊤Ω[N])) x) =ᵐ[volume]
      W1p.value (((u - v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))) := by
  have h1 := Lp.coeFn_sub (W1p.value (u : H¹(⊤Ω[N]))) (W1p.value (v : H¹(⊤Ω[N])))
  simp only [Opens.coe_top, Measure.restrict_univ] at h1
  filter_upwards [h1] with x hx
  have hcoe : W1p.value (((u - v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))) =
      W1p.value (u : H¹(⊤Ω[N])) - W1p.value (v : H¹(⊤Ω[N])) := by
    rw [Submodule.coe_sub, map_sub]
  rw [hcoe, hx, Pi.sub_apply]

private def ballOpenM (N : ℕ) (R : ℝ) : Opens ℝ^[N] := ⟨ball (0 : ℝ^[N]) R, isOpen_ball⟩

private def restrictBallValueL (N : ℕ) (R : ℝ) :
    H₀¹(⊤Ω[N]) →L[ℝ] Lp ℝ 2 (volume.restrict (ballOpenM N R : Set ℝ^[N])) :=
  ((W1p.value (mu := volume) (Omega := ballOpenM N R) (p := 2)).comp
    (W1p.restrictL (le_top : ballOpenM N R ≤ ⊤Ω[N]))).comp
    (w1p0Submodule volume ⊤Ω[N] 2).toSubmodule.subtypeL

private lemma restrictBallValueL_isCompact (N : ℕ) (R : ℝ) :
    IsCompactOperator (restrictBallValueL N R) := by
  have hVc : IsCompact (closure (ballOpenM N R : Set ℝ^[N])) :=
    (isCompact_closedBall (0 : ℝ^[N]) R).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  exact (W1p.isCompactOperator_value_restrictL (mu := volume) (p := 2) hVc
    (subset_univ _)).comp_clm _

private lemma norm_sq_restrictBallValueL (N : ℕ) (R : ℝ) (u : H₀¹(⊤Ω[N])) :
    ‖restrictBallValueL N R u‖ ^ 2 =
      ∫ x in ball (0 : ℝ^[N]) R, |W1p.value (u : H¹(⊤Ω[N])) x| ^ 2 := by
  have heval : restrictBallValueL N R u =
      W1p.value (W1p.restrictL (le_top : ballOpenM N R ≤ ⊤Ω[N]) (u : H¹(⊤Ω[N]))) := by
    simp only [restrictBallValueL, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [heval, ← real_inner_self_eq_norm_sq, W1p.inner_value_eq_setIntegral]
  have hae := W1p.value_restrictL_ae (le_top : ballOpenM N R ≤ ⊤Ω[N]) (u : H¹(⊤Ω[N]))
  refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, ← sq, sq_abs]

private lemma tendsto_restrictBallValueL_of_weak {N : ℕ} {v : ℕ → H₀¹(⊤Ω[N])} {w : H₀¹(⊤Ω[N])}
    {M : ℝ} (hbdd : ∀ n, ‖v n‖ ≤ M)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (v n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) w))) (R : ℝ) :
    Tendsto (fun n ↦ restrictBallValueL N R (v n)) atTop (𝓝 (restrictBallValueL N R w)) := by
  obtain ⟨K, hK, hKsub⟩ := (restrictBallValueL_isCompact N R).image_closedBall_subset_compact M
  refine TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (𝕜 := ℝ) hK
    (Eventually.of_forall fun n ↦ hKsub ⟨v n, by simpa using hbdd n, rfl⟩) ?_
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak)
    (f.comp (restrictBallValueL N R))

private lemma exists_strictMono_ge (N₀ : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, N₀ m ≤ φ m := by
  let φ : ℕ → ℕ := Nat.rec (N₀ 0) (fun m prev ↦ max (prev + 1) (N₀ (m + 1)))
  refine ⟨φ, strictMono_nat_of_lt_succ fun m ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _), fun m ↦ ?_⟩
  cases m with
  | zero => exact le_rfl
  | succ k => exact le_max_right _ _

private lemma ae_tendsto_of_geom_l2_ball {N : ℕ} {f : ℕ → ℝ^[N] → ℝ} {g : ℝ^[N] → ℝ} {S : Set ℝ^[N]}
    (hf : ∀ k, AEStronglyMeasurable (f k) (volume.restrict S))
    (hg : AEStronglyMeasurable g (volume.restrict S))
    (hint : ∀ k, Integrable (fun x ↦ |f k x - g x| ^ 2) (volume.restrict S))
    (hbound : ∀ k, ∫ x in S, |f k x - g x| ^ 2 ≤ (1 / 4 : ℝ) ^ k) :
    ∀ᵐ x ∂volume.restrict S, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)) := by
  have hmeas : ∀ k, AEMeasurable (fun x : ℝ^[N] ↦ (ENNReal.ofReal |f k x - g x|) ^ (2 : ℝ))
      (volume.restrict S) :=
    fun k ↦ (((hf k).sub hg).aemeasurable.norm.ennreal_ofReal).pow_const _
  have hsum_fin : ∫⁻ x in S, ∑' k : ℕ, (ENNReal.ofReal |f k x - g x|) ^ (2 : ℝ) < ∞ := by
    rw [lintegral_tsum hmeas]
    have hterm : ∀ k, ∫⁻ x in S, (ENNReal.ofReal |f k x - g x|) ^ (2 : ℝ) ≤
        ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := fun k ↦ by
      have hlint : ∫⁻ x in S, (ENNReal.ofReal |f k x - g x|) ^ (2 : ℝ) =
          ENNReal.ofReal (∫ x in S, |f k x - g x| ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint k) (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun x ↦ ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hlint]
      exact ENNReal.ofReal_le_ofReal (hbound k)
    refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
    have hgeom : ∑' k : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ k) =
        ENNReal.ofReal (∑' k : ℕ, (1 / 4 : ℝ) ^ k) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geometric_of_lt_one (by positivity) (by norm_num))).symm
    rw [hgeom]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hsum_fin.ne] with x hx
  have h0 : Tendsto (fun k ↦ (ENNReal.ofReal |f k x - g x|) ^ (2 : ℝ)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h0' : Tendsto (fun k ↦ |f k x - g x| ^ 2) atTop (𝓝 0) := by
    have htr := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0
    simp only [Function.comp_def, ENNReal.toReal_zero] at htr
    refine htr.congr fun k ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _), Real.rpow_two]
  have h0abs : Tendsto (fun k ↦ |f k x - g x|) atTop (𝓝 0) := by
    have hsq := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp h0'
    simpa only [Function.comp_def, Real.sqrt_sq (abs_nonneg _), Real.sqrt_zero] using hsq
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h0abs)

private lemma integrable_abs_sq_value_sub {N : ℕ} (u v : H₀¹(⊤Ω[N])) :
    Integrable (fun x : ℝ^[N] ↦ |W1p.value (((u - v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))) x| ^ 2) volume := by
  have hm : MemLp (W1p.value (((u - v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))) : ℝ^[N] → ℝ) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.memLp (W1p.value (((u - v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))))
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two] using
    integrable_norm_rpow_of_memLp hm two_ne_zero ENNReal.ofNat_ne_top

private lemma integrable_abs_sq_value_sub_fn {N : ℕ} (u v : H₀¹(⊤Ω[N])) (S : Set ℝ^[N]) :
    Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x - W1p.value (v : H¹(⊤Ω[N])) x| ^ 2)
      (volume.restrict S) :=
  (integrable_abs_sq_value_sub u v).integrableOn.congr_fun_ae
    ((ae_restrict_of_ae (value_sub_ae u v)).mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx])

private lemma integral_sq_ball_le_of_restrictBall {N : ℕ} {R₁ R₂ c : ℝ} (hR : R₁ ≤ R₂)
    (u v : H₀¹(⊤Ω[N])) (hlt : ‖restrictBallValueL N R₂ (u - v)‖ < c) :
    ∫ x in ball (0 : ℝ^[N]) R₁,
      |W1p.value (u : H¹(⊤Ω[N])) x - W1p.value (v : H¹(⊤Ω[N])) x| ^ 2 ≤ c ^ 2 := by
  have hcongr : (∫ x in ball (0 : ℝ^[N]) R₁,
        |W1p.value (u : H¹(⊤Ω[N])) x - W1p.value (v : H¹(⊤Ω[N])) x| ^ 2) =
      ∫ x in ball (0 : ℝ^[N]) R₁,
        |W1p.value (((u - v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))) x| ^ 2 :=
    integral_congr_ae ((ae_restrict_of_ae (value_sub_ae u v)).mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx])
  rw [hcongr]
  have hmono := setIntegral_mono_set
    ((integrable_abs_sq_value_sub u v).integrableOn (s := ball (0 : ℝ^[N]) R₂))
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall (ball_subset_ball (x := (0 : ℝ^[N])) hR))
  rw [← norm_sq_restrictBallValueL N R₂ (u - v)] at hmono
  exact hmono.trans (pow_le_pow_left₀ (norm_nonneg _) hlt.le 2)

private lemma ae_tendsto_on_ball_of_geom_restrictBall {N : ℕ} (s : ℕ → H₀¹(⊤Ω[N]))
    (w : H₀¹(⊤Ω[N])) (R : ℕ)
    (hbound : ∀ k : ℕ, ‖restrictBallValueL N (((k + R : ℕ) : ℝ) + 1) (s (k + R) - w)‖ <
      (1 / 2 : ℝ) ^ (k + R)) :
    ∀ᵐ x ∂volume.restrict (ball (0 : ℝ^[N]) ((R : ℝ) + 1)),
      Tendsto (fun k ↦ W1p.value (s k : H¹(⊤Ω[N])) x) atTop
        (𝓝 (W1p.value (w : H¹(⊤Ω[N])) x)) := by
  have hshift : ∀ᵐ x ∂volume.restrict (ball (0 : ℝ^[N]) ((R : ℝ) + 1)),
      Tendsto (fun k ↦ W1p.value (s (k + R) : H¹(⊤Ω[N])) x) atTop
        (𝓝 (W1p.value (w : H¹(⊤Ω[N])) x)) := by
    refine ae_tendsto_of_geom_l2_ball
      (fun k ↦ (Lp.aestronglyMeasurable (W1p.value (s (k + R) : H¹(⊤Ω[N])))).mono_measure
        (Measure.restrict_mono (subset_univ _) le_rfl))
      ((Lp.aestronglyMeasurable (W1p.value (w : H¹(⊤Ω[N])))).mono_measure
        (Measure.restrict_mono (subset_univ _) le_rfl))
      (fun k ↦ integrable_abs_sq_value_sub_fn (s (k + R)) w _)
      (fun k ↦ ?_)
    have h1 := integral_sq_ball_le_of_restrictBall (R₁ := (R : ℝ) + 1)
      (R₂ := ((k + R : ℕ) : ℝ) + 1) (by push_cast; linarith)
      (s (k + R)) w (hbound k)
    refine h1.trans ?_
    rw [← pow_mul, mul_comm (k + R) 2, pow_mul, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_right k R)
  filter_upwards [hshift] with x hx
  exact (tendsto_add_atTop_iff_nat R).mp hx

private lemma exists_subseq_ae_tendsto_of_weak {N : ℕ} {v : ℕ → H₀¹(⊤Ω[N])} {w : H₀¹(⊤Ω[N])}
    {M : ℝ} (hbdd : ∀ n, ‖v n‖ ≤ M)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (v n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) w))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x : ℝ^[N], Tendsto (fun k ↦ W1p.value (v (φ k) : H¹(⊤Ω[N])) x) atTop
        (𝓝 (W1p.value (w : H¹(⊤Ω[N])) x)) := by
  have hconv : ∀ m : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ‖restrictBallValueL N ((m : ℝ) + 1) (v n - w)‖ < (1 / 2 : ℝ) ^ m := by
    intro m
    have ht := tendsto_restrictBallValueL_of_weak hbdd hweak ((m : ℝ) + 1)
    have ht0 : Tendsto (fun n ↦ ‖restrictBallValueL N ((m : ℝ) + 1) (v n - w)‖) atTop (𝓝 0) := by
      have hsub := (ht.sub (tendsto_const_nhds (x := restrictBallValueL N ((m : ℝ) + 1) w))).norm
      simpa only [map_sub, sub_self, norm_zero] using hsub
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp ht0) ((1 / 2 : ℝ) ^ m) (by positivity)
    exact ⟨N₀, fun n hn ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN₀ n hn⟩
  choose N₀ hN₀ using hconv
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := exists_strictMono_ge N₀
  refine ⟨φ, hφ_mono, ?_⟩
  have huniv : (⋃ R : ℕ, ball (0 : ℝ^[N]) ((R : ℝ) + 1)) = univ := by
    ext x
    simp only [mem_iUnion, mem_ball, dist_zero_right, mem_univ, iff_true]
    exact ⟨⌈‖x‖⌉₊, lt_of_le_of_lt (Nat.le_ceil ‖x‖) (by linarith)⟩
  have h1 : ∀ᵐ x ∂volume.restrict (⋃ R : ℕ, ball (0 : ℝ^[N]) ((R : ℝ) + 1)),
      Tendsto (fun k ↦ W1p.value (v (φ k) : H¹(⊤Ω[N])) x) atTop
        (𝓝 (W1p.value (w : H¹(⊤Ω[N])) x)) := by
    rw [ae_restrict_iUnion_iff]
    exact fun R ↦ ae_tendsto_on_ball_of_geom_restrictBall
      (fun k ↦ v (φ k)) w R fun k ↦ hN₀ (k + R) (φ (k + R)) (hφ_ge (k + R))
  rwa [huniv, Measure.restrict_univ] at h1

private lemma tendsto_norm_sq_sub_of_weak_hilbert {H E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : H →L[ℝ] E) {v : ℕ → H} {w : H}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ H (v n)) atTop (𝓝 (toWeakSpace ℝ H w))) :
    Tendsto (fun n ↦ ‖L (v n)‖ ^ 2 - ‖L (v n - w)‖ ^ 2) atTop (𝓝 (‖L w‖ ^ 2)) := by
  have hinner : Tendsto (fun n ↦ ⟪L w, L (v n)⟫_ℝ) atTop (𝓝 (⟪L w, L w⟫_ℝ)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak)
      ((innerSL ℝ (L w)).comp L)
  have heq : ∀ n, ‖L (v n)‖ ^ 2 - ‖L (v n - w)‖ ^ 2 = 2 * ⟪L w, L (v n)⟫_ℝ - ‖L w‖ ^ 2 := by
    intro n
    rw [map_sub, norm_sub_sq_real, real_inner_comm (L (v n)) (L w)]
    ring
  simp_rw [heq]
  have hlim := (hinner.const_mul 2).sub (tendsto_const_nhds (x := ‖L w‖ ^ 2))
  rwa [real_inner_self_eq_norm_sq, show 2 * ‖L w‖ ^ 2 - ‖L w‖ ^ 2 = ‖L w‖ ^ 2 by ring] at hlim

private lemma eLpNorm_value_le_of_norm_le {N : ℕ} {p C M : ℝ} (hp : IsMassSubcritical N p)
    (hC : 0 < C)
    (hgn : ∀ u : H₀¹(⊤Ω[N]), ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p ≤
      C * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ ((N : ℝ) * (p - 2) / 2) *
        ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ (p - (N : ℝ) * (p - 2) / 2))
    {u : H₀¹(⊤Ω[N])} (hu : ‖u‖ ≤ M) :
    eLpNorm (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((C * M ^ p) ^ (1 / p)) := by
  have hp2 : 2 < p := (isMassSubcritical_iff.mp hp).2.1
  have hp0 : 0 < p := zero_lt_two.trans hp2
  have hM0 : 0 ≤ M := (norm_nonneg u).trans hu
  have hmeas : AEStronglyMeasurable (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (W1p.value (u : H¹(⊤Ω[N])))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hmeas]
  simp only [ENNReal.toReal_ofReal hp0.le, Real.eNorm_eq_ofReal_abs]
  have hint := integrable_abs_rpow_value_of_isMassSubcritical hp u
  have hlint : ∫⁻ x : ℝ^[N], (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ p =
      ENNReal.ofReal (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    exact lintegral_congr fun _ ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) ?_ (by positivity))
  have hval_le : ‖W1p.value (u : H¹(⊤Ω[N]))‖ ≤ M := (norm_value_le_norm_w1p0 u).trans hu
  have hgrad_le : ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ≤ M := (norm_gradient_le_norm_w1p0 u).trans hu
  have hα_nn : 0 ≤ (N : ℝ) * (p - 2) / 2 := by
    have : 0 < p - 2 := sub_pos.mpr hp2; positivity
  have hpα_nn : 0 ≤ p - (N : ℝ) * (p - 2) / 2 := by
    have h4 := hp.four_sub_dim_mul_sub_two_pos; linarith
  calc ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p
      ≤ C * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ ((N : ℝ) * (p - 2) / 2) *
          ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ (p - (N : ℝ) * (p - 2) / 2) := hgn u
    _ ≤ C * M ^ ((N : ℝ) * (p - 2) / 2) * M ^ (p - (N : ℝ) * (p - 2) / 2) := by gcongr
    _ = C * M ^ p := by
        by_cases hM0' : M = 0
        · have hα_pos : 0 < (N : ℝ) * (p - 2) / 2 := by
            have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (isMassSubcritical_iff.mp hp).1
            have : 0 < p - 2 := sub_pos.mpr hp2; positivity
          rw [hM0', Real.zero_rpow hα_pos.ne', Real.zero_rpow hp0.ne', mul_zero, zero_mul]
        · have hMp : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hM0')
          rw [mul_assoc, ← Real.rpow_add hMp, add_sub_cancel]

private lemma tendsto_integral_abs_rpow_sub_of_ae {N : ℕ} {p : ℝ}
    (hp : IsMassSubcritical N p) {v : ℕ → H₀¹(⊤Ω[N])} {w : H₀¹(⊤Ω[N])} {M : ℝ}
    (hbdd : ∀ n, ‖v n‖ ≤ M)
    (hae : ∀ᵐ x : ℝ^[N], Tendsto (fun n ↦ W1p.value (v n : H¹(⊤Ω[N])) x) atTop
      (𝓝 (W1p.value (w : H¹(⊤Ω[N])) x))) :
    Tendsto (fun n ↦ (∫ x : ℝ^[N], |W1p.value (v n : H¹(⊤Ω[N])) x| ^ p) -
        ∫ x : ℝ^[N], |W1p.value (((v n - w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))) x| ^ p) atTop
      (𝓝 (∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ p)) := by
  have hp0 : 0 < p := zero_lt_two.trans (isMassSubcritical_iff.mp hp).2.1
  obtain ⟨C, hC, hgn⟩ := exists_gagliardoNirenberg_massSubcritical hp
  have hLp_bdd : ∃ K < (∞ : ℝ≥0∞), ∀ᶠ n in atTop,
      eLpNorm (W1p.value (v n : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) (ENNReal.ofReal p) volume ≤ K :=
    ⟨ENNReal.ofReal ((C * M ^ p) ^ (1 / p)), ENNReal.ofReal_lt_top,
      Eventually.of_forall fun n ↦ eLpNorm_value_le_of_norm_le hp hC hgn (hbdd n)⟩
  have hbl := MeasureTheory.tendsto_integral_norm_rpow_sub_ofReal (μ := volume) hp0
    (fun n ↦ by simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (W1p.value (v n : H¹(⊤Ω[N]))))
    (memLp_value_of_isMassSubcritical hp w) hae hLp_bdd
  simp only [Real.norm_eq_abs] at hbl
  refine hbl.congr fun n ↦ ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [value_sub_ae (v n) w] with x hx
  rw [hx]

private lemma autonomousEnergy_sub_eq {N : ℕ} (p : ℝ) (u v : H₀¹(⊤Ω[N])) :
    autonomousEnergy ⊤Ω[N] p u - autonomousEnergy ⊤Ω[N] p v =
      (1 / 2 : ℝ) * (‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 - ‖W1p.gradient (v : H¹(⊤Ω[N]))‖ ^ 2) -
        (1 / p) * ((∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) -
          ∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) := by
  rw [autonomousEnergy_def, autonomousEnergy_def]
  simp only [Opens.coe_top, setIntegral_univ]
  ring

private lemma tendsto_autonomousEnergy_sub_of_weak_ae {N : ℕ} {p : ℝ}
    (hp : IsMassSubcritical N p) {v : ℕ → H₀¹(⊤Ω[N])} {w : H₀¹(⊤Ω[N])} {M : ℝ}
    (hbdd : ∀ n, ‖v n‖ ≤ M)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (v n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) w)))
    (hae : ∀ᵐ x : ℝ^[N], Tendsto (fun n ↦ W1p.value (v n : H¹(⊤Ω[N])) x) atTop
      (𝓝 (W1p.value (w : H¹(⊤Ω[N])) x))) :
    Tendsto (fun n ↦ autonomousEnergy ⊤Ω[N] p (v n) - autonomousEnergy ⊤Ω[N] p (v n - w))
      atTop (𝓝 (autonomousEnergy ⊤Ω[N] p w)) := by
  have hgrad := tendsto_norm_sq_sub_of_weak_hilbert
    (W1p0.gradientL (mu := volume) (Omega := ⊤Ω[N]) (p := 2)) hweak
  simp only [W1p0.gradientL_apply] at hgrad
  have hbl := tendsto_integral_abs_rpow_sub_of_ae hp hbdd hae
  have hcomb := (hgrad.const_mul (1 / 2 : ℝ)).sub (hbl.const_mul (1 / p))
  have heq_w : (1 / 2 : ℝ) * ‖W1p.gradient (w : H¹(⊤Ω[N]))‖ ^ 2 -
      (1 / p) * ∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ p = autonomousEnergy ⊤Ω[N] p w := by
    rw [autonomousEnergy_def]
    simp only [Opens.coe_top, setIntegral_univ]
  rw [heq_w] at hcomb
  exact hcomb.congr fun n ↦ (autonomousEnergy_sub_eq p (v n) (v n - w)).symm

private lemma exists_nonvanishing_shifts_of_energy_le {N : ℕ} {p I M : ℝ}
    (hp : IsMassSubcritical N p) (hI : I < 0) (hM : 0 < M)
    {u : ℕ → H₀¹(⊤Ω[N])} (hnorm : ∀ n, ‖u n‖ ≤ M)
    (heneg : ∀ n, autonomousEnergy ⊤Ω[N] p (u n) ≤ I / 2) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ ∀ n : ℕ, ∃ y : ℝ^[N],
      δ ≤ ∫ x in ball y R, |W1p.value (u n : H¹(⊤Ω[N])) x| ^ 2 := by
  have hp0 : 0 < p := zero_lt_two.trans (isMassSubcritical_iff.mp hp).2.1
  obtain ⟨R, C_L, θ, hR, hCL, hθ0, hθ1, hlions⟩ := exists_lions_nonvanishing_estimate hp
  have hα_pos : 0 < p * (1 - θ) / 2 := by have : 0 < 1 - θ := sub_pos.mpr hθ1; positivity
  have hc₀_pos : 0 < ((-I / 2) * p) / (C_L * (M ^ 2) ^ (p * θ / 2)) := by
    have : 0 < -I / 2 := by linarith
    positivity
  refine ⟨R, ((((-I / 2) * p) / (C_L * (M ^ 2) ^ (p * θ / 2))) ^ (1 / (p * (1 - θ) / 2))) / 2,
    hR, by positivity, fun n ↦ ?_⟩
  have hpot_ge : (-I / 2) * p ≤ ∫ x : ℝ^[N], |W1p.value (u n : H¹(⊤Ω[N])) x| ^ p := by
    have hlt := heneg n
    rw [autonomousEnergy_def] at hlt
    simp only [Opens.coe_top, setIntegral_univ] at hlt
    have h1 : -I / 2 ≤ (1 / p) * ∫ x : ℝ^[N], |W1p.value (u n : H¹(⊤Ω[N])) x| ^ p := by
      linarith [sq_nonneg ‖W1p.gradient (u n : H¹(⊤Ω[N]))‖]
    have h2 := mul_le_mul_of_nonneg_right h1 hp0.le
    have hcancel : (1 / p) * (∫ x : ℝ^[N], |W1p.value (u n : H¹(⊤Ω[N])) x| ^ p) * p =
        ∫ x : ℝ^[N], |W1p.value (u n : H¹(⊤Ω[N])) x| ^ p := by
      field_simp [hp0.ne']
    linarith
  have hbdd_y : BddAbove (range fun y : ℝ^[N] ↦
      ∫ x in ball y R, |W1p.value (u n : H¹(⊤Ω[N])) x| ^ 2) := by
    have hm : MemLp (W1p.value (u n : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) 2 volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value (u n : H¹(⊤Ω[N])))
    have hint2 : Integrable (fun x : ℝ^[N] ↦ |W1p.value (u n : H¹(⊤Ω[N])) x| ^ 2) volume := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two] using
        integrable_norm_rpow_of_memLp hm two_ne_zero ENNReal.ofNat_ne_top
    exact ⟨∫ x : ℝ^[N], |W1p.value (u n : H¹(⊤Ω[N])) x| ^ 2, by
      rintro _ ⟨y, rfl⟩
      exact setIntegral_le_integral hint2 (Eventually.of_forall fun _ ↦ sq_nonneg _)⟩
  have hSn_nn : 0 ≤ ⨆ y : ℝ^[N], ∫ x in ball y R, |W1p.value (u n : H¹(⊤Ω[N])) x| ^ 2 :=
    le_ciSup_of_le hbdd_y 0 (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
  have hSn_pow : ((-I / 2) * p) / (C_L * (M ^ 2) ^ (p * θ / 2)) ≤
      (⨆ y : ℝ^[N], ∫ x in ball y R, |W1p.value (u n : H¹(⊤Ω[N])) x| ^ 2) ^ (p * (1 - θ) / 2) := by
    have hMn : (‖u n‖ ^ 2) ^ (p * θ / 2) ≤ (M ^ 2) ^ (p * θ / 2) :=
      Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hnorm n) 2) (by positivity)
    have h1 : (-I / 2) * p ≤ C_L *
        (⨆ y : ℝ^[N], ∫ x in ball y R, |W1p.value (u n : H¹(⊤Ω[N])) x| ^ 2) ^ (p * (1 - θ) / 2) *
        (M ^ 2) ^ (p * θ / 2) :=
      hpot_ge.trans ((hlions (u n)).trans (mul_le_mul_of_nonneg_left hMn (by positivity)))
    rw [mul_right_comm] at h1
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hSn_ge : (((-I / 2) * p) / (C_L * (M ^ 2) ^ (p * θ / 2))) ^ (1 / (p * (1 - θ) / 2)) ≤
      ⨆ y : ℝ^[N], ∫ x in ball y R, |W1p.value (u n : H¹(⊤Ω[N])) x| ^ 2 := by
    have h1 := Real.rpow_le_rpow hc₀_pos.le hSn_pow (by positivity : 0 ≤ 1 / (p * (1 - θ) / 2))
    rwa [← Real.rpow_mul hSn_nn, mul_one_div_cancel hα_pos.ne', Real.rpow_one] at h1
  have hlt_sup : ((((-I / 2) * p) / (C_L * (M ^ 2) ^ (p * θ / 2))) ^ (1 / (p * (1 - θ) / 2))) / 2 <
      ⨆ y : ℝ^[N], ∫ x in ball y R, |W1p.value (u n : H¹(⊤Ω[N])) x| ^ 2 := by
    have : 0 < (((-I / 2) * p) / (C_L * (M ^ 2) ^ (p * θ / 2))) ^ (1 / (p * (1 - θ) / 2)) :=
      Real.rpow_pos_of_pos hc₀_pos _
    linarith
  obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup hlt_sup
  exact ⟨y, hy.le⟩

private lemma norm_value_weak_limit_pos_of_ball_lower {N : ℕ} {R δ M : ℝ} (hδ : 0 < δ)
    {s : ℕ → H₀¹(⊤Ω[N])} {w : H₀¹(⊤Ω[N])} (hbdd : ∀ n, ‖s n‖ ≤ M)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (s n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) w)))
    (hball : ∀ n, δ ≤ ∫ x in ball (0 : ℝ^[N]) R, |W1p.value (s n : H¹(⊤Ω[N])) x| ^ 2) :
    0 < ‖W1p.value (w : H¹(⊤Ω[N]))‖ := by
  have hball_conv := tendsto_restrictBallValueL_of_weak hbdd hweak R
  have hδ_le : δ ≤ ‖restrictBallValueL N R w‖ ^ 2 :=
    ge_of_tendsto ((hball_conv.norm).pow 2) (Eventually.of_forall fun n ↦ by
      rw [norm_sq_restrictBallValueL]; exact hball n)
  have hle_tot : ‖restrictBallValueL N R w‖ ^ 2 ≤ ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 := by
    rw [norm_sq_restrictBallValueL]
    have hm : MemLp (W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) 2 volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value (w : H¹(⊤Ω[N])))
    have hint2 : Integrable (fun x : ℝ^[N] ↦ |W1p.value (w : H¹(⊤Ω[N])) x| ^ 2) volume := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two] using
        integrable_norm_rpow_of_memLp hm two_ne_zero ENNReal.ofNat_ne_top
    have htot : (∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ 2) =
        ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, W1p.inner_value_eq_setIntegral]
      simp only [Opens.coe_top, setIntegral_univ, ← sq, sq_abs]
    rw [← htot]
    exact setIntegral_le_integral hint2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
  nlinarith [norm_nonneg (W1p.value (w : H¹(⊤Ω[N])))]

private lemma norm_value_eq_of_energy_split {N : ℕ} {p ρ : ℝ} (hp : IsMassSubcritical N p)
    (hρ : 0 < ρ) {s : ℕ → H₀¹(⊤Ω[N])} {w : H₀¹(⊤Ω[N])}
    (hw_pos : 0 < ‖W1p.value (w : H¹(⊤Ω[N]))‖)
    (hL2_rem : Tendsto (fun n ↦ ‖W1p.value (((s n - w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])))‖ ^ 2) atTop
      (𝓝 (ρ ^ 2 - ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2)))
    (hE_rem : Tendsto (fun n ↦ autonomousEnergy ⊤Ω[N] p (s n - w)) atTop
      (𝓝 (sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) -
        autonomousEnergy ⊤Ω[N] p w))) :
    ‖W1p.value (w : H¹(⊤Ω[N]))‖ = ρ := by
  have hw_le_ρ : ‖W1p.value (w : H¹(⊤Ω[N]))‖ ≤ ρ := by
    have hnn : 0 ≤ ρ ^ 2 - ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 :=
      ge_of_tendsto hL2_rem (Eventually.of_forall fun _ ↦ sq_nonneg _)
    nlinarith [norm_nonneg (W1p.value (w : H¹(⊤Ω[N]))), hρ]
  refine le_antisymm hw_le_ρ (le_of_not_gt fun hlt ↦ ?_)
  have hdiff_pos : 0 < ρ ^ 2 - ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 := by nlinarith [hw_pos]
  have hb_sq : (√(ρ ^ 2 - ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2)) ^ 2 =
      ρ ^ 2 - ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 := Real.sq_sqrt hdiff_pos.le
  have hb_pos : 0 < √(ρ ^ 2 - ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2) := Real.sqrt_pos.mpr hdiff_pos
  have hrem_norm : Tendsto (fun n ↦ ‖W1p.value (((s n - w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])))‖) atTop
      (𝓝 (√(ρ ^ 2 - ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2))) := by
    have hsq := (Real.continuous_sqrt.tendsto _).comp hL2_rem
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsq
  have hscale_lim : Tendsto (fun n ↦
      (‖W1p.value (((s n - w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])))‖ ^ 2 /
        (√(ρ ^ 2 - ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2)) ^ 2) ^ (1 + massSubcriticalScaleExp N p) *
        sInf (autonomousEnergy ⊤Ω[N] p ''
          massSphere ⊤Ω[N] (√(ρ ^ 2 - ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2)))) atTop
      (𝓝 (sInf (autonomousEnergy ⊤Ω[N] p ''
        massSphere ⊤Ω[N] (√(ρ ^ 2 - ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2))))) := by
    have hdiv : Tendsto (fun n ↦
        ‖W1p.value (((s n - w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])))‖ ^ 2 /
          (√(ρ ^ 2 - ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2)) ^ 2) atTop (𝓝 1) := by
      have h1 := hL2_rem.div_const ((√(ρ ^ 2 - ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2)) ^ 2)
      have hlim1 : (ρ ^ 2 - ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2) /
          (√(ρ ^ 2 - ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2)) ^ 2 = 1 := by
        rw [hb_sq, div_self hdiff_pos.ne']
      rwa [hlim1] at h1
    have hrpow := ((Real.continuousAt_rpow_const 1 (1 + massSubcriticalScaleExp N p)
      (Or.inl one_ne_zero)).tendsto.comp hdiv).mul_const
        (sInf (autonomousEnergy ⊤Ω[N] p ''
          massSphere ⊤Ω[N] (√(ρ ^ 2 - ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2))))
    simpa only [Function.comp_def, Real.one_rpow, one_mul] using hrpow
  have hrem_ge : sInf (autonomousEnergy ⊤Ω[N] p ''
        massSphere ⊤Ω[N] (√(ρ ^ 2 - ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2))) ≤
      sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) - autonomousEnergy ⊤Ω[N] p w := by
    refine le_of_tendsto_of_tendsto hscale_lim hE_rem ?_
    filter_upwards [(tendsto_order.mp hrem_norm).1 0 hb_pos] with n hpos
    have hinf := csInf_le (bddBelow_autonomousEnergy_massSphere hp hpos)
      ⟨s n - w, mem_massSphere_iff.mpr rfl, rfl⟩
    rwa [sInf_autonomousEnergy_massSphere_scaling hp hb_pos hpos] at hinf
  have hw_ge : sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ‖W1p.value (w : H¹(⊤Ω[N]))‖) ≤
      autonomousEnergy ⊤Ω[N] p w :=
    csInf_le (bddBelow_autonomousEnergy_massSphere hp hw_pos) ⟨w, mem_massSphere_iff.mpr rfl, rfl⟩
  have hstrict := sInf_autonomousEnergy_strict_subadd hp hw_pos hb_pos hρ (by linarith)
  linarith

private lemma neg_pot_le_autonomousEnergy {N : ℕ} (p : ℝ) (u : H₀¹(⊤Ω[N])) :
    -(1 / p) * (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) ≤
      autonomousEnergy ⊤Ω[N] p u := by
  rw [autonomousEnergy_def]
  simp only [Opens.coe_top, setIntegral_univ]
  linarith [sq_nonneg ‖W1p.gradient (u : H¹(⊤Ω[N]))‖]

private lemma energy_eq_inf_of_l2_conv {N : ℕ} {p ρ M : ℝ} (hp : IsMassSubcritical N p)
    (hρ : 0 < ρ) {s : ℕ → H₀¹(⊤Ω[N])} {w : H₀¹(⊤Ω[N])}
    (hw_sph : w ∈ massSphere ⊤Ω[N] ρ) (hbdd : ∀ n, ‖s n‖ ≤ M)
    (hL2_zero : Tendsto (fun n ↦ ‖W1p.value (((s n - w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])))‖ ^ 2) atTop
      (𝓝 0))
    (hE_rem : Tendsto (fun n ↦ autonomousEnergy ⊤Ω[N] p (s n - w)) atTop
      (𝓝 (sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) -
        autonomousEnergy ⊤Ω[N] p w))) :
    autonomousEnergy ⊤Ω[N] p w = sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) := by
  have hp2 : 2 < p := (isMassSubcritical_iff.mp hp).2.1
  have hrem_L2 : Tendsto (fun n ↦ ‖W1p.value (((s n - w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])))‖) atTop
      (𝓝 0) := by
    have hsq := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hL2_zero
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq
  have hrem_Lp : Tendsto (fun n ↦
      ∫ x : ℝ^[N], |W1p.value (((s n - w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))) x| ^ p) atTop (𝓝 0) := by
    obtain ⟨C, hC, hgn⟩ := exists_gagliardoNirenberg_massSubcritical hp
    have hα_nn : 0 ≤ (N : ℝ) * (p - 2) / 2 := by have : 0 < p - 2 := sub_pos.mpr hp2; positivity
    have hpα_pos : 0 < p - (N : ℝ) * (p - 2) / 2 := by
      have h4 := hp.four_sub_dim_mul_sub_two_pos; linarith
    have hB_lim : Tendsto (fun n ↦ (C * (M + ‖w‖) ^ ((N : ℝ) * (p - 2) / 2)) *
        ‖W1p.value (((s n - w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])))‖ ^ (p - (N : ℝ) * (p - 2) / 2))
        atTop (𝓝 0) := by
      have hr := (Real.continuousAt_rpow_const 0 (p - (N : ℝ) * (p - 2) / 2)
        (Or.inr hpα_pos.le)).tendsto.comp hrem_L2
      simpa only [Function.comp_def, Real.zero_rpow hpα_pos.ne', mul_zero] using hr.const_mul _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim
      (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) fun n ↦ ?_
    have hgrad_le : ‖W1p.gradient (((s n - w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])))‖ ≤ M + ‖w‖ :=
      (norm_gradient_le_norm_w1p0 (s n - w)).trans
        ((norm_sub_le (s n) w).trans (add_le_add_left (hbdd n) ‖w‖))
    calc ∫ x : ℝ^[N], |W1p.value (((s n - w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))) x| ^ p
        ≤ C * ‖W1p.gradient (((s n - w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])))‖ ^ ((N : ℝ) * (p - 2) / 2) *
            ‖W1p.value (((s n - w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])))‖ ^ (p - (N : ℝ) * (p - 2) / 2) :=
          hgn (s n - w)
      _ ≤ C * (M + ‖w‖) ^ ((N : ℝ) * (p - 2) / 2) *
            ‖W1p.value (((s n - w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])))‖ ^ (p - (N : ℝ) * (p - 2) / 2) := by
          gcongr
  have hrem_nn : 0 ≤ sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) -
      autonomousEnergy ⊤Ω[N] p w := by
    have hlb : Tendsto (fun n ↦ -(1 / p) *
        ∫ x : ℝ^[N], |W1p.value (((s n - w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))) x| ^ p) atTop (𝓝 0) := by
      simpa only [mul_zero] using hrem_Lp.const_mul (-(1 / p))
    exact le_of_tendsto_of_tendsto' hlb hE_rem fun n ↦ neg_pot_le_autonomousEnergy p (s n - w)
  exact le_antisymm (by linarith)
    (csInf_le (bddBelow_autonomousEnergy_massSphere hp hρ) ⟨w, hw_sph, rfl⟩)

private lemma norm_w1p0_le_of_grad_sq_le {N : ℕ} {ρ C₀ : ℝ}
    {u : H₀¹(⊤Ω[N])} (hsph : u ∈ massSphere ⊤Ω[N] ρ)
    (hgrad : ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 ≤ 4 * C₀) :
    ‖u‖ ≤ √(ρ ^ 2 + 4 * C₀) + 1 := by
  have hsq : ‖u‖ ^ 2 ≤ ρ ^ 2 + 4 * C₀ := by
    rw [W1p0.norm_sq_eq, mem_massSphere_iff.mp hsph]
    linarith
  calc ‖u‖ = √(‖u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg u)).symm
    _ ≤ √(ρ ^ 2 + 4 * C₀) := Real.sqrt_le_sqrt hsq
    _ ≤ √(ρ ^ 2 + 4 * C₀) + 1 := by linarith

private lemma integral_ball_translateUniv_neg {N : ℕ} (R : ℝ) (y : ℝ^[N]) (u : H₀¹(⊤Ω[N])) :
    ∫ x in ball (y : ℝ^[N]) R, |W1p.value (u : H¹(⊤Ω[N])) x| ^ 2 =
      ∫ x in ball (0 : ℝ^[N]) R,
        |W1p.value ((W1p0.translateUniv (-y) u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ 2 := by
  have hpre : (fun x : ℝ^[N] ↦ x + y) ⁻¹' ball y R = ball (0 : ℝ^[N]) R := by
    ext x; simp [Metric.mem_ball, dist_eq_norm]
  have hshift : ∫ x in ball y R, |W1p.value (u : H¹(⊤Ω[N])) x| ^ 2 =
      ∫ x in ball (0 : ℝ^[N]) R, |W1p.value (u : H¹(⊤Ω[N])) (x + y)| ^ 2 := by
    rw [← hpre]
    exact ((measurePreserving_add_right (volume : Measure ℝ^[N])
      y).setIntegral_preimage_emb (measurableEmbedding_addRight _)
      (fun x ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ 2) (ball y R)).symm
  rw [hshift]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (W1p0.value_translateUniv_ae (-y) u)] with x hx
  rw [hx, sub_neg_eq_add]

private lemma exists_unshifted_minimizing_seq {N : ℕ} {p ρ : ℝ}
    (hp : IsMassSubcritical N p) (hρ : 0 < ρ) :
    ∃ (u : ℕ → H₀¹(⊤Ω[N])) (M : ℝ), 0 < M ∧
      (∀ n, u n ∈ massSphere ⊤Ω[N] ρ) ∧ (∀ n, ‖u n‖ ≤ M) ∧
      (∀ n, autonomousEnergy ⊤Ω[N] p (u n) ≤
        sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) / 2) ∧
      Tendsto (fun n ↦ autonomousEnergy ⊤Ω[N] p (u n)) atTop
        (𝓝 (sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ))) := by
  have hI_neg := sInf_autonomousEnergy_massSphere_neg hp hρ
  have hI_bdd := bddBelow_autonomousEnergy_massSphere hp hρ
  have hne : (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ).Nonempty := by
    obtain ⟨u, hu⟩ := exists_mem_massSphere (Omega := ⊤Ω[N]) ⟨0, trivial⟩ hρ
    exact ⟨_, u, hu, rfl⟩
  have hex : ∀ n : ℕ, ∃ u : H₀¹(⊤Ω[N]), u ∈ massSphere ⊤Ω[N] ρ ∧
      autonomousEnergy ⊤Ω[N] p u <
        min (sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) / 2)
          (sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) + 1 / ((n : ℝ) + 1)) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt1 : sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) <
        sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) / 2 := by linarith
    have hlt2 : sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) <
        sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) + 1 / ((n : ℝ) + 1) := by linarith
    obtain ⟨_, ⟨u, hu, rfl⟩, hult⟩ := exists_lt_of_csInf_lt hne (lt_min hlt1 hlt2)
    exact ⟨u, hu, hult⟩
  choose u hu_sph hu_lt using hex
  have hu_tendsto : Tendsto (fun n ↦ autonomousEnergy ⊤Ω[N] p (u n)) atTop
      (𝓝 (sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ))) := by
    have hup : Tendsto (fun n : ℕ ↦
        sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ))) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ))).add
          tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n ↦ csInf_le hI_bdd ⟨u n, hu_sph n, rfl⟩)
      (fun n ↦ (hu_lt n).le.trans (min_le_right _ _))
  obtain ⟨C₀, hC₀, hcoerc⟩ := exists_autonomousEnergy_coercive hp hρ
  have hM_pos : 0 < √(ρ ^ 2 + 4 * C₀) + 1 := by positivity
  have hu_half : ∀ n, autonomousEnergy ⊤Ω[N] p (u n) ≤
      sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) / 2 :=
    fun n ↦ (hu_lt n).le.trans (min_le_left _ _)
  have hu_norm_le : ∀ n, ‖u n‖ ≤ √(ρ ^ 2 + 4 * C₀) + 1 := fun n ↦ by
    have h1 := hcoerc (u n) (hu_sph n)
    have h2 : autonomousEnergy ⊤Ω[N] p (u n) ≤ 0 := (hu_half n).trans (by linarith)
    exact norm_w1p0_le_of_grad_sq_le (hu_sph n) (by linarith)
  exact ⟨u, √(ρ ^ 2 + 4 * C₀) + 1, hM_pos, hu_sph, hu_norm_le, hu_half, hu_tendsto⟩

private lemma exists_shifted_minimizing_seq {N : ℕ} {p ρ : ℝ}
    (hp : IsMassSubcritical N p) (hρ : 0 < ρ) :
    ∃ (v : ℕ → H₀¹(⊤Ω[N])) (M R δ : ℝ), 0 < M ∧ 0 < R ∧ 0 < δ ∧
      (∀ n, v n ∈ massSphere ⊤Ω[N] ρ) ∧ (∀ n, ‖v n‖ ≤ M) ∧
      Tendsto (fun n ↦ autonomousEnergy ⊤Ω[N] p (v n)) atTop
        (𝓝 (sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ))) ∧
      ∀ n, δ ≤ ∫ x in ball (0 : ℝ^[N]) R, |W1p.value (v n : H¹(⊤Ω[N])) x| ^ 2 := by
  have hI_neg := sInf_autonomousEnergy_massSphere_neg hp hρ
  obtain ⟨u, M, hM_pos, hu_sph, hu_norm_le, hu_half, hu_tendsto⟩ :=
    exists_unshifted_minimizing_seq hp hρ
  obtain ⟨R, δ, hR, hδ, hy_ex⟩ := exists_nonvanishing_shifts_of_energy_le hp hI_neg hM_pos
    hu_norm_le hu_half
  choose y hy_ge using hy_ex
  refine ⟨fun n ↦ W1p0.translateUniv (-y n) (u n), M, R, δ, hM_pos, hR, hδ, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [mem_massSphere_iff, W1p0.norm_value_translateUniv, mem_massSphere_iff.mp (hu_sph n)]
  · intro n
    rw [LinearIsometryEquiv.norm_map]
    exact hu_norm_le n
  · exact hu_tendsto.congr fun n ↦ (autonomousEnergy_translateUniv (-y n) p (u n)).symm
  · intro n
    rw [← integral_ball_translateUniv_neg R (y n) (u n)]
    exact hy_ge n

private lemma tendsto_norm_sq_value_sub_of_massSphere_weak {N : ℕ} {ρ : ℝ}
    {s : ℕ → H₀¹(⊤Ω[N])} {w : H₀¹(⊤Ω[N])}
    (hs_sph : ∀ n, s n ∈ massSphere ⊤Ω[N] ρ)
    (hs_weak : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (s n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) w))) :
    Tendsto (fun n ↦ ‖W1p.value (((s n - w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])))‖ ^ 2) atTop
      (𝓝 (ρ ^ 2 - ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2)) := by
  have hL2_split := tendsto_norm_sq_sub_of_weak_hilbert
    (W1p0.valueL (mu := volume) (Omega := ⊤Ω[N]) (p := 2)) hs_weak
  simp only [W1p0.valueL_apply] at hL2_split
  refine ((tendsto_const_nhds (x := ρ ^ 2)).sub hL2_split).congr fun n ↦ ?_
  rw [mem_massSphere_iff.mp (hs_sph n)]
  ring

private lemma minimizer_of_weak_ae_seq {N : ℕ} {p ρ M R δ : ℝ}
    (hp : IsMassSubcritical N p) (hρ : 0 < ρ) (hδ_pos : 0 < δ)
    {s : ℕ → H₀¹(⊤Ω[N])} {w : H₀¹(⊤Ω[N])}
    (hs_sph : ∀ n, s n ∈ massSphere ⊤Ω[N] ρ) (hs_norm : ∀ n, ‖s n‖ ≤ M)
    (hs_energy : Tendsto (fun n ↦ autonomousEnergy ⊤Ω[N] p (s n)) atTop
      (𝓝 (sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ))))
    (hs_ball : ∀ n, δ ≤ ∫ x in ball (0 : ℝ^[N]) R, |W1p.value (s n : H¹(⊤Ω[N])) x| ^ 2)
    (hs_weak : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (s n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) w)))
    (hs_ae : ∀ᵐ x : ℝ^[N], Tendsto (fun n ↦ W1p.value (s n : H¹(⊤Ω[N])) x) atTop
      (𝓝 (W1p.value (w : H¹(⊤Ω[N])) x))) :
    w ∈ massSphere ⊤Ω[N] ρ ∧
      autonomousEnergy ⊤Ω[N] p w =
        sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) := by
  have hw_pos := norm_value_weak_limit_pos_of_ball_lower hδ_pos hs_norm hs_weak hs_ball
  have hL2_rem := tendsto_norm_sq_value_sub_of_massSphere_weak hs_sph hs_weak
  have hE_split := tendsto_autonomousEnergy_sub_of_weak_ae hp hs_norm hs_weak hs_ae
  have hE_rem : Tendsto (fun n ↦ autonomousEnergy ⊤Ω[N] p (s n - w)) atTop
      (𝓝 (sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) -
        autonomousEnergy ⊤Ω[N] p w)) :=
    (hs_energy.sub hE_split).congr fun n ↦ by ring
  have hw_eq_ρ := norm_value_eq_of_energy_split hp hρ hw_pos hL2_rem hE_rem
  have hw_sph : w ∈ massSphere ⊤Ω[N] ρ := mem_massSphere_iff.mpr hw_eq_ρ
  have hL2_zero : Tendsto (fun n ↦
        ‖W1p.value (((s n - w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])))‖ ^ 2) atTop (𝓝 0) := by
    simpa only [hw_eq_ρ, sub_self] using hL2_rem
  exact ⟨hw_sph, energy_eq_inf_of_l2_conv hp hρ hw_sph hs_norm hL2_zero hE_rem⟩

/-- **Existence of a mass-constrained energy minimizer**: for every mass-subcritical pair $(N, p)$
and mass $\rho > 0$, the infimum of $E_\infty$ on $S_\rho(\mathbb{R}^N)$ is attained. -/
theorem exists_massSphere_minimizer {N : ℕ} {p ρ : ℝ}
    (hp : IsMassSubcritical N p) (hρ : 0 < ρ) :
    ∃ w : H₀¹(⊤Ω[N]), w ∈ massSphere ⊤Ω[N] ρ ∧
      autonomousEnergy ⊤Ω[N] p w =
        sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) := by
  obtain ⟨v, M, R, δ, _, _, hδ_pos, hv_sph, hv_norm, hv_energy, hv_ball⟩ :=
    exists_shifted_minimizing_seq hp hρ
  have hvbdd : IsBounded (range v) := isBounded_iff_forall_norm_le.mpr
    ⟨M, by rintro _ ⟨n, rfl⟩; exact hv_norm n⟩
  obtain ⟨w, ψ, hψ_mono, hweak_ψ⟩ := W1p0.exists_subseq_tendsto_toWeakSpace
    (mu := volume) (Omega := ⊤Ω[N]) (p := 2) (by norm_num) ENNReal.ofNat_ne_top hvbdd
  obtain ⟨φ, hφ_mono, hae⟩ := exists_subseq_ae_tendsto_of_weak (fun n ↦ hv_norm (ψ n)) hweak_ψ
  exact ⟨w, minimizer_of_weak_ae_seq hp hρ hδ_pos
    (fun n ↦ hv_sph (ψ (φ n))) (fun n ↦ hv_norm (ψ (φ n)))
    (hv_energy.comp (hψ_mono.comp hφ_mono).tendsto_atTop)
    (fun n ↦ hv_ball (ψ (φ n))) (hweak_ψ.comp hφ_mono.tendsto_atTop) hae⟩

end MinimizerExistence

end TauCeti
