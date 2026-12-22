/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.PruferSpectral
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dirichlet Eigenvalues, Normalized Eigenfunctions, and Interior Nodal Sets

Spectral and nodal theory of regular Carathéodory Sturm–Liouville operators `-y'' + q(x) y = λ y`
with Dirichlet boundary conditions `y(a) = y(b) = 0` for integrable real potentials
`q ∈ L¹([a, b])` (`a < b`):

1. **Dirichlet eigenvalues (`ODE.slDirichletEigenvalue`)**: almost-everywhere congruence of IVP
   solutions and Prüfer phase on `[a, b]`, existence and uniqueness of the `m`-th Dirichlet
   eigenvalue via `θ(b; q, λ) = m * π` (`1 ≤ m`), phase order equivalences, terminal zero
   characterization of `ODE.slFundamentalS`, oscillation characterization via interior nodal count
   `m - 1`, strict index monotonicity, Sturm–Prüfer potential comparison, unconditional a.e.
   congruence, additive shift law, and constant-potential closed forms.
2. **Normalized Dirichlet eigenfunctions (`ODE.slDirichletNorm`, `ODE.slDirichletEigenfun`,
   `ODE.slDirichletEigenfunDeriv`)**: strict $L^2$-norm positivity, Carathéodory Sturm–Liouville
   solution properties, Dirichlet boundary conditions, unit $L^2$ norm, $L^2$ orthogonality via the
   Green–Lagrange Wronskian identity, one-dimensional eigenspace and normalized uniqueness, a.e.
   congruence, additive potential shift invariance, and constant-potential closed forms.
3. **Interior nodal points (`ODE.slDirichletNode`) and inverse nodal surjectivity**: unique
   interior `i * π` phase crossings (`1 ≤ i < m`), phase order characterizations, simple nodal
   vanishing, strict node ordering, exact interior zero-set enumeration and left/right nodal counts,
   subinterval Dirichlet eigenvalue restrictions, half-interval $L^2$ positivity, unconditional
   a.e. congruence, additive shift invariance, constant-potential closed forms, explicit two-step
   $L^\infty$ / $L^p$ inverse nodal surjectivity onto `(a, b)`, and non-monotonicity witnesses.

## Main declarations

* `ODE.eqOn_slIVPSol_of_ae_eq`, `ODE.eqOn_slIVPSolDeriv_of_ae_eq`,
  `ODE.eqOn_slPruferPhase_of_ae_eq`, `ODE.slPruferPhase_add_const_eq`,
  `ODE.existsUnique_slPruferPhase_terminal_eq_nat_mul_pi`,
  `ODE.slDirichletEigenvalue`, `ODE.slDirichletEigenvalue_def`,
  `ODE.slPruferPhase_slDirichletEigenvalue_terminal`,
  `ODE.slPruferPhase_terminal_eq_nat_mul_pi_iff_eq_slDirichletEigenvalue`,
  `ODE.slPruferPhase_terminal_lt_nat_mul_pi_iff_lt_slDirichletEigenvalue`,
  `ODE.nat_mul_pi_lt_slPruferPhase_terminal_iff_slDirichletEigenvalue_lt`,
  `ODE.slPruferPhase_terminal_le_nat_mul_pi_iff_le_slDirichletEigenvalue`,
  `ODE.nat_mul_pi_le_slPruferPhase_terminal_iff_slDirichletEigenvalue_le`,
  `ODE.slFundamentalS_slDirichletEigenvalue_terminal`,
  `ODE.slFundamentalS_terminal_eq_zero_iff_exists_slDirichletEigenvalue`,
  `ODE.eq_slDirichletEigenvalue_iff_exists_dirichlet_ncard`,
  `ODE.slDirichletEigenvalue_lt_slDirichletEigenvalue`, `ODE.strictMonoOn_slDirichletEigenvalue`,
  `ODE.slDirichletEigenvalue_mono_ae`, `ODE.slDirichletEigenvalue_congr_ae`,
  `ODE.slDirichletEigenvalue_add_const`, `ODE.slDirichletEigenvalue_const`,
  `ODE.slDirichletEigenvalue_zero`.
* `ODE.slDirichletNorm`, `ODE.slDirichletNorm_def`, `ODE.slDirichletNorm_pos`,
  `ODE.slDirichletEigenfun`, `ODE.slDirichletEigenfun_def`,
  `ODE.slDirichletEigenfunDeriv`, `ODE.slDirichletEigenfunDeriv_def`,
  `ODE.isCaratheodorySLSolOn_slDirichletEigenfun`,
  `ODE.continuousOn_slDirichletEigenfun`, `ODE.continuousOn_slDirichletEigenfunDeriv`,
  `ODE.slDirichletEigenfun_left`, `ODE.slDirichletEigenfun_right`,
  `ODE.slDirichletEigenfunDeriv_left_pos`,
  `ODE.setIntegral_slDirichletEigenfun_sq`, `ODE.intervalIntegral_slDirichletEigenfun_sq`,
  `ODE.setIntegral_slDirichletEigenfun_mul_eq_zero_of_ne`,
  `ODE.eqOn_const_mul_slDirichletEigenfun_of_initial_zero`,
  `ODE.eqOn_slDirichletEigenfun_of_normalized`,
  `ODE.eqOn_slDirichletEigenfun_of_ae_eq`, `ODE.eqOn_slDirichletEigenfunDeriv_of_ae_eq`,
  `ODE.eqOn_slDirichletEigenfun_add_const`, `ODE.eqOn_slDirichletEigenfunDeriv_add_const`,
  `ODE.slDirichletEigenfun_const_eq`.
* `ODE.existsUnique_mem_Ioo_slDirichletNode`, `ODE.slDirichletNode`, `ODE.slDirichletNode_def`,
  `ODE.slDirichletNode_mem_Ioo`, `ODE.lt_slDirichletNode`, `ODE.slDirichletNode_lt`,
  `ODE.slPruferPhase_slDirichletNode`, `ODE.mem_Ioo_and_slPruferPhase_eq_iff_eq_slDirichletNode`,
  `ODE.lt_slDirichletNode_iff_slPruferPhase_lt`, `ODE.slDirichletNode_lt_iff_lt_slPruferPhase`,
  `ODE.slFundamentalS_slDirichletNode`, `ODE.slDirichletEigenfun_slDirichletNode`,
  `ODE.slDirichletEigenfunDeriv_slDirichletNode_ne_zero`,
  `ODE.slDirichletNode_lt_slDirichletNode`,
  `ODE.setOf_mem_Ioo_slDirichletEigenfun_eq_zero`,
  `ODE.ncard_setOf_mem_Ioo_slDirichletEigenfun_eq_zero`,
  `ODE.ncard_setOf_mem_Ioo_left_slDirichletEigenfun_eq_zero`,
  `ODE.ncard_setOf_mem_Ioo_right_slDirichletEigenfun_eq_zero`,
  `ODE.slDirichletEigenvalue_left_slDirichletNode`,
  `ODE.slDirichletEigenvalue_right_slDirichletNode`,
  `ODE.setIntegral_slDirichletEigenfun_sq_Icc_left_pos`,
  `ODE.setIntegral_slDirichletEigenfun_sq_Icc_right_pos`,
  `ODE.setIntegral_slDirichletEigenfun_sq_left_add_right_eq_one`,
  `ODE.slDirichletNode_congr_ae`, `ODE.slDirichletNode_add_const`,
  `ODE.slDirichletNode_const`, `ODE.slDirichletNode_zero_unit`,
  `ODE.exists_memLp_top_slDirichletNode_eq`, `ODE.exists_lp_slDirichletNode_eq`,
  `ODE.slDirichletEigenvalue_zero_unit_one`,
  `ODE.not_monotone_and_not_antitone_slDirichletNode`.

## References

* Yuchao He, Mengda Wu, Yonghui Xia, Meirong Zhang, *A novel and application-oriented inverse
  nodal problem for Sturm-Liouville operators*, arXiv:2505.19129 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ODE

/-! ### 1. Almost-Everywhere Congruence and Dirichlet Eigenvalues -/

section DirichletEigenvalues

private lemma integral_abs_sub_eq_zero_of_ae_eq {q₁ q₂ : ℝ → ℝ} {a b : ℝ}
    (heq : q₁ =ᵐ[volume.restrict (Icc a b)] q₂) :
    ∫ t in Icc a b, |q₁ t - q₂ t| = 0 := by
  have hz : (fun t ↦ |q₁ t - q₂ t|) =ᵐ[volume.restrict (Icc a b)] fun _ ↦ (0 : ℝ) :=
    heq.mono fun t ht ↦ by simp [ht]
  rw [integral_congr_ae hz, integral_zero]

/-- Almost-everywhere congruence of `ODE.slIVPSol` on `Icc a b` under `q₁ =ᵐ q₂`. -/
theorem eqOn_slIVPSol_of_ae_eq {q₁ q₂ : ℝ → ℝ} {lam a b y₀ v₀ : ℝ}
    (hab : a ≤ b) (hq₁ : IntegrableOn q₁ (Icc a b))
    (heq : q₁ =ᵐ[volume.restrict (Icc a b)] q₂) :
    EqOn (slIVPSol q₁ lam a b y₀ v₀) (slIVPSol q₂ lam a b y₀ v₀) (Icc a b) :=
  (eqOn_of_isCaratheodorySLSolOn
    ((isCaratheodorySLSolOn_slIVPSol hab hq₁ lam y₀ v₀).congr heq
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (isCaratheodorySLSolOn_slIVPSol hab (hq₁.congr heq) lam y₀ v₀)
    (left_mem_Icc.mpr hab) (by simp) (by simp)).1

/-- Almost-everywhere congruence of `ODE.slIVPSolDeriv` on `Icc a b` under `q₁ =ᵐ q₂`. -/
theorem eqOn_slIVPSolDeriv_of_ae_eq {q₁ q₂ : ℝ → ℝ} {lam a b y₀ v₀ : ℝ}
    (hab : a ≤ b) (hq₁ : IntegrableOn q₁ (Icc a b))
    (heq : q₁ =ᵐ[volume.restrict (Icc a b)] q₂) :
    EqOn (slIVPSolDeriv q₁ lam a b y₀ v₀) (slIVPSolDeriv q₂ lam a b y₀ v₀) (Icc a b) :=
  (eqOn_of_isCaratheodorySLSolOn
    ((isCaratheodorySLSolOn_slIVPSol hab hq₁ lam y₀ v₀).congr heq
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (isCaratheodorySLSolOn_slIVPSol hab (hq₁.congr heq) lam y₀ v₀)
    (left_mem_Icc.mpr hab) (by simp) (by simp)).2

/-- Almost-everywhere congruence of `ODE.slPruferPhase` on `Icc a b` under `q₁ =ᵐ q₂`. -/
theorem eqOn_slPruferPhase_of_ae_eq {q₁ q₂ : ℝ → ℝ} {lam a b : ℝ}
    (hab : a ≤ b) (hq₁ : IntegrableOn q₁ (Icc a b))
    (heq : q₁ =ᵐ[volume.restrict (Icc a b)] q₂) :
    EqOn (slPruferPhase q₁ lam a b) (slPruferPhase q₂ lam a b) (Icc a b) := by
  have hq₂ : IntegrableOn q₂ (Icc a b) := hq₁.congr heq
  have hz : ∫ t in Icc a b, |q₁ t - q₂ t| = 0 := integral_abs_sub_eq_zero_of_ae_eq heq
  intro x hx
  have hbnd := abs_slPruferPhase_sub_le (lam₁ := lam) (lam₂ := lam) hq₁ hq₂ hx
  have hab_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  rw [sub_self, abs_zero, mul_zero, zero_add, hz, zero_mul] at hbnd
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [hab_nn]))

/-- Pointwise potential-spectral shift invariance of `ODE.slPruferPhase` on `Icc a b`. -/
theorem slPruferPhase_add_const_eq {q : ℝ → ℝ} {lam c a b x : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (hx : x ∈ Icc a b) :
    slPruferPhase (fun t ↦ q t + c) (lam + c) a b x = slPruferPhase q lam a b x := by
  have hq_c : IntegrableOn (fun t ↦ q t + c) (Icc a b) :=
    hq.add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  exact eqOn_slPruferPhase_of_eq_intervalIntegral hab hq
    (continuousOn_slPruferPhase hab hq_c (lam + c))
    (fun y hy ↦ by
      have hint := slPruferPhase_eq_intervalIntegral (lam := lam + c) hab hq_c hy
      simpa only [add_sub_add_right_eq_sub] using hint)
    hx

/-- **Existence and uniqueness of the `m`-th Dirichlet eigenvalue via Prüfer shooting**: for
`a < b`, `q ∈ L¹([a, b])`, and `1 ≤ m`, there exists a unique `lam : ℝ` such that
`slPruferPhase q lam a b b = m * π`. -/
theorem existsUnique_slPruferPhase_terminal_eq_nat_mul_pi {q : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hm : 1 ≤ m) :
    ∃! lam : ℝ, slPruferPhase q lam a b b = (m : ℝ) * Real.pi := by
  let f : ℝ → ℝ := fun lam ↦ slPruferPhase q lam a b b
  have hf_cont : Continuous f := continuous_slPruferPhase hq (right_mem_Icc.mpr hab.le)
  have hf_mono : StrictMono f := strictMono_slPruferPhase_terminal hab hq
  have hm_pos : 0 < (m : ℝ) * Real.pi :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))) Real.pi_pos
  obtain ⟨lam₁, hlam₁⟩ :=
    ((tendsto_slPruferPhase_atBot hab hq).eventually (Iio_mem_nhds hm_pos)).exists
  obtain ⟨lam₂, hlam₁₂, hlam₂⟩ :=
    ((eventually_ge_atTop lam₁).and
      ((tendsto_slPruferPhase_atTop hab hq).eventually_gt_atTop ((m : ℝ) * Real.pi))).exists
  obtain ⟨lam, _, hflam⟩ :=
    intermediate_value_Icc hlam₁₂ hf_cont.continuousOn ⟨hlam₁.le, hlam₂.le⟩
  exact ⟨lam, hflam, fun μ hμ ↦ hf_mono.injective (hμ.trans hflam.symm)⟩

/-- The `m`-th **Dirichlet Sturm–Liouville eigenvalue** `λ_m(q; a, b)` (`1 ≤ m`) of
`-y'' + q(x) y = λ y` on `[a, b]` (`a < b`, `q ∈ L¹([a, b])`), defined as the unique spectral
parameter `lam` satisfying `slPruferPhase q lam a b b = m * π` (defaulting to `0` outside valid
hypotheses). -/
@[expose] noncomputable def slDirichletEigenvalue (q : ℝ → ℝ) (a b : ℝ) (m : ℕ) : ℝ := by
  classical
  exact if h : a < b ∧ IntegrableOn q (Icc a b) ∧ 1 ≤ m then
    (existsUnique_slPruferPhase_terminal_eq_nat_mul_pi h.1 h.2.1 h.2.2).choose
  else 0

/-- Definitional unfolding of `ODE.slDirichletEigenvalue`. -/
theorem slDirichletEigenvalue_def (q : ℝ → ℝ) (a b : ℝ) (m : ℕ) :
    slDirichletEigenvalue q a b m = by
      classical
      exact if h : a < b ∧ IntegrableOn q (Icc a b) ∧ 1 ≤ m then
        (existsUnique_slPruferPhase_terminal_eq_nat_mul_pi h.1 h.2.1 h.2.2).choose
      else 0 := rfl

/-- Terminal Prüfer phase identity `θ(b; q, λ_m) = m * π` at `ODE.slDirichletEigenvalue`. -/
theorem slPruferPhase_slDirichletEigenvalue_terminal {q : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hm : 1 ≤ m) :
    slPruferPhase q (slDirichletEigenvalue q a b m) a b b = (m : ℝ) * Real.pi := by
  rw [slDirichletEigenvalue_def]; split_ifs with h
  · exact (existsUnique_slPruferPhase_terminal_eq_nat_mul_pi hab hq hm).choose_spec.1
  · exact absurd ⟨hab, hq, hm⟩ h

/-- Terminal Prüfer phase equality characterization of `ODE.slDirichletEigenvalue`. -/
theorem slPruferPhase_terminal_eq_nat_mul_pi_iff_eq_slDirichletEigenvalue
    {q : ℝ → ℝ} {a b : ℝ} {m : ℕ} {lam : ℝ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hm : 1 ≤ m) :
    slPruferPhase q lam a b b = (m : ℝ) * Real.pi ↔ lam = slDirichletEigenvalue q a b m := by
  rw [← slPruferPhase_slDirichletEigenvalue_terminal hab hq hm]
  exact (strictMono_slPruferPhase_terminal hab hq).injective.eq_iff

/-- Strict upper phase bound `θ(b; q, lam) < m * π` iff `lam < slDirichletEigenvalue q a b m`. -/
theorem slPruferPhase_terminal_lt_nat_mul_pi_iff_lt_slDirichletEigenvalue
    {q : ℝ → ℝ} {a b : ℝ} {m : ℕ} {lam : ℝ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hm : 1 ≤ m) :
    slPruferPhase q lam a b b < (m : ℝ) * Real.pi ↔ lam < slDirichletEigenvalue q a b m := by
  rw [← slPruferPhase_slDirichletEigenvalue_terminal hab hq hm]
  exact (strictMono_slPruferPhase_terminal hab hq).lt_iff_lt

/-- Strict lower phase bound `m * π < θ(b; q, lam)` iff `slDirichletEigenvalue q a b m < lam`. -/
theorem nat_mul_pi_lt_slPruferPhase_terminal_iff_slDirichletEigenvalue_lt
    {q : ℝ → ℝ} {a b : ℝ} {m : ℕ} {lam : ℝ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hm : 1 ≤ m) :
    (m : ℝ) * Real.pi < slPruferPhase q lam a b b ↔ slDirichletEigenvalue q a b m < lam := by
  rw [← slPruferPhase_slDirichletEigenvalue_terminal hab hq hm]
  exact (strictMono_slPruferPhase_terminal hab hq).lt_iff_lt

/-- Non-strict upper phase bound `θ(b; q, lam) ≤ m * π` iff
`lam ≤ slDirichletEigenvalue q a b m`. -/
theorem slPruferPhase_terminal_le_nat_mul_pi_iff_le_slDirichletEigenvalue
    {q : ℝ → ℝ} {a b : ℝ} {m : ℕ} {lam : ℝ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hm : 1 ≤ m) :
    slPruferPhase q lam a b b ≤ (m : ℝ) * Real.pi ↔ lam ≤ slDirichletEigenvalue q a b m := by
  rw [← slPruferPhase_slDirichletEigenvalue_terminal hab hq hm]
  exact (strictMono_slPruferPhase_terminal hab hq).le_iff_le

/-- Non-strict lower phase bound `m * π ≤ θ(b; q, lam)` iff
`slDirichletEigenvalue q a b m ≤ lam`. -/
theorem nat_mul_pi_le_slPruferPhase_terminal_iff_slDirichletEigenvalue_le
    {q : ℝ → ℝ} {a b : ℝ} {m : ℕ} {lam : ℝ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hm : 1 ≤ m) :
    (m : ℝ) * Real.pi ≤ slPruferPhase q lam a b b ↔ slDirichletEigenvalue q a b m ≤ lam := by
  rw [← slPruferPhase_slDirichletEigenvalue_terminal hab hq hm]
  exact (strictMono_slPruferPhase_terminal hab hq).le_iff_le

/-- Right-endpoint Dirichlet vanishing `S(b; q, λ_m) = 0` at `ODE.slDirichletEigenvalue`. -/
theorem slFundamentalS_slDirichletEigenvalue_terminal {q : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hm : 1 ≤ m) :
    slFundamentalS q (slDirichletEigenvalue q a b m) a b b = 0 :=
  (slFundamentalS_eq_zero_iff_exists_nat_mul_pi hq ⟨hab, le_rfl⟩).mpr
    ⟨m, hm, slPruferPhase_slDirichletEigenvalue_terminal hab hq hm⟩

/-- **Spectral characterization of Dirichlet boundary vanishing**: `S(b; q, lam) = 0` iff `lam` is
the `m`-th Dirichlet eigenvalue for some `1 ≤ m`. -/
theorem slFundamentalS_terminal_eq_zero_iff_exists_slDirichletEigenvalue
    {q : ℝ → ℝ} {a b lam : ℝ} (hab : a < b) (hq : IntegrableOn q (Icc a b)) :
    slFundamentalS q lam a b b = 0 ↔ ∃ m : ℕ, 1 ≤ m ∧ lam = slDirichletEigenvalue q a b m := by
  rw [slFundamentalS_eq_zero_iff_exists_nat_mul_pi hq ⟨hab, le_rfl⟩]
  exact exists_congr fun m ↦ and_congr_right fun hm ↦
    slPruferPhase_terminal_eq_nat_mul_pi_iff_eq_slDirichletEigenvalue hab hq hm

private lemma exists_mem_Icc_slFundamentalS_ne_zero {q : ℝ → ℝ} {lam a b c d : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hq : IntegrableOn q (Icc a b)) :
    ∃ x ∈ Icc c d, slFundamentalS q lam a b x ≠ 0 := by
  by_contra! hall
  have hS := isCaratheodorySLSolOn_slFundamentalS (hac.trans (hcd.le.trans hdb)) hq lam
  have hS_cd := hS.mono_Icc hac hcd.le hdb
  have hc_cd : c ∈ Icc c d := left_mem_Icc.mpr hcd.le
  have hd₁ := hS_cd.hasDerivWithinAt_left hc_cd
  have hd₂ : HasDerivWithinAt (slFundamentalS q lam a b) 0 (Icc c d) c :=
    (hasDerivWithinAt_const c (Icc c d) (0 : ℝ)).congr (fun x hx ↦ hall x hx) (hall c hc_cd)
  have hS'c : slFundamentalSDeriv q lam a b c = 0 := by
    have huniq := uniqueDiffOn_Icc hcd c hc_cd
    rw [← hd₁.derivWithin huniq, hd₂.derivWithin huniq]
  have hzero := eqOn_zero_of_isCaratheodorySLSolOn hS ⟨hac, hcd.le.trans hdb⟩ (hall c hc_cd) hS'c
  have h1 : slFundamentalSDeriv q lam a b a = 0 :=
    hzero.2 (left_mem_Icc.mpr (hac.trans (hcd.le.trans hdb)))
  simp at h1

/-- **Nodal oscillation characterization of `ODE.slDirichletEigenvalue`**: `lam` equals the `m`-th
Dirichlet eigenvalue iff `(q, lam)` admits a nontrivial Carathéodory Dirichlet solution on `[a, b]`
with exactly `m - 1` zeros in `(a, b)`. -/
theorem eq_slDirichletEigenvalue_iff_exists_dirichlet_ncard {q : ℝ → ℝ} {a b lam : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hm : 1 ≤ m) :
    lam = slDirichletEigenvalue q a b m ↔
      ∃ y y' : ℝ → ℝ, IsCaratheodorySLSolOn q lam a b y y' ∧ y a = 0 ∧ y b = 0 ∧
        (∃ x ∈ Icc a b, y x ≠ 0) ∧ {x ∈ Ioo a b | y x = 0}.ncard = m - 1 := by
  refine ⟨fun hlam ↦ ?_, fun ⟨y, y', hsol, hya, hyb, hne, hncard⟩ ↦ ?_⟩
  · subst hlam
    refine ⟨slFundamentalS q (slDirichletEigenvalue q a b m) a b,
      slFundamentalSDeriv q (slDirichletEigenvalue q a b m) a b,
      isCaratheodorySLSolOn_slFundamentalS hab.le hq _,
      slFundamentalS_initial _ _ _ _,
      slFundamentalS_slDirichletEigenvalue_terminal hab hq hm,
      exists_mem_Icc_slFundamentalS_ne_zero le_rfl hab le_rfl hq,
      ncard_setOf_mem_Ioo_slFundamentalS_eq_zero hab hq hm
        (slPruferPhase_slDirichletEigenvalue_terminal hab hq hm)⟩
  · have hy'a_ne : y' a ≠ 0 :=
      deriv_ne_zero_of_eq_zero_of_isCaratheodorySLSolOn hsol hne (left_mem_Icc.mpr hab.le) hya
    have hexp := (eq_linear_comb_slFundamental hsol).1
    have hy_eq : ∀ x ∈ Icc a b, y x = y' a * slFundamentalS q lam a b x := fun x hx ↦ by
      simpa only [hya, zero_mul, zero_add] using hexp x hx
    have hSb : slFundamentalS q lam a b b = 0 :=
      (mul_eq_zero.mp ((hy_eq b (right_mem_Icc.mpr hab.le)).symm.trans hyb)).resolve_left hy'a_ne
    obtain ⟨k, hk, rfl⟩ :=
      (slFundamentalS_terminal_eq_zero_iff_exists_slDirichletEigenvalue hab hq).mp hSb
    have hset : {x ∈ Ioo a b | y x = 0} =
        {x ∈ Ioo a b | slFundamentalS q (slDirichletEigenvalue q a b k) a b x = 0} := by
      ext x
      exact and_congr_right fun hx ↦ by
        rw [hy_eq x (Ioo_subset_Icc_self hx), mul_eq_zero_iff_left hy'a_ne]
    have hk_card : {x ∈ Ioo a b | y x = 0}.ncard = k - 1 := by
      rw [hset]
      exact ncard_setOf_mem_Ioo_slFundamentalS_eq_zero hab hq hk
        (slPruferPhase_slDirichletEigenvalue_terminal hab hq hk)
    have hmk : m = k := by omega
    rw [hmk]

/-- **Strict index ordering of Dirichlet eigenvalues**: `λ_{m₁} < λ_{m₂}` for `1 ≤ m₁ < m₂`. -/
theorem slDirichletEigenvalue_lt_slDirichletEigenvalue {q : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hlt : m₁ < m₂) :
    slDirichletEigenvalue q a b m₁ < slDirichletEigenvalue q a b m₂ := by
  have hm₂ : 1 ≤ m₂ := by omega
  rw [← slPruferPhase_terminal_lt_nat_mul_pi_iff_lt_slDirichletEigenvalue hab hq hm₂,
    slPruferPhase_slDirichletEigenvalue_terminal hab hq hm₁]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) Real.pi_pos

/-- Strict monotonicity of `m ↦ slDirichletEigenvalue q a b m` on `Ici 1`. -/
theorem strictMonoOn_slDirichletEigenvalue {q : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) :
    StrictMonoOn (slDirichletEigenvalue q a b) (Ici 1) :=
  fun _ hm₁ _ _ hlt ↦ slDirichletEigenvalue_lt_slDirichletEigenvalue hab hq hm₁ hlt

/-- **Potential comparison for Dirichlet eigenvalues**: if `q₁ ≤ᵐ q₂` on `Icc a b`, then
`slDirichletEigenvalue q₁ a b m ≤ slDirichletEigenvalue q₂ a b m`. -/
theorem slDirichletEigenvalue_mono_ae {q₁ q₂ : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hq₁ : IntegrableOn q₁ (Icc a b)) (hq₂ : IntegrableOn q₂ (Icc a b))
    (hm : 1 ≤ m) (hle : q₁ ≤ᵐ[volume.restrict (Icc a b)] q₂) :
    slDirichletEigenvalue q₁ a b m ≤ slDirichletEigenvalue q₂ a b m := by
  rw [← nat_mul_pi_le_slPruferPhase_terminal_iff_slDirichletEigenvalue_le hab hq₁ hm,
    ← slPruferPhase_slDirichletEigenvalue_terminal hab hq₂ hm]
  exact slPruferPhase_le_slPruferPhase hq₂ hq₁ hle le_rfl (right_mem_Icc.mpr hab.le)

/-- **Unconditional almost-everywhere congruence of `ODE.slDirichletEigenvalue`** on `Icc a b`. -/
theorem slDirichletEigenvalue_congr_ae {q₁ q₂ : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (heq : q₁ =ᵐ[volume.restrict (Icc a b)] q₂) :
    slDirichletEigenvalue q₁ a b m = slDirichletEigenvalue q₂ a b m := by
  classical
  by_cases h₁ : a < b ∧ IntegrableOn q₁ (Icc a b) ∧ 1 ≤ m
  · have hq₂ : IntegrableOn q₂ (Icc a b) := h₁.2.1.congr heq
    exact le_antisymm
      (slDirichletEigenvalue_mono_ae h₁.1 h₁.2.1 hq₂ h₁.2.2 heq.le)
      (slDirichletEigenvalue_mono_ae h₁.1 hq₂ h₁.2.1 h₁.2.2 heq.symm.le)
  · have h₂ : ¬ (a < b ∧ IntegrableOn q₂ (Icc a b) ∧ 1 ≤ m) := fun h ↦
      h₁ ⟨h.1, h.2.1.congr heq.symm, h.2.2⟩
    rw [slDirichletEigenvalue_def, dite_eq_right_iff.mpr (fun h ↦ absurd h h₁),
      slDirichletEigenvalue_def, dite_eq_right_iff.mpr (fun h ↦ absurd h h₂)]

/-- **Additive potential-shift law**: `λ_m(q + c) = λ_m(q) + c`. -/
theorem slDirichletEigenvalue_add_const {q : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hm : 1 ≤ m) (c : ℝ) :
    slDirichletEigenvalue (fun x ↦ q x + c) a b m = slDirichletEigenvalue q a b m + c := by
  have hq_c : IntegrableOn (fun x ↦ q x + c) (Icc a b) :=
    hq.add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  symm
  rw [← slPruferPhase_terminal_eq_nat_mul_pi_iff_eq_slDirichletEigenvalue hab hq_c hm,
    slPruferPhase_add_const, slPruferPhase_slDirichletEigenvalue_terminal hab hq hm]

/-- **Constant-potential Dirichlet eigenvalue closed form**:
`λ_m(c; a, b) = c + (m * π / (b - a)) ^ 2`. -/
theorem slDirichletEigenvalue_const {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (c : ℝ) :
    slDirichletEigenvalue (fun _ ↦ c) a b m = c + ((m : ℝ) * Real.pi / (b - a)) ^ 2 :=
  ((slPruferPhase_terminal_eq_nat_mul_pi_iff_eq_slDirichletEigenvalue hab
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) hm).mp
    (slPruferPhase_const_eigenvalue_terminal hab hm)).symm

/-- **Zero-potential Dirichlet eigenvalue closed form**: `λ_m(0; a, b) = (m * π / (b - a)) ^ 2`. -/
theorem slDirichletEigenvalue_zero {a b : ℝ} {m : ℕ} (hab : a < b) (hm : 1 ≤ m) :
    slDirichletEigenvalue 0 a b m = ((m : ℝ) * Real.pi / (b - a)) ^ 2 := by
  simpa only [Pi.zero_def, zero_add] using slDirichletEigenvalue_const hab hm 0

end DirichletEigenvalues

/-! ### 2. Normalized Dirichlet Eigenfunctions -/

section NormalizedEigenfunctions

private lemma setIntegral_slFundamentalS_sq_pos {q : ℝ → ℝ} {lam a b c d : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hq : IntegrableOn q (Icc a b)) :
    0 < ∫ x in Icc c d, (slFundamentalS q lam a b x) ^ 2 := by
  have hab : a ≤ b := hac.trans (hcd.le.trans hdb)
  let g : ℝ → ℝ := fun x ↦ (slFundamentalS q lam a b x) ^ 2
  have hg_cont : ContinuousOn g (Icc c d) :=
    ((isCaratheodorySLSolOn_slFundamentalS hab hq lam).continuousOn_left.mono
      (Icc_subset_Icc hac hdb)).pow 2
  have hg_iv : IntervalIntegrable g volume c d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcd.le).mpr hg_cont.integrableOn_Icc
  obtain ⟨x₀, hx₀_cd, hx₀_ne⟩ := exists_mem_Icc_slFundamentalS_ne_zero hac hcd hdb hq
  have hg_pos₀ : 0 < g x₀ := sq_pos_of_ne_zero hx₀_ne
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp (hg_cont x₀ hx₀_cd) (g x₀ / 2)
    (half_pos hg_pos₀)
  have hex_sub : ∃ c₁ d₁ : ℝ, c ≤ c₁ ∧ c₁ < d₁ ∧ d₁ ≤ d ∧ ∀ x ∈ Icc c₁ d₁, 0 < g x := by
    by_cases hx₀d : x₀ < d
    · let d₁ := min d (x₀ + δ / 2)
      refine ⟨x₀, d₁, hx₀_cd.1, lt_min hx₀d (by linarith), min_le_left _ _, fun x hx ↦ ?_⟩
      have hx_cd : x ∈ Icc c d := ⟨hx₀_cd.1.trans hx.1, hx.2.trans (min_le_left _ _)⟩
      have hdist : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        linarith [hx.2.trans (min_le_right d (x₀ + δ / 2))]
      have hclose := hδ_ball hx_cd hdist
      rw [Real.dist_eq] at hclose
      linarith [(abs_lt.mp hclose).1]
    · have hx₀_eq : x₀ = d := le_antisymm hx₀_cd.2 (not_lt.mp hx₀d)
      let c₁ := max c (d - δ / 2)
      refine ⟨c₁, d, le_max_left _ _, max_lt hcd (by linarith), le_rfl, fun x hx ↦ ?_⟩
      have hx_cd : x ∈ Icc c d := ⟨(le_max_left _ _).trans hx.1, hx.2⟩
      have hdist : dist x x₀ < δ := by
        rw [hx₀_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
        linarith [(le_max_right c (d - δ / 2)).trans hx.1]
      have hclose := hδ_ball hx_cd hdist
      rw [Real.dist_eq] at hclose
      linarith [(abs_lt.mp hclose).1]
  obtain ⟨c₁, d₁, hcc₁, hc₁d₁, hd₁d, hpos_sub⟩ := hex_sub
  have hint_sub : 0 < ∫ x in c₁..d₁, g x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (hg_iv.mono_set (uIcc_of_le hc₁d₁.le ▸ uIcc_of_le hcd.le ▸ Icc_subset_Icc hcc₁ hd₁d))
      (fun x hx ↦ hpos_sub x (Ioo_subset_Icc_self hx)) hc₁d₁
  have hint_cd : (∫ x in c₁..d₁, g x) ≤ ∫ x in c..d, g x :=
    intervalIntegral.integral_mono_interval hcc₁ hc₁d₁.le hd₁d
      (Eventually.of_forall fun x ↦ sq_nonneg _) hg_iv
  rw [intervalIntegral.integral_of_le hcd.le, ← integral_Icc_eq_integral_Ioc] at hint_cd
  exact hint_sub.trans_le hint_cd

/-- $L^2([a, b])$-normalization factor `√(∫ x in Icc a b, S(x; q, λ_m)^2)` of the `m`-th Dirichlet
eigenmode. -/
@[expose] noncomputable def slDirichletNorm (q : ℝ → ℝ) (a b : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt (∫ x in Icc a b, (slFundamentalS q (slDirichletEigenvalue q a b m) a b x) ^ 2)

/-- Definitional unfolding of `ODE.slDirichletNorm`. -/
theorem slDirichletNorm_def (q : ℝ → ℝ) (a b : ℝ) (m : ℕ) :
    slDirichletNorm q a b m =
      Real.sqrt (∫ x in Icc a b, (slFundamentalS q (slDirichletEigenvalue q a b m) a b x) ^ 2) :=
  rfl

/-- Strict positivity `0 < slDirichletNorm q a b m` whenever `a < b` and `q ∈ L¹([a, b])`. -/
theorem slDirichletNorm_pos {q : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) :
    0 < slDirichletNorm q a b m := by
  rw [slDirichletNorm_def]
  exact Real.sqrt_pos.mpr (setIntegral_slFundamentalS_sq_pos le_rfl hab le_rfl hq)

/-- Canonical $L^2$-normalized `m`-th **Dirichlet eigenfunction** `φ_m = S(·; q, λ_m) / N_m` with
`φ_m(a) = 0` and `φ_m'(a) > 0`. -/
@[expose] noncomputable def slDirichletEigenfun (q : ℝ → ℝ) (a b : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  slFundamentalS q (slDirichletEigenvalue q a b m) a b x / slDirichletNorm q a b m

/-- Derivative component `φ_m' = S'(·; q, λ_m) / N_m` of `ODE.slDirichletEigenfun`. -/
@[expose] noncomputable def slDirichletEigenfunDeriv (q : ℝ → ℝ) (a b : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  slFundamentalSDeriv q (slDirichletEigenvalue q a b m) a b x / slDirichletNorm q a b m

/-- Definitional unfolding of `ODE.slDirichletEigenfun`. -/
theorem slDirichletEigenfun_def (q : ℝ → ℝ) (a b : ℝ) (m : ℕ) (x : ℝ) :
    slDirichletEigenfun q a b m x =
      slFundamentalS q (slDirichletEigenvalue q a b m) a b x / slDirichletNorm q a b m := rfl

/-- Definitional unfolding of `ODE.slDirichletEigenfunDeriv`. -/
theorem slDirichletEigenfunDeriv_def (q : ℝ → ℝ) (a b : ℝ) (m : ℕ) (x : ℝ) :
    slDirichletEigenfunDeriv q a b m x =
      slFundamentalSDeriv q (slDirichletEigenvalue q a b m) a b x / slDirichletNorm q a b m := rfl

/-- `(slDirichletEigenfun, slDirichletEigenfunDeriv)` solves `-y'' + q(x) y = λ_m y` on `[a, b]`. -/
theorem isCaratheodorySLSolOn_slDirichletEigenfun {q : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) :
    IsCaratheodorySLSolOn q (slDirichletEigenvalue q a b m) a b
      (slDirichletEigenfun q a b m) (slDirichletEigenfunDeriv q a b m) :=
  ((isCaratheodorySLSolOn_slFundamentalS hab.le hq _).const_mul
    (slDirichletNorm q a b m)⁻¹).congr EventuallyEq.rfl
    (fun x _ ↦ by rw [slDirichletEigenfun_def, div_eq_inv_mul])
    (fun x _ ↦ by rw [slDirichletEigenfunDeriv_def, div_eq_inv_mul])

/-- Continuity of `ODE.slDirichletEigenfun` on `Icc a b`. -/
theorem continuousOn_slDirichletEigenfun {q : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) :
    ContinuousOn (slDirichletEigenfun q a b m) (Icc a b) :=
  (isCaratheodorySLSolOn_slDirichletEigenfun hab hq).continuousOn_left

/-- Continuity of `ODE.slDirichletEigenfunDeriv` on `Icc a b`. -/
theorem continuousOn_slDirichletEigenfunDeriv {q : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) :
    ContinuousOn (slDirichletEigenfunDeriv q a b m) (Icc a b) :=
  (isCaratheodorySLSolOn_slDirichletEigenfun hab hq).continuousOn_right

@[simp, grind =]
theorem slDirichletEigenfun_left (q : ℝ → ℝ) (a b : ℝ) (m : ℕ) :
    slDirichletEigenfun q a b m a = 0 := by
  simp [slDirichletEigenfun_def]

/-- Right-endpoint Dirichlet boundary condition `φ_m(b) = 0` (`1 ≤ m`). -/
theorem slDirichletEigenfun_right {q : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hm : 1 ≤ m) :
    slDirichletEigenfun q a b m b = 0 := by
  rw [slDirichletEigenfun_def, slFundamentalS_slDirichletEigenvalue_terminal hab hq hm, zero_div]

/-- Strict positivity `0 < φ_m'(a)` at the left endpoint. -/
theorem slDirichletEigenfunDeriv_left_pos {q : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) :
    0 < slDirichletEigenfunDeriv q a b m a := by
  rw [slDirichletEigenfunDeriv_def, slFundamentalSDeriv_initial]
  exact div_pos zero_lt_one (slDirichletNorm_pos hab hq)

private lemma setIntegral_slDirichletEigenfun_sq_eq_div
    (q : ℝ → ℝ) (a b : ℝ) (m : ℕ) (S : Set ℝ) :
    ∫ x in S, (slDirichletEigenfun q a b m x) ^ 2 =
      (∫ x in S, (slFundamentalS q (slDirichletEigenvalue q a b m) a b x) ^ 2) /
        (slDirichletNorm q a b m) ^ 2 := by
  have hrew : (fun x ↦ (slDirichletEigenfun q a b m x) ^ 2) =
      fun x ↦ (slFundamentalS q (slDirichletEigenvalue q a b m) a b x) ^ 2 /
        (slDirichletNorm q a b m) ^ 2 := by
    ext x; rw [slDirichletEigenfun_def, div_pow]
  rw [hrew, integral_div]

/-- **Unit $L^2([a, b])$ norm** of `ODE.slDirichletEigenfun` as a set integral over `Icc a b`. -/
theorem setIntegral_slDirichletEigenfun_sq {q : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) :
    ∫ x in Icc a b, (slDirichletEigenfun q a b m x) ^ 2 = 1 := by
  have hnorm_pos := slDirichletNorm_pos (m := m) hab hq
  have hint_nn : 0 ≤ ∫ x in Icc a b,
      (slFundamentalS q (slDirichletEigenvalue q a b m) a b x) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [setIntegral_slDirichletEigenfun_sq_eq_div]
  have hsq : (slDirichletNorm q a b m) ^ 2 =
      ∫ x in Icc a b, (slFundamentalS q (slDirichletEigenvalue q a b m) a b x) ^ 2 := by
    rw [slDirichletNorm_def, Real.sq_sqrt hint_nn]
  rw [← hsq]
  exact div_self (pow_ne_zero 2 hnorm_pos.ne')

/-- **Unit $L^2([a, b])$ norm** of `ODE.slDirichletEigenfun` as an interval integral on `a..b`. -/
theorem intervalIntegral_slDirichletEigenfun_sq {q : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) :
    ∫ x in a..b, (slDirichletEigenfun q a b m x) ^ 2 = 1 := by
  rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
    setIntegral_slDirichletEigenfun_sq hab hq]

/-- **$L^2([a, b])$ orthogonality of distinct Dirichlet eigenfunctions** (`1 ≤ m₁, m₂`,
`m₁ ≠ m₂`). -/
theorem setIntegral_slDirichletEigenfun_mul_eq_zero_of_ne {q : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hne : m₁ ≠ m₂) :
    ∫ x in Icc a b, slDirichletEigenfun q a b m₁ x * slDirichletEigenfun q a b m₂ x = 0 := by
  have hsol₁ := isCaratheodorySLSolOn_slDirichletEigenfun (m := m₁) hab hq
  have hsol₂ := isCaratheodorySLSolOn_slDirichletEigenfun (m := m₂) hab hq
  have hgl := green_lagrange_wronskian hsol₁ hsol₂
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  rw [slDirichletEigenfun_left, slDirichletEigenfun_left,
    slDirichletEigenfun_right hab hq hm₁, slDirichletEigenfun_right hab hq hm₂] at hgl
  simp only [zero_mul, mul_zero, sub_self] at hgl
  have hrew : (∫ t in a..b,
      (-(slDirichletEigenvalue q a b m₂ - slDirichletEigenvalue q a b m₁)) *
        slDirichletEigenfun q a b m₁ t * slDirichletEigenfun q a b m₂ t) =
      (-(slDirichletEigenvalue q a b m₂ - slDirichletEigenvalue q a b m₁)) *
        ∫ x in Icc a b, slDirichletEigenfun q a b m₁ x * slDirichletEigenfun q a b m₂ x := by
    simp only [mul_assoc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab.le,
      ← integral_Icc_eq_integral_Ioc]
  have hgl' : 0 = (-(slDirichletEigenvalue q a b m₂ - slDirichletEigenvalue q a b m₁)) *
      ∫ x in Icc a b, slDirichletEigenfun q a b m₁ x * slDirichletEigenfun q a b m₂ x := by
    simpa only [zero_sub, hrew] using hgl
  have hlam_ne : slDirichletEigenvalue q a b m₁ ≠ slDirichletEigenvalue q a b m₂ := fun heq ↦
    hne ((strictMonoOn_slDirichletEigenvalue hab hq).injOn hm₁ hm₂ heq)
  have hcoeff_ne : -(slDirichletEigenvalue q a b m₂ - slDirichletEigenvalue q a b m₁) ≠ 0 :=
    neg_ne_zero.mpr (sub_ne_zero.mpr hlam_ne.symm)
  exact (mul_eq_zero.mp hgl'.symm).resolve_left hcoeff_ne

/-- **One-dimensional Dirichlet initial-data proportionality**: every Carathéodory solution
`(y, y')` at `λ_m` with `y a = 0` equals `(y' a * N_m) * φ_m` on `Icc a b`. -/
theorem eqOn_const_mul_slDirichletEigenfun_of_initial_zero {q y y' : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hsol : IsCaratheodorySLSolOn q (slDirichletEigenvalue q a b m) a b y y')
    (hya : y a = 0) :
    EqOn y (fun x ↦ (y' a * slDirichletNorm q a b m) * slDirichletEigenfun q a b m x)
      (Icc a b) := by
  have hnorm_ne := (slDirichletNorm_pos (m := m) hab hsol.integrableOn_potential).ne'
  intro x hx
  have hexp := (eq_linear_comb_slFundamental hsol).1 x hx
  rw [hya, zero_mul, zero_add] at hexp
  dsimp only
  rw [hexp, slDirichletEigenfun_def]
  field_simp [hnorm_ne]

/-- **Canonical normalized eigenfunction uniqueness**: any Carathéodory solution `(y, y')` at `λ_m`
with `y a = 0`, `0 < y' a`, and `∫ x in Icc a b, (y x)^2 = 1` agrees with `ODE.slDirichletEigenfun`
on `Icc a b`. -/
theorem eqOn_slDirichletEigenfun_of_normalized {q y y' : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hsol : IsCaratheodorySLSolOn q (slDirichletEigenvalue q a b m) a b y y')
    (hya : y a = 0) (hy'a : 0 < y' a) (hnorm : ∫ x in Icc a b, (y x) ^ 2 = 1) :
    EqOn y (slDirichletEigenfun q a b m) (Icc a b) := by
  have hq := hsol.integrableOn_potential
  let c : ℝ := y' a * slDirichletNorm q a b m
  have hc_pos : 0 < c := mul_pos hy'a (slDirichletNorm_pos hab hq)
  have hprop := eqOn_const_mul_slDirichletEigenfun_of_initial_zero hab hsol hya
  have hsq_eq : ∫ x in Icc a b, (y x) ^ 2 =
      c ^ 2 * ∫ x in Icc a b, (slDirichletEigenfun q a b m x) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    rw [hprop hx, mul_pow]
  rw [hnorm, setIntegral_slDirichletEigenfun_sq hab hq, mul_one] at hsq_eq
  have hc_eq : c = 1 := by
    nlinarith [hsq_eq, hc_pos]
  intro x hx
  simpa only [c, hc_eq, one_mul] using hprop hx

private lemma slDirichletNorm_congr_ae {q₁ q₂ : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a ≤ b) (hq₁ : IntegrableOn q₁ (Icc a b))
    (heq : q₁ =ᵐ[volume.restrict (Icc a b)] q₂) :
    slDirichletNorm q₁ a b m = slDirichletNorm q₂ a b m := by
  rw [slDirichletNorm_def, slDirichletNorm_def, slDirichletEigenvalue_congr_ae heq]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  rw [slFundamentalS_def, slFundamentalS_def, eqOn_slIVPSol_of_ae_eq hab hq₁ heq hx]

/-- Almost-everywhere congruence of `ODE.slDirichletEigenfun` on `Icc a b` under `q₁ =ᵐ q₂`. -/
theorem eqOn_slDirichletEigenfun_of_ae_eq {q₁ q₂ : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a ≤ b) (hq₁ : IntegrableOn q₁ (Icc a b))
    (heq : q₁ =ᵐ[volume.restrict (Icc a b)] q₂) :
    EqOn (slDirichletEigenfun q₁ a b m) (slDirichletEigenfun q₂ a b m) (Icc a b) := by
  intro x hx
  rw [slDirichletEigenfun_def, slDirichletEigenfun_def, slDirichletEigenvalue_congr_ae heq,
    slDirichletNorm_congr_ae hab hq₁ heq, slFundamentalS_def, slFundamentalS_def,
    eqOn_slIVPSol_of_ae_eq hab hq₁ heq hx]

/-- Almost-everywhere congruence of `ODE.slDirichletEigenfunDeriv` on `Icc a b` under `q₁ =ᵐ q₂`. -/
theorem eqOn_slDirichletEigenfunDeriv_of_ae_eq {q₁ q₂ : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a ≤ b) (hq₁ : IntegrableOn q₁ (Icc a b))
    (heq : q₁ =ᵐ[volume.restrict (Icc a b)] q₂) :
    EqOn (slDirichletEigenfunDeriv q₁ a b m) (slDirichletEigenfunDeriv q₂ a b m) (Icc a b) := by
  intro x hx
  rw [slDirichletEigenfunDeriv_def, slDirichletEigenfunDeriv_def,
    slDirichletEigenvalue_congr_ae heq, slDirichletNorm_congr_ae hab hq₁ heq,
    slFundamentalSDeriv_def, slFundamentalSDeriv_def, eqOn_slIVPSolDeriv_of_ae_eq hab hq₁ heq hx]

/-- Additive potential-shift invariance of `ODE.slDirichletEigenfun` on `Icc a b`. -/
theorem eqOn_slDirichletEigenfun_add_const {q : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hm : 1 ≤ m) (c : ℝ) :
    EqOn (slDirichletEigenfun (fun x ↦ q x + c) a b m)
      (slDirichletEigenfun q a b m) (Icc a b) := by
  intro x _
  rw [slDirichletEigenfun_def, slDirichletEigenfun_def, slDirichletNorm_def, slDirichletNorm_def,
    slDirichletEigenvalue_add_const hab hq hm c, slFundamentalS_add_const]

/-- Additive potential-shift invariance of `ODE.slDirichletEigenfunDeriv` on `Icc a b`. -/
theorem eqOn_slDirichletEigenfunDeriv_add_const {q : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hm : 1 ≤ m) (c : ℝ) :
    EqOn (slDirichletEigenfunDeriv (fun x ↦ q x + c) a b m)
      (slDirichletEigenfunDeriv q a b m) (Icc a b) := by
  intro x _
  rw [slDirichletEigenfunDeriv_def, slDirichletEigenfunDeriv_def, slDirichletNorm_def,
    slDirichletNorm_def, slDirichletEigenvalue_add_const hab hq hm c,
    slFundamentalS_add_const, slFundamentalSDeriv_add_const]

/-- **Constant-potential normalized Dirichlet eigenfunction closed form**: for `a < b`, `1 ≤ m`,
and `x ∈ Icc a b`, `φ_m(x; c) = √(2 / (b - a)) * sin(m * π * (x - a) / (b - a))`. -/
theorem slDirichletEigenfun_const_eq {a b x : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (c : ℝ) (hx : x ∈ Icc a b) :
    slDirichletEigenfun (fun _ ↦ c) a b m x =
      Real.sqrt (2 / (b - a)) * Real.sin ((m : ℝ) * Real.pi * (x - a) / (b - a)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let ω : ℝ := (m : ℝ) * Real.pi / (b - a)
  have hω : 0 < ω := div_pos (mul_pos hm_pos Real.pi_pos) hba
  let A : ℝ := Real.sqrt (2 / (b - a))
  have hA : 0 < A := Real.sqrt_pos.mpr (div_pos two_pos hba)
  let y : ℝ → ℝ := fun t ↦ A * Real.sin (ω * (t - a))
  let y' : ℝ → ℝ := fun t ↦ A * ω * Real.cos (ω * (t - a))
  have hsol : IsCaratheodorySLSolOn (fun _ ↦ c)
      (slDirichletEigenvalue (fun _ ↦ c) a b m) a b y y' := by
    rw [slDirichletEigenvalue_const hab hm c]
    have hS := (isCaratheodorySLSolOn_slFundamentalS (q := fun _ ↦ c) hab.le
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) (c + ω ^ 2)).const_mul (A * ω)
    refine hS.congr EventuallyEq.rfl (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · dsimp only [y]
      rw [slFundamentalS_const_eq_sin_div hab.le hω ht]
      field_simp [hω.ne']
    · dsimp only [y']
      rw [slFundamentalSDeriv_const_eq_cos hab.le hω ht]
  have hint : ∫ t in Icc a b, (y t) ^ 2 = 1 := by
    let F : ℝ → ℝ := fun t ↦ (t - a) / 2 - Real.sin (2 * ω * (t - a)) / (4 * ω)
    have hdF : ∀ t : ℝ, HasDerivAt F (Real.sin (ω * (t - a)) ^ 2) t := fun t ↦ by
      have hlin₁ : HasDerivAt (fun s ↦ (s - a) / 2) (1 / 2) t := by
        simpa only [sub_zero] using ((hasDerivAt_id' t).sub_const a).div_const 2
      have hlin₂ : HasDerivAt (fun s ↦ 2 * ω * (s - a)) (2 * ω) t := by
        simpa only [sub_zero, mul_one] using ((hasDerivAt_id' t).sub_const a).const_mul (2 * ω)
      refine (hlin₁.sub (hlin₂.sin.div_const (4 * ω))).congr_deriv ?_
      have hcos2 : Real.cos (2 * ω * (t - a)) = 1 - 2 * Real.sin (ω * (t - a)) ^ 2 := by
        rw [show 2 * ω * (t - a) = 2 * (ω * (t - a)) by ring, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (ω * (t - a))]
      rw [hcos2]; field_simp [hω.ne']; ring
    have hsin_iv : IntervalIntegrable (fun t ↦ Real.sin (ω * (t - a)) ^ 2) volume a b :=
      ((Real.continuous_sin.comp (continuous_const.mul
        (continuous_id'.sub continuous_const))).pow 2).intervalIntegrable a b
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hdF t) hsin_iv
    have hFa : F a = 0 := by simp [F]
    have hFb : F b = (b - a) / 2 := by
      have harg : 2 * ω * (b - a) = ((2 * (m : ℤ) : ℤ) : ℝ) * Real.pi := by
        dsimp [ω]; rw [mul_assoc, div_mul_cancel₀ _ hba.ne']; push_cast; ring
      dsimp [F]; rw [harg, Real.sin_int_mul_pi, zero_div, sub_zero]
    have hrew : (fun t ↦ (y t) ^ 2) = fun t ↦ A ^ 2 * Real.sin (ω * (t - a)) ^ 2 := by
      ext t; dsimp [y]; ring
    rw [hrew, integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab.le, hftc, hFa, hFb, sub_zero]
    dsimp [A]; rw [Real.sq_sqrt (div_nonneg zero_le_two hba.le)]
    field_simp [hba.ne']
  have heq := eqOn_slDirichletEigenfun_of_normalized hab hsol
    (by simp [y]) (by simpa [y'] using mul_pos hA hω) hint hx
  rw [← heq]
  dsimp [y, A, ω]; rw [div_mul_eq_mul_div]

end NormalizedEigenfunctions

/-! ### 3. Interior Nodes and Inverse Nodal Surjectivity -/

section InteriorNodes

/-- **Existence and uniqueness of the `i`-th interior Dirichlet node** (`1 ≤ i < m`): there exists
a unique `x ∈ Ioo a b` with `slPruferPhase q (slDirichletEigenvalue q a b m) a b x = i * π`. -/
theorem existsUnique_mem_Ioo_slDirichletNode {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    ∃! x, x ∈ Ioo a b ∧
      slPruferPhase q (slDirichletEigenvalue q a b m) a b x = (i : ℝ) * Real.pi := by
  have hm : 1 ≤ m := by omega
  refine (existsUnique_mem_Ioo_slPruferPhase_eq_nat_mul_pi_iff hab hq hi).mpr ?_
  rw [slPruferPhase_slDirichletEigenvalue_terminal hab hq hm]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr him) Real.pi_pos

/-- The `i`-th **interior nodal point** `T_{i, m}(q; a, b) ∈ (a, b)` (`1 ≤ i < m`) of the `m`-th
Dirichlet eigenmode on `[a, b]`, defined as the unique point in `(a, b)` where the Prüfer phase at
`λ_m` equals `i * π` (defaulting to `a` outside valid hypotheses). -/
@[expose] noncomputable def slDirichletNode (q : ℝ → ℝ) (a b : ℝ) (i m : ℕ) : ℝ := by
  classical
  exact if h : a < b ∧ IntegrableOn q (Icc a b) ∧ 1 ≤ i ∧ i < m then
    (existsUnique_mem_Ioo_slDirichletNode h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else a

/-- Definitional unfolding of `ODE.slDirichletNode`. -/
theorem slDirichletNode_def (q : ℝ → ℝ) (a b : ℝ) (i m : ℕ) :
    slDirichletNode q a b i m = by
      classical
      exact if h : a < b ∧ IntegrableOn q (Icc a b) ∧ 1 ≤ i ∧ i < m then
        (existsUnique_mem_Ioo_slDirichletNode h.1 h.2.1 h.2.2.1 h.2.2.2).choose
      else a := rfl

/-- Membership `slDirichletNode q a b i m ∈ Ioo a b` for `a < b`, `q ∈ L¹([a, b])`, `1 ≤ i < m`. -/
theorem slDirichletNode_mem_Ioo {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    slDirichletNode q a b i m ∈ Ioo a b := by
  rw [slDirichletNode_def]; split_ifs with h
  · exact (existsUnique_mem_Ioo_slDirichletNode hab hq hi him).choose_spec.1.1
  · exact absurd ⟨hab, hq, hi, him⟩ h

/-- Strict lower endpoint bound `a < slDirichletNode q a b i m`. -/
theorem lt_slDirichletNode {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    a < slDirichletNode q a b i m :=
  (slDirichletNode_mem_Ioo hab hq hi him).1

/-- Strict upper endpoint bound `slDirichletNode q a b i m < b`. -/
theorem slDirichletNode_lt {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    slDirichletNode q a b i m < b :=
  (slDirichletNode_mem_Ioo hab hq hi him).2

/-- Prüfer phase value `θ(T_{i, m}; q, λ_m) = i * π` at `ODE.slDirichletNode`. -/
theorem slPruferPhase_slDirichletNode {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    slPruferPhase q (slDirichletEigenvalue q a b m) a b (slDirichletNode q a b i m) =
      (i : ℝ) * Real.pi := by
  rw [slDirichletNode_def]; split_ifs with h
  · exact (existsUnique_mem_Ioo_slDirichletNode hab hq hi him).choose_spec.1.2
  · exact absurd ⟨hab, hq, hi, him⟩ h

/-- Unique interior `i * π` phase crossing characterization of `ODE.slDirichletNode`. -/
theorem mem_Ioo_and_slPruferPhase_eq_iff_eq_slDirichletNode {q : ℝ → ℝ} {a b x : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    x ∈ Ioo a b ∧ slPruferPhase q (slDirichletEigenvalue q a b m) a b x = (i : ℝ) * Real.pi ↔
      x = slDirichletNode q a b i m :=
  ⟨fun hx ↦ (existsUnique_mem_Ioo_slDirichletNode hab hq hi him).unique hx
      ⟨slDirichletNode_mem_Ioo hab hq hi him, slPruferPhase_slDirichletNode hab hq hi him⟩,
    fun h ↦ h ▸ ⟨slDirichletNode_mem_Ioo hab hq hi him,
      slPruferPhase_slDirichletNode hab hq hi him⟩⟩

/-- **Left phase-order characterization**: for `x ∈ Icc a b`, `x < T_{i, m}` iff
`θ(x; q, λ_m) < i * π`. -/
theorem lt_slDirichletNode_iff_slPruferPhase_lt {q : ℝ → ℝ} {a b x : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) (hx : x ∈ Icc a b) :
    x < slDirichletNode q a b i m ↔
      slPruferPhase q (slDirichletEigenvalue q a b m) a b x < (i : ℝ) * Real.pi := by
  have ht_ab : slDirichletNode q a b i m ∈ Icc a b :=
    Ioo_subset_Icc_self (slDirichletNode_mem_Ioo hab hq hi him)
  have hθt := slPruferPhase_slDirichletNode hab hq hi him
  refine ⟨fun hlt ↦ slPruferPhase_lt_of_eq_nat_mul_pi hq ht_ab hθt ⟨hx.1, hlt⟩, fun hθ_lt ↦ ?_⟩
  rcases lt_trichotomy x (slDirichletNode q a b i m) with hlt | rfl | hgt
  · exact hlt
  · exact absurd hθt hθ_lt.ne
  · exact absurd (slPruferPhase_gt_of_eq_nat_mul_pi hq ht_ab hθt ⟨hgt, hx.2⟩) hθ_lt.not_gt

/-- **Right phase-order characterization**: for `x ∈ Icc a b`, `T_{i, m} < x` iff
`i * π < θ(x; q, λ_m)`. -/
theorem slDirichletNode_lt_iff_lt_slPruferPhase {q : ℝ → ℝ} {a b x : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) (hx : x ∈ Icc a b) :
    slDirichletNode q a b i m < x ↔
      (i : ℝ) * Real.pi < slPruferPhase q (slDirichletEigenvalue q a b m) a b x := by
  have ht_ab : slDirichletNode q a b i m ∈ Icc a b :=
    Ioo_subset_Icc_self (slDirichletNode_mem_Ioo hab hq hi him)
  have hθt := slPruferPhase_slDirichletNode hab hq hi him
  refine ⟨fun hgt ↦ slPruferPhase_gt_of_eq_nat_mul_pi hq ht_ab hθt ⟨hgt, hx.2⟩, fun hθ_gt ↦ ?_⟩
  rcases lt_trichotomy x (slDirichletNode q a b i m) with hlt | rfl | hgt
  · exact absurd (slPruferPhase_lt_of_eq_nat_mul_pi hq ht_ab hθt ⟨hx.1, hlt⟩) hθ_gt.not_gt
  · exact absurd hθt hθ_gt.ne'
  · exact hgt

/-- Nodal vanishing of `ODE.slFundamentalS` at `ODE.slDirichletNode`. -/
theorem slFundamentalS_slDirichletNode {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    slFundamentalS q (slDirichletEigenvalue q a b m) a b (slDirichletNode q a b i m) = 0 :=
  (slFundamentalS_eq_zero_iff_exists_nat_mul_pi hq
    (Ioo_subset_Ioc_self (slDirichletNode_mem_Ioo hab hq hi him))).mpr
    ⟨i, hi, slPruferPhase_slDirichletNode hab hq hi him⟩

/-- Nodal vanishing `φ_m(T_{i, m}) = 0` of `ODE.slDirichletEigenfun`. -/
theorem slDirichletEigenfun_slDirichletNode {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    slDirichletEigenfun q a b m (slDirichletNode q a b i m) = 0 := by
  rw [slDirichletEigenfun_def, slFundamentalS_slDirichletNode hab hq hi him, zero_div]

/-- Nonvanishing derivative `φ_m'(T_{i, m}) ≠ 0` (simplicity of every interior node). -/
theorem slDirichletEigenfunDeriv_slDirichletNode_ne_zero {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    slDirichletEigenfunDeriv q a b m (slDirichletNode q a b i m) ≠ 0 := by
  rw [slDirichletEigenfunDeriv_def]
  refine div_ne_zero ?_ (slDirichletNorm_pos hab hq).ne'
  rw [slFundamentalSDeriv_eq_mul_cos_slPruferPhase hab.le hq
      (Ioo_subset_Icc_self (slDirichletNode_mem_Ioo hab hq hi him)),
    slPruferPhase_slDirichletNode hab hq hi him, Real.cos_nat_mul_pi]
  exact mul_ne_zero (slPruferAmp_ne_zero _ _ _ _ _) (pow_ne_zero i (by norm_num))

/-- **Strict ordering of interior Dirichlet nodes**: `T_{i, m} < T_{j, m}` for `1 ≤ i < j < m`. -/
theorem slDirichletNode_lt_slDirichletNode {q : ℝ → ℝ} {a b : ℝ} {i j m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (hij : i < j) (hjm : j < m) :
    slDirichletNode q a b i m < slDirichletNode q a b j m := by
  have him : i < m := hij.trans hjm
  have hj : 1 ≤ j := hi.trans hij.le
  rw [lt_slDirichletNode_iff_slPruferPhase_lt hab hq hj hjm
      (Ioo_subset_Icc_self (slDirichletNode_mem_Ioo hab hq hi him)),
    slPruferPhase_slDirichletNode hab hq hi him]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_pos

private lemma injOn_slDirichletNode_Ico {q : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) :
    InjOn (fun i ↦ slDirichletNode q a b i m) (Ico 1 m) := by
  have hsm : StrictMonoOn (fun i ↦ slDirichletNode q a b i m) (Ico 1 m) :=
    fun i hi j hj hij ↦ slDirichletNode_lt_slDirichletNode hab hq hi.1 hij hj.2
  exact hsm.injOn

/-- **Exact interior nodal zero-set enumeration** of `ODE.slDirichletEigenfun` (`1 ≤ m`). -/
theorem setOf_mem_Ioo_slDirichletEigenfun_eq_zero {q : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hm : 1 ≤ m) :
    {x ∈ Ioo a b | slDirichletEigenfun q a b m x = 0} =
      (fun i ↦ slDirichletNode q a b i m) '' Ico 1 m := by
  have hnorm_ne := (slDirichletNorm_pos (m := m) hab hq).ne'
  ext x
  simp only [Set.mem_ofPred_eq, mem_image, mem_Ico]
  refine ⟨fun ⟨hx, hφ⟩ ↦ ?_, fun ⟨i, ⟨hi, him⟩, hx⟩ ↦ hx ▸
    ⟨slDirichletNode_mem_Ioo hab hq hi him, slDirichletEigenfun_slDirichletNode hab hq hi him⟩⟩
  rw [slDirichletEigenfun_def, div_eq_zero_iff] at hφ
  have hS : slFundamentalS q (slDirichletEigenvalue q a b m) a b x = 0 :=
    hφ.resolve_right hnorm_ne
  obtain ⟨i, hi, hθi⟩ :=
    (slFundamentalS_eq_zero_iff_exists_nat_mul_pi hq (Ioo_subset_Ioc_self hx)).mp hS
  have hlt_b : (i : ℝ) * Real.pi < (m : ℝ) * Real.pi := by
    rw [← slPruferPhase_slDirichletEigenvalue_terminal hab hq hm]
    exact slPruferPhase_gt_of_eq_nat_mul_pi hq (Ioo_subset_Icc_self hx) hθi ⟨hx.2, le_rfl⟩
  have him : i < m := Nat.cast_lt.mp (lt_of_mul_lt_mul_right hlt_b Real.pi_pos.le)
  exact ⟨i, ⟨hi, him⟩,
    ((mem_Ioo_and_slPruferPhase_eq_iff_eq_slDirichletNode hab hq hi him).mp ⟨hx, hθi⟩).symm⟩

/-- **Interior nodal zero count** `{x ∈ Ioo a b | φ_m x = 0}.ncard = m - 1` (`1 ≤ m`). -/
theorem ncard_setOf_mem_Ioo_slDirichletEigenfun_eq_zero {q : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hm : 1 ≤ m) :
    {x ∈ Ioo a b | slDirichletEigenfun q a b m x = 0}.ncard = m - 1 := by
  rw [setOf_mem_Ioo_slDirichletEigenfun_eq_zero hab hq hm,
    (injOn_slDirichletNode_Ico hab hq).ncard_image, Set.ncard_Ico_nat]

/-- **Left subinterval interior nodal count**: `φ_m` has `i - 1` zeros in `(a, T_{i, m})`. -/
theorem ncard_setOf_mem_Ioo_left_slDirichletEigenfun_eq_zero {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    {x ∈ Ioo a (slDirichletNode q a b i m) | slDirichletEigenfun q a b m x = 0}.ncard = i - 1 := by
  have hm : 1 ≤ m := by omega
  have htb : slDirichletNode q a b i m < b := slDirichletNode_lt hab hq hi him
  have hset : {x ∈ Ioo a (slDirichletNode q a b i m) | slDirichletEigenfun q a b m x = 0} =
      (fun k ↦ slDirichletNode q a b k m) '' Ico 1 i := by
    ext x
    refine ⟨fun ⟨hx, hφ⟩ ↦ ?_, fun ⟨k, hk, hx⟩ ↦ hx ▸ ?_⟩
    · have hx_ab : x ∈ Ioo a b := ⟨hx.1, hx.2.trans htb⟩
      have hmem : x ∈ (fun k ↦ slDirichletNode q a b k m) '' Ico 1 m := by
        rw [← setOf_mem_Ioo_slDirichletEigenfun_eq_zero hab hq hm]
        exact ⟨hx_ab, hφ⟩
      obtain ⟨k, hk, rfl⟩ := hmem
      refine ⟨k, ⟨hk.1, ?_⟩, rfl⟩
      by_contra! hik
      rcases hik.eq_or_lt with rfl | hlt
      · exact hx.2.false
      · exact (hx.2.trans (slDirichletNode_lt_slDirichletNode hab hq hi hlt hk.2)).false
    · exact ⟨⟨lt_slDirichletNode hab hq hk.1 (hk.2.trans him),
        slDirichletNode_lt_slDirichletNode hab hq hk.1 hk.2 him⟩,
        slDirichletEigenfun_slDirichletNode hab hq hk.1 (hk.2.trans him)⟩
  rw [hset, ((injOn_slDirichletNode_Ico hab hq).mono (Ico_subset_Ico_right him.le)).ncard_image,
    Set.ncard_Ico_nat]

/-- **Right subinterval interior nodal count**: `φ_m` has `m - 1 - i` zeros in `(T_{i, m}, b)`. -/
theorem ncard_setOf_mem_Ioo_right_slDirichletEigenfun_eq_zero {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    {x ∈ Ioo (slDirichletNode q a b i m) b | slDirichletEigenfun q a b m x = 0}.ncard =
      m - 1 - i := by
  have hm : 1 ≤ m := by omega
  have hat : a < slDirichletNode q a b i m := lt_slDirichletNode hab hq hi him
  have hset : {x ∈ Ioo (slDirichletNode q a b i m) b | slDirichletEigenfun q a b m x = 0} =
      (fun k ↦ slDirichletNode q a b k m) '' Ico (i + 1) m := by
    ext x
    refine ⟨fun ⟨hx, hφ⟩ ↦ ?_, fun ⟨k, hk, hx⟩ ↦ hx ▸ ?_⟩
    · have hx_ab : x ∈ Ioo a b := ⟨hat.trans hx.1, hx.2⟩
      have hmem : x ∈ (fun k ↦ slDirichletNode q a b k m) '' Ico 1 m := by
        rw [← setOf_mem_Ioo_slDirichletEigenfun_eq_zero hab hq hm]
        exact ⟨hx_ab, hφ⟩
      obtain ⟨k, hk, rfl⟩ := hmem
      refine ⟨k, ⟨?_, hk.2⟩, rfl⟩
      by_contra! hki
      have hle : k ≤ i := by omega
      rcases hle.eq_or_lt with rfl | hlt
      · exact hx.1.false
      · exact (hx.1.trans (slDirichletNode_lt_slDirichletNode hab hq hk.1 hlt him)).false
    · have hk1 : 1 ≤ k := by have := hk.1; omega
      have hik : i < k := by have := hk.1; omega
      exact ⟨⟨slDirichletNode_lt_slDirichletNode hab hq hi hik hk.2,
        slDirichletNode_lt hab hq hk1 hk.2⟩,
        slDirichletEigenfun_slDirichletNode hab hq hk1 hk.2⟩
  rw [hset, ((injOn_slDirichletNode_Ico hab hq).mono (Ico_subset_Ico_left (by omega))).ncard_image,
    Set.ncard_Ico_nat]
  omega

/-- **Left nodal domain-restriction eigenvalue identity**: `λ_i(q; a, T_{i, m}) = λ_m(q; a, b)`. -/
theorem slDirichletEigenvalue_left_slDirichletNode {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    slDirichletEigenvalue q a (slDirichletNode q a b i m) i = slDirichletEigenvalue q a b m := by
  have hat : a < slDirichletNode q a b i m := lt_slDirichletNode hab hq hi him
  have htb : slDirichletNode q a b i m ≤ b := (slDirichletNode_lt hab hq hi him).le
  have hq_left : IntegrableOn q (Icc a (slDirichletNode q a b i m)) :=
    hq.mono_set (Icc_subset_Icc_right htb)
  symm
  rw [← slPruferPhase_terminal_eq_nat_mul_pi_iff_eq_slDirichletEigenvalue hat hq_left hi,
    (slPruferPhase_and_amp_eq_of_le hat.le htb hq).1 (right_mem_Icc.mpr hat.le)]
  exact slPruferPhase_slDirichletNode hab hq hi him

/-- **Right nodal domain-restriction eigenvalue identity**:
`λ_{m - i}(q; T_{i, m}, b) = λ_m(q; a, b)`. -/
theorem slDirichletEigenvalue_right_slDirichletNode {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    slDirichletEigenvalue q (slDirichletNode q a b i m) b (m - i) =
      slDirichletEigenvalue q a b m := by
  let t := slDirichletNode q a b i m
  have hat : a ≤ t := (lt_slDirichletNode hab hq hi him).le
  have htb : t < b := slDirichletNode_lt hab hq hi him
  have hq_right : IntegrableOn q (Icc t b) := hq.mono_set (Icc_subset_Icc_left hat)
  have hmi : 1 ≤ m - i := by omega
  have hm : 1 ≤ m := by omega
  have hsol_right : IsCaratheodorySLSolOn q (slDirichletEigenvalue q a b m) t b
      (slDirichletEigenfun q a b m) (slDirichletEigenfunDeriv q a b m) :=
    (isCaratheodorySLSolOn_slDirichletEigenfun hab hq).mono_Icc hat htb.le le_rfl
  have hne : ∃ x ∈ Icc t b, slDirichletEigenfun q a b m x ≠ 0 := by
    by_contra! hall
    have ht_mem : t ∈ Icc t b := left_mem_Icc.mpr htb.le
    have huniq := uniqueDiffOn_Icc htb t ht_mem
    have hd₁ := hsol_right.hasDerivWithinAt_left ht_mem
    have hd₂ : HasDerivWithinAt (slDirichletEigenfun q a b m) 0 (Icc t b) t :=
      (hasDerivWithinAt_const t (Icc t b) (0 : ℝ)).congr (fun x hx ↦ hall x hx) (hall t ht_mem)
    have hφ't : slDirichletEigenfunDeriv q a b m t = 0 := by
      rw [← hd₁.derivWithin huniq, hd₂.derivWithin huniq]
    exact slDirichletEigenfunDeriv_slDirichletNode_ne_zero hab hq hi him hφ't
  symm
  rw [eq_slDirichletEigenvalue_iff_exists_dirichlet_ncard htb hq_right hmi]
  refine ⟨slDirichletEigenfun q a b m, slDirichletEigenfunDeriv q a b m, hsol_right,
    slDirichletEigenfun_slDirichletNode hab hq hi him,
    slDirichletEigenfun_right hab hq hm, hne, ?_⟩
  rw [ncard_setOf_mem_Ioo_right_slDirichletEigenfun_eq_zero hab hq hi him]
  omega

/-- Strict positivity of the left half-interval $L^2$ integral `∫ x in Icc a T_{i,m}, φ_m(x)^2`. -/
theorem setIntegral_slDirichletEigenfun_sq_Icc_left_pos {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    0 < ∫ x in Icc a (slDirichletNode q a b i m), (slDirichletEigenfun q a b m x) ^ 2 := by
  rw [setIntegral_slDirichletEigenfun_sq_eq_div]
  exact div_pos (setIntegral_slFundamentalS_sq_pos le_rfl (lt_slDirichletNode hab hq hi him)
    (slDirichletNode_lt hab hq hi him).le hq) (pow_pos (slDirichletNorm_pos hab hq) 2)

/-- Strict positivity of the right half-interval $L^2$ integral `∫ x in Icc T_{i,m} b, φ_m(x)^2`. -/
theorem setIntegral_slDirichletEigenfun_sq_Icc_right_pos {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    0 < ∫ x in Icc (slDirichletNode q a b i m) b, (slDirichletEigenfun q a b m x) ^ 2 := by
  rw [setIntegral_slDirichletEigenfun_sq_eq_div]
  exact div_pos (setIntegral_slFundamentalS_sq_pos (lt_slDirichletNode hab hq hi him).le
    (slDirichletNode_lt hab hq hi him) le_rfl hq) (pow_pos (slDirichletNorm_pos hab hq) 2)

/-- Partition of unit $L^2$ mass across any interior node `T_{i, m}`. -/
theorem setIntegral_slDirichletEigenfun_sq_left_add_right_eq_one {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    (∫ x in Icc a (slDirichletNode q a b i m), (slDirichletEigenfun q a b m x) ^ 2) +
      (∫ x in Icc (slDirichletNode q a b i m) b, (slDirichletEigenfun q a b m x) ^ 2) = 1 := by
  let t := slDirichletNode q a b i m
  have hat : a ≤ t := (lt_slDirichletNode hab hq hi him).le
  have htb : t ≤ b := (slDirichletNode_lt hab hq hi him).le
  have hg_cont : ContinuousOn (fun x ↦ (slDirichletEigenfun q a b m x) ^ 2) (Icc a b) :=
    (continuousOn_slDirichletEigenfun hab hq).pow 2
  have hiv₁ : IntervalIntegrable (fun x ↦ (slDirichletEigenfun q a b m x) ^ 2) volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mpr
      (hg_cont.integrableOn_Icc.mono_set (Icc_subset_Icc_right htb))
  have hiv₂ : IntervalIntegrable (fun x ↦ (slDirichletEigenfun q a b m x) ^ 2) volume t b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htb).mpr
      (hg_cont.integrableOn_Icc.mono_set (Icc_subset_Icc_left hat))
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hat, ← intervalIntegral.integral_of_le htb,
    intervalIntegral.integral_add_adjacent_intervals hiv₁ hiv₂,
    intervalIntegral_slDirichletEigenfun_sq hab hq]

/-- **Unconditional almost-everywhere congruence of `ODE.slDirichletNode`** on `Icc a b`. -/
theorem slDirichletNode_congr_ae {q₁ q₂ : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (heq : q₁ =ᵐ[volume.restrict (Icc a b)] q₂) :
    slDirichletNode q₁ a b i m = slDirichletNode q₂ a b i m := by
  classical
  by_cases h₁ : a < b ∧ IntegrableOn q₁ (Icc a b) ∧ 1 ≤ i ∧ i < m
  · obtain ⟨hab, hq₁, hi, him⟩ := h₁
    have hq₂ : IntegrableOn q₂ (Icc a b) := hq₁.congr heq
    have hx₁ : slDirichletNode q₁ a b i m ∈ Ioo a b := slDirichletNode_mem_Ioo hab hq₁ hi him
    refine (mem_Ioo_and_slPruferPhase_eq_iff_eq_slDirichletNode hab hq₂ hi him).mp ⟨hx₁, ?_⟩
    rw [← slDirichletEigenvalue_congr_ae heq,
      ← eqOn_slPruferPhase_of_ae_eq hab.le hq₁ heq (Ioo_subset_Icc_self hx₁)]
    exact slPruferPhase_slDirichletNode hab hq₁ hi him
  · have h₂ : ¬ (a < b ∧ IntegrableOn q₂ (Icc a b) ∧ 1 ≤ i ∧ i < m) := fun h ↦
      h₁ ⟨h.1, h.2.1.congr heq.symm, h.2.2⟩
    rw [slDirichletNode_def, dite_eq_right_iff.mpr (fun h ↦ absurd h h₁),
      slDirichletNode_def, dite_eq_right_iff.mpr (fun h ↦ absurd h h₂)]

/-- **Additive potential-shift invariance of `ODE.slDirichletNode`**:
`T_{i, m}(q + c) = T_{i, m}(q)`. -/
theorem slDirichletNode_add_const {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) (c : ℝ) :
    slDirichletNode (fun x ↦ q x + c) a b i m = slDirichletNode q a b i m := by
  have hm : 1 ≤ m := by omega
  have hq_c : IntegrableOn (fun x ↦ q x + c) (Icc a b) :=
    hq.add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  symm
  refine (mem_Ioo_and_slPruferPhase_eq_iff_eq_slDirichletNode hab hq_c hi him).mp
    ⟨slDirichletNode_mem_Ioo hab hq hi him, ?_⟩
  rw [slDirichletEigenvalue_add_const hab hq hm c, slPruferPhase_add_const,
    slPruferPhase_slDirichletNode hab hq hi him]

/-- **Constant-potential interior node closed form**:
`T_{i, m}(c; a, b) = a + (i / m) * (b - a)`. -/
theorem slDirichletNode_const {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) (c : ℝ) :
    slDirichletNode (fun _ ↦ c) a b i m = a + (i : ℝ) / (m : ℝ) * (b - a) := by
  have hm : 1 ≤ m := by omega
  have hba : 0 < b - a := sub_pos.mpr hab
  have hi_pos : 0 < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hfrac_pos : 0 < (i : ℝ) / (m : ℝ) := div_pos hi_pos hm_pos
  have hfrac_lt : (i : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr him)
  let x₀ : ℝ := a + (i : ℝ) / (m : ℝ) * (b - a)
  have hx₀_ioo : x₀ ∈ Ioo a b :=
    ⟨by dsimp [x₀]; linarith [mul_pos hfrac_pos hba],
      by dsimp [x₀]; nlinarith [hfrac_lt, hba]⟩
  have hq_const : IntegrableOn (fun _ : ℝ ↦ c) (Icc a b) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  symm
  refine (mem_Ioo_and_slPruferPhase_eq_iff_eq_slDirichletNode hab hq_const hi him).mp
    ⟨hx₀_ioo, ?_⟩
  have hfreq : (m : ℝ) * Real.pi / (b - a) = (i : ℝ) * Real.pi / (x₀ - a) := by
    have hsub : x₀ - a = (i : ℝ) / (m : ℝ) * (b - a) := by dsimp [x₀]; ring
    rw [hsub]; field_simp [hi_pos.ne', hm_pos.ne', hba.ne']
  rw [slDirichletEigenvalue_const hab hm c,
    ← (slPruferPhase_and_amp_eq_of_le hx₀_ioo.1.le hx₀_ioo.2.le hq_const).1
      (right_mem_Icc.mpr hx₀_ioo.1.le),
    hfreq]
  exact slPruferPhase_const_eigenvalue_terminal hx₀_ioo.1 hi

/-- Zero-potential interior node closed form on `[0, 1]`: `T_{i, m}(0; 0, 1) = i / m`. -/
theorem slDirichletNode_zero_unit {i m : ℕ} (hi : 1 ≤ i) (him : i < m) :
    slDirichletNode 0 0 1 i m = (i : ℝ) / (m : ℝ) := by
  simpa only [Pi.zero_def, zero_add, sub_zero, mul_one] using
    slDirichletNode_const zero_lt_one hi him 0

private noncomputable def slTwoStepPotential (a b t : ℝ) (i m : ℕ) (x : ℝ) : ℝ :=
  if x ≤ t then -(((i : ℝ) * Real.pi / (t - a)) ^ 2)
  else -((((m - i : ℕ) : ℝ) * Real.pi / (b - t)) ^ 2)

private lemma slTwoStepPotential_spec {a b t : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) (ht : t ∈ Ioo a b) :
    let q := slTwoStepPotential a b t i m
    (∀ x, q x ≤ 0) ∧ MemLp q ⊤ (volume.restrict (Icc a b)) ∧ IntegrableOn q (Icc a b) ∧
      slDirichletEigenvalue q a b m = 0 ∧ slDirichletNode q a b i m = t := by
  intro q
  have hm : 1 ≤ m := by omega
  have hmi : 1 ≤ m - i := by omega
  have hta : 0 < t - a := sub_pos.mpr ht.1
  have hbt : 0 < b - t := sub_pos.mpr ht.2
  let ω₁ : ℝ := (i : ℝ) * Real.pi / (t - a)
  let ω₂ : ℝ := ((m - i : ℕ) : ℝ) * Real.pi / (b - t)
  have hω₁ : 0 < ω₁ :=
    div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))) Real.pi_pos) hta
  have hω₂ : 0 < ω₂ :=
    div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))) Real.pi_pos) hbt
  have hq_nonpos : ∀ x, q x ≤ 0 := fun x ↦ by
    dsimp [q, slTwoStepPotential]
    split_ifs <;> exact neg_nonpos.mpr (sq_nonneg _)
  have hq_meas : Measurable q := Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hq_memLp : MemLp q ⊤ (volume.restrict (Icc a b)) := by
    refine memLp_top_of_bound hq_meas.aestronglyMeasurable (max (ω₁ ^ 2) (ω₂ ^ 2))
      (Eventually.of_forall fun x ↦ ?_)
    dsimp [q, slTwoStepPotential, ω₁, ω₂]
    split_ifs
    · rw [abs_neg, abs_of_nonneg (sq_nonneg _)]; exact le_max_left _ _
    · rw [abs_neg, abs_of_nonneg (sq_nonneg _)]; exact le_max_right _ _
  have hfin : Fact (volume (Icc a b) < ⊤) := ⟨measure_Icc_lt_top⟩
  have hq_int : IntegrableOn q (Icc a b) := hq_memLp.integrable le_top
  let q₁ : ℝ → ℝ := fun _ ↦ -(ω₁ ^ 2)
  let q₂ : ℝ → ℝ := fun _ ↦ -(ω₂ ^ 2)
  have hq_eq_left : EqOn q q₁ (Icc a t) := fun x hx ↦ by
    dsimp [q, slTwoStepPotential, q₁, ω₁]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h]
  have hq_ae_left : q₁ =ᵐ[volume.restrict (Icc a t)] q := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using (hq_eq_left hx).symm
  have hq_ae_right : q₂ =ᵐ[volume.restrict (Icc t b)] q := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    have hne_t : ∀ᵐ x : ℝ, x ≠ t := by simp [ae_iff, measure_singleton]
    filter_upwards [hne_t] with x hxt hx
    have hgt : ¬ x ≤ t := not_le.mpr (hx.1.lt_of_ne' hxt)
    dsimp [q, slTwoStepPotential, q₂, ω₂]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
  let u₁ := slFundamentalS q₁ 0 a t
  let u₁' := slFundamentalSDeriv q₁ 0 a t
  let s : ℝ := (-1 : ℝ) ^ i
  have hs_ne : s ≠ 0 := pow_ne_zero i (by norm_num)
  let u₂ : ℝ → ℝ := fun x ↦ s * slFundamentalS q₂ 0 t b x
  let u₂' : ℝ → ℝ := fun x ↦ s * slFundamentalSDeriv q₂ 0 t b x
  have hsol₁ : IsCaratheodorySLSolOn q 0 a t u₁ u₁' :=
    (isCaratheodorySLSolOn_slFundamentalS ht.1.le
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) 0).congr
      hq_ae_left (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hsol₂ : IsCaratheodorySLSolOn q 0 t b u₂ u₂' :=
    ((isCaratheodorySLSolOn_slFundamentalS ht.2.le
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) 0).const_mul s).congr
      hq_ae_right (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hu₁_t : u₁ t = 0 := by
    dsimp only [u₁]
    rw [show (0 : ℝ) = -(ω₁ ^ 2) + ω₁ ^ 2 by ring,
      slFundamentalS_const_eq_sin_div ht.1.le hω₁ (right_mem_Icc.mpr ht.1.le)]
    have harg : ω₁ * (t - a) = ((i : ℤ) : ℝ) * Real.pi := by
      dsimp [ω₁]; rw [div_mul_cancel₀ _ hta.ne']; norm_cast
    rw [harg, Real.sin_int_mul_pi, zero_div]
    ring
  have hu₁'_t : u₁' t = s := by
    dsimp only [u₁']
    rw [show (0 : ℝ) = -(ω₁ ^ 2) + ω₁ ^ 2 by ring,
      slFundamentalSDeriv_const_eq_cos ht.1.le hω₁ (right_mem_Icc.mpr ht.1.le)]
    have harg : ω₁ * (t - a) = (i : ℝ) * Real.pi := by
      dsimp [ω₁]; rw [div_mul_cancel₀ _ hta.ne']
    rw [harg, Real.cos_nat_mul_pi]
  have hu₂_b : u₂ b = 0 := by
    dsimp [u₂]
    rw [show (0 : ℝ) = -(ω₂ ^ 2) + ω₂ ^ 2 by ring,
      slFundamentalS_const_eq_sin_div ht.2.le hω₂ (right_mem_Icc.mpr ht.2.le)]
    have harg : ω₂ * (b - t) = (((m - i : ℕ) : ℤ) : ℝ) * Real.pi := by
      dsimp [ω₂]; rw [div_mul_cancel₀ _ hbt.ne']; norm_cast
    rw [harg, Real.sin_int_mul_pi, zero_div, mul_zero]
    ring
  let u : ℝ → ℝ := fun x ↦ if x ≤ t then u₁ x else u₂ x
  let u' : ℝ → ℝ := fun x ↦ if x ≤ t then u₁' x else u₂' x
  have hsol : IsCaratheodorySLSolOn q 0 a b u u' :=
    hsol₁.glue hsol₂ (by simp [u₂, hu₁_t]) (by simp [u₂', hu₁'_t])
  have hua : u a = 0 := by simp [u, u₁, ht.1.le]
  have hu'a : u' a = 1 := by simp [u', u₁', ht.1.le]
  have hub : u b = 0 := by simp [u, not_le.mpr ht.2, hu₂_b]
  have hne_u : ∃ x ∈ Icc a b, u x ≠ 0 := by
    by_contra! hall
    have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    have huniq := uniqueDiffOn_Icc hab a ha_mem
    have hd₁ := hsol.hasDerivWithinAt_left ha_mem
    have hd₂ : HasDerivWithinAt u 0 (Icc a b) a :=
      (hasDerivWithinAt_const a (Icc a b) (0 : ℝ)).congr (fun x hx ↦ hall x hx) (hall a ha_mem)
    have hu'a0 : u' a = 0 := by rw [← hd₁.derivWithin huniq, hd₂.derivWithin huniq]
    linarith [hu'a, hu'a0]
  let Z₁ := {x ∈ Ioo a t | u₁ x = 0}
  let Z₂ := {x ∈ Ioo t b | slFundamentalS q₂ 0 t b x = 0}
  have hZ₁_fin : Z₁.Finite := finite_setOf_mem_Ioo_slFundamentalS_eq_zero
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hZ₂_fin : Z₂.Finite := finite_setOf_mem_Ioo_slFundamentalS_eq_zero
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hZ₁_card : Z₁.ncard = i - 1 := by
    have hc := ncard_setOf_mem_Ioo_slFundamentalS_const_eigenvalue (c := -(ω₁ ^ 2)) ht.1 hi
    rw [show -(ω₁ ^ 2) + ((i : ℝ) * Real.pi / (t - a)) ^ 2 = 0 by dsimp [ω₁]; ring] at hc
    exact hc
  have hZ₂_card : Z₂.ncard = m - i - 1 := by
    have hc := ncard_setOf_mem_Ioo_slFundamentalS_const_eigenvalue (c := -(ω₂ ^ 2)) ht.2 hmi
    rw [show -(ω₂ ^ 2) + (((m - i : ℕ) : ℝ) * Real.pi / (b - t)) ^ 2 = 0 by
      dsimp [ω₂]; ring] at hc
    exact hc
  have hZ_split : {x ∈ Ioo a b | u x = 0} = Z₁ ∪ insert t Z₂ := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_union, mem_insert_iff, Z₁, Z₂, u, u₂]
    rcases lt_trichotomy x t with hlt | rfl | hgt
    · simp [hlt, hlt.le, hlt.ne, hlt.trans ht.2, not_lt.mpr hlt.le]
    · simp [ht.1, ht.2, hu₁_t]
    · simp [not_le.mpr hgt, not_lt.mpr hgt.le, hgt.ne', hgt, ht.1.trans hgt,
        mul_eq_zero_iff_left hs_ne]
  have hdisj : Disjoint Z₁ (insert t Z₂) :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases hx₂ with rfl | hx₂
      · exact hx₁.1.2.false
      · exact (hx₁.1.2.trans hx₂.1.1).false
  have ht_notMem : t ∉ Z₂ := fun h ↦ h.1.1.false
  have hcard : {x ∈ Ioo a b | u x = 0}.ncard = m - 1 := by
    rw [hZ_split, Set.ncard_union_eq hdisj hZ₁_fin (hZ₂_fin.insert t),
      Set.ncard_insert_of_notMem ht_notMem hZ₂_fin, hZ₁_card, hZ₂_card]
    omega
  have hlam₀ : slDirichletEigenvalue q a b m = 0 :=
    ((eq_slDirichletEigenvalue_iff_exists_dirichlet_ncard hab hq_int hm).mpr
      ⟨u, u', hsol, hua, hub, hne_u, hcard⟩).symm
  have hθ_t : slPruferPhase q (slDirichletEigenvalue q a b m) a b t = (i : ℝ) * Real.pi := by
    rw [hlam₀, ← (slPruferPhase_and_amp_eq_of_le ht.1.le ht.2.le hq_int).1
        (right_mem_Icc.mpr ht.1.le),
      ← eqOn_slPruferPhase_of_ae_eq ht.1.le (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hq_ae_left (right_mem_Icc.mpr ht.1.le)]
    have hterm := slPruferPhase_const_eigenvalue_terminal (c := -(ω₁ ^ 2)) ht.1 hi
    rw [show -(ω₁ ^ 2) + ((i : ℝ) * Real.pi / (t - a)) ^ 2 = 0 by dsimp [ω₁]; ring] at hterm
    exact hterm
  have hnode_t : slDirichletNode q a b i m = t :=
    ((mem_Ioo_and_slPruferPhase_eq_iff_eq_slDirichletNode hab hq_int hi him).mp ⟨ht, hθ_t⟩).symm
  exact ⟨hq_nonpos, hq_memLp, hq_int, hlam₀, hnode_t⟩

/-- **Inverse nodal surjectivity onto `(a, b)` in $L^\infty([a, b])$**: for every `a < b`,
`1 ≤ i < m`, and target node `t ∈ Ioo a b`, there exists an essentially bounded potential
`q ∈ L^\infty([a, b])` with `λ_m(q; a, b) = 0` and `T_{i, m}(q; a, b) = t`. -/
theorem exists_memLp_top_slDirichletNode_eq {a b t : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) (ht : t ∈ Ioo a b) :
    ∃ q : ℝ → ℝ, MemLp q ⊤ (volume.restrict (Icc a b)) ∧ IntegrableOn q (Icc a b) ∧
      slDirichletEigenvalue q a b m = 0 ∧ slDirichletNode q a b i m = t := by
  obtain ⟨_, hmemLp, hint, hlam, hnode⟩ := slTwoStepPotential_spec hab hi him ht
  exact ⟨slTwoStepPotential a b t i m, hmemLp, hint, hlam, hnode⟩

/-- **Inverse nodal surjectivity in `Lp ℝ p (volume.restrict (Icc a b))`** for every `p : ℝ≥0∞`. -/
theorem exists_lp_slDirichletNode_eq {a b t : ℝ} {i m : ℕ} (p : ℝ≥0∞)
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) (ht : t ∈ Ioo a b) :
    ∃ u : Lp ℝ p (volume.restrict (Icc a b)), slDirichletNode u a b i m = t := by
  have hfin : Fact (volume (Icc a b) < ⊤) := ⟨measure_Icc_lt_top⟩
  obtain ⟨q, hmemLp, _, _, hnode⟩ := exists_memLp_top_slDirichletNode_eq hab hi him ht
  have hmem_p : MemLp q p (volume.restrict (Icc a b)) := hmemLp.mono_exponent le_top
  refine ⟨hmem_p.toLp q, ?_⟩
  rw [slDirichletNode_congr_ae (hmem_p.coeFn_toLp), hnode]

end InteriorNodes

/-! ### 4. `[Nontrivial]` Spectral Witnesses and Nodal Non-Monotonicity -/

section Witnesses

/-- Concrete ground-state Dirichlet eigenvalue `λ_1(0; 0, 1) = π^2` on `[0, 1]`. -/
theorem slDirichletEigenvalue_zero_unit_one :
    slDirichletEigenvalue 0 0 1 1 = Real.pi ^ 2 := by
  simpa using slDirichletEigenvalue_zero zero_lt_one le_rfl

/-- **Negative witness (failure of nodal monotonicity and antitonicity)**: unlike Dirichlet
eigenvalues (`ODE.slDirichletEigenvalue_mono_ae`), the interior node functional
`q ↦ slDirichletNode q 0 1 1 2` is neither monotone nor antitone under pointwise order `q₁ ≤ q₂`. -/
theorem not_monotone_and_not_antitone_slDirichletNode :
    ¬ Monotone (fun q : ℝ → ℝ ↦ slDirichletNode q 0 1 1 2) ∧
      ¬ Antitone (fun q : ℝ → ℝ ↦ slDirichletNode q 0 1 1 2) := by
  have h0 : slDirichletNode (0 : ℝ → ℝ) 0 1 1 2 = 1 / 2 := by
    simpa using slDirichletNode_zero_unit le_rfl one_lt_two
  obtain ⟨hle₁, _, _, _, hnode₁⟩ :=
    slTwoStepPotential_spec zero_lt_one le_rfl one_lt_two
      (show (1 / 4 : ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
  obtain ⟨hle₂, _, _, _, hnode₂⟩ :=
    slTwoStepPotential_spec zero_lt_one le_rfl one_lt_two
      (show (3 / 4 : ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
  refine ⟨fun hmono ↦ ?_, fun hanti ↦ ?_⟩
  · have hcmp : slDirichletNode (slTwoStepPotential 0 1 (3 / 4) 1 2) 0 1 1 2 ≤
        slDirichletNode (0 : ℝ → ℝ) 0 1 1 2 := hmono hle₂
    linarith [hnode₂, h0]
  · have hcmp : slDirichletNode (0 : ℝ → ℝ) 0 1 1 2 ≤
        slDirichletNode (slTwoStepPotential 0 1 (1 / 4) 1 2) 0 1 1 2 := hanti hle₁
    linarith [hnode₁, h0]

end Witnesses

end ODE
