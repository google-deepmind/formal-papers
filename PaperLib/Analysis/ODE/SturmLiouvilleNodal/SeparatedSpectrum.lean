/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.SeparatedPruferSpectral
public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.Spectral

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Weighted Separated-Boundary Sturm–Liouville Eigenvalues and Eigenfunctions

Spectral and nodal theory of regular weighted second-order Sturm–Liouville operators
`-(y')' + q(x) y = λ w(x) y` on `[a, b]` (`a < b`) with `w, q ∈ L¹([a, b])`, uniform
a.e. lower weight bound `0 < c_w ≤ w`, and separated boundary conditions
`y(a) cos γ + y'(a) sin γ = 0`, `y(b) cos δ + y'(b) sin δ = 0` (`γ ∈ (0, π]`, `δ ∈ [0, π)`):

1. **Separated-boundary eigenvalues (`ODE.slSeparatedEigenvalue`)**: existence and uniqueness
   via weighted Prüfer shooting `θ(b; λ) = n * π + (π - δ)`, phase order equivalences, right
   boundary characterization, nodal oscillation characterization with `n` interior zeros, strict
   index monotonicity, potential/weight monotonicity, a.e. congruence, affine shift law, and
   Dirichlet bridge at `(γ, δ) = (π, 0)`.
2. **$L^2_w$-normalized eigenfunctions (`ODE.slSeparatedNorm`, `ODE.slSeparatedEigenfun`,
   `ODE.slSeparatedEigenfunDeriv`)**: strict $L^2_w$-norm positivity, separated-BC solution
   properties, unit $L^2_w$ norm, $L^2_w$ orthogonality, 1D eigenspace uniqueness, strict positivity
   of the ground mode (`n = 0`) on `(a, b)`, exact `n`-zero nodal count, and Lebesgue measure zero
   of the closed-interval nodal set `[a, b]`.

## Main declarations

* `ODE.existsUnique_weightedSLPruferPhase_terminal_eq`, `ODE.slSeparatedEigenvalue`,
  `ODE.slSeparatedEigenvalue_def`, `ODE.weightedSLPruferPhase_slSeparatedEigenvalue_terminal`,
  `ODE.weightedSLBoundarySol_right_bc_iff_exists_slSeparatedEigenvalue`,
  `ODE.eq_slSeparatedEigenvalue_iff_exists_separated_ncard`,
  `ODE.slSeparatedEigenvalue_lt_slSeparatedEigenvalue`,
  `ODE.strictMono_slSeparatedEigenvalue`, `ODE.slSeparatedEigenvalue_mono_potential`,
  `ODE.slSeparatedEigenvalue_le_of_mul_le`, `ODE.slSeparatedEigenvalue_congr_ae`,
  `ODE.slSeparatedEigenvalue_add_const_mul_weight`,
  `ODE.slSeparatedEigenvalue_const_weight_eq_dirichlet`.
* `ODE.slSeparatedNorm`, `ODE.slSeparatedNorm_def`, `ODE.slSeparatedNorm_pos`,
  `ODE.slSeparatedEigenfun`, `ODE.slSeparatedEigenfun_def`,
  `ODE.slSeparatedEigenfunDeriv`, `ODE.slSeparatedEigenfunDeriv_def`,
  `ODE.isWeightedSLSolOn_slSeparatedEigenfun`, `ODE.hasSeparatedBC_slSeparatedEigenfun`,
  `ODE.setIntegral_weight_mul_slSeparatedEigenfun_sq`,
  `ODE.setIntegral_weight_mul_slSeparatedEigenfun_mul_eq_zero_of_ne`,
  `ODE.eqOn_const_mul_slSeparatedEigenfun`, `ODE.slSeparatedEigenfun_zero_pos_of_mem_Ioo`,
  `ODE.slSeparatedEigenfun_zero_neg_of_mem_Ioo`, `ODE.slSeparatedEigenfun_pos_of_mem_Ioo`,
  `ODE.ncard_setOf_mem_Ioo_slSeparatedEigenfun_eq_zero`,
  `ODE.measure_setOf_slSeparatedEigenfun_eq_zero`.

## References

* Yuri Ashrafyan, Dominik L. Michels, *On Ambarzumyan-type Inverse Problems of Vibrating String
  Equations*, arXiv:2008.13035 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Separated-Boundary Eigenvalues -/

section SeparatedEigenvalues

/-- **Existence and uniqueness of the `n`-th separated-boundary eigenvalue**: for `a < b`,
`w, q ∈ L¹([a, b])`, `0 < c_w ≤ᵐ w` on `Icc a b`, `γ ∈ (0, π]`, `δ ∈ [0, π)`, and `n : ℕ`,
there is a unique `lam : ℝ` such that
`weightedSLPruferPhase w q lam (π - γ) a b b = n * π + (π - δ)`. -/
theorem existsUnique_weightedSLPruferPhase_terminal_eq
    {w q : ℝ → ℝ} {γ δ a b c_w : ℝ} (n : ℕ)
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    ∃! lam : ℝ, weightedSLPruferPhase w q lam (Real.pi - γ) a b b =
      (n : ℝ) * Real.pi + (Real.pi - δ) := by
  let θ₀ : ℝ := Real.pi - γ
  have hθ₀_mem : θ₀ ∈ Ico 0 Real.pi := ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
  have hw_pos : ∀ᵐ t ∂volume.restrict (Icc a b), 0 < w t :=
    hw_lb.mono fun _ ht ↦ hc_w.trans_le ht
  let f : ℝ → ℝ := fun lam ↦ weightedSLPruferPhase w q lam θ₀ a b b
  have hf_cont : Continuous f :=
    continuous_weightedSLPruferPhase hw hq (right_mem_Icc.mpr hab.le)
  have hf_mono : StrictMono f := strictMono_weightedSLPruferPhase_terminal hab hw hq hw_pos
  let target : ℝ := (n : ℝ) * Real.pi + (Real.pi - δ)
  have ht_pos : 0 < target := by
    have hpi_n : 0 ≤ (n : ℝ) * Real.pi := mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le
    linarith [hδ.2]
  obtain ⟨lam₁, hlam₁⟩ :=
    ((tendsto_weightedSLPruferPhase_atBot hab hw hq hc_w hw_lb hθ₀_mem).eventually
      (Iio_mem_nhds ht_pos)).exists
  obtain ⟨lam₂, hlam₁₂, hlam₂⟩ :=
    ((eventually_ge_atTop lam₁).and
      ((tendsto_weightedSLPruferPhase_atTop hab hw hq hc_w hw_lb hθ₀_mem.1).eventually_gt_atTop
        target)).exists
  obtain ⟨lam, _, hflam⟩ :=
    intermediate_value_Icc hlam₁₂ hf_cont.continuousOn ⟨hlam₁.le, hlam₂.le⟩
  exact ⟨lam, hflam, fun μ hμ ↦ hf_mono.injective (hμ.trans hflam.symm)⟩

/-- The `n`-th **separated-boundary weighted Sturm–Liouville eigenvalue** `λ_n(w, q, γ, δ; a, b)`
(`n : ℕ`) of `-(y')' + q(x) y = λ w(x) y` on `[a, b]` with `y(a) cos γ + y'(a) sin γ = 0` and
`y(b) cos δ + y'(b) sin δ = 0` (`γ ∈ (0, π]`, `δ ∈ [0, π)`), defined as the unique `lam` with
`weightedSLPruferPhase w q lam (π - γ) a b b = n * π + (π - δ)` (defaulting to `0` outside valid
hypotheses). -/
@[expose] noncomputable def slSeparatedEigenvalue
    (w q : ℝ → ℝ) (γ δ a b : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if h : a < b ∧ IntegrableOn w (Icc a b) ∧ IntegrableOn q (Icc a b) ∧
      (∃ c_w > 0, ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t) ∧
      γ ∈ Ioc 0 Real.pi ∧ δ ∈ Ico 0 Real.pi then
    (existsUnique_weightedSLPruferPhase_terminal_eq n h.1 h.2.1 h.2.2.1
      h.2.2.2.1.choose_spec.1 h.2.2.2.1.choose_spec.2 h.2.2.2.2.1 h.2.2.2.2.2).choose
  else 0

/-- Definitional unfolding of `ODE.slSeparatedEigenvalue`. -/
theorem slSeparatedEigenvalue_def (w q : ℝ → ℝ) (γ δ a b : ℝ) (n : ℕ) :
    slSeparatedEigenvalue w q γ δ a b n = by
      classical
      exact if h : a < b ∧ IntegrableOn w (Icc a b) ∧ IntegrableOn q (Icc a b) ∧
          (∃ c_w > 0, ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t) ∧
          γ ∈ Ioc 0 Real.pi ∧ δ ∈ Ico 0 Real.pi then
        (existsUnique_weightedSLPruferPhase_terminal_eq n h.1 h.2.1 h.2.2.1
          h.2.2.2.1.choose_spec.1 h.2.2.2.1.choose_spec.2 h.2.2.2.2.1 h.2.2.2.2.2).choose
      else 0 := rfl

/-- Terminal weighted Prüfer phase identity
`θ(b; w, q, λ_n, π - γ) = n * π + (π - δ)` at `ODE.slSeparatedEigenvalue`. -/
theorem weightedSLPruferPhase_slSeparatedEigenvalue_terminal
    {w q : ℝ → ℝ} {γ δ a b c_w : ℝ} {n : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    weightedSLPruferPhase w q (slSeparatedEigenvalue w q γ δ a b n) (Real.pi - γ) a b b =
      (n : ℝ) * Real.pi + (Real.pi - δ) := by
  rw [slSeparatedEigenvalue_def]; split_ifs with h
  · exact (existsUnique_weightedSLPruferPhase_terminal_eq n h.1 h.2.1 h.2.2.1
      h.2.2.2.1.choose_spec.1 h.2.2.2.1.choose_spec.2
      h.2.2.2.2.1 h.2.2.2.2.2).choose_spec.1
  · exact absurd ⟨hab, hw, hq, ⟨c_w, hc_w, hw_lb⟩, hγ, hδ⟩ h

/-- Terminal Prüfer phase equality characterization of `ODE.slSeparatedEigenvalue`. -/
theorem weightedSLPruferPhase_terminal_eq_iff_eq_slSeparatedEigenvalue
    {w q : ℝ → ℝ} {γ δ a b c_w lam : ℝ} {n : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    weightedSLPruferPhase w q lam (Real.pi - γ) a b b = (n : ℝ) * Real.pi + (Real.pi - δ) ↔
      lam = slSeparatedEigenvalue w q γ δ a b n := by
  rw [← weightedSLPruferPhase_slSeparatedEigenvalue_terminal hab hw hq hc_w hw_lb hγ hδ (n := n)]
  exact (strictMono_weightedSLPruferPhase_terminal hab hw hq
    (hw_lb.mono fun _ ht ↦ hc_w.trans_le ht)).injective.eq_iff

/-- Strict upper terminal Prüfer phase equivalence with `< λ_n`. -/
theorem weightedSLPruferPhase_terminal_lt_iff_lt_slSeparatedEigenvalue
    {w q : ℝ → ℝ} {γ δ a b c_w lam : ℝ} {n : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    weightedSLPruferPhase w q lam (Real.pi - γ) a b b < (n : ℝ) * Real.pi + (Real.pi - δ) ↔
      lam < slSeparatedEigenvalue w q γ δ a b n := by
  rw [← weightedSLPruferPhase_slSeparatedEigenvalue_terminal hab hw hq hc_w hw_lb hγ hδ (n := n)]
  exact (strictMono_weightedSLPruferPhase_terminal hab hw hq
    (hw_lb.mono fun _ ht ↦ hc_w.trans_le ht)).lt_iff_lt

/-- Strict lower terminal Prüfer phase equivalence with `λ_n < lam`. -/
theorem lt_weightedSLPruferPhase_terminal_iff_slSeparatedEigenvalue_lt
    {w q : ℝ → ℝ} {γ δ a b c_w lam : ℝ} {n : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    (n : ℝ) * Real.pi + (Real.pi - δ) < weightedSLPruferPhase w q lam (Real.pi - γ) a b b ↔
      slSeparatedEigenvalue w q γ δ a b n < lam := by
  rw [← weightedSLPruferPhase_slSeparatedEigenvalue_terminal hab hw hq hc_w hw_lb hγ hδ (n := n)]
  exact (strictMono_weightedSLPruferPhase_terminal hab hw hq
    (hw_lb.mono fun _ ht ↦ hc_w.trans_le ht)).lt_iff_lt

/-- Non-strict upper terminal Prüfer phase equivalence with `≤ λ_n`. -/
theorem weightedSLPruferPhase_terminal_le_iff_le_slSeparatedEigenvalue
    {w q : ℝ → ℝ} {γ δ a b c_w lam : ℝ} {n : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    weightedSLPruferPhase w q lam (Real.pi - γ) a b b ≤ (n : ℝ) * Real.pi + (Real.pi - δ) ↔
      lam ≤ slSeparatedEigenvalue w q γ δ a b n := by
  rw [← weightedSLPruferPhase_slSeparatedEigenvalue_terminal hab hw hq hc_w hw_lb hγ hδ (n := n)]
  exact (strictMono_weightedSLPruferPhase_terminal hab hw hq
    (hw_lb.mono fun _ ht ↦ hc_w.trans_le ht)).le_iff_le

/-- Non-strict lower terminal Prüfer phase equivalence with `λ_n ≤ lam`. -/
theorem le_weightedSLPruferPhase_terminal_iff_slSeparatedEigenvalue_le
    {w q : ℝ → ℝ} {γ δ a b c_w lam : ℝ} {n : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    (n : ℝ) * Real.pi + (Real.pi - δ) ≤ weightedSLPruferPhase w q lam (Real.pi - γ) a b b ↔
      slSeparatedEigenvalue w q γ δ a b n ≤ lam := by
  rw [← weightedSLPruferPhase_slSeparatedEigenvalue_terminal hab hw hq hc_w hw_lb hγ hδ (n := n)]
  exact (strictMono_weightedSLPruferPhase_terminal hab hw hq
    (hw_lb.mono fun _ ht ↦ hc_w.trans_le ht)).le_iff_le

/-- Right-endpoint separated boundary condition satisfied by `ODE.weightedSLBoundarySol` at
`λ_n = slSeparatedEigenvalue w q γ δ a b n`. -/
theorem weightedSLBoundarySol_slSeparatedEigenvalue_right_bc
    {w q : ℝ → ℝ} {γ δ a b c_w : ℝ} {n : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    weightedSLBoundarySol w q (slSeparatedEigenvalue w q γ δ a b n) γ a b b * Real.cos δ +
      weightedSLBoundarySolDeriv w q (slSeparatedEigenvalue w q γ δ a b n) γ a b b *
        Real.sin δ = 0 := by
  have hb := right_mem_Icc.mpr hab.le
  rw [weightedSLBoundarySol_eq_mul_sin hab.le hw hq hb,
    weightedSLBoundarySolDeriv_eq_mul_cos hab.le hw hq hb,
    weightedSLPruferPhase_slSeparatedEigenvalue_terminal hab hw hq hc_w hw_lb hγ hδ,
    add_comm ((n : ℝ) * Real.pi) (Real.pi - δ),
    Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi,
    Real.sin_pi_sub, Real.cos_pi_sub]
  ring

/-- Separated boundary conditions satisfied by `(weightedSLBoundarySol, weightedSLBoundarySolDeriv)`
at `λ_n`. -/
theorem hasSeparatedBC_weightedSLBoundarySol_slSeparatedEigenvalue
    {w q : ℝ → ℝ} {γ δ a b c_w : ℝ} {n : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    HasSeparatedBC
      (weightedSLBoundarySol w q (slSeparatedEigenvalue w q γ δ a b n) γ a b)
      (weightedSLBoundarySolDeriv w q (slSeparatedEigenvalue w q γ δ a b n) γ a b) a b γ δ :=
  ⟨weightedSLBoundarySol_left_bc _ _ _ _ _ _,
   weightedSLBoundarySol_slSeparatedEigenvalue_right_bc hab hw hq hc_w hw_lb hγ hδ⟩

/-- **Spectral characterization via right-boundary shooting**: `lam` makes `weightedSLBoundarySol`
satisfy the right boundary condition at `b` iff `lam = slSeparatedEigenvalue w q γ δ a b n` for
some `n : ℕ`. -/
theorem weightedSLBoundarySol_right_bc_iff_exists_slSeparatedEigenvalue
    {w q : ℝ → ℝ} {γ δ a b c_w lam : ℝ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    weightedSLBoundarySol w q lam γ a b b * Real.cos δ +
        weightedSLBoundarySolDeriv w q lam γ a b b * Real.sin δ = 0 ↔
      ∃ n : ℕ, lam = slSeparatedEigenvalue w q γ δ a b n := by
  refine ⟨fun hbc ↦ ?_, fun ⟨n, hn⟩ ↦
    hn ▸ weightedSLBoundarySol_slSeparatedEigenvalue_right_bc hab hw hq hc_w hw_lb hγ hδ⟩
  have hb := right_mem_Icc.mpr hab.le
  rw [weightedSLBoundarySol_eq_mul_sin hab.le hw hq hb,
    weightedSLBoundarySolDeriv_eq_mul_cos hab.le hw hq hb] at hbc
  have hr_ne : weightedSLPruferAmp w q lam (Real.pi - γ) a b b ≠ 0 :=
    weightedSLPruferAmp_ne_zero w q lam (Real.pi - γ) a b b
  have hsin_add : Real.sin (weightedSLPruferPhase w q lam (Real.pi - γ) a b b + δ) = 0 := by
    rw [Real.sin_add]
    have hmul : weightedSLPruferAmp w q lam (Real.pi - γ) a b b *
        (Real.sin (weightedSLPruferPhase w q lam (Real.pi - γ) a b b) * Real.cos δ +
          Real.cos (weightedSLPruferPhase w q lam (Real.pi - γ) a b b) * Real.sin δ) = 0 := by
      linear_combination hbc
    exact (mul_eq_zero.mp hmul).resolve_left hr_ne
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin_add
  have hθb_pos : 0 < weightedSLPruferPhase w q lam (Real.pi - γ) a b b :=
    weightedSLPruferPhase_pos_of_mem_Ioc hw hq (by linarith [hγ.2]) ⟨hab, le_rfl⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    pos_of_mul_pos_left (hm.symm ▸ (by linarith [hθb_pos, hδ.1])) Real.pi_pos.le
  have hm_ge1 : 1 ≤ m := Int.add_one_le_iff.mpr (Int.cast_pos.mp hm_pos)
  let n : ℕ := (m - 1).toNat
  have hm_eq : (m : ℝ) = (n : ℝ) + 1 := by
    have h1 : (m - 1 : ℤ) = (n : ℤ) := (Int.toNat_of_nonneg (by omega : 0 ≤ m - 1)).symm
    exact_mod_cast (by omega : m = (n : ℤ) + 1)
  have hθb_eq : weightedSLPruferPhase w q lam (Real.pi - γ) a b b =
      (n : ℝ) * Real.pi + (Real.pi - δ) := by
    rw [hm_eq, add_mul, one_mul] at hm
    linarith [hm]
  exact ⟨n, (weightedSLPruferPhase_terminal_eq_iff_eq_slSeparatedEigenvalue
    hab hw hq hc_w hw_lb hγ hδ).mp hθb_eq⟩

/-- **Nodal oscillation characterization of `ODE.slSeparatedEigenvalue`**: `lam = λ_n` iff
`(w, q, lam)` admits a nontrivial separated-BC solution on `[a, b]` with exactly `n` zeros in
`Ioo a b`. -/
theorem eq_slSeparatedEigenvalue_iff_exists_separated_ncard
    {w q : ℝ → ℝ} {γ δ a b c_w lam : ℝ} {n : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    lam = slSeparatedEigenvalue w q γ δ a b n ↔
      ∃ y y' : ℝ → ℝ, IsWeightedSLSolOn w q lam a b y y' ∧ HasSeparatedBC y y' a b γ δ ∧
        (∃ x ∈ Icc a b, y x ≠ 0) ∧ {x ∈ Ioo a b | y x = 0}.ncard = n := by
  refine ⟨fun hlam ↦ ?_, fun ⟨y, y', hsol, hbc, hne, hncard⟩ ↦ ?_⟩
  · subst hlam
    refine ⟨weightedSLBoundarySol w q (slSeparatedEigenvalue w q γ δ a b n) γ a b,
      weightedSLBoundarySolDeriv w q (slSeparatedEigenvalue w q γ δ a b n) γ a b,
      isWeightedSLSolOn_weightedSLBoundarySol hab.le hw hq _ γ,
      hasSeparatedBC_weightedSLBoundarySol_slSeparatedEigenvalue hab hw hq hc_w hw_lb hγ hδ,
      ?_, ncard_setOf_mem_Ioo_weightedSLBoundarySol_eq_zero hab hw hq hγ hδ
        (weightedSLPruferPhase_slSeparatedEigenvalue_terminal hab hw hq hc_w hw_lb hγ hδ)⟩
    have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    by_cases hsin : Real.sin γ = 0
    · obtain ⟨x₀, hx₀, hy₀⟩ : ∃ x₀ ∈ Icc a b,
          weightedSLBoundarySol w q (slSeparatedEigenvalue w q γ δ a b n) γ a b x₀ ≠ 0 := by
        by_contra! hall
        have hsol_b := isWeightedSLSolOn_weightedSLBoundarySol hab.le hw hq
          (slSeparatedEigenvalue w q γ δ a b n) γ
        have hd₁ := hsol_b.hasDerivWithinAt_left ha_mem
        have hd₂ : HasDerivWithinAt
            (weightedSLBoundarySol w q (slSeparatedEigenvalue w q γ δ a b n) γ a b) 0
            (Icc a b) a :=
          (hasDerivWithinAt_const a (Icc a b) (0 : ℝ)).congr (fun x hx ↦ hall x hx)
            (hall a ha_mem)
        have huniq := uniqueDiffOn_Icc hab a ha_mem
        have hdy : weightedSLBoundarySolDeriv w q
            (slSeparatedEigenvalue w q γ δ a b n) γ a b a = 0 := by
          rw [← hd₁.derivWithin huniq, hd₂.derivWithin huniq]
        rw [weightedSLBoundarySolDeriv_initial] at hdy
        nlinarith [Real.sin_sq_add_cos_sq γ, hsin, hdy]
      exact ⟨x₀, hx₀, hy₀⟩
    · exact ⟨a, ha_mem, by simpa only [weightedSLBoundarySol_initial] using hsin⟩
  · obtain ⟨c, hy_eq, hy'_eq⟩ := eq_const_mul_weightedSLBoundarySol hsol hbc.1
    have hc_ne : c ≠ 0 := by
      intro hc0
      obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
      exact hx₀_ne (by simpa [hc0] using hy_eq hx₀)
    have hrbc : weightedSLBoundarySol w q lam γ a b b * Real.cos δ +
        weightedSLBoundarySolDeriv w q lam γ a b b * Real.sin δ = 0 := by
      have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
      have hmul : c * (weightedSLBoundarySol w q lam γ a b b * Real.cos δ +
          weightedSLBoundarySolDeriv w q lam γ a b b * Real.sin δ) = 0 := by
        have h2 := hbc.2
        rw [hy_eq hb_mem, hy'_eq hb_mem] at h2
        linear_combination h2
      exact (mul_eq_zero.mp hmul).resolve_left hc_ne
    obtain ⟨k, rfl⟩ := (weightedSLBoundarySol_right_bc_iff_exists_slSeparatedEigenvalue
      hab hw hq hc_w hw_lb hγ hδ).mp hrbc
    have hset : {x ∈ Ioo a b | y x = 0} =
        {x ∈ Ioo a b |
          weightedSLBoundarySol w q (slSeparatedEigenvalue w q γ δ a b k) γ a b x = 0} := by
      ext x
      exact and_congr_right fun hx ↦ by
        rw [hy_eq (Ioo_subset_Icc_self hx), mul_eq_zero_iff_left hc_ne]
    have hk_card : {x ∈ Ioo a b | y x = 0}.ncard = k := by
      rw [hset]
      exact ncard_setOf_mem_Ioo_weightedSLBoundarySol_eq_zero hab hw hq hγ hδ
        (weightedSLPruferPhase_slSeparatedEigenvalue_terminal hab hw hq hc_w hw_lb hγ hδ)
    rw [hk_card] at hncard
    rw [hncard]

/-- **Strict index ordering**: `λ_{n₁} < λ_{n₂}` for `n₁ < n₂`. -/
theorem slSeparatedEigenvalue_lt_slSeparatedEigenvalue
    {w q : ℝ → ℝ} {γ δ a b c_w : ℝ} {n₁ n₂ : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) (hlt : n₁ < n₂) :
    slSeparatedEigenvalue w q γ δ a b n₁ < slSeparatedEigenvalue w q γ δ a b n₂ := by
  rw [← weightedSLPruferPhase_terminal_lt_iff_lt_slSeparatedEigenvalue
      hab hw hq hc_w hw_lb hγ hδ (n := n₂),
    weightedSLPruferPhase_slSeparatedEigenvalue_terminal hab hw hq hc_w hw_lb hγ hδ]
  have hpi : (n₁ : ℝ) * Real.pi < (n₂ : ℝ) * Real.pi :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) Real.pi_pos
  linarith

/-- Strict monotonicity of `n ↦ slSeparatedEigenvalue w q γ δ a b n`. -/
theorem strictMono_slSeparatedEigenvalue
    {w q : ℝ → ℝ} {γ δ a b c_w : ℝ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    StrictMono (slSeparatedEigenvalue w q γ δ a b) :=
  fun _ _ hlt ↦ slSeparatedEigenvalue_lt_slSeparatedEigenvalue hab hw hq hc_w hw_lb hγ hδ hlt

/-- **Potential comparison for `ODE.slSeparatedEigenvalue`**: if `q₁ ≤ᵐ q₂` on `Icc a b`, then
`slSeparatedEigenvalue w q₁ γ δ a b n ≤ slSeparatedEigenvalue w q₂ γ δ a b n`. -/
theorem slSeparatedEigenvalue_mono_potential
    {w q₁ q₂ : ℝ → ℝ} {γ δ a b c_w : ℝ} {n : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b))
    (hq₁ : IntegrableOn q₁ (Icc a b)) (hq₂ : IntegrableOn q₂ (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (hle : q₁ ≤ᵐ[volume.restrict (Icc a b)] q₂) :
    slSeparatedEigenvalue w q₁ γ δ a b n ≤ slSeparatedEigenvalue w q₂ γ δ a b n := by
  rw [← le_weightedSLPruferPhase_terminal_iff_slSeparatedEigenvalue_le
      hab hw hq₁ hc_w hw_lb hγ hδ,
    ← weightedSLPruferPhase_slSeparatedEigenvalue_terminal hab hw hq₂ hc_w hw_lb hγ hδ (n := n)]
  refine weightedSLPruferPhase_le_weightedSLPruferPhase hw hq₂ hw hq₁ le_rfl ?_
    (right_mem_Icc.mpr hab.le)
  filter_upwards [hle] with t ht
  linarith

/-- **Signed weight comparison for `ODE.slSeparatedEigenvalue`**: if
`λ_n(w₂) * w₁ ≤ᵐ λ_n(w₂) * w₂` on `Icc a b`, then `λ_n(w₂) ≤ λ_n(w₁)`. This unifies the
`0 ≤ λ_n` (`w₁ ≤ᵐ w₂`) and `λ_n ≤ 0` (`w₂ ≤ᵐ w₁`) comparison regimes. -/
theorem slSeparatedEigenvalue_le_of_mul_le
    {w₁ w₂ q : ℝ → ℝ} {γ δ a b c₁ c₂ : ℝ} {n : ℕ}
    (hab : a < b) (hw₁ : IntegrableOn w₁ (Icc a b)) (hw₂ : IntegrableOn w₂ (Icc a b))
    (hq : IntegrableOn q (Icc a b))
    (hc₁ : 0 < c₁) (hw₁_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c₁ ≤ w₁ t)
    (hc₂ : 0 < c₂) (hw₂_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c₂ ≤ w₂ t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (hmul_le : (fun t ↦ slSeparatedEigenvalue w₂ q γ δ a b n * w₁ t)
      ≤ᵐ[volume.restrict (Icc a b)]
      fun t ↦ slSeparatedEigenvalue w₂ q γ δ a b n * w₂ t) :
    slSeparatedEigenvalue w₂ q γ δ a b n ≤ slSeparatedEigenvalue w₁ q γ δ a b n := by
  rw [← weightedSLPruferPhase_terminal_le_iff_le_slSeparatedEigenvalue
      hab hw₁ hq hc₁ hw₁_lb hγ hδ,
    ← weightedSLPruferPhase_slSeparatedEigenvalue_terminal hab hw₂ hq hc₂ hw₂_lb hγ hδ (n := n)]
  refine weightedSLPruferPhase_le_weightedSLPruferPhase hw₁ hq hw₂ hq le_rfl ?_
    (right_mem_Icc.mpr hab.le)
  filter_upwards [hmul_le] with t ht
  linarith

/-- **Unconditional almost-everywhere congruence of `ODE.slSeparatedEigenvalue`** on `Icc a b`. -/
theorem slSeparatedEigenvalue_congr_ae
    {w₁ w₂ q₁ q₂ : ℝ → ℝ} {γ δ a b : ℝ} {n : ℕ}
    (hw : w₁ =ᵐ[volume.restrict (Icc a b)] w₂)
    (hq : q₁ =ᵐ[volume.restrict (Icc a b)] q₂) :
    slSeparatedEigenvalue w₁ q₁ γ δ a b n = slSeparatedEigenvalue w₂ q₂ γ δ a b n := by
  classical
  have hlhs_iff :
      (a < b ∧ IntegrableOn w₁ (Icc a b) ∧ IntegrableOn q₁ (Icc a b) ∧
        (∃ c_w > 0, ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w₁ t) ∧
        γ ∈ Ioc 0 Real.pi ∧ δ ∈ Ico 0 Real.pi) ↔
      (a < b ∧ IntegrableOn w₂ (Icc a b) ∧ IntegrableOn q₂ (Icc a b) ∧
        (∃ c_w > 0, ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w₂ t) ∧
        γ ∈ Ioc 0 Real.pi ∧ δ ∈ Ico 0 Real.pi) := by
    refine ⟨fun ⟨hab, hw₁, hq₁, ⟨c, hc, hlb⟩, hγ, hδ⟩ ↦ ⟨hab, hw₁.congr hw, hq₁.congr hq,
      ⟨c, hc, by filter_upwards [hlb, hw] with t ht heq; rw [← heq]; exact ht⟩, hγ, hδ⟩,
      fun ⟨hab, hw₂, hq₂, ⟨c, hc, hlb⟩, hγ, hδ⟩ ↦ ⟨hab, hw₂.congr hw.symm, hq₂.congr hq.symm,
      ⟨c, hc, by filter_upwards [hlb, hw] with t ht heq; rw [heq]; exact ht⟩, hγ, hδ⟩⟩
  by_cases h₁ : a < b ∧ IntegrableOn w₁ (Icc a b) ∧ IntegrableOn q₁ (Icc a b) ∧
      (∃ c_w > 0, ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w₁ t) ∧
      γ ∈ Ioc 0 Real.pi ∧ δ ∈ Ico 0 Real.pi
  · have h₂ := hlhs_iff.mp h₁
    obtain ⟨c₁, hc₁, hlb₁⟩ := h₁.2.2.2.1
    obtain ⟨c₂, hc₂, hlb₂⟩ := h₂.2.2.2.1
    have hθ := eqOn_weightedSLPruferPhase_of_ae_eq (lam := slSeparatedEigenvalue w₁ q₁ γ δ a b n)
      (θ₀ := Real.pi - γ) h₁.2.1 h₁.2.2.1 hw hq (right_mem_Icc.mpr h₁.1.le)
    rw [weightedSLPruferPhase_slSeparatedEigenvalue_terminal h₁.1 h₁.2.1 h₁.2.2.1 hc₁ hlb₁
        h₁.2.2.2.2.1 h₁.2.2.2.2.2] at hθ
    exact (weightedSLPruferPhase_terminal_eq_iff_eq_slSeparatedEigenvalue h₂.1 h₂.2.1 h₂.2.2.1
      hc₂ hlb₂ h₂.2.2.2.2.1 h₂.2.2.2.2.2).mp hθ.symm
  · have h₂ := mt hlhs_iff.mpr h₁
    rw [slSeparatedEigenvalue_def, dite_eq_right_iff.mpr (fun h ↦ absurd h h₁),
      slSeparatedEigenvalue_def, dite_eq_right_iff.mpr (fun h ↦ absurd h h₂)]

/-- **Additive weighted-potential shift law**: `λ_n(w, q + c * w) = λ_n(w, q) + c`. -/
theorem slSeparatedEigenvalue_add_const_mul_weight
    {w q : ℝ → ℝ} {γ δ a b c_w : ℝ} {n : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) (c : ℝ) :
    slSeparatedEigenvalue w (fun t ↦ q t + c * w t) γ δ a b n =
      slSeparatedEigenvalue w q γ δ a b n + c := by
  have hq_c : IntegrableOn (fun t ↦ q t + c * w t) (Icc a b) := hq.add (hw.const_mul c)
  symm
  rw [← weightedSLPruferPhase_terminal_eq_iff_eq_slSeparatedEigenvalue
      hab hw hq_c hc_w hw_lb hγ hδ,
    weightedSLPruferPhase_add_const_mul_weight hab.le hw hq c (right_mem_Icc.mpr hab.le),
    weightedSLPruferPhase_slSeparatedEigenvalue_terminal hab hw hq hc_w hw_lb hγ hδ]

/-- **Dirichlet eigenvalue bridge**: at `(γ, δ) = (π, 0)` and constant positive weight `w ≡ c_w`,
`slSeparatedEigenvalue (fun _ ↦ c_w) q π 0 a b n = slDirichletEigenvalue q a b (n + 1) / c_w`. -/
theorem slSeparatedEigenvalue_const_weight_eq_dirichlet
    {q : ℝ → ℝ} {a b c_w : ℝ} {n : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hc_w : 0 < c_w) :
    slSeparatedEigenvalue (fun _ ↦ c_w) q Real.pi 0 a b n =
      slDirichletEigenvalue q a b (n + 1) / c_w := by
  have hw : IntegrableOn (fun _ ↦ c_w) (Icc a b) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hw_lb : ∀ᵐ _ ∂volume.restrict (Icc a b), c_w ≤ c_w := Eventually.of_forall fun _ ↦ le_rfl
  have hγ : Real.pi ∈ Ioc 0 Real.pi := ⟨Real.pi_pos, le_rfl⟩
  have hδ : (0 : ℝ) ∈ Ico 0 Real.pi := ⟨le_rfl, Real.pi_pos⟩
  symm
  rw [← weightedSLPruferPhase_terminal_eq_iff_eq_slSeparatedEigenvalue
      hab hw hq hc_w hw_lb hγ hδ]
  have hb := right_mem_Icc.mpr hab.le
  have hw1 : IntegrableOn (1 : ℝ → ℝ) (Icc a b) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hphase_eq :
      weightedSLPruferPhase (fun _ ↦ c_w) q (slDirichletEigenvalue q a b (n + 1) / c_w)
        (Real.pi - Real.pi) a b b =
        weightedSLPruferPhase 1 q (slDirichletEigenvalue q a b (n + 1)) 0 a b b := by
    refine eqOn_weightedSLPruferPhase_of_eq_intervalIntegral hab.le hw1 hq
      ((continuousOn_weightedSLPruferPhase hab.le hw hq _ _).congr fun _ _ ↦ rfl)
      (fun y hy ↦ ?_) hb
    have hint := weightedSLPruferPhase_eq_intervalIntegral
      (w := fun _ ↦ c_w) (q := q)
      (lam := slDirichletEigenvalue q a b (n + 1) / c_w) (θ₀ := Real.pi - Real.pi)
      hab.le hw hq hy
    have hrew : ∀ t, (slDirichletEigenvalue q a b (n + 1) / c_w) * c_w - q t =
        slDirichletEigenvalue q a b (n + 1) * (1 : ℝ → ℝ) t - q t := fun t ↦ by
      simp only [Pi.one_apply, mul_one, div_mul_cancel₀ _ hc_w.ne']
    simpa only [sub_self, hrew] using hint
  rw [hphase_eq, weightedSLPruferPhase_one_zero_eq hab.le hq hb,
    slPruferPhase_slDirichletEigenvalue_terminal hab hq (Nat.succ_pos n)]
  push_cast; ring

end SeparatedEigenvalues

/-! ### 2. $L^2_w$-Normalized Eigenfunctions, Positivity of Ground Mode, and Zero Sets -/

section NormalizedSeparatedEigenfunctions

private lemma setIntegral_weight_mul_boundarySol_sq_pos
    {w q : ℝ → ℝ} {lam γ a b c_w : ℝ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t) :
    0 < ∫ x in Icc a b, w x * (weightedSLBoundarySol w q lam γ a b x) ^ 2 := by
  let y := weightedSLBoundarySol w q lam γ a b
  have hsol := isWeightedSLSolOn_weightedSLBoundarySol hab.le hw hq lam γ
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hex_ne : ∃ x₀ ∈ Icc a b, y x₀ ≠ 0 := by
    by_cases hsin : Real.sin γ = 0
    · by_contra! hall
      have hd₁ := hsol.hasDerivWithinAt_left ha_mem
      have hd₂ : HasDerivWithinAt y 0 (Icc a b) a :=
        (hasDerivWithinAt_const a (Icc a b) (0 : ℝ)).congr (fun x hx ↦ hall x hx) (hall a ha_mem)
      have huniq := uniqueDiffOn_Icc hab a ha_mem
      have hdy : weightedSLBoundarySolDeriv w q lam γ a b a = 0 := by
        rw [← hd₁.derivWithin huniq, hd₂.derivWithin huniq]
      rw [weightedSLBoundarySolDeriv_initial] at hdy
      nlinarith [Real.sin_sq_add_cos_sq γ, hsin, hdy]
    · exact ⟨a, ha_mem, by simpa only [y, weightedSLBoundarySol_initial] using hsin⟩
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hex_ne
  let g : ℝ → ℝ := fun x ↦ (y x) ^ 2
  have hg_cont : ContinuousOn g (Icc a b) := hsol.continuousOn_left.pow 2
  have hg_pos₀ : 0 < g x₀ := sq_pos_of_ne_zero hx₀_ne
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp (hg_cont x₀ hx₀) (g x₀ / 2)
    (half_pos hg_pos₀)
  have hex_sub : ∃ c₁ d₁ : ℝ, a ≤ c₁ ∧ c₁ < d₁ ∧ d₁ ≤ b ∧ ∀ x ∈ Icc c₁ d₁, 0 < g x := by
    by_cases hx₀b : x₀ < b
    · let d₁ := min b (x₀ + δ / 2)
      refine ⟨x₀, d₁, hx₀.1, lt_min hx₀b (by linarith), min_le_left _ _, fun x hx ↦ ?_⟩
      have hx_ab : x ∈ Icc a b := ⟨hx₀.1.trans hx.1, hx.2.trans (min_le_left _ _)⟩
      have hdist : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        linarith [hx.2.trans (min_le_right b (x₀ + δ / 2))]
      have hclose := hδ_ball hx_ab hdist
      rw [Real.dist_eq] at hclose
      linarith [(abs_lt.mp hclose).1]
    · have hx₀_eq : x₀ = b := le_antisymm hx₀.2 (not_lt.mp hx₀b)
      let c₁ := max a (b - δ / 2)
      refine ⟨c₁, b, le_max_left _ _, max_lt hab (by linarith), le_rfl, fun x hx ↦ ?_⟩
      have hx_ab : x ∈ Icc a b := ⟨(le_max_left _ _).trans hx.1, hx.2⟩
      have hdist : dist x x₀ < δ := by
        rw [hx₀_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
        linarith [(le_max_right a (b - δ / 2)).trans hx.1]
      have hclose := hδ_ball hx_ab hdist
      rw [Real.dist_eq] at hclose
      linarith [(abs_lt.mp hclose).1]
  obtain ⟨c₁, d₁, hac₁, hc₁d₁, hd₁b, hpos_sub⟩ := hex_sub
  have hg_iv : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hg_cont.integrableOn_Icc
  have hint_sub : 0 < ∫ x in c₁..d₁, g x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (hg_iv.mono_set (uIcc_of_le hc₁d₁.le ▸ uIcc_of_le hab.le ▸ Icc_subset_Icc hac₁ hd₁b))
      (fun x hx ↦ hpos_sub x (Ioo_subset_Icc_self hx)) hc₁d₁
  have hint_ab : 0 < ∫ x in Icc a b, g x := by
    have hle := intervalIntegral.integral_mono_interval hac₁ hc₁d₁.le hd₁b
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hg_iv
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc] at hle
    exact hint_sub.trans_le hle
  have hcw_pos : 0 < ∫ x in Icc a b, c_w * g x := by
    rw [integral_const_mul]; exact mul_pos hc_w hint_ab
  have hwy_int : IntegrableOn (fun x ↦ w x * g x) (Icc a b) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    refine (hw.norm.mul_const (max M 0)).mono'
      (hw.aestronglyMeasurable.mul (hg_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 0)) (norm_nonneg _)
  have hcw_int : IntegrableOn (fun x ↦ c_w * g x) (Icc a b) :=
    hg_cont.integrableOn_Icc.const_mul c_w
  refine hcw_pos.trans_le (integral_mono_ae hcw_int hwy_int ?_)
  filter_upwards [hw_lb] with x hx
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

/-- $L^2_w([a, b])$-normalization factor `√(∫ x in Icc a b, w x * φ_n(x)^2)` of the `n`-th
separated-boundary eigenmode. -/
@[expose] noncomputable def slSeparatedNorm
    (w q : ℝ → ℝ) (γ δ a b : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (∫ x in Icc a b,
    w x * (weightedSLBoundarySol w q (slSeparatedEigenvalue w q γ δ a b n) γ a b x) ^ 2)

/-- Definitional unfolding of `ODE.slSeparatedNorm`. -/
theorem slSeparatedNorm_def (w q : ℝ → ℝ) (γ δ a b : ℝ) (n : ℕ) :
    slSeparatedNorm w q γ δ a b n = Real.sqrt (∫ x in Icc a b,
      w x * (weightedSLBoundarySol w q (slSeparatedEigenvalue w q γ δ a b n) γ a b x) ^ 2) :=
  rfl

/-- Strict positivity `0 < slSeparatedNorm w q γ δ a b n`. -/
theorem slSeparatedNorm_pos {w q : ℝ → ℝ} {γ δ a b c_w : ℝ} {n : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t) :
    0 < slSeparatedNorm w q γ δ a b n :=
  Real.sqrt_pos.mpr (setIntegral_weight_mul_boundarySol_sq_pos hab hw hq hc_w hw_lb)

/-- Canonical $L^2_w$-normalized `n`-th **separated-boundary eigenfunction** `φ_n = y_n / N_n`. -/
@[expose] noncomputable def slSeparatedEigenfun
    (w q : ℝ → ℝ) (γ δ a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  weightedSLBoundarySol w q (slSeparatedEigenvalue w q γ δ a b n) γ a b x /
    slSeparatedNorm w q γ δ a b n

/-- Derivative component `φ_n' = y_n' / N_n` of `ODE.slSeparatedEigenfun`. -/
@[expose] noncomputable def slSeparatedEigenfunDeriv
    (w q : ℝ → ℝ) (γ δ a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  weightedSLBoundarySolDeriv w q (slSeparatedEigenvalue w q γ δ a b n) γ a b x /
    slSeparatedNorm w q γ δ a b n

/-- Definitional unfolding of `ODE.slSeparatedEigenfun`. -/
theorem slSeparatedEigenfun_def (w q : ℝ → ℝ) (γ δ a b : ℝ) (n : ℕ) (x : ℝ) :
    slSeparatedEigenfun w q γ δ a b n x =
      weightedSLBoundarySol w q (slSeparatedEigenvalue w q γ δ a b n) γ a b x /
        slSeparatedNorm w q γ δ a b n := rfl

/-- Definitional unfolding of `ODE.slSeparatedEigenfunDeriv`. -/
theorem slSeparatedEigenfunDeriv_def (w q : ℝ → ℝ) (γ δ a b : ℝ) (n : ℕ) (x : ℝ) :
    slSeparatedEigenfunDeriv w q γ δ a b n x =
      weightedSLBoundarySolDeriv w q (slSeparatedEigenvalue w q γ δ a b n) γ a b x /
        slSeparatedNorm w q γ δ a b n := rfl

/-- Left-endpoint value `φ_n(a) = sin γ / N_n` of `ODE.slSeparatedEigenfun`. -/
@[simp]
theorem slSeparatedEigenfun_left (w q : ℝ → ℝ) (γ δ a b : ℝ) (n : ℕ) :
    slSeparatedEigenfun w q γ δ a b n a = Real.sin γ / slSeparatedNorm w q γ δ a b n := by
  simp [slSeparatedEigenfun_def]

/-- Left-endpoint derivative `φ_n'(a) = -cos γ / N_n` of `ODE.slSeparatedEigenfunDeriv`. -/
@[simp]
theorem slSeparatedEigenfunDeriv_left (w q : ℝ → ℝ) (γ δ a b : ℝ) (n : ℕ) :
    slSeparatedEigenfunDeriv w q γ δ a b n a =
      -Real.cos γ / slSeparatedNorm w q γ δ a b n := by
  simp [slSeparatedEigenfunDeriv_def]

/-- `(slSeparatedEigenfun, slSeparatedEigenfunDeriv)` solves the weighted Sturm–Liouville
equation at `λ_n = slSeparatedEigenvalue w q γ δ a b n`. -/
theorem isWeightedSLSolOn_slSeparatedEigenfun {w q : ℝ → ℝ} {γ δ a b : ℝ} {n : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b)) :
    IsWeightedSLSolOn w q (slSeparatedEigenvalue w q γ δ a b n) a b
      (slSeparatedEigenfun w q γ δ a b n) (slSeparatedEigenfunDeriv w q γ δ a b n) :=
  ((isWeightedSLSolOn_weightedSLBoundarySol hab.le hw hq _ γ).const_mul
    (slSeparatedNorm w q γ δ a b n)⁻¹).congr EventuallyEq.rfl EventuallyEq.rfl
    (fun x _ ↦ by rw [slSeparatedEigenfun_def, div_eq_inv_mul])
    (fun x _ ↦ by rw [slSeparatedEigenfunDeriv_def, div_eq_inv_mul])

/-- `ODE.slSeparatedEigenfun` satisfies separated boundary conditions `(γ, δ)`. -/
theorem hasSeparatedBC_slSeparatedEigenfun
    {w q : ℝ → ℝ} {γ δ a b c_w : ℝ} {n : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    HasSeparatedBC (slSeparatedEigenfun w q γ δ a b n)
      (slSeparatedEigenfunDeriv w q γ δ a b n) a b γ δ :=
  ((hasSeparatedBC_weightedSLBoundarySol_slSeparatedEigenvalue
    hab hw hq hc_w hw_lb hγ hδ).const_mul (slSeparatedNorm w q γ δ a b n)⁻¹).imp
    (fun h ↦ by simpa only [slSeparatedEigenfun_def, slSeparatedEigenfunDeriv_def,
      div_eq_inv_mul] using h)
    (fun h ↦ by simpa only [slSeparatedEigenfun_def, slSeparatedEigenfunDeriv_def,
      div_eq_inv_mul] using h)

/-- **Unit $L^2_w([a, b])$ norm**: `∫ x in Icc a b, w x * (φ_n x)^2 = 1`. -/
theorem setIntegral_weight_mul_slSeparatedEigenfun_sq
    {w q : ℝ → ℝ} {γ δ a b c_w : ℝ} {n : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t) :
    ∫ x in Icc a b, w x * (slSeparatedEigenfun w q γ δ a b n x) ^ 2 = 1 := by
  have hnorm_pos := slSeparatedNorm_pos (γ := γ) (δ := δ) (n := n) hab hw hq hc_w hw_lb
  have hint_pos := setIntegral_weight_mul_boundarySol_sq_pos (γ := γ)
    (lam := slSeparatedEigenvalue w q γ δ a b n) hab hw hq hc_w hw_lb
  have hrew : (fun x ↦ w x * (slSeparatedEigenfun w q γ δ a b n x) ^ 2) =
      fun x ↦ w x * (weightedSLBoundarySol w q (slSeparatedEigenvalue w q γ δ a b n) γ a b x) ^ 2 /
        (slSeparatedNorm w q γ δ a b n) ^ 2 := by
    ext x; rw [slSeparatedEigenfun_def, div_pow, mul_div_assoc]
  rw [hrew, integral_div]
  have hsq : (slSeparatedNorm w q γ δ a b n) ^ 2 =
      ∫ x in Icc a b, w x *
        (weightedSLBoundarySol w q (slSeparatedEigenvalue w q γ δ a b n) γ a b x) ^ 2 := by
    rw [slSeparatedNorm_def, Real.sq_sqrt hint_pos.le]
  rw [← hsq]
  exact div_self (pow_ne_zero 2 hnorm_pos.ne')

/-- **$L^2_w([a, b])$ orthogonality** of distinct separated-boundary eigenfunctions (`n₁ ≠ n₂`). -/
theorem setIntegral_weight_mul_slSeparatedEigenfun_mul_eq_zero_of_ne
    {w q : ℝ → ℝ} {γ δ a b c_w : ℝ} {n₁ n₂ : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) (hne : n₁ ≠ n₂) :
    ∫ x in Icc a b,
      w x * (slSeparatedEigenfun w q γ δ a b n₁ x * slSeparatedEigenfun w q γ δ a b n₂ x) =
      0 := by
  have hsol₁ := isWeightedSLSolOn_slSeparatedEigenfun (n := n₁) (γ := γ) (δ := δ) hab hw hq
  have hsol₂ := isWeightedSLSolOn_slSeparatedEigenfun (n := n₂) (γ := γ) (δ := δ) hab hw hq
  have hbc₁ := hasSeparatedBC_slSeparatedEigenfun (n := n₁) hab hw hq hc_w hw_lb hγ hδ
  have hbc₂ := hasSeparatedBC_slSeparatedEigenfun (n := n₂) hab hw hq hc_w hw_lb hγ hδ
  have hgl := green_lagrange_wronskian_weighted hsol₁ hsol₂
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  rw [hasSeparatedBC_wronskian_sub_eq_zero hbc₁ hbc₂] at hgl
  have hrew : (∫ x in a..b, ((q x - slSeparatedEigenvalue w q γ δ a b n₂ * w x) -
        (q x - slSeparatedEigenvalue w q γ δ a b n₁ * w x)) *
      slSeparatedEigenfun w q γ δ a b n₁ x * slSeparatedEigenfun w q γ δ a b n₂ x) =
      (-(slSeparatedEigenvalue w q γ δ a b n₂ - slSeparatedEigenvalue w q γ δ a b n₁)) *
        ∫ x in Icc a b, w x *
          (slSeparatedEigenfun w q γ δ a b n₁ x * slSeparatedEigenfun w q γ δ a b n₂ x) := by
    have hpt : ∀ x, ((q x - slSeparatedEigenvalue w q γ δ a b n₂ * w x) -
          (q x - slSeparatedEigenvalue w q γ δ a b n₁ * w x)) *
        slSeparatedEigenfun w q γ δ a b n₁ x * slSeparatedEigenfun w q γ δ a b n₂ x =
        (-(slSeparatedEigenvalue w q γ δ a b n₂ - slSeparatedEigenvalue w q γ δ a b n₁)) *
          (w x * (slSeparatedEigenfun w q γ δ a b n₁ x *
            slSeparatedEigenfun w q γ δ a b n₂ x)) := fun x ↦ by ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab.le,
      ← integral_Icc_eq_integral_Ioc]
  rw [hrew] at hgl
  have hlam_ne : slSeparatedEigenvalue w q γ δ a b n₁ ≠
      slSeparatedEigenvalue w q γ δ a b n₂ := fun heq ↦
    hne ((strictMono_slSeparatedEigenvalue hab hw hq hc_w hw_lb hγ hδ).injective heq)
  have hcoeff_ne : -(slSeparatedEigenvalue w q γ δ a b n₂ -
      slSeparatedEigenvalue w q γ δ a b n₁) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hlam_ne.symm)
  exact (mul_eq_zero.mp hgl.symm).resolve_left hcoeff_ne

/-- **One-dimensional eigenspace proportionality**: every weighted solution `(y, y')` at `λ_n`
satisfying the left boundary condition `γ` is a constant scalar multiple of `φ_n` on `Icc a b`. -/
theorem eqOn_const_mul_slSeparatedEigenfun
    {w q y y' : ℝ → ℝ} {γ δ a b c_w : ℝ} {n : ℕ}
    (hab : a < b) (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hsol : IsWeightedSLSolOn w q (slSeparatedEigenvalue w q γ δ a b n) a b y y')
    (hleft : y a * Real.cos γ + y' a * Real.sin γ = 0) :
    ∃ c : ℝ, EqOn y (fun x ↦ c * slSeparatedEigenfun w q γ δ a b n x) (Icc a b) ∧
      EqOn y' (fun x ↦ c * slSeparatedEigenfunDeriv w q γ δ a b n x) (Icc a b) := by
  obtain ⟨c₀, hy_eq, hy'_eq⟩ := eq_const_mul_weightedSLBoundarySol hsol hleft
  let N := slSeparatedNorm w q γ δ a b n
  have hN_ne := (slSeparatedNorm_pos (γ := γ) (δ := δ) (n := n)
    hab hsol.integrableOn_weight hsol.integrableOn_potential hc_w hw_lb).ne'
  refine ⟨c₀ * N, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only; rw [hy_eq hx, slSeparatedEigenfun_def]; dsimp only [N]; field_simp [hN_ne]
  · dsimp only; rw [hy'_eq hx, slSeparatedEigenfunDeriv_def]; dsimp only [N]; field_simp [hN_ne]

/-- Strict positivity of the ground-mode left shooting solution
`weightedSLBoundarySol w q (slSeparatedEigenvalue w q γ δ a b 0) γ a b` on `(a, b)`. -/
theorem slSeparatedEigenfun_zero_pos_of_mem_Ioo
    {w q : ℝ → ℝ} {γ δ a b c_w x : ℝ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) (hx : x ∈ Ioo a b) :
    0 < weightedSLBoundarySol w q (slSeparatedEigenvalue w q γ δ a b 0) γ a b x := by
  let lam₀ := slSeparatedEigenvalue w q γ δ a b 0
  let θ := weightedSLPruferPhase w q lam₀ (Real.pi - γ) a b
  have hθ_b : θ b = Real.pi - δ := by
    simpa only [θ, lam₀, Nat.cast_zero, zero_mul, zero_add] using
      weightedSLPruferPhase_slSeparatedEigenvalue_terminal hab hw hq hc_w hw_lb hγ hδ (n := 0)
  have hθ_pos : 0 < θ x :=
    weightedSLPruferPhase_pos_of_mem_Ioc hw hq (by linarith [hγ.2]) (Ioo_subset_Ioc_self hx)
  have hθ_lt_pi : θ x < Real.pi := by
    by_contra! hge
    rcases hge.eq_or_lt with heq | hlt
    · have heq' :
          weightedSLPruferPhase w q lam₀ (Real.pi - γ) a b x = ((1 : ℤ) : ℝ) * Real.pi := by
        simpa [θ] using heq.symm
      have hgt_b := weightedSLPruferPhase_gt_of_eq_int_mul_pi (k := 1) (w := w) (q := q)
        (lam := lam₀) (θ₀ := Real.pi - γ) hw hq (Ioo_subset_Icc_self hx) heq' ⟨hx.2, le_rfl⟩
      rw [show θ b = weightedSLPruferPhase w q lam₀ (Real.pi - γ) a b b from rfl] at hθ_b
      simp only [Int.cast_one, one_mul] at hgt_b
      linarith [hδ.1]
    · obtain ⟨c, hc, hθc⟩ := intermediate_value_Icc hx.1.le
        ((continuousOn_weightedSLPruferPhase hab.le hw hq lam₀ (Real.pi - γ)).mono
          (Icc_subset_Icc_right hx.2.le))
        ⟨by rw [weightedSLPruferPhase_initial]; linarith [hγ.1], hlt.le⟩
      have hc_lt_b : c < b := hc.2.trans_lt hx.2
      have hθc' :
          weightedSLPruferPhase w q lam₀ (Real.pi - γ) a b c = ((1 : ℤ) : ℝ) * Real.pi := by
        simpa using hθc
      have hgt_b := weightedSLPruferPhase_gt_of_eq_int_mul_pi (k := 1) (w := w) (q := q)
        (lam := lam₀) (θ₀ := Real.pi - γ) hw hq ⟨hc.1, hc.2.trans hx.2.le⟩ hθc'
        ⟨hc_lt_b, le_rfl⟩
      simp only [Int.cast_one, one_mul] at hgt_b
      linarith [hθ_b, hδ.1]
  rw [weightedSLBoundarySol_eq_mul_sin hab.le hw hq (Ioo_subset_Icc_self hx)]
  exact mul_pos (weightedSLPruferAmp_pos w q lam₀ (Real.pi - γ) a b x)
    (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi)

/-- Negative version of ground-mode interior positivity (`weightedSLBoundarySol` is strictly
positive on `(a, b)`, so never vanishes on `(a, b)`). -/
theorem slSeparatedEigenfun_zero_neg_of_mem_Ioo
    {w q : ℝ → ℝ} {γ δ a b c_w x : ℝ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) (hx : x ∈ Ioo a b) :
    slSeparatedEigenfun w q γ δ a b 0 x ≠ 0 := by
  rw [slSeparatedEigenfun_def]
  exact div_ne_zero
    (slSeparatedEigenfun_zero_pos_of_mem_Ioo hab hw hq hc_w hw_lb hγ hδ hx).ne'
    (slSeparatedNorm_pos hab hw hq hc_w hw_lb).ne'

/-- **Strict positivity of the normalized ground eigenfunction `φ₀`** on `Ioo a b`. -/
theorem slSeparatedEigenfun_pos_of_mem_Ioo
    {w q : ℝ → ℝ} {γ δ a b c_w x : ℝ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) (hx : x ∈ Ioo a b) :
    0 < slSeparatedEigenfun w q γ δ a b 0 x :=
  div_pos (slSeparatedEigenfun_zero_pos_of_mem_Ioo hab hw hq hc_w hw_lb hγ hδ hx)
    (slSeparatedNorm_pos hab hw hq hc_w hw_lb)

/-- **Exact interior nodal count** of `ODE.slSeparatedEigenfun`: `φ_n` has `n` zeros in
`Ioo a b`. -/
theorem ncard_setOf_mem_Ioo_slSeparatedEigenfun_eq_zero
    {w q : ℝ → ℝ} {γ δ a b c_w : ℝ} {n : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    {x ∈ Ioo a b | slSeparatedEigenfun w q γ δ a b n x = 0}.ncard = n := by
  have hN_ne := (slSeparatedNorm_pos (γ := γ) (δ := δ) (n := n) hab hw hq hc_w hw_lb).ne'
  have hset : {x ∈ Ioo a b | slSeparatedEigenfun w q γ δ a b n x = 0} =
      {x ∈ Ioo a b |
        weightedSLBoundarySol w q (slSeparatedEigenvalue w q γ δ a b n) γ a b x = 0} := by
    ext x
    exact and_congr_right fun _ ↦ by
      rw [slSeparatedEigenfun_def, div_eq_zero_iff, or_iff_left hN_ne]
  rw [hset]
  exact ncard_setOf_mem_Ioo_weightedSLBoundarySol_eq_zero hab hw hq hγ hδ
    (weightedSLPruferPhase_slSeparatedEigenvalue_terminal hab hw hq hc_w hw_lb hγ hδ)

/-- **Measure zero of the eigenfunction zero set**: `{x ∈ Icc a b | φ_n x = 0}` is finite and
hence has Lebesgue measure `0`. -/
theorem measure_setOf_slSeparatedEigenfun_eq_zero
    {w q : ℝ → ℝ} {γ δ a b c_w : ℝ} {n : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hγ : γ ∈ Ioc 0 Real.pi) :
    volume {x ∈ Icc a b | slSeparatedEigenfun w q γ δ a b n x = 0} = 0 := by
  have hN_ne := (slSeparatedNorm_pos (γ := γ) (δ := δ) (n := n) hab hw hq hc_w hw_lb).ne'
  have hfin_ioo :
      {x ∈ Ioo a b | slSeparatedEigenfun w q γ δ a b n x = 0}.Finite := by
    have hset : {x ∈ Ioo a b | slSeparatedEigenfun w q γ δ a b n x = 0} =
        {x ∈ Ioo a b |
          weightedSLBoundarySol w q (slSeparatedEigenvalue w q γ δ a b n) γ a b x = 0} := by
      ext x
      exact and_congr_right fun _ ↦ by
        rw [slSeparatedEigenfun_def, div_eq_zero_iff, or_iff_left hN_ne]
    rw [hset]
    exact finite_setOf_mem_Ioo_weightedSLBoundarySol_eq_zero hw hq hγ
  have hsub : {x ∈ Icc a b | slSeparatedEigenfun w q γ δ a b n x = 0} ⊆
      ({x ∈ Ioo a b | slSeparatedEigenfun w q γ δ a b n x = 0} ∪ ({a, b} : Set ℝ)) := by
    intro x ⟨hx, hzx⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨⟨hax, hxb⟩, hzx⟩
  exact ((hfin_ioo.union (Set.toFinite ({a, b} : Set ℝ))).subset hsub).measure_zero volume

end NormalizedSeparatedEigenfunctions

end ODE
