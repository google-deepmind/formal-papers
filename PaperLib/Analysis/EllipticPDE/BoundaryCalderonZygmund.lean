module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Meta.Megatheorem
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.EllipticPDE.BoundaryEstimate
import PaperLib.Analysis.EllipticPDE.DirichletExistence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.PDE.Regularity.Hessian.Interval
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Global Boundary Calderón–Zygmund `W^{2,p}` Regularity and Strong Dirichlet Solvability

This module provides the canonical global boundary Calderón–Zygmund `W^{2,p}` (`1 < p < ∞`)
a priori estimate and strong Dirichlet solvability pillars on bounded `C^{1,1}` domains
(Calderón–Zygmund 1952; Agmon–Douglis–Nirenberg 1959; Gilbarg–Trudinger 2001), together with
standard structural corollaries and base cases under standard Lean axioms and sharpness
counterexamples.

## Main declarations

* `TauCeti.PDE.HasZeroDirichletTrace`: canonical `W^{2,p}(Ω, μ) ∩ W^{1,p}_0(Ω, μ)` homogeneous
  Dirichlet boundary-condition predicate (`Wkp.firstOrder 1 u ∈ w1p0Submodule mu Omega p`) for any
  additive Haar measure `μ`, with `_def`/`_iff`, linear-subspace (`zero`, `add`, `sub`, `neg`,
  `smul`), classical-vanishing-boundary, and non-tautology negative witness
  (`TauCeti.PDE.exists_not_hasZeroDirichletTrace_ball`) API.
* `TauCeti.PDE.calderonZygmund_oneDim_Ioo_base`: proved under standard Lean axioms,
  one-dimensional base case on `(a, b) ⊆ ℝ`
  giving unique strong `W^{2,p} ∩ W^{1,p}_0` solvability and the explicit global coercive bound.
* `TauCeti.PDE.calderonZygmund_ball_quadratic_strong_witness`: proved under standard Lean axioms,
  active nontrivial strong
  `W^{2,p} ∩ W^{1,p}_0` witness `q(x) = R² - ‖x‖²` on `B_R(0) ⊆ ℝⁿ` (`n ≥ 1`) with `Δq = -2n`.
* `TauCeti.PDE.not_unique_strong_dirichlet_eigenvalue`: sharpness under standard Lean axioms
  counterexample on
  `(0, 1) ⊆ ℝ¹` (`c = π²`) via `sin(π x₀)` refuting uniqueness and coercive bounds without `c ≤ 0`.
* `TauCeti.PDE.calderonZygmund_global_w2p_estimate`: proved under standard Lean axioms, global
  boundary `W^{2,p}`
  (`1 < p < ∞`) a priori estimate on bounded `C^{1,1}` domains for any additive Haar measure `μ`,
  and its (under standard Lean axioms) classical `C²` compatibility consequence
  `TauCeti.PDE.calderonZygmund_global_w2p_classical_estimate`.
* `TauCeti.PDE.calderonZygmund_dirichlet_w2p_existsUnique`: canonical global strong `W^{2,p}`
  (`1 < p < ∞`) Dirichlet solvability and coercive bound on bounded `C^{1,1}` domains (`c ≤ 0`).
* `TauCeti.PDE.calderonZygmund_global_w2p_coercive_estimate`,
  `TauCeti.PDE.calderonZygmund_dirichlet_w2p_stability`,
  `TauCeti.PDE.calderonZygmund_dirichlet_w2p_inhomogeneous_existsUnique`,
  `TauCeti.PDE.calderonZygmund_dirichlet_w2p_poisson`,
  `TauCeti.PDE.calderonZygmund_dirichlet_w2p_ball`: `@[megatheorem_corollary]` consequences
  (coercive bound, Lipschitz stability, inhomogeneous data, Poisson, balls) for any additive Haar
  measure `μ`.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

/-! ### Private (under standard Lean axioms) analytic helpers -/

section OpLinearity

variable {n : ℕ} {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (c : EuclideanSpace ℝ (Fin n) → ℝ)

/-- `strongNonDivergenceOp` is subtractive almost everywhere on `Ω`. -/
private lemma strongNonDivergenceOp_sub_ae (u v : Wkp mu Omega p 2) :
    strongNonDivergenceOp a b c (u - v) =ᵐ[mu.restrict Omega]
      fun x ↦ strongNonDivergenceOp a b c u x - strongNonDivergenceOp a b c v x := by
  have hv : Wkp.value 2 (u - v) = Wkp.value 2 u - Wkp.value 2 v := by
    rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
  have hg : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (u - v)) =
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) -
        Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) := by
    rw [← Wkp.lowerOrderL_apply, map_sub, ← Wkp.iteratedGradientL_apply, map_sub,
      Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply,
      Wkp.iteratedGradientL_apply, Wkp.iteratedGradientL_apply]
  have hh : Wkp.iteratedGradient 1 (u - v) =
      Wkp.iteratedGradient 1 u - Wkp.iteratedGradient 1 v := by
    rw [← Wkp.iteratedGradientL_apply, map_sub,
      Wkp.iteratedGradientL_apply, Wkp.iteratedGradientL_apply]
  filter_upwards [Lp.coeFn_sub (Wkp.value 2 u) (Wkp.value 2 v),
    Lp.coeFn_sub (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)),
    Lp.coeFn_sub (Wkp.iteratedGradient 1 u) (Wkp.iteratedGradient 1 v)] with x hxv hxg hxh
  rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, strongNonDivergenceOp_apply,
    hv, hg, hh, hxv, hxg, hxh]
  simp only [Pi.sub_apply, sub_apply, inner_sub_left, inner_sub_right,
    mul_sub, Finset.sum_sub_distrib]
  ring

/-- `strongNonDivergenceOp` is additive almost everywhere on `Ω`. -/
private lemma strongNonDivergenceOp_add_ae (u v : Wkp mu Omega p 2) :
    strongNonDivergenceOp a b c (u + v) =ᵐ[mu.restrict Omega]
      fun x ↦ strongNonDivergenceOp a b c u x + strongNonDivergenceOp a b c v x := by
  have hsub := strongNonDivergenceOp_sub_ae a b c (u + v) v
  rw [add_sub_cancel_right] at hsub
  filter_upwards [hsub] with x hx; linarith

/-- If `ℒ u = f₁` and `ℒ v = f₂` almost everywhere in `Lᵖ(Ω)`, then `ℒ(u - v) = f₁ - f₂` a.e. -/
private lemma strongNonDivergenceOp_sub_ae_lp {a b c} {u v : Wkp mu Omega p 2}
    {f₁ f₂ : Lp ℝ p (mu.restrict Omega)}
    (h1 : strongNonDivergenceOp a b c u =ᵐ[mu.restrict Omega] f₁)
    (h2 : strongNonDivergenceOp a b c v =ᵐ[mu.restrict Omega] f₂) :
    strongNonDivergenceOp a b c (u - v) =ᵐ[mu.restrict Omega]
      ((f₁ - f₂ : Lp ℝ p (mu.restrict Omega)) : EuclideanSpace ℝ (Fin n) → ℝ) := by
  filter_upwards [strongNonDivergenceOp_sub_ae a b c u v, h1, h2,
    Lp.coeFn_sub f₁ f₂] with x hsub hx1 hx2 hlp
  rw [hsub, hx1, hx2, hlp, Pi.sub_apply]

end OpLinearity

section Helpers

/-- A `W^{2,p}(Ω, μ)` function agreeing a.e. with a continuous function positive somewhere in `Ω`
has strictly positive value norm (and hence strictly positive `W^{2,p}` norm). -/
private lemma norm_value_pos_of_ae_eq_continuousOn_pos {n : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : Wkp mu Omega p 2) {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContinuousOn w Omega)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Omega) (hpos : 0 < w x₀)
    (huw : (Wkp.value 2 u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[mu.restrict Omega] w) :
    0 < ‖Wkp.value 2 u‖ := by
  by_contra hle
  have hzero : Wkp.value 2 u = 0 := norm_le_zero_iff.mp (not_lt.mp hle)
  let s : Set (EuclideanSpace ℝ (Fin n)) := Omega
  have hv0 : (Wkp.value 2 u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[mu.restrict s] 0 := by
    rw [hzero]; exact Lp.coeFn_zero ℝ p (mu.restrict s)
  have hw0 : ∀ᵐ x ∂(mu.restrict s), w x = 0 := by
    filter_upwards [huw, hv0] with x h1 h2; exact h1.symm.trans h2
  let U : Set (EuclideanSpace ℝ (Fin n)) := s ∩ w ⁻¹' Ioi 0
  have hU_open : IsOpen U := hw.isOpen_inter_preimage Omega.isOpen isOpen_Ioi
  have hU_pos : 0 < mu U := hU_open.measure_pos mu ⟨x₀, hx₀, hpos⟩
  have hnull : mu.restrict s U = 0 :=
    measure_mono_null (fun _ hx ↦ ne_of_gt hx.2) (ae_iff.mp hw0)
  rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_left.mpr inter_subset_left] at hnull
  exact hU_pos.ne' hnull

/-- A `W^{2,p}(Ω, μ)` function agreeing a.e. with a continuous function positive somewhere in `Ω`
has strictly positive norm. -/
private lemma norm_pos_of_value_ae_eq_continuousOn_pos {n : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : Wkp mu Omega p 2) {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContinuousOn w Omega)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Omega) (hpos : 0 < w x₀)
    (huw : (Wkp.value 2 u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[mu.restrict Omega] w) :
    0 < ‖u‖ :=
  (norm_value_pos_of_ae_eq_continuousOn_pos u hw hx₀ hpos huw).trans_le (Wkp.norm_value_le 2 u)

/-- Bound `|⟪H eᵢ, eⱼ⟫| ≤ ‖H‖` for any continuous linear endomorphism `H` of `ℝⁿ`. -/
private lemma abs_inner_clm_single_le {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    |⟪H (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫| ≤ ‖H‖ := by
  calc |⟪H (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫|
      ≤ ‖H (EuclideanSpace.single i 1)‖ *
          ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖H‖ * ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ *
          ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ := by
        gcongr; exact H.le_opNorm _
    _ = ‖H‖ := by simp

/-- Package a measurable function pointwise dominated by `C * ‖u x‖` into `Lp ℝ p μ`. -/
private lemma exists_lp_of_ae_norm_le_mul {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} {u : Lp E p μ}
    {f : α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : AEStronglyMeasurable f μ)
    (hpt : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖u x‖) :
    ∃ L : Lp ℝ p μ, (L : α → ℝ) =ᵐ[μ] f ∧ ‖L‖ ≤ C * ‖u‖ := by
  have hmem : MemLp f p μ :=
    ((Lp.memLp u).norm.const_mul C).of_le hf
      (hpt.mono fun x hx ↦ hx.trans_eq (Real.norm_of_nonneg (by positivity)).symm)
  exact ⟨hmem.toLp f, hmem.coeFn_toLp, Lp.norm_le_mul_norm_of_ae_le_mul
    (by filter_upwards [hmem.coeFn_toLp, hpt] with x h1 h2; rwa [h1])⟩

/-- Under uniform ellipticity and bounded measurable lower-order coefficients,
`strongNonDivergenceOp a b c g` belongs to `Lᵖ(Ω, μ)` with norm controlled uniformly by `‖g‖`. -/
private lemma exists_Lp_eq_strongNonDivergenceOp_and_norm_le {n : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂(mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂(mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), |c x| ≤ γ)
    (g : Wkp mu Omega p 2) :
    ∃ Lg : Lp ℝ p (mu.restrict Omega),
      strongNonDivergenceOp a b c g =ᵐ[mu.restrict Omega] Lg ∧
      ‖Lg‖ ≤ ((n : ℝ) ^ 2 * Lam + max β 0 + max γ 0) * ‖g‖ := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := mu.restrict Omega
  have hLam0 : 0 ≤ Lam := ha_ell.upper_nonneg
  have hβ0 : 0 ≤ max β 0 := le_max_right β 0
  have hγ0 : 0 ≤ max γ 0 := le_max_right γ 0
  obtain ⟨L2, hL2_ae, hL2⟩ := exists_lp_of_ae_norm_le_mul (μ := μ) (u := Wkp.iteratedGradient 1 g)
    (f := fun x ↦ ∑ i : Fin n, ∑ j : Fin n, a x i j *
      ⟪Wkp.iteratedGradient 1 g x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫)
    (C := (n : ℝ) ^ 2 * Lam) (by positivity)
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        (((continuous_apply_apply i j).comp_continuousOn
          (ha_cont.mono subset_closure)).aestronglyMeasurable Omega.isOpen.measurableSet).mul
          (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace.single i 1)).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 g))).inner
            aestronglyMeasurable_const)) (by
      filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hxΩ
      calc ‖∑ i : Fin n, ∑ j : Fin n, a x i j *
              ⟪Wkp.iteratedGradient 1 g x (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫‖
          ≤ ∑ i : Fin n, ∑ j : Fin n, ‖a x i j *
              ⟪Wkp.iteratedGradient 1 g x (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, Lam * ‖Wkp.iteratedGradient 1 g x‖ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (ha_ell.abs_apply_le hxΩ i j)
                (abs_inner_clm_single_le (Wkp.iteratedGradient 1 g x) i j) (abs_nonneg _) hLam0
        _ = (n : ℝ) ^ 2 * Lam * ‖Wkp.iteratedGradient 1 g x‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  obtain ⟨L1, hL1_ae, hL1⟩ := exists_lp_of_ae_norm_le_mul (μ := μ)
    (u := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 g)) hβ0 (hb.inner (Lp.aestronglyMeasurable _))
    (hbβ.mono fun x hbx ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hbx.trans (le_max_left β 0)) (norm_nonneg _)))
  obtain ⟨L0, hL0_ae, hL0⟩ := exists_lp_of_ae_norm_le_mul (μ := μ) (u := Wkp.value 2 g)
    (f := fun x ↦ c x * Wkp.value 2 g x) hγ0
    (hc.mul (Lp.aestronglyMeasurable (Wkp.value 2 g))) (hcγ.mono fun x hcx ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hcx.trans (le_max_left γ 0)) (abs_nonneg _))
  refine ⟨L2 + L1 + L0, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add (L2 + L1) L0, Lp.coeFn_add L2 L1,
      hL2_ae, hL1_ae, hL0_ae] with x ha1 ha2 h2 h1 h0
    rw [strongNonDivergenceOp_apply, ha1, Pi.add_apply, ha2, Pi.add_apply, h2, h1, h0]
  · have h2' := hL2.trans (mul_le_mul_of_nonneg_left
      (Wkp.norm_iteratedGradient_le 1 g) (by positivity))
    have h1' := hL1.trans (mul_le_mul_of_nonneg_left
      ((Wkp.norm_iteratedGradient_le 0 (Wkp.lowerOrder 1 g)).trans
        (Wkp.norm_lowerOrder_le 1 g)) hβ0)
    have h0' := hL0.trans (mul_le_mul_of_nonneg_left (Wkp.norm_value_le 2 g) hγ0)
    linarith [norm_add_le (L2 + L1) L0, norm_add_le L2 L1]

end Helpers

/-! ### Homogeneous Dirichlet trace in `W^{2,p}(Ω, μ) ∩ W^{1,p}_0(Ω, μ)` -/

section ZeroDirichletTrace

variable {n : ℕ} {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Omega : Opens (EuclideanSpace ℝ (Fin n))}

/-- **Homogeneous Dirichlet trace condition in `W^{2,p}(Ω, μ) ∩ W^{1,p}_0(Ω, μ)`**: a second-order
Sobolev function `u ∈ W^{2,p}(Ω, μ)` (with respect to an additive Haar measure `μ`) has zero
Dirichlet trace when its first-order Sobolev part `Wkp.firstOrder 1 u` lies in `W^{1,p}_0(Ω, μ)`
(`w1p0Submodule`). This is strictly weaker than `u ∈ W^{2,p}_0(Ω, μ)` (which also requires vanishing
normal derivative on `∂Ω`) and is the canonical solution space for second-order strong elliptic
Dirichlet problems (Gilbarg–Trudinger, Ch. 9). -/
def HasZeroDirichletTrace (u : Wkp mu Omega p 2) : Prop :=
  Wkp.firstOrder 1 u ∈ w1p0Submodule mu Omega p

/-- Definitional expansion of `HasZeroDirichletTrace`. -/
theorem hasZeroDirichletTrace_def (u : Wkp mu Omega p 2) :
    HasZeroDirichletTrace u = (Wkp.firstOrder 1 u ∈ w1p0Submodule mu Omega p) := by rfl

/-- Characterization of `HasZeroDirichletTrace` via `W^{1,p}_0(Ω, μ)` membership. -/
theorem hasZeroDirichletTrace_iff {u : Wkp mu Omega p 2} :
    HasZeroDirichletTrace u ↔ Wkp.firstOrder 1 u ∈ w1p0Submodule mu Omega p := by rfl

/-- The zero function in `W^{2,p}(Ω, μ)` has zero Dirichlet trace. -/
@[simp]
theorem hasZeroDirichletTrace_zero :
    HasZeroDirichletTrace (0 : Wkp mu Omega p 2) := by
  rw [hasZeroDirichletTrace_iff, ← Wkp.firstOrderL_apply, map_zero]
  exact (w1p0Submodule mu Omega p).toSubmodule.zero_mem

/-- Zero Dirichlet trace in `W^{2,p}(Ω, μ)` is closed under addition. -/
theorem HasZeroDirichletTrace.add {u v : Wkp mu Omega p 2}
    (hu : HasZeroDirichletTrace u) (hv : HasZeroDirichletTrace v) :
    HasZeroDirichletTrace (u + v) := by
  rw [hasZeroDirichletTrace_iff, ← Wkp.firstOrderL_apply, map_add,
    Wkp.firstOrderL_apply, Wkp.firstOrderL_apply]
  exact (w1p0Submodule mu Omega p).toSubmodule.add_mem hu hv

/-- Zero Dirichlet trace in `W^{2,p}(Ω, μ)` is closed under subtraction. -/
theorem HasZeroDirichletTrace.sub {u v : Wkp mu Omega p 2}
    (hu : HasZeroDirichletTrace u) (hv : HasZeroDirichletTrace v) :
    HasZeroDirichletTrace (u - v) := by
  rw [hasZeroDirichletTrace_iff, ← Wkp.firstOrderL_apply, map_sub,
    Wkp.firstOrderL_apply, Wkp.firstOrderL_apply]
  exact (w1p0Submodule mu Omega p).toSubmodule.sub_mem hu hv

/-- Zero Dirichlet trace in `W^{2,p}(Ω, μ)` is closed under negation. -/
theorem HasZeroDirichletTrace.neg {u : Wkp mu Omega p 2} (hu : HasZeroDirichletTrace u) :
    HasZeroDirichletTrace (-u) := by
  simpa using hasZeroDirichletTrace_zero.sub hu

/-- Zero Dirichlet trace in `W^{2,p}(Ω, μ)` is closed under real scalar multiplication. -/
theorem HasZeroDirichletTrace.smul (c : ℝ) {u : Wkp mu Omega p 2}
    (hu : HasZeroDirichletTrace u) :
    HasZeroDirichletTrace (c • u) := by
  rw [hasZeroDirichletTrace_iff, ← Wkp.firstOrderL_apply, map_smul, Wkp.firstOrderL_apply]
  exact (w1p0Submodule mu Omega p).toSubmodule.smul_mem c hu

/-- A function `u ∈ W^{2,p}(Ω, μ)` (`1 ≤ p < ∞`) on a bounded open set `Ω` that agrees a.e. with a
continuous function on `closure Ω` vanishing on `frontier Ω` has zero Dirichlet trace. -/
theorem hasZeroDirichletTrace_of_continuousOn_closure (hp_top : p ≠ ⊤)
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {u : Wkp mu Omega p 2} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_cont : ContinuousOn w (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hw0 : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n))), w x = 0)
    (huw : (Wkp.value 2 u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[mu.restrict Omega] w) :
    HasZeroDirichletTrace u :=
  W1p.mem_w1p0Submodule_of_continuousOn_closure hp_top hΩ hw_cont hw0
    (by rw [Wkp.value_firstOrder]; exact huw)

end ZeroDirichletTrace

section ZeroDirichletTraceWitness

/-- Poincaré inequality on `W^{1,p}_0(B_R(0), μ)` for any additive Haar measure `μ` and `1 ≤ p ≤ ∞`:
obtained by scaling `TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball` on test functions
and closing via `w1p0Submodule_subset_of_isClosed`. -/
private lemma norm_value_le_mul_norm_gradient_of_mem_w1p0_ball {m : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin (m + 1)))} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ}
    {v : W1p mu ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, isOpen_ball⟩ p}
    (hv : v ∈ w1p0Submodule mu ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, isOpen_ball⟩ p) :
    ‖W1p.value v‖ ≤ 2 * R * ‖W1p.gradient v‖ := by
  let Omega : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball 0 R, isOpen_ball⟩
  have hclosed : IsClosed {w : W1p mu Omega p |
      ‖W1p.value w‖ ≤ 2 * R * ‖W1p.gradient w‖} :=
    isClosed_le (W1p.value (mu := mu) (Omega := Omega) (p := p)).continuous.norm
      ((W1p.gradient (mu := mu) (Omega := Omega) (p := p)).continuous.norm.const_mul _)
  refine w1p0Submodule_subset_of_isClosed hclosed (fun phi ↦ ?_) hv
  let c : ℝ≥0 := Measure.addHaarScalarFactor mu volume
  have hc_ne : (c : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure mu volume).ne'
  have hmu_eq : mu = (c : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) :=
    Measure.isAddLeftInvariant_eq_smul mu volume
  have hvol := W1p.norm_value_le_mul_norm_gradient_of_subset_ball (n := m) (Omega := Omega)
    (p := p) (c := 0) (R := R) Subset.rfl (W1p.ofTestFunctionₗ_mem_w1p0Submodule phi)
  let s : ℝ≥0∞ := (c : ℝ≥0∞) ^ (1 / p).toReal
  have hval_mu : ‖W1p.value (W1p.ofTestFunctionₗ mu Omega p phi)‖ =
      s.toReal * ‖W1p.value (W1p.ofTestFunctionₗ volume Omega p phi)‖ := by
    rw [W1p.value_ofTestFunctionₗ, W1p.value_ofTestFunctionₗ,
      Lp.norm_def, ← Lp.eNorm_def, enorm_testFunctionLp_eq_eLpNorm,
      Lp.norm_def, ← Lp.eNorm_def, enorm_testFunctionLp_eq_eLpNorm, hmu_eq,
      eLpNorm_smul_measure_of_ne_zero hc_ne, smul_eq_mul, ENNReal.toReal_mul]
  have hgrad_mu : ‖W1p.gradient (W1p.ofTestFunctionₗ mu Omega p phi)‖ =
      s.toReal * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Omega p phi)‖ := by
    rw [W1p.gradient_ofTestFunctionₗ, W1p.gradient_ofTestFunctionₗ,
      Lp.norm_def, ← Lp.eNorm_def, enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv,
      Lp.norm_def, ← Lp.eNorm_def, enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv, hmu_eq,
      eLpNorm_smul_measure_of_ne_zero hc_ne, smul_eq_mul, ENNReal.toReal_mul]
  rw [Set.mem_ofPred_eq, hval_mu, hgrad_mu]
  calc s.toReal * ‖W1p.value (W1p.ofTestFunctionₗ volume Omega p phi)‖
      ≤ s.toReal * (2 * R * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Omega p phi)‖) :=
        mul_le_mul_of_nonneg_left hvol ENNReal.toReal_nonneg
    _ = 2 * R * (s.toReal * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Omega p phi)‖) := by ring

/-- **Non-tautology negative witness for `HasZeroDirichletTrace`.**
In every positive dimension `n ≥ 1`, for every additive Haar measure `μ`, `1 ≤ p ≤ ∞`, and `R > 0`,
the constant function `1` represents an element `u ∈ W^{2,p}(B_R(0), μ)` that does not satisfy
`HasZeroDirichletTrace u`. -/
theorem exists_not_hasZeroDirichletTrace_ball {n : ℕ} (hn : 0 < n)
    {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ} (hR : 0 < R) :
    let Omega : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩
    ∃ u : Wkp mu Omega p 2,
      (Wkp.value 2 u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[mu.restrict Omega] (fun _ ↦ 1) ∧
      ¬ HasZeroDirichletTrace u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro Omega
  obtain ⟨u, hu⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := mu)
    (Omega := Omega) (p := p) 2 isOpen_univ (contDiff_const (c := (1 : ℝ))).contDiffOn
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R)
    ball_subset_closedBall (subset_univ _)
  refine ⟨u, hu, fun hu0 ↦ ?_⟩
  have hpoinc := norm_value_le_mul_norm_gradient_of_mem_w1p0_ball (hasZeroDirichletTrace_iff.1 hu0)
  have hgrad_ae :
      (W1p.gradient (Wkp.firstOrder 1 u) :
        EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) =ᵐ[mu.restrict Omega]
        (0 : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [Wkp.gradient_firstOrder_one]
    have h1 := Wkp.iteratedGradient_ae_eq_of_contDiffOn (mu := mu) (Omega := Omega) (p := p)
      0 (Wkp.lowerOrder 1 u) (contDiff_const (c := (1 : ℝ))).contDiffOn
      (by rw [← Wkp.value_succ 1 u]; exact hu)
    filter_upwards [h1] with x hx
    rw [hx, Pi.zero_apply, ← norm_eq_zero, norm_iteratedGradientChain,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero 0), Pi.zero_apply, norm_zero]
  have hgrad0 : W1p.gradient (Wkp.firstOrder 1 u) = 0 :=
    Lp.ext (hgrad_ae.trans (Lp.coeFn_zero _ p (mu.restrict Omega)).symm)
  have hval_pos : 0 < ‖W1p.value (Wkp.firstOrder 1 u)‖ := by
    rw [Wkp.value_firstOrder]
    exact norm_value_pos_of_ae_eq_continuousOn_pos u continuousOn_const
      (mem_ball_self hR) zero_lt_one hu
  rw [hgrad0, norm_zero, mul_zero] at hpoinc
  exact hval_pos.not_ge hpoinc

end ZeroDirichletTraceWitness

/-! ### Base cases and sharpness counterexamples (under standard Lean axioms) -/

section BaseCasesAndSharpness

/-- **One-dimensional base case under standard Lean axioms for the global `W^{2,p}` Dirichlet
problem.**
For any nonempty bounded open interval `(a, b) ⊆ ℝ`, `1 ≤ p < ∞`, and measurable coefficient
`σ ≥ λ > 0` almost everywhere on `(a, b)`, the Dirichlet problem `-σ u'' = f` on `(a, b)` with
`u ∈ W^{2,p}(a, b) ∩ W^{1,p}_0(a, b)` admits a unique strong solution for every `f ∈ Lᵖ(a, b)`,
satisfying `‖u‖ ≤ (1 + 2 (b - a) + 2 (b - a)²) / λ · ‖f‖`. -/
theorem calderonZygmund_oneDim_Ioo_base {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) (hab : a < b) {σ : ℝ → ℝ}
    (hσm : AEStronglyMeasurable σ (volume.restrict (Ioo a b))) {lam : ℝ} (hlam : 0 < lam)
    (hσ : ∀ᵐ x ∂volume.restrict (Ioo a b), lam ≤ σ x) :
    (∀ f : Lp ℝ p (volume.restrict (Ioo a b)),
      ∃! u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2,
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p ∧
          ∀ᵐ x ∂volume.restrict (Ioo a b), -(σ x * Wkp.iteratedGradient 1 u x 1) = f x) ∧
    ∀ (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) (f : Lp ℝ p (volume.restrict (Ioo a b))),
      Wkp.firstOrder 1 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p →
      (∀ᵐ x ∂volume.restrict (Ioo a b), -(σ x * Wkp.iteratedGradient 1 u x 1) = f x) →
      ‖u‖ ≤ (1 + 2 * (b - a) + 2 * (b - a) ^ 2) / lam * ‖f‖ :=
  ⟨fun f ↦
    existsUnique_firstOrder_mem_w1p0Submodule_and_neg_mul_iteratedGradient_eq_of_Ioo
      hp_top hab hσm hlam hσ f,
   fun _ _ hu0 hu ↦ norm_le_of_neg_mul_iteratedGradient_eq_of_Ioo hab hlam hσ hu0 hu⟩

/-- **Active nontrivial strong `W^{2,p} ∩ W^{1,p}_0` witness on Euclidean balls.**
In every positive dimension `n ≥ 1`, for every `R > 0` and `1 ≤ p < ∞`, the ball `Ω = B_R(0) ⊆ ℝⁿ`
is `C^{1,1}` and carries `u ∈ W^{2,p}(Ω)` representing `q(x) = R² - ‖x‖²` with
`HasZeroDirichletTrace u`, `strongNonDivergenceOp (fun _ ↦ 1) 0 0 u = -2n` a.e., and `0 < ‖u‖`. -/
theorem calderonZygmund_ball_quadratic_strong_witness {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    let Omega : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩
    IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2,
        (Wkp.value 2 u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega]
          (fun x ↦ R ^ 2 - ‖x‖ ^ 2) ∧
        HasZeroDirichletTrace u ∧
        strongNonDivergenceOp (fun _ ↦ 1) 0 0 u =ᵐ[volume.restrict Omega]
          (fun _ ↦ -(2 * (n : ℝ))) ∧
        0 < ‖u‖ := by
  intro Omega
  refine ⟨isC11Domain_ball hn 0 hR, ?_⟩
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ R ^ 2 - ‖x‖ ^ 2
  have hq_cd : ContDiff ℝ 2 q := contDiff_const.sub (contDiff_norm_sq ℝ)
  obtain ⟨u, hu⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Omega) (p := p) 2 isOpen_univ hq_cd.contDiffOn
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ball_subset_closedBall (subset_univ _)
  have hu0 : HasZeroDirichletTrace u := by
    refine hasZeroDirichletTrace_of_continuousOn_closure hp_top isBounded_ball
      hq_cd.continuous.continuousOn (fun x hx ↦ ?_) hu
    have hfront : frontier (ball (0 : EuclideanSpace ℝ (Fin n)) R) = sphere 0 R := by
      rw [frontier, closure_ball (0 : EuclideanSpace ℝ (Fin n)) hR.ne',
        isOpen_ball.interior_eq, closedBall_sdiff_ball]
    have hx_norm : ‖x‖ = R := by simpa [Omega, hfront, mem_sphere, dist_zero_right] using hx
    simp [q, hx_norm]
  have hLq : strongNonDivergenceOp (fun _ ↦ 1) 0 0 u =ᵐ[volume.restrict Omega]
      fun _ ↦ -(2 * (n : ℝ)) := by
    filter_upwards [strongNonDivergenceOp_ae_eq_nonDivergenceOp_of_contDiffOn
      (fun _ ↦ 1) 0 0 u hq_cd.contDiffOn hu] with x hx
    rw [hx]
    have hq_split : q = (fun _ : EuclideanSpace ℝ (Fin n) ↦ R ^ 2) -
        (2 : ℝ) • fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
      ext y; simp only [q, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hcd_half : ContDiffAt ℝ 2
        ((2 : ℝ) • fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x :=
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).const_smul (2 : ℝ)).contDiffAt
    rw [hq_split, nonDivergenceOp_sub _ _ _ contDiffAt_const hcd_half,
      nonDivergenceOp_const, nonDivergenceOp_smul, nonDivergenceOp_one_zero_zero_half_norm_sq]
    simp
  have hq0 : 0 < q 0 := by
    change 0 < R ^ 2 - ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2
    rw [norm_zero, zero_pow two_ne_zero, sub_zero]; positivity
  exact ⟨u, hu, hu0, hLq,
    norm_pos_of_value_ae_eq_continuousOn_pos u hq_cd.continuous.continuousOn
      (mem_ball_self hR) hq0 hu⟩

/-- **Sharpness counterexample for `c ≤ 0` via the first Dirichlet eigenfunction.**
On the `C^{1,1}` unit interval `Ω = {x ∈ ℝ¹ | 0 < x₀ < 1}` with `a ≡ 1`, `b ≡ 0`, and `c ≡ π²`,
`x ↦ sin(π x₀)` defines a nonzero `u ∈ W^{2,p}(Ω)` (`1 ≤ p < ∞`) with `HasZeroDirichletTrace u`
solving `strongNonDivergenceOp (fun _ ↦ 1) 0 (fun _ ↦ π²) u = 0` almost everywhere, refuting
uniqueness and any coercive bound `‖u‖ ≤ C ‖f‖`. -/
theorem not_unique_strong_dirichlet_eigenvalue {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    let Omega : Opens (EuclideanSpace ℝ (Fin 1)) :=
      ⟨{x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1},
        (isC2AlphaDomain_Ioo_oneDim zero_lt_one le_rfl).isOpen⟩
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict Omega
    IsC11Domain zero_lt_one (Omega : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (∃ u : Wkp volume Omega p 2,
        u ≠ 0 ∧
        HasZeroDirichletTrace u ∧
        strongNonDivergenceOp (fun _ ↦ 1) 0 (fun _ ↦ Real.pi ^ 2) u =ᵐ[μ] (0 : Lp ℝ p μ)) ∧
      ¬ (∃! u : Wkp volume Omega p 2,
          HasZeroDirichletTrace u ∧
          strongNonDivergenceOp (fun _ ↦ 1) 0 (fun _ ↦ Real.pi ^ 2) u =ᵐ[μ] (0 : Lp ℝ p μ)) ∧
      ¬ ∃ C : ℝ,
          ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p μ),
            HasZeroDirichletTrace u →
            strongNonDivergenceOp (fun _ ↦ 1) 0 (fun _ ↦ Real.pi ^ 2) u =ᵐ[μ] f →
            ‖u‖ ≤ C * ‖f‖ := by
  intro Omega μ
  have hΩ : IsC11Domain zero_lt_one (Omega : Set (EuclideanSpace ℝ (Fin 1))) :=
    (isC2AlphaDomain_Ioo_oneDim zero_lt_one le_rfl).isC11Domain
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
  let s : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sin (Real.pi * L x)
  have hs_cd : ContDiff ℝ 2 s := Real.contDiff_sin.comp (contDiff_const.mul L.contDiff)
  obtain ⟨u, hu⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Omega) (p := p) 2 isOpen_univ hs_cd.contDiffOn hΩ.isCompact_closure
    subset_closure (subset_univ _)
  let c₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  have hu0 : HasZeroDirichletTrace u := by
    refine hasZeroDirichletTrace_of_continuousOn_closure hp_top hΩ.isBounded
      hs_cd.continuous.continuousOn (fun x hx ↦ ?_) hu
    have hnorm : ∀ y : EuclideanSpace ℝ (Fin 1), ‖y - c₀‖ = |y 0 - 1 / 2| := fun y ↦ by
      have hsq : ‖y - c₀‖ ^ 2 = |y 0 - 1 / 2| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [c₀, Real.norm_eq_abs]
      nlinarith [norm_nonneg (y - c₀), abs_nonneg (y 0 - 1 / 2)]
    have hball_eq : (Omega : Set (EuclideanSpace ℝ (Fin 1))) = ball c₀ (1 / 2) := by
      ext y; change (0 < y 0 ∧ y 0 < 1) ↔ y ∈ ball c₀ (1 / 2)
      rw [mem_ball, dist_eq_norm, hnorm, abs_lt]
      constructor <;> intro h <;> constructor <;> linarith
    have hfront : frontier (Omega : Set (EuclideanSpace ℝ (Fin 1))) = sphere c₀ (1 / 2) := by
      rw [hball_eq, frontier, closure_ball c₀ (by norm_num), isOpen_ball.interior_eq,
        closedBall_sdiff_ball]
    rw [hfront, mem_sphere, dist_eq_norm, hnorm] at hx
    rcases eq_or_eq_neg_of_abs_eq hx with h1 | h2
    · have hx1 : L x = 1 := by change x 0 = 1; linarith
      simp [s, hx1, Real.sin_pi]
    · have hx0 : L x = 0 := by change x 0 = 0; linarith
      simp [s, hx0]
  have hfderiv1 : fderiv ℝ s = fun x ↦ (Real.pi * Real.cos (Real.pi * L x)) • L := by
    ext x v; rw [(L.hasFDerivAt.const_mul Real.pi).sin.fderiv, smul_smul, mul_comm]
  have hLs_zero : ∀ x : EuclideanSpace ℝ (Fin 1),
      nonDivergenceOp (fun _ ↦ 1) 0 (fun _ ↦ Real.pi ^ 2) s x = 0 := fun x ↦ by
    have h3 : HasFDerivAt (fderiv ℝ s)
        ((Real.pi • ((-Real.sin (Real.pi * L x)) • (Real.pi • L))).smulRight L) x := by
      rw [hfderiv1]; exact ((L.hasFDerivAt.const_mul Real.pi).cos.const_mul Real.pi).smul_const L
    have hLe : L (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
      change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1; simp [EuclideanSpace.single]
    rw [nonDivergenceOp_apply, Fin.sum_univ_one, Fin.sum_univ_one, Matrix.one_apply_eq, one_mul,
      h3.fderiv]
    simp only [Pi.zero_apply, map_zero, add_zero, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, hLe, s]; ring
  have hLu : strongNonDivergenceOp (fun _ ↦ 1) 0 (fun _ ↦ Real.pi ^ 2) u =ᵐ[μ]
      (0 : Lp ℝ p μ) := by
    filter_upwards [strongNonDivergenceOp_ae_eq_nonDivergenceOp_of_contDiffOn
      (fun _ ↦ 1) 0 (fun _ ↦ Real.pi ^ 2) u hs_cd.contDiffOn hu,
      Lp.coeFn_zero ℝ p μ] with x hx h0
    rw [hx, hLs_zero x, h0, Pi.zero_apply]
  have hu_pos : 0 < ‖u‖ := by
    refine norm_pos_of_value_ae_eq_continuousOn_pos u hs_cd.continuous.continuousOn
      (x₀ := c₀) (by change 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1; constructor <;> norm_num) ?_ hu
    have hval : s c₀ = Real.sin (Real.pi / 2) := by
      change Real.sin (Real.pi * (1 / 2 : ℝ)) = Real.sin (Real.pi / 2); ring_nf
    rw [hval, Real.sin_pi_div_two]; exact zero_lt_one
  have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
  have h0_mem : HasZeroDirichletTrace (0 : Wkp volume Omega p 2) := hasZeroDirichletTrace_zero
  have h0_eq : strongNonDivergenceOp (fun _ ↦ 1) 0 (fun _ ↦ Real.pi ^ 2)
      (0 : Wkp volume Omega p 2) =ᵐ[μ] (0 : Lp ℝ p μ) := by
    filter_upwards [strongNonDivergenceOp_zero_ae (mu := volume) (Omega := Omega) (p := p)
      (fun _ ↦ 1) 0 (fun _ ↦ Real.pi ^ 2), Lp.coeFn_zero ℝ p μ] with x h1 h2
    rw [h1, h2]
  refine ⟨hΩ, ⟨u, hu_ne, hu0, hLu⟩, ?_, ?_⟩
  · rintro ⟨w, -, hw⟩; exact hu_ne ((hw u ⟨hu0, hLu⟩).trans (hw 0 ⟨h0_mem, h0_eq⟩).symm)
  · rintro ⟨C, hC⟩
    have hle := hC u (0 : Lp ℝ p μ) hu0 hLu; rw [norm_zero, mul_zero] at hle; linarith

end BaseCasesAndSharpness

/-! ### Canonical global boundary Calderón–Zygmund `megatheorem` pillars -/

section Megatheorems

/-- **Global boundary Calderón–Zygmund `W^{2,p}` a priori estimate on bounded `C^{1,1}` domains**
(Calderón–Zygmund 1952; Agmon–Douglis–Nirenberg 1959; Gilbarg–Trudinger 2001).
Let `Ω ⊆ ℝⁿ` (`n ≥ 1`) be a bounded `C^{1,1}` domain, `μ` an additive Haar measure on `ℝⁿ`,
`1 < p < ∞`, and let `a` be continuous on `closure Ω` and uniformly elliptic on `Ω`. For all
uniform lower-order bounds `β, γ ≥ 0`, there exists `C > 0` such that every `u ∈ W^{2,p}(Ω)` with
`HasZeroDirichletTrace u` (i.e., `Wkp.firstOrder 1 u ∈ W^{1,p}_0(Ω)`) and
`strongNonDivergenceOp a b c u = f ∈ Lᵖ(Ω)` almost everywhere (for measurable `b, c` with `‖b‖ ≤ β`
and `|c| ≤ γ` almost everywhere) satisfies `‖u‖ ≤ C (‖f‖ + ‖Wkp.value 2 u‖)`. -/
theorem calderonZygmund_global_w2p_estimate
    {n : ℕ} (hn : 0 < n) {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c : EuclideanSpace ℝ (Fin n) → ℝ}
        (u : Wkp mu Omega p 2) (f : Lp ℝ p (mu.restrict Omega)),
        AEStronglyMeasurable b (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        (∀ᵐ x ∂(mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), ‖b x‖ ≤ β) →
        AEStronglyMeasurable c (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        (∀ᵐ x ∂(mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), |c x| ≤ γ) →
        HasZeroDirichletTrace u →
        strongNonDivergenceOp a b c u =ᵐ[mu.restrict Omega] f →
        ‖u‖ ≤ C * (‖f‖ + ‖Wkp.value 2 u‖) :=
  calderonZygmund_global_w2p_estimate_aux hn hp hp_top hΩ ha_cont ha_ell hβ hγ

/-- **Global strong `W^{2,p}` Dirichlet solvability and coercive a priori bound on bounded
`C^{1,1}` domains** (Calderón–Zygmund 1952; Agmon–Douglis–Nirenberg 1959; Gilbarg–Trudinger 2001).
Let `Ω ⊆ ℝⁿ` (`n ≥ 1`) be a bounded `C^{1,1}` domain, `μ` an additive Haar measure on `ℝⁿ`,
`1 < p < ∞`, `a` continuous on `closure Ω` and uniformly elliptic on `Ω`, and `b, c` bounded
measurable on `Ω` with `c ≤ 0` almost everywhere. Then there exists `C > 0` such that for every
`f ∈ Lᵖ(Ω)` there is a unique strong solution `u ∈ W^{2,p}(Ω)` with `HasZeroDirichletTrace u`
(i.e., `Wkp.firstOrder 1 u ∈ W^{1,p}_0(Ω)`) and `strongNonDivergenceOp a b c u = f` almost
everywhere, and every such solution satisfies `‖u‖ ≤ C ‖f‖`. -/
theorem calderonZygmund_dirichlet_w2p_existsUnique
    {n : ℕ} (hn : 0 < n) {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂(mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂(mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), |c x| ≤ γ)
    (hc_nonpos : ∀ᵐ x ∂(mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), c x ≤ 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : Lp ℝ p (mu.restrict Omega),
        (∃! u : Wkp mu Omega p 2,
          HasZeroDirichletTrace u ∧
          strongNonDivergenceOp a b c u =ᵐ[mu.restrict Omega] f) ∧
        ∀ u : Wkp mu Omega p 2,
          HasZeroDirichletTrace u →
          strongNonDivergenceOp a b c u =ᵐ[mu.restrict Omega] f →
          ‖u‖ ≤ C * ‖f‖ := by
  simpa only [hasZeroDirichletTrace_iff] using
    DirichletW2p.calderonZygmund_dirichlet_w2p_existsUnique_proof hn hp hp_top hΩ
      ha_cont ha_ell hb hbβ hc hcγ hc_nonpos

end Megatheorems

/-! ### Standard consequences -/

section DirichletCorollaries

variable {n : ℕ} (hn : 0 < n) {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
  {Omega : Opens (EuclideanSpace ℝ (Fin n))}
  (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
  {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
  (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
  (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
  (hb : AEStronglyMeasurable b (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
  (hbβ : ∀ᵐ x ∂(mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), ‖b x‖ ≤ β)
  (hc : AEStronglyMeasurable c (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
  (hcγ : ∀ᵐ x ∂(mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), |c x| ≤ γ)
  (hc_nonpos : ∀ᵐ x ∂(mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), c x ≤ 0)

include hn hp hp_top hΩ ha_cont ha_ell hb hbβ hc hcγ hc_nonpos

/-- Coercive global boundary `W^{2,p}(Ω, μ)` a priori bound `‖u‖ ≤ C ‖f‖` under `c ≤ 0` almost
everywhere on a bounded `C^{1,1}` domain for any additive Haar measure `μ`. -/
theorem calderonZygmund_global_w2p_coercive_estimate :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Wkp mu Omega p 2) (f : Lp ℝ p (mu.restrict Omega)),
        HasZeroDirichletTrace u →
        strongNonDivergenceOp a b c u =ᵐ[mu.restrict Omega] f →
        ‖u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hsol⟩ := calderonZygmund_dirichlet_w2p_existsUnique hn hp hp_top hΩ
    ha_cont ha_ell hb hbβ hc hcγ hc_nonpos
  exact ⟨C, hC, fun u f hu0 heq ↦ (hsol f).2 u hu0 heq⟩

/-- Continuous dependence (global `W^{2,p}(Ω, μ)` Lipschitz stability) for strong Dirichlet
solutions on a bounded `C^{1,1}` domain under `c ≤ 0` almost everywhere for any additive Haar
measure `μ`: `‖u₁ - u₂‖ ≤ C ‖f₁ - f₂‖`. -/
theorem calderonZygmund_dirichlet_w2p_stability :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u₁ u₂ : Wkp mu Omega p 2) (f₁ f₂ : Lp ℝ p (mu.restrict Omega)),
        HasZeroDirichletTrace u₁ →
        HasZeroDirichletTrace u₂ →
        strongNonDivergenceOp a b c u₁ =ᵐ[mu.restrict Omega] f₁ →
        strongNonDivergenceOp a b c u₂ =ᵐ[mu.restrict Omega] f₂ →
        ‖u₁ - u₂‖ ≤ C * ‖f₁ - f₂‖ := by
  obtain ⟨C, hC, hsol⟩ := calderonZygmund_dirichlet_w2p_existsUnique hn hp hp_top hΩ
    ha_cont ha_ell hb hbβ hc hcγ hc_nonpos
  exact ⟨C, hC, fun u₁ u₂ f₁ f₂ hu₁ hu₂ heq₁ heq₂ ↦
    (hsol (f₁ - f₂)).2 (u₁ - u₂) (hu₁.sub hu₂) (strongNonDivergenceOp_sub_ae_lp heq₁ heq₂)⟩

/-- **Inhomogeneous strong `W^{2,p}(Ω, μ)` Dirichlet solvability and global bound on bounded
`C^{1,1}` domains.** For any additive Haar measure `μ`, every `f ∈ Lᵖ(Ω, μ)`, and every boundary
datum `g ∈ W^{2,p}(Ω, μ)`, there is a unique strong solution `u ∈ W^{2,p}(Ω, μ)` with
`HasZeroDirichletTrace (u - g)` and `strongNonDivergenceOp a b c u = f` a.e., satisfying
`‖u‖ ≤ C' (‖f‖ + ‖g‖)`. -/
theorem calderonZygmund_dirichlet_w2p_inhomogeneous_existsUnique :
    ∃ C : ℝ, 0 < C ∧
      (∀ (f : Lp ℝ p (mu.restrict Omega)) (g : Wkp mu Omega p 2),
        ∃! u : Wkp mu Omega p 2,
          HasZeroDirichletTrace (u - g) ∧
          strongNonDivergenceOp a b c u =ᵐ[mu.restrict Omega] f) ∧
      ∀ (u g : Wkp mu Omega p 2) (f : Lp ℝ p (mu.restrict Omega)),
        HasZeroDirichletTrace (u - g) →
        strongNonDivergenceOp a b c u =ᵐ[mu.restrict Omega] f →
        ‖u‖ ≤ C * (‖f‖ + ‖g‖) := by
  obtain ⟨C, hC, hsol⟩ := calderonZygmund_dirichlet_w2p_existsUnique hn hp hp_top hΩ
    ha_cont ha_ell hb hbβ hc hcγ hc_nonpos
  let M : ℝ := (n : ℝ) ^ 2 * Lam + max β 0 + max γ 0
  let C' : ℝ := max C (C * M + 1)
  refine ⟨C', lt_of_lt_of_le hC (le_max_left _ _), fun f g ↦ ?_, fun u g f hug heq ↦ ?_⟩
  · obtain ⟨Lg, hLg_ae, _⟩ := exists_Lp_eq_strongNonDivergenceOp_and_norm_le
      ha_cont ha_ell hb hbβ hc hcγ g
    obtain ⟨w, ⟨hw0, hweq⟩, hw_uniq⟩ := (hsol (f - Lg)).1
    refine ⟨w + g, ⟨by rwa [add_sub_cancel_right], ?_⟩, fun v ⟨hv0, hveq⟩ ↦ ?_⟩
    · filter_upwards [strongNonDivergenceOp_add_ae a b c w g, hweq, hLg_ae,
        Lp.coeFn_sub f Lg] with x hadd hw_x hLg_x hsub
      rw [hadd, hw_x, hLg_x, hsub, Pi.sub_apply]; ring
    · exact eq_add_of_sub_eq
        (hw_uniq (v - g) ⟨hv0, strongNonDivergenceOp_sub_ae_lp hveq hLg_ae⟩)
  · obtain ⟨Lg, hLg_ae, hLg_norm⟩ := exists_Lp_eq_strongNonDivergenceOp_and_norm_le
      ha_cont ha_ell hb hbβ hc hcγ g
    have hdiff := (hsol (f - Lg)).2 (u - g) hug (strongNonDivergenceOp_sub_ae_lp heq hLg_ae)
    have hfl : ‖f - Lg‖ ≤ ‖f‖ + M * ‖g‖ := by linarith [norm_sub_le f Lg]
    have hu_le : ‖u‖ ≤ ‖u - g‖ + ‖g‖ := by simpa [sub_add_cancel] using norm_add_le (u - g) g
    have h1 : C * ‖f - Lg‖ ≤ C * ‖f‖ + C * M * ‖g‖ :=
      (mul_le_mul_of_nonneg_left hfl hC.le).trans_eq (by ring)
    have h2 : C * ‖f‖ ≤ C' * ‖f‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f)
    have h3 : (C * M + 1) * ‖g‖ ≤ C' * ‖g‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg g)
    linarith

end DirichletCorollaries

section SpecializedCorollaries

/-- **Global strong `W^{2,p}(Ω, μ)` Dirichlet solvability for the Poisson equation on bounded
`C^{1,1}` domains.** For every bounded `C^{1,1}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), additive Haar measure
`μ`, and `1 < p < ∞`, the Poisson problem `strongNonDivergenceOp (fun _ ↦ 1) 0 0 u = f` with
`HasZeroDirichletTrace u` is uniquely solvable for every `f ∈ Lᵖ(Ω, μ)` with `‖u‖ ≤ C ‖f‖`. -/
theorem calderonZygmund_dirichlet_w2p_poisson
    {n : ℕ} (hn : 0 < n) {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C : ℝ, 0 < C ∧
      (∀ f : Lp ℝ p (mu.restrict Omega),
        ∃! u : Wkp mu Omega p 2,
          HasZeroDirichletTrace u ∧
          strongNonDivergenceOp (fun _ ↦ 1) 0 0 u =ᵐ[mu.restrict Omega] f) ∧
      ∀ (u : Wkp mu Omega p 2) (f : Lp ℝ p (mu.restrict Omega)),
        HasZeroDirichletTrace u →
        strongNonDivergenceOp (fun _ ↦ 1) 0 0 u =ᵐ[mu.restrict Omega] f →
        ‖u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hsol⟩ := calderonZygmund_dirichlet_w2p_existsUnique hn (mu := mu) hp hp_top hΩ
    (a := fun _ ↦ 1) (b := 0) (c := 0) (β := 0) (γ := 0) continuousOn_const
    (uniformlyEllipticOn_const_one_one (Omega : Set (EuclideanSpace ℝ (Fin n))))
    aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ ↦ by simp)
    aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ ↦ by simp)
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  exact ⟨C, hC, fun f ↦ (hsol f).1, fun u f hu0 heq ↦ (hsol f).2 u hu0 heq⟩

/-- **Global strong `W^{2,p}(B_R(x₀), μ)` Dirichlet solvability on Euclidean balls.**
Specialization of `calderonZygmund_dirichlet_w2p_existsUnique` to any open Euclidean ball
`B_R(x₀) ⊆ ℝⁿ` (`n ≥ 1`, `R > 0`) and any additive Haar measure `μ` using `isC11Domain_ball`. -/
theorem calderonZygmund_dirichlet_w2p_ball
    {n : ℕ} (hn : 0 < n) {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (ball x₀ R)))
    (ha_ell : UniformlyEllipticOn (ball x₀ R) a lam Lam)
    (hb : AEStronglyMeasurable b (mu.restrict (ball x₀ R)))
    (hbβ : ∀ᵐ x ∂(mu.restrict (ball x₀ R)), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (mu.restrict (ball x₀ R)))
    (hcγ : ∀ᵐ x ∂(mu.restrict (ball x₀ R)), |c x| ≤ γ)
    (hc_nonpos : ∀ᵐ x ∂(mu.restrict (ball x₀ R)), c x ≤ 0) :
    let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ R, isOpen_ball⟩
    ∃ C : ℝ, 0 < C ∧
      (∀ f : Lp ℝ p (mu.restrict Omega),
        ∃! u : Wkp mu Omega p 2,
          HasZeroDirichletTrace u ∧
          strongNonDivergenceOp a b c u =ᵐ[mu.restrict Omega] f) ∧
      ∀ (u : Wkp mu Omega p 2) (f : Lp ℝ p (mu.restrict Omega)),
        HasZeroDirichletTrace u →
        strongNonDivergenceOp a b c u =ᵐ[mu.restrict Omega] f →
        ‖u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hsol⟩ := calderonZygmund_dirichlet_w2p_existsUnique hn hp hp_top
    (Omega := ⟨ball x₀ R, isOpen_ball⟩) (isC11Domain_ball hn x₀ hR)
    ha_cont ha_ell hb hbβ hc hcγ hc_nonpos
  exact ⟨C, hC, fun f ↦ (hsol f).1, fun u f hu0 heq ↦ (hsol f).2 u hu0 heq⟩

/-- **Classical `C²(Ω) ∩ C⁰(cl Ω)` compatibility for the global boundary Calderón–Zygmund
estimate.** If `u ∈ W^{2,p}(Ω, μ)` (`1 < p < ∞`) on a bounded `C^{1,1}` domain `Ω` (with respect
to any additive Haar measure `μ`) agrees a.e. with `w ∈ C²(Ω) ∩ C⁰(cl Ω)` vanishing on `frontier Ω`
and solving `nonDivergenceOp a b c w = f ∈ Lᵖ(Ω, μ)` a.e., then
`‖u‖ ≤ C (‖f‖ + ‖Wkp.value 2 u‖)`. -/
theorem calderonZygmund_global_w2p_classical_estimate
    {n : ℕ} (hn : 0 < n) {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c : EuclideanSpace ℝ (Fin n) → ℝ}
        (u : Wkp mu Omega p 2) {w : EuclideanSpace ℝ (Fin n) → ℝ}
        (f : Lp ℝ p (mu.restrict Omega)),
        AEStronglyMeasurable b (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        (∀ᵐ x ∂(mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), ‖b x‖ ≤ β) →
        AEStronglyMeasurable c (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        (∀ᵐ x ∂(mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), |c x| ≤ γ) →
        ContDiffOn ℝ 2 w Omega →
        ContinuousOn w (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        (∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n))), w x = 0) →
        (Wkp.value 2 u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[mu.restrict Omega] w →
        nonDivergenceOp a b c w =ᵐ[mu.restrict Omega] f →
        ‖u‖ ≤ C * (‖f‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨C, hC, hest⟩ := calderonZygmund_global_w2p_estimate hn (mu := mu) hp hp_top hΩ
    ha_cont ha_ell hβ hγ
  refine ⟨C, hC, fun {b c} u {w} f hb hbβ hc hcγ hw hw_cont hw0 huw hfw ↦ ?_⟩
  have hu0 : HasZeroDirichletTrace u :=
    hasZeroDirichletTrace_of_continuousOn_closure hp_top hΩ.isBounded hw_cont hw0 huw
  exact hest u f hb hbβ hc hcγ hu0
    ((strongNonDivergenceOp_ae_eq_nonDivergenceOp_of_contDiffOn a b c u hw huw).trans hfw)

end SpecializedCorollaries

end TauCeti.PDE
