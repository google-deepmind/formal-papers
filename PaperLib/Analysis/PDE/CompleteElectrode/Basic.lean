module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Complete Electrode Model: Variational Space, Bilinear Form, and Well-Posedness

This module develops the Hilbert-space variational theory of the Somersalo--Cheney--Isaacson
Complete Electrode Model (CEM) on bounded Lipschitz domains
`\Omega \subset \mathbb{R} \times E` under standard Lean axioms:

1. **Coordinate transport and frontier surface measure**:
   - `CompleteElectrode.finSuccEquivProdLp`: linear isometry equivalence identifying
     `EuclideanSpace ℝ (Fin (d + 1))` with `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`.
   - `CompleteElectrode.frontierMeasure` and `CompleteElectrode.frontierMeasure_ball_pos`:
     normalized `(\dim E)`-dimensional Euclidean Hausdorff surface measure on `\partial\Omega`,
     with strict positivity on every metric ball centred on `\partial\Omega`.
2. **Grounded electrode hyperplane and CEM product Hilbert space**:
   - `CompleteElectrode.meanZeroSubmodule`: closed hyperplane
     `\mathbb{R}^\iota_\diamond = \{W \in \mathbb{R}^\iota : \sum_i W_i = 0\}` of grounded
     electrode potentials, equipped with `CompleteSpace`.
   - `CompleteElectrode.CemSpace`, `CompleteElectrode.potentialProj`, and
     `CompleteElectrode.electrodeVecProj`: the real Hilbert space
     `H^1(\Omega) \times \mathbb{R}^\iota_\diamond` and its continuous linear projections.
3. **Electrode trace gap, CEM bilinear form, and classical boundary-flux bridge**:
   - `CompleteElectrode.electrodeGapL` and `CompleteElectrode.cemBilinForm`: continuous linear
     electrode trace-gap operators `(u, U) \mapsto (\gamma_\Omega u)|_{e_i} - U_i` and the
     continuous symmetric Somersalo--Cheney--Isaacson bilinear form.
   - `CompleteElectrode.currentFunctional`, `CompleteElectrode.IsWeakCemSolution`, and
     `CompleteElectrode.isWeakCemSolution_of_normalFlux`: weak formulation and derivation from
     Green's identity, off-electrode insulation, contact-impedance Robin law, and prescribed
     electrode currents.
4. **Uniform coercivity, Lax--Milgram solvability, sharpness, and ball non-vacuity**:
   - `CompleteElectrode.isCoercive_cemBilinForm` and `CompleteElectrode.cemCoercivityConst`:
     coercivity proved by Rellich--Kondrachov compactness, finite-dimensional compactness on
     `\mathbb{R}^\iota_\diamond`, and Poincaré--Wirtinger constancy, with a conductivity-uniform
     lower bound `min \sigma_{\min} 1 \cdot c_1`.
   - `CompleteElectrode.cemSolution`, `CompleteElectrode.existsUnique_isWeakCemSolution`, and
     `CompleteElectrode.norm_cemSolution_le`: unique weak solvability, linearity, and explicit
     `H^1(\Omega) \times \mathbb{R}^\iota` norm stability.
   - `CompleteElectrode.not_isCoercive_cemBilinForm_empty_electrodes`,
     `CompleteElectrode.not_isCoercive_cemBilinForm_of_measure_zero`, and
     `CompleteElectrode.existsUnique_isWeakCemSolution_ball`: hypothesis-sharpness counterexamples
     and concrete ball-cap instantiation.

## Main declarations

* `CompleteElectrode.finSuccEquivProdLp`
* `CompleteElectrode.frontierMeasure`, `CompleteElectrode.frontierMeasure_ball_pos`
* `CompleteElectrode.meanZeroSubmodule`, `CompleteElectrode.CemSpace`,
  `CompleteElectrode.potentialProj`, `CompleteElectrode.electrodeVecProj`
* `CompleteElectrode.electrodeGapL`, `CompleteElectrode.cemBilinForm`
* `CompleteElectrode.currentFunctional`, `CompleteElectrode.IsWeakCemSolution`,
  `CompleteElectrode.isWeakCemSolution_of_normalFlux`
* `CompleteElectrode.isCoercive_cemBilinForm`, `CompleteElectrode.cemCoercivityConst`,
  `CompleteElectrode.cemSolution`, `CompleteElectrode.existsUnique_isWeakCemSolution`,
  `CompleteElectrode.norm_cemSolution_le`
* `CompleteElectrode.not_isCoercive_cemBilinForm_empty_electrodes`,
  `CompleteElectrode.existsUnique_isWeakCemSolution_ball`

## References

* E. Somersalo, M. Cheney, and D. Isaacson, *"Existence and uniqueness for electrode models for
  electric current computed tomography"*, SIAM J. Appl. Math. 52(4), 1023--1040 (1992).
* Yizhuang Song, Yanying Wang, Dong Liu, *A nonlinear weighted anisotropic total variation
  regularization for electrical impedance tomography*, arXiv:2203.00250 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

universe u v

namespace CompleteElectrode

/-! ### Isometric coordinate bridge from `\mathbb{R}^{d+1}` to `\mathbb{R} \times \mathbb{R}^d` -/

/-- Canonical linear isometry equivalence splitting off the zeroth coordinate of
`EuclideanSpace ℝ (Fin (d + 1))` onto `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`. -/
def finSuccEquivProdLp (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i : Fin d ↦ x i.succ)
  map_add' x y :=
    (WithLp.equiv 2 _).injective <| Prod.ext (by simp) (by ext i; simp)
  map_smul' c x :=
    (WithLp.equiv 2 _).injective <| Prod.ext (by simp) (by ext i; simp)
  invFun z := WithLp.toLp 2 (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) z.fst fun i : Fin d ↦ z.snd i)
  left_inv x := by
    ext j; exact Fin.cases (by simp) (fun i ↦ by simp) j
  right_inv z :=
    (WithLp.equiv 2 _).injective <| Prod.ext (by simp) (by ext i; simp)
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i : Fin d ↦ x i.succ)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        Fin.sum_univ_succ]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
theorem finSuccEquivProdLp_apply_fst (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (finSuccEquivProdLp d x).fst = x 0 := by rfl

@[simp]
theorem finSuccEquivProdLp_apply_snd (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    (finSuccEquivProdLp d x).snd i = x i.succ := by rfl

@[simp]
theorem finSuccEquivProdLp_symm_apply_zero (d : ℕ)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    (finSuccEquivProdLp d).symm z 0 = z.fst := by
  change Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) z.fst (fun i : Fin d ↦ z.snd i) 0 = z.fst
  simp

@[simp]
theorem finSuccEquivProdLp_symm_apply_succ (d : ℕ)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    (finSuccEquivProdLp d).symm z i.succ = z.snd i := by
  change Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) z.fst (fun j : Fin d ↦ z.snd j) i.succ = z.snd i
  simp

/-! ### Frontier surface measure and local ball positivity on Lipschitz boundaries -/

section FrontierMeasure

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

/-- Normalized `(\dim E)`-dimensional Euclidean Hausdorff surface measure restricted to
`\partial\Omega`. Marked `@[expose]` so `Lp ℝ 2 (frontierMeasure Ω)` unifies in the kernel with
the codomain of `TauCeti.W1p.frontierTrace`. -/
@[expose]
def frontierMeasure (Ω : Opens (WithLp 2 (ℝ × E))) : Measure (WithLp 2 (ℝ × E)) :=
  (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω : Set (WithLp 2 (ℝ × E))))

theorem frontierMeasure_def (Ω : Opens (WithLp 2 (ℝ × E))) :
    frontierMeasure Ω = (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))) := by rfl

/-- On a bounded Lipschitz domain `\Omega`, `frontierMeasure Ω` is a finite measure. -/
theorem isFiniteMeasure_frontierMeasure
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    IsFiniteMeasure (frontierMeasure Ω) := by
  rw [frontierMeasure_def, isFiniteMeasure_restrict]
  have hlt := hΩ.isLipschitzDomain.euclideanHausdorffMeasure_frontier_lt_top hb
  have hdim : finrank ℝ (WithLp 2 (ℝ × E)) - 1 = finrank ℝ E := by
    rw [WithLp.finrank_prod, Module.finrank_self]; omega
  rw [hdim] at hlt
  exact hlt.ne

theorem frontierMeasure_lt_top
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (s : Set (WithLp 2 (ℝ × E))) :
    frontierMeasure Ω s < (∞ : ℝ≥0∞) := by
  have : IsFiniteMeasure (frontierMeasure Ω) := isFiniteMeasure_frontierMeasure hΩ hb
  exact measure_lt_top (frontierMeasure Ω) s

@[simp]
theorem frontierMeasure_frontier_inter (Ω : Opens (WithLp 2 (ℝ × E)))
    (s : Set (WithLp 2 (ℝ × E))) :
    frontierMeasure Ω (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ s) = frontierMeasure Ω s := by
  rw [frontierMeasure_def, Measure.restrict_apply' isClosed_frontier.measurableSet,
    Measure.restrict_apply' isClosed_frontier.measurableSet, inter_comm (frontier _),
    inter_assoc, inter_self]

/-- **Local positivity of frontier surface measure**: for every `L`-Lipschitz domain `\Omega`,
every boundary point `p \in \partial\Omega`, and every radius `\delta > 0`, `B(p, \delta)` has
strictly positive frontier surface measure. -/
theorem frontierMeasure_ball_pos
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {p : WithLp 2 (ℝ × E)} (hp : p ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))))
    {δ : ℝ} (hδ : 0 < δ) :
    0 < frontierMeasure Ω (ball p δ) := by
  rw [frontierMeasure_def, Measure.restrict_apply' isClosed_frontier.measurableSet,
    inter_comm, pos_iff_ne_zero]
  have hat := ((Set.isLipschitzDomainWith_iff ..).1 hΩ).2 p hp
  exact hat.euclideanHausdorffMeasure_frontier_inter_ne_zero (ball_mem_nhds p hδ)

/-- Every open boundary cap `\partial\Omega \cap B(p, \delta)` centred at `p \in \partial\Omega`
with `\delta > 0` has strictly positive `frontierMeasure Ω`. -/
theorem frontierMeasure_frontier_inter_ball_pos
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {p : WithLp 2 (ℝ × E)} (hp : p ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))))
    {δ : ℝ} (hδ : 0 < δ) :
    0 < frontierMeasure Ω (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ ball p δ) := by
  rw [frontierMeasure_frontier_inter]; exact frontierMeasure_ball_pos hΩ hp hδ

end FrontierMeasure

/-! ### Grounded electrode hyperplane and CEM product Hilbert space -/

/-- The grounded electrode potential hyperplane
`\mathbb{R}^\iota_\diamond = \{W \in \mathbb{R}^\iota : \sum_{i \in \iota} W_i = 0\}` inside
`EuclideanSpace ℝ ι`. -/
def meanZeroSubmodule (ι : Type v) [Fintype ι] : Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {W : EuclideanSpace ℝ ι | ∑ i : ι, W i = 0}
  add_mem' {a b} ha hb := by
    change ∑ i : ι, (a + b) i = 0
    have ha' : ∑ i : ι, a i = 0 := ha
    have hb' : ∑ i : ι, b i = 0 := hb
    simp only [PiLp.add_apply, Finset.sum_add_distrib, ha', hb', add_zero]
  zero_mem' := by change ∑ _i : ι, (0 : EuclideanSpace ℝ ι) _i = 0; simp
  smul_mem' c {a} ha := by
    change ∑ i : ι, (c • a) i = 0
    have ha' : ∑ i : ι, a i = 0 := ha
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha', mul_zero]

theorem meanZeroSubmodule_def (ι : Type v) [Fintype ι] :
    (meanZeroSubmodule ι : Set (EuclideanSpace ℝ ι)) =
      {W : EuclideanSpace ℝ ι | ∑ i : ι, W i = 0} := by rfl

@[simp]
theorem mem_meanZeroSubmodule_iff {ι : Type v} [Fintype ι] {W : EuclideanSpace ℝ ι} :
    W ∈ meanZeroSubmodule ι ↔ ∑ i : ι, W i = 0 := by rfl

@[simp]
theorem sum_coe_meanZeroSubmodule {ι : Type v} [Fintype ι] (W : meanZeroSubmodule ι) :
    ∑ i : ι, (W : EuclideanSpace ℝ ι) i = 0 := W.property

/-- `meanZeroSubmodule ι` is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_meanZeroSubmodule (ι : Type v) [Fintype ι] :
    IsClosed (meanZeroSubmodule ι : Set (EuclideanSpace ℝ ι)) := by
  let S : EuclideanSpace ℝ ι →L[ℝ] ℝ := ∑ i : ι, EuclideanSpace.proj i
  have hpre : (meanZeroSubmodule ι : Set (EuclideanSpace ℝ ι)) = S ⁻¹' {0} := by
    ext W; simp [S]
  rw [hpre]; exact isClosed_singleton.preimage S.continuous

instance instCompleteSpaceMeanZeroSubmodule (ι : Type v) [Fintype ι] :
    CompleteSpace (meanZeroSubmodule ι) :=
  (isClosed_meanZeroSubmodule ι).completeSpace_coe

section AmbientSpace

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Complete Electrode Model Hilbert space `H^1(\Omega) \times \mathbb{R}^\iota_\diamond`,
endowed with the `\ell^2` product Hilbert norm. -/
abbrev CemSpace (Ω : Opens (WithLp 2 (ℝ × E))) (ι : Type v) [Fintype ι] : Type (max u v) :=
  WithLp 2 (W1p volume Ω 2 × meanZeroSubmodule ι)

/-- Continuous linear projection from `CemSpace Ω ι` onto `W1p volume Ω 2`. -/
def potentialProj {Ω : Opens (WithLp 2 (ℝ × E))} {ι : Type v} [Fintype ι] :
    CemSpace Ω ι →L[ℝ] W1p volume Ω 2 :=
  WithLp.fstL 2 ℝ (W1p volume Ω 2) (meanZeroSubmodule ι)

theorem potentialProj_def {Ω : Opens (WithLp 2 (ℝ × E))} {ι : Type v} [Fintype ι] :
    potentialProj (Ω := Ω) (ι := ι) =
      WithLp.fstL 2 ℝ (W1p volume Ω 2) (meanZeroSubmodule ι) := by rfl

@[simp]
theorem potentialProj_apply {Ω : Opens (WithLp 2 (ℝ × E))} {ι : Type v} [Fintype ι]
    (p : CemSpace Ω ι) : potentialProj p = p.fst := by rfl

/-- Continuous linear projection from `CemSpace Ω ι` onto `EuclideanSpace ℝ ι`. -/
def electrodeVecProj {Ω : Opens (WithLp 2 (ℝ × E))} {ι : Type v} [Fintype ι] :
    CemSpace Ω ι →L[ℝ] EuclideanSpace ℝ ι :=
  (meanZeroSubmodule ι).subtypeL.comp (WithLp.sndL 2 ℝ (W1p volume Ω 2) (meanZeroSubmodule ι))

theorem electrodeVecProj_def {Ω : Opens (WithLp 2 (ℝ × E))} {ι : Type v} [Fintype ι] :
    electrodeVecProj (Ω := Ω) (ι := ι) =
      (meanZeroSubmodule ι).subtypeL.comp
        (WithLp.sndL 2 ℝ (W1p volume Ω 2) (meanZeroSubmodule ι)) := by rfl

@[simp]
theorem electrodeVecProj_apply {Ω : Opens (WithLp 2 (ℝ × E))} {ι : Type v} [Fintype ι]
    (p : CemSpace Ω ι) : electrodeVecProj p = (p.snd : EuclideanSpace ℝ ι) := by rfl

theorem norm_sq_cemSpace {Ω : Opens (WithLp 2 (ℝ × E))} {ι : Type v} [Fintype ι]
    (p : CemSpace Ω ι) :
    ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖(p.snd : EuclideanSpace ℝ ι)‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- Continuous linear current-injection functional mapping `(v, W)` in `CemSpace Ω ι` to
`\langle I_{\mathrm{pat}}, W\rangle_{\mathbb{R}} = \sum_{i \in \iota} (I_{\mathrm{pat}})_i W_i`. -/
def currentFunctional {ι : Type v} [Fintype ι] (Ω : Opens (WithLp 2 (ℝ × E)))
    (Ipat : EuclideanSpace ℝ ι) : StrongDual ℝ (CemSpace Ω ι) :=
  (innerSL ℝ Ipat).comp electrodeVecProj

theorem currentFunctional_def {ι : Type v} [Fintype ι] (Ω : Opens (WithLp 2 (ℝ × E)))
    (Ipat : EuclideanSpace ℝ ι) :
    currentFunctional Ω Ipat = (innerSL ℝ Ipat).comp electrodeVecProj := by rfl

@[simp]
theorem currentFunctional_apply {ι : Type v} [Fintype ι] (Ω : Opens (WithLp 2 (ℝ × E)))
    (Ipat : EuclideanSpace ℝ ι) (test : CemSpace Ω ι) :
    currentFunctional Ω Ipat test = ⟪Ipat, (test.snd : EuclideanSpace ℝ ι)⟫_ℝ := by rfl

theorem currentFunctional_eq_sum {ι : Type v} [Fintype ι] (Ω : Opens (WithLp 2 (ℝ × E)))
    (Ipat : EuclideanSpace ℝ ι) (test : CemSpace Ω ι) :
    currentFunctional Ω Ipat test =
      ∑ i : ι, Ipat i * (test.snd : EuclideanSpace ℝ ι) i := by
  rw [currentFunctional_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Continuous linear dependence of `currentFunctional Ω` on the injected current pattern. -/
def currentFunctionalL (Ω : Opens (WithLp 2 (ℝ × E))) (ι : Type v) [Fintype ι] :
    EuclideanSpace ℝ ι →L[ℝ] StrongDual ℝ (CemSpace Ω ι) :=
  ((ContinuousLinearMap.compL ℝ (CemSpace Ω ι) (EuclideanSpace ℝ ι) ℝ).flip
    electrodeVecProj).comp (innerSL ℝ)

@[simp]
theorem currentFunctionalL_apply {ι : Type v} [Fintype ι] (Ω : Opens (WithLp 2 (ℝ × E)))
    (Ipat : EuclideanSpace ℝ ι) :
    currentFunctionalL Ω ι Ipat = currentFunctional Ω Ipat := by rfl

end AmbientSpace

/-! ### Electrode trace gap and Somersalo--Cheney--Isaacson bilinear form -/

section ElectrodeGap

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type v} [Fintype ι] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

/-- Continuous linear electrode trace-gap operator mapping `(u, U)` in `CemSpace Ω ι` to
`((\gamma_\Omega u)|_{\mathrm{elec}\,i} - U_i)` in `L^2(\partial\Omega|_{\mathrm{elec}\,i})`. -/
def electrodeGapL
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (elec : ι → Set (WithLp 2 (ℝ × E))) (i : ι) :
    CemSpace Ω ι →L[ℝ] Lp ℝ 2 ((frontierMeasure Ω).restrict (elec i)) :=
  have : IsFiniteMeasure (frontierMeasure Ω) := isFiniteMeasure_frontierMeasure hΩ hb
  (LpToLpRestrictCLM (WithLp 2 (ℝ × E)) ℝ ℝ (frontierMeasure Ω) 2 (elec i)).comp
      ((W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb).comp potentialProj) -
    (Lp.constL 2 ((frontierMeasure Ω).restrict (elec i)) ℝ).comp
      ((EuclideanSpace.proj i).comp electrodeVecProj)

theorem electrodeGapL_ae_eq
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (elec : ι → Set (WithLp 2 (ℝ × E))) (i : ι) (p : CemSpace Ω ι) :
    ∀ᵐ x ∂(frontierMeasure Ω).restrict (elec i),
      electrodeGapL hΩ hb elec i p x =
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb p.fst x -
          (p.snd : EuclideanSpace ℝ ι) i := by
  have : IsFiniteMeasure (frontierMeasure Ω) := isFiniteMeasure_frontierMeasure hΩ hb
  have hconst : (Lp.constL 2 ((frontierMeasure Ω).restrict (elec i)) ℝ)
      ((p.snd : EuclideanSpace ℝ ι) i) =ᵐ[(frontierMeasure Ω).restrict (elec i)]
      fun _ ↦ (p.snd : EuclideanSpace ℝ ι) i := by
    rw [Lp.constL_apply]
    exact Lp.coeFn_const 2 ((frontierMeasure Ω).restrict (elec i))
      ((p.snd : EuclideanSpace ℝ ι) i)
  have hae : electrodeGapL hΩ hb elec i p =ᵐ[(frontierMeasure Ω).restrict (elec i)]
      fun x ↦ W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb p.fst x -
        (p.snd : EuclideanSpace ℝ ι) i :=
    (Lp.coeFn_sub _ _).trans ((LpToLpRestrictCLM_coeFn ℝ (elec i) _).sub hconst)
  exact hae.mono fun _ hx ↦ hx

theorem inner_electrodeGapL_eq
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (elec : ι → Set (WithLp 2 (ℝ × E))) (i : ι) (p q : CemSpace Ω ι) :
    ⟪electrodeGapL hΩ hb elec i p, electrodeGapL hΩ hb elec i q⟫_ℝ =
      ∫ x in elec i,
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb p.fst x -
          (p.snd : EuclideanSpace ℝ ι) i) *
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb q.fst x -
          (q.snd : EuclideanSpace ℝ ι) i) ∂frontierMeasure Ω := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [electrodeGapL_ae_eq hΩ hb elec i p,
    electrodeGapL_ae_eq hΩ hb elec i q] with x hp hq
  rw [RCLike.inner_apply, RCLike.conj_to_real, hp, hq, mul_comm]

theorem norm_electrodeGapL_sq_eq
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (elec : ι → Set (WithLp 2 (ℝ × E))) (i : ι) (p : CemSpace Ω ι) :
    ‖electrodeGapL hΩ hb elec i p‖ ^ 2 =
      ∫ x in elec i,
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb p.fst x -
          (p.snd : EuclideanSpace ℝ ι) i) ^ 2 ∂frontierMeasure Ω := by
  rw [← real_inner_self_eq_norm_sq, inner_electrodeGapL_eq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (sq _).symm)

private lemma integrable_weighted_inner_gradient
    (σ : WithLp 2 (ℝ × E) → ℝ)
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    (u v : W1p volume Ω 2) :
    Integrable (fun x ↦ σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ)
      (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) := by
  obtain ⟨M, hM⟩ := hσ_bdd
  have hM' : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), ‖σ x‖ ≤ M :=
    hM.mono fun _ hx ↦ by rwa [Real.norm_eq_abs]
  exact ((Lp.memLp (W1p.gradient u)).integrable_inner (Lp.memLp (W1p.gradient v))).bdd_mul
    hσ_meas hM'

private lemma abs_integral_weighted_inner_gradient_le
    (σ : WithLp 2 (ℝ × E) → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    (u v : W1p volume Ω 2) :
    |∫ x in (Ω : Set (WithLp 2 (ℝ × E))), σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ| ≤
      M * ‖W1p.gradient u‖ * ‖W1p.gradient v‖ := by
  set μ := volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))
  have hgu : MemLp (fun x ↦ ‖W1p.gradient u x‖) 2 μ := (Lp.memLp (W1p.gradient u)).norm
  have hgv : MemLp (fun x ↦ ‖W1p.gradient v x‖) 2 μ := (Lp.memLp (W1p.gradient v)).norm
  have hprod_int : Integrable (fun x ↦ M * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖)) μ :=
    (hgu.integrable_mul hgv).const_mul M
  have hbound : ∀ᵐ x ∂μ,
      ‖σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ‖ ≤
        M * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖) := by
    filter_upwards [hM] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hx (abs_real_inner_le_norm _ _) (abs_nonneg _) hM0
  have hcs : ∫ x, ‖W1p.gradient u x‖ * ‖W1p.gradient v x‖ ∂μ ≤
      ‖W1p.gradient u‖ * ‖W1p.gradient v‖ := by
    have heq : ∫ x, ‖W1p.gradient u x‖ * ‖W1p.gradient v x‖ ∂μ =
        ⟪hgv.toLp (fun x ↦ ‖W1p.gradient v x‖), hgu.toLp (fun x ↦ ‖W1p.gradient u x‖)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hgu.coeFn_toLp, hgv.coeFn_toLp] with x hu hv
      rw [RCLike.inner_apply, RCLike.conj_to_real, hu, hv]
    have hnu : ‖hgu.toLp (fun x ↦ ‖W1p.gradient u x‖)‖ = ‖W1p.gradient u‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      exact congrArg ENNReal.toReal
        (eLpNorm_norm _ (Lp.aestronglyMeasurable (W1p.gradient u)))
    have hnv : ‖hgv.toLp (fun x ↦ ‖W1p.gradient v x‖)‖ = ‖W1p.gradient v‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      exact congrArg ENNReal.toReal
        (eLpNorm_norm _ (Lp.aestronglyMeasurable (W1p.gradient v)))
    rw [heq]; exact (real_inner_le_norm _ _).trans_eq (by rw [hnu, hnv, mul_comm])
  calc
    |∫ x, σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂μ|
        = ‖∫ x, σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, M * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖) ∂μ :=
        norm_integral_le_of_norm_le hprod_int hbound
    _ = M * ∫ x, ‖W1p.gradient u x‖ * ‖W1p.gradient v x‖ ∂μ := integral_const_mul M _
    _ ≤ M * (‖W1p.gradient u‖ * ‖W1p.gradient v‖) := mul_le_mul_of_nonneg_left hcs hM0
    _ = M * ‖W1p.gradient u‖ * ‖W1p.gradient v‖ := (mul_assoc _ _ _).symm

private lemma gradient_smul_w1p (c : ℝ) (u : W1p volume Ω 2) :
    W1p.gradient (c • u) = c • W1p.gradient u :=
  map_smul W1p.gradient c u

private lemma norm_fst_le_cemSpace (p : CemSpace Ω ι) : ‖p.fst‖ ≤ ‖p‖ := by
  have hsq : ‖p.fst‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [norm_sq_cemSpace]
    linarith [sq_nonneg ‖(p.snd : EuclideanSpace ℝ ι)‖]
  nlinarith [norm_nonneg p.fst, norm_nonneg p]

private def cemRawVal
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (elec : ι → Set (WithLp 2 (ℝ × E))) (z : ι → ℝ) (σ : WithLp 2 (ℝ × E) → ℝ)
    (p q : CemSpace Ω ι) : ℝ :=
  (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
    σ x * ⟪W1p.gradient p.fst x, W1p.gradient q.fst x⟫_ℝ) +
  ∑ i : ι, (z i)⁻¹ * ⟪electrodeGapL hΩ hb elec i p, electrodeGapL hΩ hb elec i q⟫_ℝ

private lemma cemRawVal_add_right
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (elec : ι → Set (WithLp 2 (ℝ × E))) (z : ι → ℝ) (σ : WithLp 2 (ℝ × E) → ℝ)
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    (p q₁ q₂ : CemSpace Ω ι) :
    cemRawVal hΩ hb elec z σ p (q₁ + q₂) =
      cemRawVal hΩ hb elec z σ p q₁ + cemRawVal hΩ hb elec z σ p q₂ := by
  dsimp only [cemRawVal]
  have hfst : W1p.gradient (q₁ + q₂).fst = W1p.gradient q₁.fst + W1p.gradient q₂.fst :=
    map_add W1p.gradient q₁.fst q₂.fst
  have hint : (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
      σ x * ⟪W1p.gradient p.fst x, W1p.gradient (q₁ + q₂).fst x⟫_ℝ) =
      (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        σ x * ⟪W1p.gradient p.fst x, W1p.gradient q₁.fst x⟫_ℝ) +
      (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        σ x * ⟪W1p.gradient p.fst x, W1p.gradient q₂.fst x⟫_ℝ) := by
    rw [hfst, ← integral_add (integrable_weighted_inner_gradient σ hσ_meas hσ_bdd p.fst q₁.fst)
      (integrable_weighted_inner_gradient σ hσ_meas hσ_bdd p.fst q₂.fst)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (W1p.gradient q₁.fst) (W1p.gradient q₂.fst)] with x hx
    rw [hx, Pi.add_apply, inner_add_right, mul_add]
  have hsum : (∑ i : ι, (z i)⁻¹ *
      ⟪electrodeGapL hΩ hb elec i p, electrodeGapL hΩ hb elec i (q₁ + q₂)⟫_ℝ) =
      (∑ i : ι, (z i)⁻¹ * ⟪electrodeGapL hΩ hb elec i p, electrodeGapL hΩ hb elec i q₁⟫_ℝ) +
      (∑ i : ι, (z i)⁻¹ * ⟪electrodeGapL hΩ hb elec i p, electrodeGapL hΩ hb elec i q₂⟫_ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_add, inner_add_right, mul_add]
  linarith

private lemma cemRawVal_smul_right
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (elec : ι → Set (WithLp 2 (ℝ × E))) (z : ι → ℝ) (σ : WithLp 2 (ℝ × E) → ℝ)
    (p : CemSpace Ω ι) (c : ℝ) (q : CemSpace Ω ι) :
    cemRawVal hΩ hb elec z σ p (c • q) = c * cemRawVal hΩ hb elec z σ p q := by
  dsimp only [cemRawVal]
  have hfst : W1p.gradient (c • q).fst = c • W1p.gradient q.fst := gradient_smul_w1p c q.fst
  have hint : (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
      σ x * ⟪W1p.gradient p.fst x, W1p.gradient (c • q).fst x⟫_ℝ) =
      c * ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        σ x * ⟪W1p.gradient p.fst x, W1p.gradient q.fst x⟫_ℝ := by
    rw [hfst, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (W1p.gradient q.fst)] with x hx
    rw [hx, Pi.smul_apply, inner_smul_right]; ring
  have hsum : (∑ i : ι, (z i)⁻¹ *
      ⟪electrodeGapL hΩ hb elec i p, electrodeGapL hΩ hb elec i (c • q)⟫_ℝ) =
      c * ∑ i : ι, (z i)⁻¹ * ⟪electrodeGapL hΩ hb elec i p, electrodeGapL hΩ hb elec i q⟫_ℝ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, inner_smul_right]; ring
  rw [hint, hsum, mul_add]

private lemma cemRawVal_symm
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (elec : ι → Set (WithLp 2 (ℝ × E))) (z : ι → ℝ) (σ : WithLp 2 (ℝ × E) → ℝ)
    (p q : CemSpace Ω ι) :
    cemRawVal hΩ hb elec z σ p q = cemRawVal hΩ hb elec z σ q p := by
  dsimp only [cemRawVal]
  congr 1
  · exact integral_congr_ae
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_comm])
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm]

private lemma cemRawVal_bound
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (elec : ι → Set (WithLp 2 (ℝ × E))) (z : ι → ℝ) (σ : WithLp 2 (ℝ × E) → ℝ)
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    (p q : CemSpace Ω ι) :
    ‖cemRawVal hΩ hb elec z σ p q‖ ≤
      (max hσ_bdd.choose 0 + ∑ i : ι, |(z i)⁻¹| * ‖electrodeGapL hΩ hb elec i‖ ^ 2) *
        ‖p‖ * ‖q‖ := by
  dsimp only [cemRawVal]
  set M := max hσ_bdd.choose 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M :=
    hσ_bdd.choose_spec.mono fun _ hx ↦ hx.trans (le_max_left _ _)
  have hp_fst : ‖W1p.gradient p.fst‖ ≤ ‖p‖ :=
    (W1p.norm_gradient_le p.fst).trans (norm_fst_le_cemSpace p)
  have hq_fst : ‖W1p.gradient q.fst‖ ≤ ‖q‖ :=
    (W1p.norm_gradient_le q.fst).trans (norm_fst_le_cemSpace q)
  have hint_le : |∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
      σ x * ⟪W1p.gradient p.fst x, W1p.gradient q.fst x⟫_ℝ| ≤ M * ‖p‖ * ‖q‖ :=
    (abs_integral_weighted_inner_gradient_le σ hM0 hM p.fst q.fst).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hp_fst hM0) hq_fst
        (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _)))
  have hsum_le : |∑ i : ι, (z i)⁻¹ *
      ⟪electrodeGapL hΩ hb elec i p, electrodeGapL hΩ hb elec i q⟫_ℝ| ≤
      (∑ i : ι, |(z i)⁻¹| * ‖electrodeGapL hΩ hb elec i‖ ^ 2) * ‖p‖ * ‖q‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_mul, Finset.sum_mul]))
    rw [abs_mul]
    have hcs : |⟪electrodeGapL hΩ hb elec i p, electrodeGapL hΩ hb elec i q⟫_ℝ| ≤
        (‖electrodeGapL hΩ hb elec i‖ * ‖p‖) * (‖electrodeGapL hΩ hb elec i‖ * ‖q‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul
        ((electrodeGapL hΩ hb elec i).le_opNorm p) ((electrodeGapL hΩ hb elec i).le_opNorm q)
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    exact (mul_le_mul_of_nonneg_left hcs (abs_nonneg _)).trans_eq (by ring)
  rw [Real.norm_eq_abs]
  exact (abs_add_le _ _).trans ((add_le_add hint_le hsum_le).trans_eq (by ring))

private def cemRawLinearRight
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (elec : ι → Set (WithLp 2 (ℝ × E))) (z : ι → ℝ) (σ : WithLp 2 (ℝ × E) → ℝ)
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    (p : CemSpace Ω ι) : CemSpace Ω ι →ₗ[ℝ] ℝ where
  toFun := cemRawVal hΩ hb elec z σ p
  map_add' := cemRawVal_add_right hΩ hb elec z σ hσ_meas hσ_bdd p
  map_smul' c q := by
    rw [RingHom.id_apply, smul_eq_mul]
    exact cemRawVal_smul_right hΩ hb elec z σ p c q

end ElectrodeGap

section FixedModel

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type v} [Fintype ι] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
  (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
  (elec : ι → Set (WithLp 2 (ℝ × E))) (z : ι → ℝ) (σ : WithLp 2 (ℝ × E) → ℝ)
  (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
  (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)

/-- The continuous symmetric Somersalo--Cheney--Isaacson bilinear form on `CemSpace Ω ι`. -/
def cemBilinForm : CemSpace Ω ι →L[ℝ] CemSpace Ω ι →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := cemRawLinearRight hΩ hb elec z σ hσ_meas hσ_bdd
      map_add' := fun p₁ p₂ ↦ LinearMap.ext fun q ↦ by
        change cemRawVal hΩ hb elec z σ (p₁ + p₂) q =
          cemRawVal hΩ hb elec z σ p₁ q + cemRawVal hΩ hb elec z σ p₂ q
        rw [cemRawVal_symm hΩ hb elec z σ (p₁ + p₂) q,
          cemRawVal_add_right hΩ hb elec z σ hσ_meas hσ_bdd q p₁ p₂,
          cemRawVal_symm hΩ hb elec z σ q p₁, cemRawVal_symm hΩ hb elec z σ q p₂]
      map_smul' := fun c p ↦ LinearMap.ext fun q ↦ by
        change cemRawVal hΩ hb elec z σ (c • p) q = c * cemRawVal hΩ hb elec z σ p q
        rw [cemRawVal_symm hΩ hb elec z σ (c • p) q,
          cemRawVal_smul_right hΩ hb elec z σ q c p, cemRawVal_symm hΩ hb elec z σ q p] }
    (max hσ_bdd.choose 0 + ∑ i : ι, |(z i)⁻¹| * ‖electrodeGapL hΩ hb elec i‖ ^ 2)
    fun p q ↦ cemRawVal_bound hΩ hb elec z σ hσ_bdd p q

@[simp]
theorem cemBilinForm_apply (p q : CemSpace Ω ι) :
    cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd p q =
      (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        σ x * ⟪W1p.gradient p.fst x, W1p.gradient q.fst x⟫_ℝ) +
      ∑ i : ι, (z i)⁻¹ * ∫ x in elec i,
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb p.fst x -
          (p.snd : EuclideanSpace ℝ ι) i) *
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb q.fst x -
          (q.snd : EuclideanSpace ℝ ι) i) ∂frontierMeasure Ω := by
  change _ + ∑ i : ι, (z i)⁻¹ * ⟪electrodeGapL hΩ hb elec i p, electrodeGapL hΩ hb elec i q⟫_ℝ = _
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [inner_electrodeGapL_eq])

theorem cemBilinForm_self_eq (p : CemSpace Ω ι) :
    cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd p p =
      (∫ x in (Ω : Set (WithLp 2 (ℝ × E))), σ x * ‖W1p.gradient p.fst x‖ ^ 2) +
      ∑ i : ι, (z i)⁻¹ * ‖electrodeGapL hΩ hb elec i p‖ ^ 2 := by
  change (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
      σ x * ⟪W1p.gradient p.fst x, W1p.gradient p.fst x⟫_ℝ) +
    ∑ i : ι, (z i)⁻¹ * ⟪electrodeGapL hΩ hb elec i p, electrodeGapL hΩ hb elec i p⟫_ℝ = _
  congr 1
  · exact integral_congr_ae
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_self_eq_norm_sq])
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_self_eq_norm_sq]

/-- Symmetry of the Complete Electrode Model bilinear form. -/
theorem cemBilinForm_symm (p q : CemSpace Ω ι) :
    cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd p q =
      cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd q p :=
  cemRawVal_symm hΩ hb elec z σ p q

/-- Diagonal nonnegativity of `cemBilinForm` when `0 ≤ σ` a.e. on `\Omega` and `0 < z i`. -/
theorem cemBilinForm_self_nonneg (hz : ∀ i : ι, 0 < z i)
    (hσ_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), 0 ≤ σ x)
    (p : CemSpace Ω ι) :
    0 ≤ cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd p p := by
  rw [cemBilinForm_self_eq]
  exact add_nonneg
    (integral_nonneg_of_ae (hσ_nonneg.mono fun _ hx ↦ mul_nonneg hx (sq_nonneg _)))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hz i).le) (sq_nonneg _))

/-- Variational weak formulation of the Complete Electrode Model. -/
def IsWeakCemSolution (Ipat : EuclideanSpace ℝ ι) (sol : CemSpace Ω ι) : Prop :=
  ∀ test : CemSpace Ω ι,
    cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd sol test = currentFunctional Ω Ipat test

theorem isWeakCemSolution_def (Ipat : EuclideanSpace ℝ ι) :
    IsWeakCemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat =
      fun sol : CemSpace Ω ι ↦ ∀ test : CemSpace Ω ι,
        cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd sol test = currentFunctional Ω Ipat test := by
  rfl

@[simp]
theorem isWeakCemSolution_iff (Ipat : EuclideanSpace ℝ ι) (sol : CemSpace Ω ι) :
    IsWeakCemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat sol ↔
      ∀ test : CemSpace Ω ι,
        cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd sol test = currentFunctional Ω Ipat test := by
  rfl

/-- Continuous linear Lax--Milgram solution operator mapping `Ipat` to the unique weak CEM
solution in `CemSpace Ω ι` whenever `cemBilinForm` is coercive (and `0` otherwise). -/
def cemSolutionL : EuclideanSpace ℝ ι →L[ℝ] CemSpace Ω ι := by
  classical
  exact if hB : IsCoercive (E := CemSpace Ω ι) (cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd) then
    hB.solutionOfFunctional.comp (currentFunctionalL Ω ι)
  else 0

/-- Weak CEM solution `(u, U) \in H^1(\Omega) \times \mathbb{R}^\iota_\diamond` associated to an
injected current pattern `Ipat`. -/
def cemSolution (Ipat : EuclideanSpace ℝ ι) : CemSpace Ω ι :=
  cemSolutionL hΩ hb elec z σ hσ_meas hσ_bdd Ipat

theorem cemSolution_def :
    cemSolution hΩ hb elec z σ hσ_meas hσ_bdd =
      ⇑(cemSolutionL hΩ hb elec z σ hσ_meas hσ_bdd) := by rfl

@[simp]
theorem cemSolutionL_apply (Ipat : EuclideanSpace ℝ ι) :
    cemSolutionL hΩ hb elec z σ hσ_meas hσ_bdd Ipat =
      cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat := by rfl

@[simp]
theorem cemSolution_zero : cemSolution hΩ hb elec z σ hσ_meas hσ_bdd 0 = 0 :=
  (cemSolutionL hΩ hb elec z σ hσ_meas hσ_bdd).map_zero

@[simp]
theorem cemSolution_add (I₁ I₂ : EuclideanSpace ℝ ι) :
    cemSolution hΩ hb elec z σ hσ_meas hσ_bdd (I₁ + I₂) =
      cemSolution hΩ hb elec z σ hσ_meas hσ_bdd I₁ +
        cemSolution hΩ hb elec z σ hσ_meas hσ_bdd I₂ :=
  (cemSolutionL hΩ hb elec z σ hσ_meas hσ_bdd).map_add I₁ I₂

@[simp]
theorem cemSolution_smul (c : ℝ) (Ipat : EuclideanSpace ℝ ι) :
    cemSolution hΩ hb elec z σ hσ_meas hσ_bdd (c • Ipat) =
      c • cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat :=
  (cemSolutionL hΩ hb elec z σ hσ_meas hσ_bdd).map_smul c Ipat

@[simp]
theorem cemSolution_sub (I₁ I₂ : EuclideanSpace ℝ ι) :
    cemSolution hΩ hb elec z σ hσ_meas hσ_bdd (I₁ - I₂) =
      cemSolution hΩ hb elec z σ hσ_meas hσ_bdd I₁ -
        cemSolution hΩ hb elec z σ hσ_meas hσ_bdd I₂ :=
  (cemSolutionL hΩ hb elec z σ hσ_meas hσ_bdd).map_sub I₁ I₂

end FixedModel

section BridgeAndWellPosedness

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type v} [Fintype ι] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

theorem cemBilinForm_congr_ae
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (elec : ι → Set (WithLp 2 (ℝ × E))) (z : ι → ℝ)
    {σ₁ σ₂ : WithLp 2 (ℝ × E) → ℝ}
    (hσ₁_meas : AEStronglyMeasurable σ₁ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ₁_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ₁ x| ≤ M)
    (hσ₂_meas : AEStronglyMeasurable σ₂ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ₂_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ₂ x| ≤ M)
    (hσ_eq : σ₁ =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] σ₂) :
    cemBilinForm hΩ hb elec z σ₁ hσ₁_meas hσ₁_bdd =
      cemBilinForm hΩ hb elec z σ₂ hσ₂_meas hσ₂_bdd := by
  ext p q
  rw [cemBilinForm_apply, cemBilinForm_apply]
  exact congrArg (· + _) (integral_congr_ae (hσ_eq.mono fun _ hx ↦ by dsimp only; rw [hx]))

theorem cemSolution_eq_solutionOfFunctional
    {hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L}
    {hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))}
    {elec : ι → Set (WithLp 2 (ℝ × E))} {z : ι → ℝ} {σ : WithLp 2 (ℝ × E) → ℝ}
    {hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))}
    {hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M}
    (hB : IsCoercive (E := CemSpace Ω ι) (cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd))
    (Ipat : EuclideanSpace ℝ ι) :
    cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat =
      hB.solutionOfFunctional (currentFunctional Ω Ipat) := by
  change cemSolutionL hΩ hb elec z σ hσ_meas hσ_bdd Ipat = _
  unfold cemSolutionL; split_ifs with h <;> [rfl; exact False.elim (h hB)]

theorem isWeakCemSolution_cemSolution_of_isCoercive
    {hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L}
    {hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))}
    {elec : ι → Set (WithLp 2 (ℝ × E))} {z : ι → ℝ} {σ : WithLp 2 (ℝ × E) → ℝ}
    {hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))}
    {hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M}
    (hB : IsCoercive (E := CemSpace Ω ι) (cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd))
    (Ipat : EuclideanSpace ℝ ι) :
    IsWeakCemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat
      (cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat) := fun test ↦ by
  rw [cemSolution_eq_solutionOfFunctional hB]
  exact hB.apply_solutionOfFunctional_eq (currentFunctional Ω Ipat) test

theorem cemSolution_congr_ae
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (elec : ι → Set (WithLp 2 (ℝ × E))) (z : ι → ℝ)
    {σ₁ σ₂ : WithLp 2 (ℝ × E) → ℝ}
    (hσ₁_meas : AEStronglyMeasurable σ₁ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ₁_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ₁ x| ≤ M)
    (hσ₂_meas : AEStronglyMeasurable σ₂ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ₂_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ₂ x| ≤ M)
    (hσ_eq : σ₁ =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] σ₂)
    (Ipat : EuclideanSpace ℝ ι) :
    cemSolution hΩ hb elec z σ₁ hσ₁_meas hσ₁_bdd Ipat =
      cemSolution hΩ hb elec z σ₂ hσ₂_meas hσ₂_bdd Ipat := by
  classical
  have hB_eq := cemBilinForm_congr_ae hΩ hb elec z hσ₁_meas hσ₁_bdd hσ₂_meas hσ₂_bdd hσ_eq
  by_cases hB₁ : IsCoercive (E := CemSpace Ω ι) (cemBilinForm hΩ hb elec z σ₁ hσ₁_meas hσ₁_bdd)
  · have hB₂ : IsCoercive (E := CemSpace Ω ι) (cemBilinForm hΩ hb elec z σ₂ hσ₂_meas hσ₂_bdd) :=
      hB_eq ▸ hB₁
    rw [cemSolution_eq_solutionOfFunctional hB₁, cemSolution_eq_solutionOfFunctional hB₂]
    refine hB₂.eq_solutionOfFunctional fun v ↦ ?_
    rw [← hB_eq]; exact hB₁.apply_solutionOfFunctional_eq (currentFunctional Ω Ipat) v
  · have hB₂ : ¬ IsCoercive (E := CemSpace Ω ι) (cemBilinForm hΩ hb elec z σ₂ hσ₂_meas hσ₂_bdd) :=
      hB_eq ▸ hB₁
    have h₁ : cemSolution hΩ hb elec z σ₁ hσ₁_meas hσ₁_bdd Ipat = 0 := by
      change cemSolutionL hΩ hb elec z σ₁ hσ₁_meas hσ₁_bdd Ipat = 0
      unfold cemSolutionL; split_ifs with h <;> [exact False.elim (hB₁ h); rfl]
    have h₂ : cemSolution hΩ hb elec z σ₂ hσ₂_meas hσ₂_bdd Ipat = 0 := by
      change cemSolutionL hΩ hb elec z σ₂ hσ₂_meas hσ₂_bdd Ipat = 0
      unfold cemSolutionL; split_ifs with h <;> [exact False.elim (hB₂ h); rfl]
    rw [h₁, h₂]

private lemma integral_frontierMeasure_eq_sum_electrodes
    {elec : ι → Set (WithLp 2 (ℝ × E))} (helec_meas : ∀ i : ι, MeasurableSet (elec i))
    (helec_disj : Pairwise fun i j ↦ AEDisjoint (frontierMeasure Ω) (elec i) (elec j))
    {f : WithLp 2 (ℝ × E) → ℝ} (hf : Integrable f (frontierMeasure Ω))
    (hoff : ∀ᵐ x ∂frontierMeasure Ω, (∀ i : ι, x ∉ elec i) → f x = 0) :
    ∫ x, f x ∂frontierMeasure Ω = ∑ i : ι, ∫ x in elec i, f x ∂frontierMeasure Ω := by
  have : Countable ι := Finite.to_countable
  set S : Set (WithLp 2 (ℝ × E)) := ⋃ i : ι, elec i
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion helec_meas
  have h_ind : f =ᵐ[frontierMeasure Ω] S.indicator f := by
    filter_upwards [hoff] with x hx
    by_cases hxS : x ∈ S
    · exact (Set.indicator_of_mem hxS f).symm
    · rw [Set.indicator_of_notMem hxS, hx fun i hi ↦ hxS (mem_iUnion.mpr ⟨i, hi⟩)]
  rw [integral_congr_ae h_ind, integral_indicator hS_meas,
    integral_iUnion_ae (fun i ↦ (helec_meas i).nullMeasurableSet) helec_disj hf.integrableOn,
    tsum_fintype]

/-- **Conservation of total electrode current** from Green's identity and off-electrode
insulation. -/
theorem sum_current_eq_zero_of_normalFlux
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {elec : ι → Set (WithLp 2 (ℝ × E))} (helec_meas : ∀ i : ι, MeasurableSet (elec i))
    (helec_disj : Pairwise fun i j ↦ AEDisjoint (frontierMeasure Ω) (elec i) (elec j))
    {σ : WithLp 2 (ℝ × E) → ℝ} {u : W1p volume Ω 2}
    {qn : WithLp 2 (ℝ × E) → ℝ} (hqn : MemLp qn 2 (frontierMeasure Ω))
    (hGreen : ∀ v : W1p volume Ω 2,
      ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ =
        ∫ x, qn x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x ∂frontierMeasure Ω)
    (hinsul : ∀ᵐ x ∂frontierMeasure Ω, (∀ i : ι, x ∉ elec i) → qn x = 0)
    {Ipat : EuclideanSpace ℝ ι}
    (hcurr : ∀ i : ι, ∫ x in elec i, qn x ∂frontierMeasure Ω = Ipat i) :
    ∑ i : ι, Ipat i = 0 := by
  have : IsFiniteMeasure (frontierMeasure Ω) := isFiniteMeasure_frontierMeasure hΩ hb
  have : IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have htr1 : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (W1p.const 1) =ᵐ[
      frontierMeasure Ω] (fun _ ↦ (1 : ℝ)) := by
    refine W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb continuousOn_const ?_
    rw [W1p.value_const]; exact Lp.coeFn_const 2 _ 1
  have h0 : ∫ x, qn x ∂frontierMeasure Ω = 0 := by
    have hG := hGreen (W1p.const 1)
    have hlhs : ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        σ x * ⟪W1p.gradient u x, W1p.gradient (W1p.const 1 : W1p volume Ω 2) x⟫_ℝ = 0 := by
      rw [W1p.gradient_const]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero (WithLp 2 (ℝ × E)) 2
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))] with x hx
      rw [hx, Pi.zero_apply, inner_zero_right, mul_zero]; rfl
    have hrhs : ∫ x, qn x *
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (W1p.const 1) x
        ∂frontierMeasure Ω = ∫ x, qn x ∂frontierMeasure Ω :=
      integral_congr_ae (htr1.mono fun _ hx ↦ by dsimp only; rw [hx, mul_one])
    linarith
  simp_rw [← hcurr]
  rw [← integral_frontierMeasure_eq_sum_electrodes helec_meas helec_disj
    (hqn.integrable one_le_two) hinsul, h0]

/-- **Classical-to-weak CEM bridge** from Green's identity, off-electrode insulation, the
contact-impedance Robin law, and prescribed electrode current integrals. -/
theorem isWeakCemSolution_of_normalFlux
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {elec : ι → Set (WithLp 2 (ℝ × E))} (helec_meas : ∀ i : ι, MeasurableSet (elec i))
    (helec_disj : Pairwise fun i j ↦ AEDisjoint (frontierMeasure Ω) (elec i) (elec j))
    {z : ι → ℝ} (hz : ∀ i : ι, z i ≠ 0)
    {σ : WithLp 2 (ℝ × E) → ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    {u : W1p volume Ω 2} {U : meanZeroSubmodule ι}
    {qn : WithLp 2 (ℝ × E) → ℝ} (hqn : MemLp qn 2 (frontierMeasure Ω))
    (hGreen : ∀ v : W1p volume Ω 2,
      ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ =
        ∫ x, qn x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x ∂frontierMeasure Ω)
    (hinsul : ∀ᵐ x ∂frontierMeasure Ω, (∀ i : ι, x ∉ elec i) → qn x = 0)
    (himped : ∀ i : ι, ∀ᵐ x ∂(frontierMeasure Ω).restrict (elec i),
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x + z i * qn x =
        (U : EuclideanSpace ℝ ι) i)
    {Ipat : EuclideanSpace ℝ ι}
    (hcurr : ∀ i : ι, ∫ x in elec i, qn x ∂frontierMeasure Ω = Ipat i) :
    IsWeakCemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat (WithLp.toLp 2 (u, U)) := by
  have : IsFiniteMeasure (frontierMeasure Ω) := isFiniteMeasure_frontierMeasure hΩ hb
  intro test
  set Tv := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb test.fst
  set W := (test.snd : EuclideanSpace ℝ ι)
  rw [cemBilinForm_apply, currentFunctional_eq_sum]
  have hqn_int : Integrable qn (frontierMeasure Ω) := hqn.integrable one_le_two
  have hqTv_int : Integrable (fun x ↦ qn x * Tv x) (frontierMeasure Ω) :=
    hqn.integrable_mul (Lp.memLp Tv)
  have hGreen_sum : ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
      σ x * ⟪W1p.gradient u x, W1p.gradient test.fst x⟫_ℝ =
      ∑ i : ι, ∫ x in elec i, qn x * Tv x ∂frontierMeasure Ω := by
    rw [hGreen test.fst]
    exact integral_frontierMeasure_eq_sum_electrodes helec_meas helec_disj hqTv_int
      (hinsul.mono fun _ hx hall ↦ by rw [hx hall, zero_mul])
  have hterm : ∀ i : ι,
      (z i)⁻¹ * ∫ x in elec i,
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x -
          (U : EuclideanSpace ℝ ι) i) * (Tv x - W i) ∂frontierMeasure Ω =
      -(∫ x in elec i, qn x * Tv x ∂frontierMeasure Ω) + Ipat i * W i := fun i ↦ by
    rw [← integral_const_mul]
    have hae : ∀ᵐ x ∂(frontierMeasure Ω).restrict (elec i),
        (z i)⁻¹ * ((W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x -
          (U : EuclideanSpace ℝ ι) i) * (Tv x - W i)) = -(qn x * Tv x) + qn x * W i := by
      filter_upwards [himped i] with x hx
      have hdiff : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x -
          (U : EuclideanSpace ℝ ι) i = -(z i * qn x) := by linarith
      rw [hdiff]
      have hzi : (z i)⁻¹ * z i = 1 := inv_mul_cancel₀ (hz i)
      calc
        (z i)⁻¹ * (-(z i * qn x) * (Tv x - W i))
            = -(((z i)⁻¹ * z i) * qn x * (Tv x - W i)) := by ring
        _ = -(qn x * Tv x) + qn x * W i := by rw [hzi]; ring
    rw [integral_congr_ae hae, integral_add (f := fun a ↦ -(qn a * Tv a))
      hqTv_int.neg.integrableOn (hqn_int.integrableOn.mul_const (W i)),
      integral_neg, integral_mul_const, hcurr i]
  change (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
      σ x * ⟪W1p.gradient u x, W1p.gradient test.fst x⟫_ℝ) +
    ∑ i : ι, (z i)⁻¹ * ∫ x in elec i,
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x -
        (U : EuclideanSpace ℝ ι) i) * (Tv x - W i) ∂frontierMeasure Ω = ∑ i : ι, Ipat i * W i
  rw [hGreen_sum, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, add_neg_cancel_left]

private lemma eq_zero_of_cemBilinForm_self_eq_zero [Nonempty ι]
    (hconn : IsConnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {elec : ι → Set (WithLp 2 (ℝ × E))} (helec : ∀ i : ι, 0 < frontierMeasure Ω (elec i))
    {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σmin : ℝ} (hσmin : 0 < σmin)
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ x)
    {p : CemSpace Ω ι} (hp0 : cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd p p = 0) :
    p = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hint_nn : 0 ≤ ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), σ x * ‖W1p.gradient p.fst x‖ ^ 2 :=
    integral_nonneg_of_ae (hσ_lb.mono fun _ hx ↦ mul_nonneg (hσmin.le.trans hx) (sq_nonneg _))
  have hsum_nn : 0 ≤ ∑ i : ι, (z i)⁻¹ * ‖electrodeGapL hΩ hb elec i p‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hz i).le) (sq_nonneg _)
  rw [cemBilinForm_self_eq] at hp0
  have hint_zero : ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), σ x * ‖W1p.gradient p.fst x‖ ^ 2 = 0 := by
    linarith
  have hsum_zero : ∑ i : ι, (z i)⁻¹ * ‖electrodeGapL hΩ hb elec i p‖ ^ 2 = 0 := by linarith
  have hgrad_le : σmin * ‖W1p.gradient p.fst‖ ^ 2 ≤
      ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), σ x * ‖W1p.gradient p.fst x‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp (W1p.gradient p.fst)).norm.integrable_sq.const_mul σmin) ?_
      (hσ_lb.mono fun _ hx ↦ mul_le_mul_of_nonneg_right hx (sq_nonneg _))
    simpa only [real_inner_self_eq_norm_sq] using
      integrable_weighted_inner_gradient σ hσ_meas hσ_bdd p.fst p.fst
  have hgrad_zero : W1p.gradient p.fst = 0 := by
    have hle0 : σmin * ‖W1p.gradient p.fst‖ ^ 2 ≤ 0 := hint_zero ▸ hgrad_le
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hle0 hσmin) (sq_nonneg _)))
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn.isPreconnected hgrad_zero
  have hu_const : p.fst = W1p.const c := W1p.ext_value <| by
    rw [W1p.value_const, Lp.ext_iff]
    exact Filter.EventuallyEq.trans hc (Lp.coeFn_const 2 _ c).symm
  have htr_const : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb p.fst =ᵐ[
      frontierMeasure Ω] (fun _ ↦ c) := by
    rw [hu_const]
    refine W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb continuousOn_const ?_
    rw [W1p.value_const]; exact Lp.coeFn_const 2 _ c
  have hUi_eq_c : ∀ i : ι, (p.snd : EuclideanSpace ℝ ι) i = c := fun i ↦ by
    have hterm0 : (z i)⁻¹ * ‖electrodeGapL hΩ hb elec i p‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (inv_nonneg.mpr (hz j).le) (sq_nonneg _)).mp hsum_zero i (Finset.mem_univ i)
    have hgap0 : ‖electrodeGapL hΩ hb elec i p‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left (inv_ne_zero (hz i).ne')
    rw [norm_electrodeGapL_sq_eq] at hgap0
    have hae : ∀ᵐ x ∂(frontierMeasure Ω).restrict (elec i),
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb p.fst x -
          (p.snd : EuclideanSpace ℝ ι) i) ^ 2 = (c - (p.snd : EuclideanSpace ℝ ι) i) ^ 2 := by
      filter_upwards [ae_mono Measure.restrict_le_self htr_const] with x hx; rw [hx]
    rw [integral_congr_ae hae, integral_const, Measure.real_def, Measure.restrict_apply_univ,
      smul_eq_mul] at hgap0
    have hm_pos : 0 < (frontierMeasure Ω (elec i)).toReal :=
      ENNReal.toReal_pos (helec i).ne' (frontierMeasure_lt_top hΩ hb (elec i)).ne
    linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hgap0).resolve_left hm_pos.ne')]
  have hc0 : c = 0 := by
    have hsum0 : ∑ i : ι, (p.snd : EuclideanSpace ℝ ι) i = 0 := p.snd.property
    simp only [hUi_eq_c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum0
    exact (mul_eq_zero.mp hsum0).resolve_left (Nat.cast_pos.mpr (Fintype.card_pos (α := ι))).ne'
  have hsnd0 : p.snd = 0 := by ext i; simp [hUi_eq_c i, hc0]
  have hfst0 : p.fst = 0 := by
    rw [hu_const, hc0]; refine W1p.ext_value ?_
    rw [Lp.ext_iff]
    exact (W1p.value_const_ae 0).trans W1p.value_zero_ae.symm
  exact (WithLp.equiv 2 _).injective (Prod.ext hfst0 hsnd0)

private lemma exists_subseq_tendsto_cemSpace_of_grad_tendsto_zero
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {q : ℕ → CemSpace Ω ι} (hq_norm : ∀ n : ℕ, ‖q n‖ = 1)
    (hgrad_tendsto : Tendsto (fun n ↦ W1p.gradient (q n).fst) atTop (𝓝 0)) :
    ∃ (q₀ : CemSpace Ω ι) (ψ : ℕ → ℕ), StrictMono ψ ∧ Tendsto (fun k ↦ q (ψ k)) atTop (𝓝 q₀) := by
  have hu_bdd : IsBounded (range fun n ↦ (q n).fst) := isBounded_iff_forall_norm_le.mpr ⟨1, by
    rintro _ ⟨n, rfl⟩; exact (norm_fst_le_cemSpace (q n)).trans_eq (hq_norm n)⟩
  have hcomp_val := W1p.isCompactOperator_value_of_isLipschitzDomainWith (p := 2) hΩ hb
  obtain ⟨v₀, _, φ₁, hφ₁, hv₀⟩ := (IsCompactOperator.isCompact_closure_image_of_bounded (𝕜₁ := ℝ)
      (f := (W1p.value (mu := volume) (Omega := Ω) (p := 2)).toLinearMap) hcomp_val
      hu_bdd).tendsto_subseq fun n ↦ subset_closure (mem_image_of_mem _ (mem_range_self n))
  have hU_bdd : ∀ k : ℕ, (q (φ₁ k)).snd ∈ closedBall (0 : meanZeroSubmodule ι) 1 := fun k ↦ by
    rw [mem_closedBall_zero_iff, ← Submodule.norm_coe]
    have hsq : ‖((q (φ₁ k)).snd : EuclideanSpace ℝ ι)‖ ^ 2 ≤ ‖q (φ₁ k)‖ ^ 2 := by
      rw [norm_sq_cemSpace]; linarith [sq_nonneg ‖(q (φ₁ k)).fst‖]
    refine (?_ : ‖((q (φ₁ k)).snd : EuclideanSpace ℝ ι)‖ ≤ ‖q (φ₁ k)‖).trans_eq (hq_norm _)
    nlinarith [norm_nonneg ((q (φ₁ k)).snd : EuclideanSpace ℝ ι), norm_nonneg (q (φ₁ k))]
  obtain ⟨U₀, _, φ₂, hφ₂, hU₀⟩ :=
    (isCompact_closedBall (0 : meanZeroSubmodule ι) 1).tendsto_subseq hU_bdd
  set ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ : StrictMono ψ := hφ₁.comp hφ₂
  have hv_sub : Tendsto (fun k ↦ W1p.value (q (ψ k)).fst) atTop (𝓝 v₀) :=
    hv₀.comp hφ₂.tendsto_atTop
  have hg_sub : Tendsto (fun k ↦ W1p.gradient (q (ψ k)).fst) atTop (𝓝 0) :=
    hgrad_tendsto.comp hψ.tendsto_atTop
  have hu_cauchy : CauchySeq (fun k ↦ (q (ψ k)).fst) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hv_sub.cauchySeq (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hg_sub.cauchySeq (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    calc ‖(q (ψ m)).fst - (q (ψ n)).fst‖
        ≤ ‖W1p.value ((q (ψ m)).fst - (q (ψ n)).fst)‖ +
          ‖W1p.gradient ((q (ψ m)).fst - (q (ψ n)).fst)‖ :=
          W1p.norm_le_norm_value_add_norm_gradient _
      _ = dist (W1p.value (q (ψ m)).fst) (W1p.value (q (ψ n)).fst) +
          dist (W1p.gradient (q (ψ m)).fst) (W1p.gradient (q (ψ n)).fst) := by
          rw [map_sub, ← dist_eq_norm, map_sub, ← dist_eq_norm]
      _ < ε / 2 + ε / 2 := add_lt_add
          (hN₁ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn))
          (hN₂ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn))
      _ = ε := add_halves ε
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  exact ⟨WithLp.toLp 2 (u₀, U₀), ψ, hψ, ((WithLp.prod_continuous_toLp (p := 2) (α := W1p volume Ω 2)
    (β := meanZeroSubmodule ι)).tendsto (u₀, U₀)).comp (hu₀.prodMk_nhds hU₀)⟩

/-- **Somersalo--Cheney--Isaacson Coercivity Theorem**: on a bounded connected Lipschitz domain
`\Omega` with a nonempty family of electrodes of strictly positive surface measure, positive
contact impedances `z_i > 0`, and conductivity bounded away from zero (`0 < σmin ≤ σ` a.e.),
`cemBilinForm` is coercive on `CemSpace Ω ι`. -/
theorem isCoercive_cemBilinForm [Nonempty ι]
    (hconn : IsConnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {elec : ι → Set (WithLp 2 (ℝ × E))} (helec : ∀ i : ι, 0 < frontierMeasure Ω (elec i))
    {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σmin : ℝ} (hσmin : 0 < σmin)
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ x) :
    IsCoercive (E := CemSpace Ω ι) (cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd) := by
  by_contra hnot
  have hex : ∀ n : ℕ, ∃ q : CemSpace Ω ι, ‖q‖ = 1 ∧
      cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd q q < 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hnot_all : ¬ ∀ p : CemSpace Ω ι,
        (1 / ((n : ℝ) + 1)) * ‖p‖ * ‖p‖ ≤ cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd p p :=
      fun hall ↦ hnot ⟨1 / ((n : ℝ) + 1), by positivity, hall⟩
    push Not at hnot_all; obtain ⟨p, hp⟩ := hnot_all
    have hnp : 0 < ‖p‖ := norm_pos_iff.mpr fun hp0 ↦ by simp [hp0] at hp
    have hinv : ‖p‖⁻¹ * ‖p‖ = 1 := inv_mul_cancel₀ hnp.ne'
    refine ⟨‖p‖⁻¹ • p, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnp), hinv]
    · simp only [map_smul, smul_apply, smul_eq_mul]
      refine (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hp (inv_pos.mpr hnp))
        (inv_pos.mpr hnp)).trans_eq ?_
      calc ‖p‖⁻¹ * (‖p‖⁻¹ * ((1 / ((n : ℝ) + 1)) * ‖p‖ * ‖p‖))
          = (1 / ((n : ℝ) + 1)) * (‖p‖⁻¹ * ‖p‖) * (‖p‖⁻¹ * ‖p‖) := by ring
        _ = 1 / ((n : ℝ) + 1) := by rw [hinv, mul_one, mul_one]
  choose q hq_norm hq_lt using hex
  have hB_nn : ∀ n : ℕ, 0 ≤ cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd (q n) (q n) := fun n ↦
    cemBilinForm_self_nonneg hΩ hb elec z σ hσ_meas hσ_bdd hz
      (hσ_lb.mono fun _ hx ↦ hσmin.le.trans hx) (q n)
  have hB_tendsto : Tendsto (fun n ↦ cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd (q n) (q n))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) hB_nn fun n ↦ (hq_lt n).le
  have hgrad_tendsto : Tendsto (fun n ↦ W1p.gradient (q n).fst) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ n : ℕ, ‖W1p.gradient (q n).fst‖ ^ 2 ≤
        σmin⁻¹ * cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd (q n) (q n) := fun n ↦ by
      have hsum_nn : 0 ≤ ∑ i : ι, (z i)⁻¹ * ‖electrodeGapL hΩ hb elec i (q n)‖ ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hz i).le) (sq_nonneg _)
      have hint_ge : σmin * ‖W1p.gradient (q n).fst‖ ^ 2 ≤
          ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), σ x * ‖W1p.gradient (q n).fst x‖ ^ 2 := by
        rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_const_mul]
        refine integral_mono_ae
          ((Lp.memLp (W1p.gradient (q n).fst)).norm.integrable_sq.const_mul σmin) ?_
          (hσ_lb.mono fun _ hx ↦ mul_le_mul_of_nonneg_right hx (sq_nonneg _))
        simpa only [real_inner_self_eq_norm_sq] using
          integrable_weighted_inner_gradient σ hσ_meas hσ_bdd (q n).fst (q n).fst
      have hB_eq := cemBilinForm_self_eq hΩ hb elec z σ hσ_meas hσ_bdd (q n)
      exact (le_inv_mul_iff₀ hσmin).mpr (by linarith)
    have hsq_tendsto : Tendsto (fun n ↦ ‖W1p.gradient (q n).fst‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hB_tendsto.const_mul σmin⁻¹) (fun _ ↦ sq_nonneg _) hle
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  obtain ⟨q₀, ψ, hψ, hq_sub⟩ :=
    exists_subseq_tendsto_cemSpace_of_grad_tendsto_zero hΩ hb hq_norm hgrad_tendsto
  have hnorm_q0 : ‖q₀‖ = 1 :=
    tendsto_nhds_unique ((continuous_norm.tendsto q₀).comp hq_sub)
      (by simpa only [Function.comp_def, hq_norm] using tendsto_const_nhds)
  have hB_cont : Continuous (fun p : CemSpace Ω ι ↦
      cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd p p) :=
    ((cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd).continuous.comp continuous_id).clm_apply
      continuous_id
  have hB_q0 : cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd q₀ q₀ = 0 :=
    tendsto_nhds_unique ((hB_cont.tendsto q₀).comp hq_sub) (hB_tendsto.comp hψ.tendsto_atTop)
  have hq0_zero : q₀ = 0 :=
    eq_zero_of_cemBilinForm_self_eq_zero hconn hΩ hb helec hz hσmin hσ_meas hσ_bdd hσ_lb hB_q0
  rw [hq0_zero, norm_zero (E := CemSpace Ω ι)] at hnorm_q0
  exact zero_ne_one hnorm_q0

/-- Pointwise comparison of `cemBilinForm` against the unit-conductivity form. -/
theorem min_one_mul_unit_cemBilinForm_le
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (elec : ι → Set (WithLp 2 (ℝ × E))) {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σmin : ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ x)
    (p : CemSpace Ω ι) :
    min σmin 1 * cemBilinForm hΩ hb elec z (fun _ ↦ 1) aestronglyMeasurable_const
        ⟨1, Filter.Eventually.of_forall fun _ ↦ abs_one.le⟩ p p ≤
      cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd p p := by
  rw [cemBilinForm_self_eq, cemBilinForm_self_eq, mul_add]
  refine add_le_add ?_ ?_
  · rw [← integral_const_mul]
    refine integral_mono_ae
      (((integrable_weighted_inner_gradient (fun _ ↦ 1) aestronglyMeasurable_const
        ⟨1, Filter.Eventually.of_forall fun _ ↦ abs_one.le⟩ p.fst p.fst).congr
        (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only; rw [real_inner_self_eq_norm_sq])).const_mul _)
      ((integrable_weighted_inner_gradient σ hσ_meas hσ_bdd p.fst p.fst).congr
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_self_eq_norm_sq]))
      (hσ_lb.mono fun x hx ↦ ?_)
    dsimp only; rw [one_mul]
    exact mul_le_mul_of_nonneg_right ((min_le_left σmin 1).trans hx) (sq_nonneg _)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_right (min_le_right σmin 1)
      (mul_nonneg (inv_nonneg.mpr (hz i).le) (sq_nonneg _))).trans_eq (one_mul _)

/-- Geometric-and-impedance reference coercivity constant of `cemBilinForm` at unit conductivity
`\sigma \equiv 1`, depending only on `(\Omega, \mathrm{elec}, z)`. -/
def cemCoercivityConst [Nonempty ι]
    (hconn : IsConnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {elec : ι → Set (WithLp 2 (ℝ × E))} (helec : ∀ i : ι, 0 < frontierMeasure Ω (elec i))
    {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i) : ℝ :=
  (isCoercive_cemBilinForm hconn hΩ hb helec hz zero_lt_one aestronglyMeasurable_const
    ⟨1, Filter.Eventually.of_forall fun _ ↦ abs_one.le⟩
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)).choose

theorem cemCoercivityConst_pos [Nonempty ι]
    (hconn : IsConnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {elec : ι → Set (WithLp 2 (ℝ × E))} (helec : ∀ i : ι, 0 < frontierMeasure Ω (elec i))
    {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i) :
    0 < cemCoercivityConst hconn hΩ hb helec hz :=
  (isCoercive_cemBilinForm hconn hΩ hb helec hz zero_lt_one aestronglyMeasurable_const
    ⟨1, Filter.Eventually.of_forall fun _ ↦ abs_one.le⟩
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)).choose_spec.1

end BridgeAndWellPosedness

section AdmissibleSolvability

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type v} [Fintype ι] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} [Nonempty ι]
  (hconn : IsConnected (Ω : Set (WithLp 2 (ℝ × E))))
  (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
  (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
  {elec : ι → Set (WithLp 2 (ℝ × E))} (helec : ∀ i : ι, 0 < frontierMeasure Ω (elec i))
  {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i)
  {σ : WithLp 2 (ℝ × E) → ℝ} {σmin : ℝ} (hσmin : 0 < σmin)
  (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
  (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
  (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ x)

include hconn helec hz hσmin hσ_lb

/-- **Uniform Conductivity Coercivity Bound** valid uniformly for all `0 < σmin ≤ σ` a.e. -/
theorem cemBilinForm_self_ge_mul_norm_sq (p : CemSpace Ω ι) :
    (min σmin 1 * cemCoercivityConst hconn hΩ hb helec hz) * ‖p‖ * ‖p‖ ≤
      cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd p p := by
  have hunit := (isCoercive_cemBilinForm hconn hΩ hb helec hz zero_lt_one aestronglyMeasurable_const
    ⟨1, Filter.Eventually.of_forall fun _ ↦ abs_one.le⟩
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)).choose_spec.2 p
  calc
    (min σmin 1 * cemCoercivityConst hconn hΩ hb helec hz) * ‖p‖ * ‖p‖
        = min σmin 1 * (cemCoercivityConst hconn hΩ hb helec hz * ‖p‖ * ‖p‖) := by ring
    _ ≤ min σmin 1 * cemBilinForm hΩ hb elec z (fun _ ↦ 1) aestronglyMeasurable_const
          ⟨1, Filter.Eventually.of_forall fun _ ↦ abs_one.le⟩ p p :=
        mul_le_mul_of_nonneg_left hunit (le_min hσmin.le zero_le_one)
    _ ≤ cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd p p :=
        min_one_mul_unit_cemBilinForm_le hΩ hb elec hz hσ_meas hσ_bdd hσ_lb p

/-- Under the Somersalo--Cheney--Isaacson hypotheses, `cemSolution` is a weak CEM solution. -/
theorem isWeakCemSolution_cemSolution (Ipat : EuclideanSpace ℝ ι) :
    IsWeakCemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat
      (cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat) :=
  isWeakCemSolution_cemSolution_of_isCoercive
    (isCoercive_cemBilinForm hconn hΩ hb helec hz hσmin hσ_meas hσ_bdd hσ_lb) Ipat

/-- Uniqueness of weak CEM solutions: any weak solution equals `cemSolution`. -/
theorem eq_cemSolution {Ipat : EuclideanSpace ℝ ι} {sol : CemSpace Ω ι}
    (hsol : IsWeakCemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat sol) :
    sol = cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat := by
  have hB := isCoercive_cemBilinForm hconn hΩ hb helec hz hσmin hσ_meas hσ_bdd hσ_lb
  rw [cemSolution_eq_solutionOfFunctional hB]
  exact hB.eq_solutionOfFunctional hsol

/-- **Somersalo--Cheney--Isaacson Existence and Uniqueness Theorem**. -/
theorem existsUnique_isWeakCemSolution (Ipat : EuclideanSpace ℝ ι) :
    ∃! sol : CemSpace Ω ι, IsWeakCemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat sol :=
  ⟨cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat,
    isWeakCemSolution_cemSolution hconn hΩ hb helec hz hσmin hσ_meas hσ_bdd hσ_lb Ipat,
    fun _ hsol ↦ eq_cemSolution hconn hΩ hb helec hz hσmin hσ_meas hσ_bdd hσ_lb hsol⟩

/-- Explicit `H^1(\Omega) \times \mathbb{R}^\iota_\diamond` norm bound on `cemSolution`. -/
theorem norm_cemSolution_le (Ipat : EuclideanSpace ℝ ι) :
    ‖cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat‖ ≤
      (min σmin 1 * cemCoercivityConst hconn hΩ hb helec hz)⁻¹ * ‖Ipat‖ := by
  set sol : CemSpace Ω ι := cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat
  set c := min σmin 1 * cemCoercivityConst hconn hΩ hb helec hz
  have hc : 0 < c :=
    mul_pos (lt_min hσmin zero_lt_one) (cemCoercivityConst_pos hconn hΩ hb helec hz)
  by_cases hsol0 : sol = 0
  · rw [hsol0, norm_zero (E := CemSpace Ω ι)]; positivity
  · have hnsol : 0 < ‖sol‖ := norm_pos_iff.mpr hsol0
    have hcoerc := cemBilinForm_self_ge_mul_norm_sq hconn hΩ hb helec hz hσmin
      hσ_meas hσ_bdd hσ_lb sol
    have hweak := isWeakCemSolution_cemSolution hconn hΩ hb helec hz hσmin
      hσ_meas hσ_bdd hσ_lb Ipat sol
    have hsnd_le : ‖(sol.snd : EuclideanSpace ℝ ι)‖ ≤ ‖sol‖ := by
      have hsq : ‖(sol.snd : EuclideanSpace ℝ ι)‖ ^ 2 ≤ ‖sol‖ ^ 2 := by
        rw [norm_sq_cemSpace]; linarith [sq_nonneg ‖sol.fst‖]
      nlinarith [norm_nonneg (sol.snd : EuclideanSpace ℝ ι), norm_nonneg sol]
    have hdual : cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd sol sol ≤ ‖Ipat‖ * ‖sol‖ := by
      rw [hweak, currentFunctional_apply]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hsnd_le (norm_nonneg _))
    exact (le_inv_mul_iff₀ hc).mpr (le_of_mul_le_mul_right (hcoerc.trans hdual) hnsol)

end AdmissibleSolvability

section SharpnessAndBall

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type v} [Fintype ι] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

/-- **Hypothesis sharpness (zero-measure electrode)**: when `|\iota| \ge 2` (`Nontrivial ι`) and
an electrode `i₀` has zero frontier surface measure, `cemBilinForm` is not coercive. -/
theorem not_isCoercive_cemBilinForm_of_measure_zero [Nontrivial ι]
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {elec : ι → Set (WithLp 2 (ℝ × E))} {i₀ : ι}
    (hi₀ : frontierMeasure Ω (elec i₀) = 0) (z : ι → ℝ) (σ : WithLp 2 (ℝ × E) → ℝ)
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M) :
    ¬ IsCoercive (E := CemSpace Ω ι) (cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd) := by
  classical
  have : IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  set m : ℝ := (Fintype.card ι : ℝ) - 1
  have hm_pos : 0 < m := by
    have : (1 : ℝ) < Fintype.card ι := Nat.one_lt_cast.mpr Fintype.one_lt_card
    linarith
  let Wvec : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i : ι ↦ if i = i₀ then -m else 1
  have hW_mem : Wvec ∈ meanZeroSubmodule ι := by
    rw [mem_meanZeroSubmodule_iff,
      ← Finset.add_sum_erase Finset.univ (fun i ↦ Wvec i) (Finset.mem_univ i₀)]
    have hi0_val : Wvec i₀ = -m := by change (if i₀ = i₀ then -m else 1) = -m; simp
    have herase : ∑ i ∈ Finset.univ.erase i₀, Wvec i = m := by
      have hcongr : ∑ i ∈ Finset.univ.erase i₀, Wvec i = ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          change (if i = i₀ then -m else 1) = 1; simp [hne]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    linarith
  set p : CemSpace Ω ι := WithLp.toLp 2 (W1p.const 1, ⟨Wvec, hW_mem⟩)
  have hp_ne : p ≠ 0 := fun hp0 ↦ by
    have hsnd0 : (p.snd : EuclideanSpace ℝ ι) i₀ = (0 : EuclideanSpace ℝ ι) i₀ :=
      congrArg (fun q : CemSpace Ω ι ↦ (q.snd : EuclideanSpace ℝ ι) i₀) hp0
    have hval : (p.snd : EuclideanSpace ℝ ι) i₀ = -m := by
      change (if i₀ = i₀ then -m else 1) = -m; simp
    rw [hval, PiLp.zero_apply] at hsnd0
    linarith
  have hB0 : cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd p p = 0 := by
    rw [cemBilinForm_self_eq]
    have hint0 : ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), σ x * ‖W1p.gradient p.fst x‖ ^ 2 = 0 := by
      change ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        σ x * ‖W1p.gradient (W1p.const 1 : W1p volume Ω 2) x‖ ^ 2 = 0
      rw [W1p.gradient_const]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero (WithLp 2 (ℝ × E)) 2
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))] with x hx
      rw [hx, Pi.zero_apply, norm_zero, sq, mul_zero, mul_zero]; rfl
    have hsum0 : ∑ i : ι, (z i)⁻¹ * ‖electrodeGapL hΩ hb elec i p‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [norm_electrodeGapL_sq_eq]
      by_cases hii₀ : i = i₀
      · subst hii₀
        rw [Measure.restrict_eq_zero.mpr hi₀, integral_zero_measure, mul_zero]
      · have htr1 : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb p.fst =ᵐ[
            frontierMeasure Ω] (fun _ ↦ (1 : ℝ)) := by
          change W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (W1p.const 1) =ᵐ[_] _
          refine W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb
            continuousOn_const ?_
          rw [W1p.value_const]; exact Lp.coeFn_const 2 _ 1
        have hae0 : ∀ᵐ x ∂(frontierMeasure Ω).restrict (elec i),
            (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb p.fst x -
              (p.snd : EuclideanSpace ℝ ι) i) ^ 2 = 0 := by
          filter_upwards [ae_mono Measure.restrict_le_self htr1] with x hx
          have hWi : (p.snd : EuclideanSpace ℝ ι) i = 1 := by
            change (if i = i₀ then -m else 1) = 1; simp [hii₀]
          rw [hx, hWi, sub_self, sq, mul_zero]
        rw [integral_eq_zero_of_ae hae0, mul_zero]
    rw [hint0, hsum0, add_zero]
  rintro ⟨C, hC, hle⟩
  have hpos : 0 < C * ‖p‖ * ‖p‖ :=
    mul_pos (mul_pos hC (norm_pos_iff.mpr hp_ne)) (norm_pos_iff.mpr hp_ne)
  linarith [hle p]

/-- **Hypothesis sharpness (empty electrodes)**: if `elec = fun _ ↦ ∅` and `|\iota| \ge 2`,
`cemBilinForm` is not coercive. -/
theorem not_isCoercive_cemBilinForm_empty_electrodes [Nontrivial ι]
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (z : ι → ℝ) (σ : WithLp 2 (ℝ × E) → ℝ)
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M) :
    ¬ IsCoercive (E := CemSpace Ω ι)
        (cemBilinForm hΩ hb (fun _ : ι ↦ (∅ : Set (WithLp 2 (ℝ × E)))) z σ hσ_meas hσ_bdd) := by
  obtain ⟨i₀, _⟩ := exists_pair_ne ι
  exact not_isCoercive_cemBilinForm_of_measure_zero hΩ hb (i₀ := i₀)
    (measure_empty (μ := frontierMeasure Ω)) z σ hσ_meas hσ_bdd

/-- **Concrete ball non-vacuity witness**: on any open Euclidean ball
`B(0, r) \subset \mathbb{R} \times E` (`0 < r`) with boundary-cap electrodes
`\partial B(0, r) \cap B(q_i, \delta)` (`\Vert q_i\Vert = r`, `0 < \delta`), positive contact
impedances `z_i > 0`, and constant conductivity `\sigma_0 > 0`, every current pattern `Ipat`
admits a unique weak CEM solution. -/
theorem existsUnique_isWeakCemSolution_ball [Nonempty ι]
    {r δ σ₀ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hσ₀ : 0 < σ₀)
    {q : ι → WithLp 2 (ℝ × E)} (hq : ∀ i : ι, ‖q i‖ = r)
    {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i) (Ipat : EuclideanSpace ℝ ι) :
    let Ωball : Opens (WithLp 2 (ℝ × E)) := ⟨ball 0 r, isOpen_ball⟩
    let hΩ : (Ωball : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith 1 :=
      isLipschitzDomainWith_ball 0 hr zero_lt_one
    ∃! sol : CemSpace Ωball ι,
      IsWeakCemSolution hΩ isBounded_ball
        (fun i ↦ frontier (ball (0 : WithLp 2 (ℝ × E)) r) ∩ ball (q i) δ) z
        (fun _ ↦ σ₀) aestronglyMeasurable_const
        ⟨|σ₀|, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩ Ipat sol := by
  intro Ωball hΩ
  have hconn : IsConnected (Ωball : Set (WithLp 2 (ℝ × E))) :=
    (convex_ball (0 : WithLp 2 (ℝ × E)) r).isConnected (nonempty_ball.mpr hr)
  have helec : ∀ i : ι,
      0 < frontierMeasure Ωball (frontier (ball (0 : WithLp 2 (ℝ × E)) r) ∩ ball (q i) δ) := by
    intro i
    have hqi : q i ∈ frontier (Ωball : Set (WithLp 2 (ℝ × E))) := by
      change q i ∈ frontier (ball (0 : WithLp 2 (ℝ × E)) r)
      rw [frontier_ball (0 : WithLp 2 (ℝ × E)) hr.ne', mem_sphere_zero_iff_norm]
      exact hq i
    exact frontierMeasure_frontier_inter_ball_pos hΩ hqi hδ
  exact existsUnique_isWeakCemSolution hconn hΩ isBounded_ball helec hz hσ₀
    aestronglyMeasurable_const ⟨|σ₀|, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) Ipat

end SharpnessAndBall

end CompleteElectrode
