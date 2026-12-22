module

public import PaperLib.Analysis.Sobolev.IntervalComplex
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Self-Adjoint 1D Dirichlet and Zero-Mean Neumann Laplacians on Bounded Intervals

Rigorous unbounded self-adjoint operator realizations of $-\partial_{xx}$ on a general bounded open
interval $(a, b)$ ($a < b$), built on `TauCeti.IsInH1Interval`, `TauCeti.IsInH1ZeroInterval`, and
`TauCeti.IsInZeroMeanL2Interval`:

1. **Hilbert spaces**: `intervalL2 a b` ($L^2(a, b; \mathbb{C})$) and its closed zero-mean subspace
   `intervalZeroMeanL2 a b hab` ($L^2_*(a, b; \mathbb{C}) = \{v \in L^2 : \int_a^b v = 0\}$), with
   `isClosed_intervalZeroMeanL2` and `CompleteSpace (intervalZeroMeanL2 a b hab)`.
2. **Second-order Sobolev predicates**: `IsInH2IntervalOn`, `IsInH2DirichletOn` ($H^2 \cap H_0^1$),
   and `IsInH2ZeroMeanNeumannOn` ($\{v \in H^2 \cap L^2_* : v'(a) = v'(b) = 0\}$), with closure
   properties, `HasDerivWithinAt` regularity, `deriv (deriv u) ∈ L²`, and sesquilinear IBP.
3. **Canonical continuous representatives and operators**: `continuousRepOnIcc`, `dirichletRep`,
   `neumannZeroMeanRep`, `dirichletLaplacian1D`, and `neumannZeroMeanLaplacian1D`, with exact
   domain and action specifications.
4. **Self-adjointness and invertibility at `0`**: formal symmetry and nonnegativity by double IBP,
   Green's-function surjectivity at $\mu = 0$, self-adjointness and dense domains via
   `LinearPMap.isSelfAdjoint_of_surjective_sub_smul`, and `(0 : ℂ) ∈ resolventSet` via 1D Poincaré.

## Main declarations

* `IntervalLaplacian.intervalL2`, `IntervalLaplacian.toIntervalL2`,
  `IntervalLaplacian.intervalZeroMeanL2`, `IntervalLaplacian.isClosed_intervalZeroMeanL2`,
  `IntervalLaplacian.toIntervalZeroMeanL2`.
* `IntervalLaplacian.IsInH2IntervalOn`, `IntervalLaplacian.IsInH2DirichletOn`,
  `IntervalLaplacian.IsInH2ZeroMeanNeumannOn`, `IntervalLaplacian.h2IntervalOnSubmodule`,
  `IntervalLaplacian.h2DirichletOnSubmodule`, `IntervalLaplacian.h2ZeroMeanNeumannOnSubmodule`.
* `IntervalLaplacian.dirichletLaplacian1D`, `IntervalLaplacian.neumannZeroMeanLaplacian1D`,
  `IntervalLaplacian.dirichletLaplacian1D_apply_eq`,
  `IntervalLaplacian.neumannZeroMeanLaplacian1D_apply_eq`.
* `IntervalLaplacian.isFormalAdjoint_dirichletLaplacian1D`,
  `IntervalLaplacian.isNonnegative_dirichletLaplacian1D`,
  `IntervalLaplacian.surjective_dirichletLaplacian1D`,
  `IntervalLaplacian.isSelfAdjoint_dirichletLaplacian1D`,
  `IntervalLaplacian.dense_dirichletLaplacian1D_domain`,
  `IntervalLaplacian.zero_mem_resolventSet_dirichletLaplacian1D`.
* `IntervalLaplacian.isFormalAdjoint_neumannZeroMeanLaplacian1D`,
  `IntervalLaplacian.isNonnegative_neumannZeroMeanLaplacian1D`,
  `IntervalLaplacian.surjective_neumannZeroMeanLaplacian1D`,
  `IntervalLaplacian.isSelfAdjoint_neumannZeroMeanLaplacian1D`,
  `IntervalLaplacian.dense_neumannZeroMeanLaplacian1D_domain`,
  `IntervalLaplacian.zero_mem_resolventSet_neumannZeroMeanLaplacian1D`.

## References

* Fredy Maglorio Sobrado Suárez, Gilson Tumelero, Jackson Luchesi, Marieli Musial Tumelero,
  Santos Richard Wieller Sanguino Bejarano, *Analyticity for Double Wall Carbon Nanotubes
  Modeled as Timoshenko Beams with Kelvin-Voigt and Intermediate Damping*, arXiv:2510.09865
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace IntervalLaplacian

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval LinearPMap Topology

/-! ### 1. Complex Lebesgue Space `intervalL2` and Zero-Mean Subspace `intervalZeroMeanL2` -/

section IntervalSpaces

/-- The complex Hilbert space `L²(a, b; ℂ)` on the open interval `Ioo a b`. -/
abbrev intervalL2 (a b : ℝ) : Type := MeasureTheory.Lp ℂ 2 (volume.restrict (Set.Ioo a b))

theorem intervalL2_def (a b : ℝ) :
    intervalL2 a b = MeasureTheory.Lp ℂ 2 (volume.restrict (Set.Ioo a b)) := rfl

/-- Embed a function satisfying `TauCeti.IsInL2Interval a b f` into `intervalL2 a b`. -/
def toIntervalL2 {a b : ℝ} (f : ℝ → ℂ) (hf : TauCeti.IsInL2Interval a b f) : intervalL2 a b :=
  (TauCeti.isInL2Interval_iff.1 hf).toLp f

theorem toIntervalL2_def {a b : ℝ} (f : ℝ → ℂ) (hf : TauCeti.IsInL2Interval a b f) :
    toIntervalL2 f hf = (TauCeti.isInL2Interval_iff.1 hf).toLp f := rfl

/-- Almost-everywhere representative of `toIntervalL2 f hf` on `Ioo a b`. -/
theorem coeFn_toIntervalL2_ae {a b : ℝ} {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval a b f) :
    (toIntervalL2 f hf : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] f :=
  (TauCeti.isInL2Interval_iff.1 hf).coeFn_toLp

/-- Almost-everywhere equal `L²(a, b; ℂ)` functions yield the same `intervalL2 a b` element. -/
theorem toIntervalL2_congr_ae {a b : ℝ} {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval a b f) (hg : TauCeti.IsInL2Interval a b g)
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : toIntervalL2 f hf = toIntervalL2 g hg :=
  Lp.ext <| (coeFn_toIntervalL2_ae hf).trans (h.trans (coeFn_toIntervalL2_ae hg).symm)

/-- Characterization of equality with `toIntervalL2 f hf` via `=ᵐ` on `Ioo a b`. -/
theorem eq_toIntervalL2_iff_ae {a b : ℝ} {u : intervalL2 a b} {f : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval a b f) :
    u = toIntervalL2 f hf ↔ (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] f :=
  ⟨fun h ↦ h ▸ coeFn_toIntervalL2_ae hf, fun h ↦ Lp.ext (h.trans (coeFn_toIntervalL2_ae hf).symm)⟩

@[simp, grind =] theorem toIntervalL2_zero (a b : ℝ) :
    toIntervalL2 0 (TauCeti.isInL2Interval_zero a b) = 0 :=
  Lp.ext <| (coeFn_toIntervalL2_ae (TauCeti.isInL2Interval_zero a b)).trans
    (Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo a b))).symm

theorem toIntervalL2_add {a b : ℝ} {f g : ℝ → ℂ} (hf : TauCeti.IsInL2Interval a b f)
    (hg : TauCeti.IsInL2Interval a b g) :
    toIntervalL2 (f + g) (hf.add hg) = toIntervalL2 f hf + toIntervalL2 g hg :=
  MemLp.toLp_add (TauCeti.isInL2Interval_iff.1 hf) (TauCeti.isInL2Interval_iff.1 hg)

theorem toIntervalL2_neg {a b : ℝ} {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval a b f) :
    toIntervalL2 (-f) hf.neg = -toIntervalL2 f hf :=
  MemLp.toLp_neg (TauCeti.isInL2Interval_iff.1 hf)

theorem toIntervalL2_sub {a b : ℝ} {f g : ℝ → ℂ} (hf : TauCeti.IsInL2Interval a b f)
    (hg : TauCeti.IsInL2Interval a b g) :
    toIntervalL2 (f - g) (hf.sub hg) = toIntervalL2 f hf - toIntervalL2 g hg :=
  MemLp.toLp_sub (TauCeti.isInL2Interval_iff.1 hf) (TauCeti.isInL2Interval_iff.1 hg)

theorem toIntervalL2_const_smul {a b : ℝ} {f : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval a b f) (c : ℂ) :
    toIntervalL2 (c • f) (hf.const_smul c) = c • toIntervalL2 f hf := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toIntervalL2_ae (hf.const_smul c),
    Lp.coeFn_smul c (toIntervalL2 f hf), coeFn_toIntervalL2_ae hf] with t h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢; rw [h1, h2, h3]

/-- Every element of `intervalL2 a b` satisfies `TauCeti.IsInL2Interval a b`. -/
theorem intervalL2_isInL2Interval {a b : ℝ} (u : intervalL2 a b) : TauCeti.IsInL2Interval a b u :=
  TauCeti.isInL2Interval_iff.2 (Lp.memLp u)

/-- For `a ≤ b`, every element of `intervalL2 a b` is interval integrable on `a..b`. -/
theorem intervalL2_intervalIntegrable {a b : ℝ} (hab : a ≤ b) (u : intervalL2 a b) :
    IntervalIntegrable u volume a b := (intervalL2_isInL2Interval u).intervalIntegrable hab

private lemma intervalIntegral_congr_ae_Ioo {a b : ℝ} (hab : a ≤ b) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : ∫ t in a..b, f t = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

/-- Inner product on `intervalL2 a b` expressed as an interval integral (`a ≤ b`). -/
theorem intervalL2_inner_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (u v : intervalL2 a b) :
    ⟪u, v⟫_ℂ = ∫ t in a..b, star (u t) * v t := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by
    dsimp only; rw [RCLike.inner_apply', Complex.star_def])

/-- Inner product of two `toIntervalL2` embeddings as an interval integral (`a ≤ b`). -/
theorem toIntervalL2_inner {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval a b f) (hg : TauCeti.IsInL2Interval a b g) :
    ⟪toIntervalL2 f hf, toIntervalL2 g hg⟫_ℂ = ∫ t in a..b, star (f t) * g t := by
  rw [intervalL2_inner_eq_intervalIntegral hab]
  exact intervalIntegral_congr_ae_Ioo hab (by
    filter_upwards [coeFn_toIntervalL2_ae hf, coeFn_toIntervalL2_ae hg] with t h1 h2; rw [h1, h2])

/-- Squared norm on `intervalL2 a b` as an interval integral (`a ≤ b`). -/
theorem intervalL2_norm_sq_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (u : intervalL2 a b) :
    ‖u‖ ^ 2 = ∫ t in a..b, ‖u t‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) u, intervalL2_inner_eq_intervalIntegral hab u u]
  have heq : (fun t ↦ star (u t) * u t) = fun t ↦ ((‖u t‖ ^ 2 : ℝ) : ℂ) := funext fun t ↦ by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [heq, intervalIntegral.integral_ofReal, RCLike.re_to_complex, Complex.ofReal_re]

/-- Squared norm of `toIntervalL2 f hf` as an interval integral (`a ≤ b`). -/
theorem toIntervalL2_norm_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval a b f) : ‖toIntervalL2 f hf‖ ^ 2 = ∫ t in a..b, ‖f t‖ ^ 2 := by
  rw [intervalL2_norm_sq_eq_intervalIntegral hab]
  exact intervalIntegral_congr_ae_Ioo hab ((coeFn_toIntervalL2_ae hf).mono fun t ht ↦ by
    dsimp only; rw [ht])

/-- The closed zero-mean subspace `L²_*(a, b; ℂ) = {u ∈ L²(a, b; ℂ) | ∫ t in a..b, u t = 0}`
for `a < b`. -/
def intervalZeroMeanL2 (a b : ℝ) (hab : a < b) : Submodule ℂ (intervalL2 a b) where
  carrier := {u : intervalL2 a b | ∫ t in a..b, u t = 0}
  zero_mem' := by
    change ∫ t in a..b, ((0 : intervalL2 a b) : ℝ → ℂ) t = 0
    rw [intervalIntegral_congr_ae_Ioo hab.le (Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo a b)))]; simp
  add_mem' {u v} hu hv := by
    change ∫ t in a..b, ((u + v : intervalL2 a b) : ℝ → ℂ) t = 0
    rw [intervalIntegral_congr_ae_Ioo hab.le (Lp.coeFn_add u v)]
    change ∫ t in a..b, (u t + v t) = 0
    rw [intervalIntegral.integral_add (intervalL2_intervalIntegrable hab.le u)
      (intervalL2_intervalIntegrable hab.le v)]
    change (∫ t in a..b, u t) + (∫ t in a..b, v t) = 0; rw [hu, hv, add_zero]
  smul_mem' c {u} hu := by
    change ∫ t in a..b, ((c • u : intervalL2 a b) : ℝ → ℂ) t = 0
    rw [intervalIntegral_congr_ae_Ioo hab.le (Lp.coeFn_smul c u)]
    change ∫ t in a..b, c * u t = 0
    rw [intervalIntegral.integral_const_mul]; change c * ∫ t in a..b, u t = 0; rw [hu, mul_zero]

theorem intervalZeroMeanL2_def (a b : ℝ) (hab : a < b) :
    (intervalZeroMeanL2 a b hab : Set (intervalL2 a b)) =
      {u : intervalL2 a b | ∫ t in a..b, u t = 0} := rfl

@[simp, grind =] theorem mem_intervalZeroMeanL2_iff {a b : ℝ} (hab : a < b) {u : intervalL2 a b} :
    u ∈ intervalZeroMeanL2 a b hab ↔ ∫ t in a..b, u t = 0 := Iff.rfl

private def oneIntervalL2 (a b : ℝ) : intervalL2 a b :=
  toIntervalL2 (fun _ ↦ 1) (TauCeti.isInL2Interval_of_continuousOn continuousOn_const)

private lemma inner_oneIntervalL2_eq {a b : ℝ} (hab : a ≤ b) (u : intervalL2 a b) :
    ⟪oneIntervalL2 a b, u⟫_ℂ = ∫ t in a..b, u t := by
  rw [intervalL2_inner_eq_intervalIntegral hab]
  refine intervalIntegral_congr_ae_Ioo hab ?_
  filter_upwards [coeFn_toIntervalL2_ae (TauCeti.isInL2Interval_of_continuousOn (a := a) (b := b)
    (w := fun _ ↦ (1 : ℂ)) continuousOn_const)] with t ht
  rw [show (oneIntervalL2 a b : ℝ → ℂ) t = (1 : ℂ) from ht, star_one, one_mul]

/-- The zero-mean subspace `intervalZeroMeanL2 a b hab` is closed in `intervalL2 a b`. -/
theorem isClosed_intervalZeroMeanL2 (a b : ℝ) (hab : a < b) :
    IsClosed (intervalZeroMeanL2 a b hab : Set (intervalL2 a b)) := by
  have heq : (intervalZeroMeanL2 a b hab : Set (intervalL2 a b)) =
      (innerSL ℂ (oneIntervalL2 a b)) ⁻¹' {(0 : ℂ)} := by
    ext u; simp only [SetLike.mem_coe, mem_intervalZeroMeanL2_iff, Set.mem_preimage,
      Set.mem_singleton_iff, innerSL_apply_apply, inner_oneIntervalL2_eq hab.le]
  rw [heq]; exact isClosed_singleton.preimage (innerSL ℂ (oneIntervalL2 a b)).continuous

instance instCompleteSpaceIntervalZeroMeanL2 (a b : ℝ) (hab : a < b) :
    CompleteSpace (intervalZeroMeanL2 a b hab) :=
  let _ : IsClosed (intervalZeroMeanL2 a b hab : Set (intervalL2 a b)) :=
    isClosed_intervalZeroMeanL2 a b hab
  IsClosed.completeSpace_coe

/-- Characterization of when `toIntervalL2 f hf` lies in `intervalZeroMeanL2 a b hab`. -/
theorem toIntervalL2_mem_intervalZeroMeanL2_iff {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval a b f) :
    toIntervalL2 f hf ∈ intervalZeroMeanL2 a b hab ↔ ∫ t in a..b, f t = 0 := by
  rw [mem_intervalZeroMeanL2_iff, intervalIntegral_congr_ae_Ioo hab.le (coeFn_toIntervalL2_ae hf)]

/-- Embed a function satisfying `TauCeti.IsInZeroMeanL2Interval a b f` into
`intervalZeroMeanL2 a b hab`. -/
def toIntervalZeroMeanL2 {a b : ℝ} (hab : a < b) (f : ℝ → ℂ)
    (hf : TauCeti.IsInZeroMeanL2Interval a b f) : intervalZeroMeanL2 a b hab :=
  ⟨toIntervalL2 f hf.isInL2Interval,
    (toIntervalL2_mem_intervalZeroMeanL2_iff hab hf.isInL2Interval).2 hf.integral_eq_zero⟩

theorem toIntervalZeroMeanL2_def {a b : ℝ} (hab : a < b) (f : ℝ → ℂ)
    (hf : TauCeti.IsInZeroMeanL2Interval a b f) : toIntervalZeroMeanL2 hab f hf =
    ⟨toIntervalL2 f hf.isInL2Interval,
      (toIntervalL2_mem_intervalZeroMeanL2_iff hab hf.isInL2Interval).2 hf.integral_eq_zero⟩ := rfl

@[simp, grind =] theorem coe_toIntervalZeroMeanL2 {a b : ℝ} (hab : a < b) (f : ℝ → ℂ)
    (hf : TauCeti.IsInZeroMeanL2Interval a b f) :
    ((toIntervalZeroMeanL2 hab f hf : intervalZeroMeanL2 a b hab) : intervalL2 a b) =
      toIntervalL2 f hf.isInL2Interval := rfl

/-- Almost-everywhere representative of `toIntervalZeroMeanL2 hab f hf` on `Ioo a b`. -/
theorem coeFn_toIntervalZeroMeanL2_ae {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : TauCeti.IsInZeroMeanL2Interval a b f) :
    ((toIntervalZeroMeanL2 hab f hf : intervalL2 a b) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] f :=
  coeFn_toIntervalL2_ae hf.isInL2Interval

/-- Inner product on `intervalZeroMeanL2 a b hab` expressed as an interval integral. -/
theorem intervalZeroMeanL2_inner_eq_intervalIntegral {a b : ℝ} (hab : a < b)
    (u v : intervalZeroMeanL2 a b hab) :
    ⟪u, v⟫_ℂ = ∫ t in a..b, star ((u : intervalL2 a b) t) * (v : intervalL2 a b) t :=
  intervalL2_inner_eq_intervalIntegral hab.le (u : intervalL2 a b) (v : intervalL2 a b)

end IntervalSpaces

/-! ### 2. Second-Order Sobolev Spaces on Bounded Intervals `[a, b]` -/

section SecondOrderSobolev

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} (h : ∀ t ∈ Ioo a b, f t = g t) :
    ∫ t in a..b, f t = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegral_conj_eq {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℂ) :
    ∫ t in a..b, star (f t) = star (∫ t in a..b, f t) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    Complex.star_def, integral_conj]

/-- Two functions continuous on `Icc a b` (`a < b`) that agree almost everywhere on `Ioo a b`
agree pointwise everywhere on `Icc a b`. -/
theorem eqOn_Icc_of_ae_eq_Ioo {a b : ℝ} (hab : a < b) {u v : ℝ → ℂ}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
    (hae : u =ᵐ[volume.restrict (Set.Ioo a b)] v) : Set.EqOn u v (Set.Icc a b) :=
  (Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hu.mono Ioo_subset_Icc_self)
    (hv.mono Ioo_subset_Icc_self)).of_subset_closure hu hv Ioo_subset_Icc_self
    (closure_Ioo hab.ne).ge

private lemma isInH1Interval_congr_on_Icc {a b : ℝ} {u v : ℝ → ℂ} (huv : Set.EqOn u v (Set.Icc a b))
    (hu : TauCeti.IsInH1Interval a b u) : TauCeti.IsInH1Interval a b v := by
  obtain ⟨hcu, u', hwd, hlp⟩ := TauCeti.isInH1Interval_iff.1 hu
  refine TauCeti.isInH1Interval_iff.2 ⟨hcu.congr huv.symm, u', hwd.congr_ae ?_, hlp⟩
  dsimp only [TopologicalSpace.Opens.coe_mk]
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun _ hy ↦ huv (Ioo_subset_Icc_self hy)

private lemma derivWithin_Icc_eq_deriv_of_mem {a b : ℝ} {u : ℝ → ℂ} {t : ℝ}
    (ht : t ∈ Set.Ioo a b) : derivWithin u (Set.Icc a b) t = deriv u t :=
  derivWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)

private lemma deriv_derivWithin_Icc_eq_deriv2_of_mem {a b : ℝ} {u : ℝ → ℂ} {t : ℝ}
    (ht : t ∈ Set.Ioo a b) : deriv (derivWithin u (Set.Icc a b)) t = deriv (deriv u) t :=
  Filter.EventuallyEq.deriv_eq <| Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦
    derivWithin_Icc_eq_deriv_of_mem hs

private lemma hasDerivWithinAt_of_integral_eq {a b : ℝ} (hab : a ≤ b) {u g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc a b)) (hftc : ∀ t ∈ Icc a b, ∫ s in a..t, g s = u t - u a)
    {t : ℝ} (ht : t ∈ Icc a b) : HasDerivWithinAt u (g t) (Icc a b) t := by
  let clamp : ℝ → ℝ := fun r ↦ max a (min b r)
  have hcm : ∀ r, clamp r ∈ Icc a b := fun r ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hce : ∀ r ∈ Icc a b, clamp r = r := fun r hr ↦ by
    simp only [clamp, min_eq_right hr.2, max_eq_right hr.1]
  let gExt : ℝ → ℂ := fun r ↦ g (clamp r)
  have hgExt : Continuous gExt :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hcm
  have hI := intervalIntegral.integral_hasDerivAt_right (hgExt.intervalIntegrable a t)
    hgExt.stronglyMeasurable.stronglyMeasurableAtFilter hgExt.continuousAt
  have hfun : HasDerivWithinAt (fun r ↦ u a + ∫ s in a..r, gExt s) (g t) (Icc a b) t := by
    have hgt : g t = gExt t := by simp only [gExt, hce t ht]
    rw [hgt]; simpa only [zero_add] using ((hasDerivAt_const t (u a)).fun_add hI).hasDerivWithinAt
  have hcongr : ∀ r ∈ Icc a b, u r = u a + ∫ s in a..r, gExt s := fun r hr ↦ by
    have heq : ∫ s in a..r, gExt s = ∫ s in a..r, g s := intervalIntegral.integral_congr fun s hs ↦
      by rw [uIcc_of_le hr.1] at hs; simp only [gExt, hce s ⟨hs.1, hs.2.trans hr.2⟩]
    rw [heq, hftc r hr, add_sub_cancel]
  exact hfun.congr hcongr (hcongr t ht)

section Predicates

variable {a b : ℝ} {u v : ℝ → ℂ}

/-- Membership predicate for the second-order complex Sobolev space `H²(a, b; ℂ)`:
`u ∈ H¹(a, b; ℂ)` and its within-interval derivative `derivWithin u (Icc a b)` belongs to
`H¹(a, b; ℂ)`. -/
def IsInH2IntervalOn (a b : ℝ) (u : ℝ → ℂ) : Prop :=
  TauCeti.IsInH1Interval a b u ∧ TauCeti.IsInH1Interval a b (derivWithin u (Icc a b))

theorem isInH2IntervalOn_def (a b : ℝ) (u : ℝ → ℂ) :
    IsInH2IntervalOn a b u =
      (TauCeti.IsInH1Interval a b u ∧ TauCeti.IsInH1Interval a b (derivWithin u (Icc a b))) := rfl

@[grind =] theorem isInH2IntervalOn_iff : IsInH2IntervalOn a b u ↔
    TauCeti.IsInH1Interval a b u ∧ TauCeti.IsInH1Interval a b (derivWithin u (Icc a b)) := Iff.rfl

theorem IsInH2IntervalOn.isInH1Interval (hu : IsInH2IntervalOn a b u) :
    TauCeti.IsInH1Interval a b u := hu.1

theorem IsInH2IntervalOn.isInH1Interval_derivWithin (hu : IsInH2IntervalOn a b u) :
    TauCeti.IsInH1Interval a b (derivWithin u (Icc a b)) := hu.2

theorem IsInH2IntervalOn.continuousOn (hu : IsInH2IntervalOn a b u) : ContinuousOn u (Icc a b) :=
  hu.1.continuousOn

theorem IsInH2IntervalOn.continuousOn_derivWithin (hu : IsInH2IntervalOn a b u) :
    ContinuousOn (derivWithin u (Icc a b)) (Icc a b) := hu.2.continuousOn

/-- Every `u ∈ H²(a, b; ℂ)` (`a < b`) is differentiable within `Icc a b` at every `t ∈ Icc a b`
with continuous derivative `derivWithin u (Icc a b) t`. -/
theorem IsInH2IntervalOn.hasDerivWithinAt (hab : a < b) (hu : IsInH2IntervalOn a b u) {t : ℝ}
    (ht : t ∈ Icc a b) : HasDerivWithinAt u (derivWithin u (Icc a b) t) (Icc a b) t := by
  refine hasDerivWithinAt_of_integral_eq hab.le hu.2.continuousOn (fun r hr ↦ ?_) ht
  rw [← hu.1.integral_deriv_eq_sub ⟨le_rfl, hab.le⟩ hr]
  exact intervalIntegral_congr_Ioo hr.1 fun y hy ↦
    derivWithin_Icc_eq_deriv_of_mem ⟨hy.1, lt_of_lt_of_le hy.2 hr.2⟩

/-- At every interior point `t ∈ Ioo a b`, `u ∈ H²(a, b; ℂ)` (`a < b`) has classical derivative
`derivWithin u (Icc a b) t`. -/
theorem IsInH2IntervalOn.hasDerivAt (hab : a < b) (hu : IsInH2IntervalOn a b u) {t : ℝ}
    (ht : t ∈ Ioo a b) : HasDerivAt u (derivWithin u (Icc a b) t) t :=
  (hu.hasDerivWithinAt hab (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- For `u ∈ H²(a, b; ℂ)`, `deriv (deriv u)` belongs to `L²(a, b; ℂ)`. -/
theorem IsInH2IntervalOn.isInL2Interval_deriv2 (hu : IsInH2IntervalOn a b u) :
    TauCeti.IsInL2Interval a b (deriv (deriv u)) := by
  refine TauCeti.isInL2Interval_iff.2 (hu.2.memLp_deriv.ae_eq ?_)
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun _ hy ↦ deriv_derivWithin_Icc_eq_deriv2_of_mem hy

/-- For `a < b` and `u ∈ H²(a, b; ℂ)`, `deriv (deriv u)` is interval integrable on `a..b`. -/
theorem IsInH2IntervalOn.intervalIntegrable_deriv2 (hab : a < b) (hu : IsInH2IntervalOn a b u) :
    IntervalIntegrable (deriv (deriv u)) volume a b :=
  hu.isInL2Interval_deriv2.intervalIntegrable hab.le

/-- Fundamental theorem of calculus for the second derivative of `u ∈ H²(a, b; ℂ)`. -/
theorem IsInH2IntervalOn.integral_deriv2_eq_sub (hu : IsInH2IntervalOn a b u)
    {s r : ℝ} (hs : s ∈ Icc a b) (hr : r ∈ Icc a b) :
    ∫ t in s..r, deriv (deriv u) t = derivWithin u (Icc a b) r - derivWithin u (Icc a b) s := by
  rw [← hu.2.integral_deriv_eq_sub hs hr]
  rcases le_total s r with hsr | hrs
  · exact (intervalIntegral_congr_Ioo hsr fun t ht ↦
      deriv_derivWithin_Icc_eq_deriv2_of_mem ⟨hs.1.trans_lt ht.1, ht.2.trans_le hr.2⟩).symm
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_symm (a := r)]
    congr 1; exact (intervalIntegral_congr_Ioo hrs fun t ht ↦
      deriv_derivWithin_Icc_eq_deriv2_of_mem ⟨hr.1.trans_lt ht.1, ht.2.trans_le hs.2⟩).symm

/-- Constructor for `IsInH2IntervalOn a b u` (`a < b`) from `u ∈ H¹`, `g ∈ H¹`, and
`g =ᵐ deriv u` on `Ioo a b`, simultaneously identifying `derivWithin u (Icc a b) = g` on `Icc a b`.
-/
theorem isInH2IntervalOn_of_deriv_ae_eq (hab : a < b) {g : ℝ → ℂ}
    (hu : TauCeti.IsInH1Interval a b u) (hg : TauCeti.IsInH1Interval a b g)
    (hae : g =ᵐ[volume.restrict (Ioo a b)] deriv u) :
    IsInH2IntervalOn a b u ∧ EqOn (derivWithin u (Icc a b)) g (Icc a b) := by
  have hftc : ∀ t ∈ Icc a b, ∫ s in a..t, g s = u t - u a := fun t ht ↦ by
    rw [← hu.integral_deriv_eq_sub ⟨le_rfl, hab.le⟩ ht]
    exact intervalIntegral_congr_ae_Ioo ht.1
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hae)
  have heq : EqOn (derivWithin u (Icc a b)) g (Icc a b) := fun t ht ↦
    (hasDerivWithinAt_of_integral_eq hab.le hg.continuousOn hftc ht).derivWithin
      (uniqueDiffOn_Icc hab t ht)
  exact ⟨⟨hu, isInH1Interval_congr_on_Icc heq.symm hg⟩, heq⟩

theorem IsInH2IntervalOn.congr_on_Icc (hu : IsInH2IntervalOn a b u) (huv : EqOn u v (Icc a b)) :
    IsInH2IntervalOn a b v :=
  ⟨isInH1Interval_congr_on_Icc huv hu.1,
    isInH1Interval_congr_on_Icc (fun _ ht ↦ derivWithin_congr huv (huv ht)) hu.2⟩

theorem isInH2IntervalOn_zero (a b : ℝ) : IsInH2IntervalOn a b 0 :=
  ⟨TauCeti.isInH1Interval_zero a b, by
    rw [show derivWithin (0 : ℝ → ℂ) (Icc a b) = 0 from derivWithin_const (Icc a b) (0 : ℂ)]
    exact TauCeti.isInH1Interval_zero a b⟩

theorem IsInH2IntervalOn.add (hab : a < b) (hu : IsInH2IntervalOn a b u)
    (hv : IsInH2IntervalOn a b v) : IsInH2IntervalOn a b (u + v) :=
  ⟨hu.1.add hv.1, isInH1Interval_congr_on_Icc (fun t ht ↦
    (((hu.hasDerivWithinAt hab ht).add (hv.hasDerivWithinAt hab ht)).derivWithin
      (uniqueDiffOn_Icc hab t ht)).symm) (hu.2.add hv.2)⟩

theorem IsInH2IntervalOn.neg (hab : a < b) (hu : IsInH2IntervalOn a b u) :
    IsInH2IntervalOn a b (-u) :=
  ⟨hu.1.neg, isInH1Interval_congr_on_Icc (fun t ht ↦
    ((hu.hasDerivWithinAt hab ht).neg.derivWithin (uniqueDiffOn_Icc hab t ht)).symm) hu.2.neg⟩

theorem IsInH2IntervalOn.sub (hab : a < b) (hu : IsInH2IntervalOn a b u)
    (hv : IsInH2IntervalOn a b v) : IsInH2IntervalOn a b (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hab (hv.neg hab)

theorem IsInH2IntervalOn.const_smul (hab : a < b) (hu : IsInH2IntervalOn a b u) (c : ℂ) :
    IsInH2IntervalOn a b (c • u) :=
  ⟨hu.1.const_smul c, isInH1Interval_congr_on_Icc (fun t ht ↦
    (((hu.hasDerivWithinAt hab ht).const_smul c).derivWithin
      (uniqueDiffOn_Icc hab t ht)).symm) (hu.2.const_smul c)⟩

theorem isInH2IntervalOn_of_contDiffOn (hab : a < b) (hu : ContDiffOn ℝ 2 u (Icc a b)) :
    IsInH2IntervalOn a b u :=
  ⟨TauCeti.isInH1Interval_of_contDiffOn (hu.of_le (by norm_num)),
    TauCeti.isInH1Interval_of_contDiffOn (hu.derivWithin (uniqueDiffOn_Icc hab) (by norm_num))⟩

theorem isInH2IntervalOn_of_contDiff (hab : a < b) (hu : ContDiff ℝ 2 u) : IsInH2IntervalOn a b u :=
  isInH2IntervalOn_of_contDiffOn hab hu.contDiffOn

/-- Second-order complex Sobolev space `H²(a, b; ℂ)` as a complex `Submodule` (`a < b`). -/
def h2IntervalOnSubmodule (a b : ℝ) (hab : a < b) : Submodule ℂ (ℝ → ℂ) where
  carrier := {u | IsInH2IntervalOn a b u}
  zero_mem' := isInH2IntervalOn_zero a b
  add_mem' hu hv := hu.add hab hv
  smul_mem' c _ hu := hu.const_smul hab c

theorem h2IntervalOnSubmodule_def (a b : ℝ) (hab : a < b) :
    (h2IntervalOnSubmodule a b hab : Set (ℝ → ℂ)) = {u | IsInH2IntervalOn a b u} := rfl

@[simp, grind =] theorem mem_h2IntervalOnSubmodule_iff (hab : a < b) :
    u ∈ h2IntervalOnSubmodule a b hab ↔ IsInH2IntervalOn a b u := Iff.rfl

/-- Second-order sesquilinear integration by parts on `H²(a, b; ℂ) × H¹(a, b; ℂ)` for `a < b`. -/
theorem integral_deriv2_mul_star_eq_sub (hab : a < b)
    (hu : IsInH2IntervalOn a b u) (hv : TauCeti.IsInH1Interval a b v) :
    ∫ t in a..b, deriv (deriv u) t * star (v t) =
      derivWithin u (Icc a b) b * star (v b) - derivWithin u (Icc a b) a * star (v a) -
        ∫ t in a..b, deriv u t * star (deriv v t) := by
  have hibp := TauCeti.integral_deriv_mul_star_eq_sub hab.le hu.2 hv
  have hL : ∫ t in a..b, deriv (deriv u) t * star (v t) =
      ∫ t in a..b, deriv (derivWithin u (Icc a b)) t * star (v t) :=
    intervalIntegral_congr_Ioo hab.le fun t ht ↦ by rw [deriv_derivWithin_Icc_eq_deriv2_of_mem ht]
  have hR : ∫ t in a..b, deriv u t * star (deriv v t) =
      ∫ t in a..b, derivWithin u (Icc a b) t * star (deriv v t) :=
    intervalIntegral_congr_Ioo hab.le fun t ht ↦ by rw [derivWithin_Icc_eq_deriv_of_mem ht]
  rw [hL, hR, hibp]

/-- Membership predicate for `H²(a, b; ℂ) ∩ H₀¹(a, b; ℂ)` (Dirichlet Laplacian domain). -/
def IsInH2DirichletOn (a b : ℝ) (u : ℝ → ℂ) : Prop :=
  IsInH2IntervalOn a b u ∧ u a = 0 ∧ u b = 0

theorem isInH2DirichletOn_def (a b : ℝ) (u : ℝ → ℂ) :
    IsInH2DirichletOn a b u = (IsInH2IntervalOn a b u ∧ u a = 0 ∧ u b = 0) := rfl

@[grind =] theorem isInH2DirichletOn_iff :
    IsInH2DirichletOn a b u ↔ IsInH2IntervalOn a b u ∧ u a = 0 ∧ u b = 0 := Iff.rfl

theorem IsInH2DirichletOn.isInH2IntervalOn (hu : IsInH2DirichletOn a b u) :
    IsInH2IntervalOn a b u := hu.1

theorem IsInH2DirichletOn.left_eq_zero (hu : IsInH2DirichletOn a b u) : u a = 0 := hu.2.1

theorem IsInH2DirichletOn.right_eq_zero (hu : IsInH2DirichletOn a b u) : u b = 0 := hu.2.2

theorem IsInH2DirichletOn.isInH1ZeroInterval (hu : IsInH2DirichletOn a b u) :
    TauCeti.IsInH1ZeroInterval a b u := TauCeti.isInH1ZeroInterval_iff.2 ⟨hu.1.1, hu.2.1, hu.2.2⟩

theorem IsInH2DirichletOn.congr_on_Icc (hab : a ≤ b) (hu : IsInH2DirichletOn a b u)
    (huv : EqOn u v (Icc a b)) : IsInH2DirichletOn a b v :=
  ⟨hu.1.congr_on_Icc huv, (huv ⟨le_rfl, hab⟩).symm.trans hu.2.1,
    (huv ⟨hab, le_rfl⟩).symm.trans hu.2.2⟩

theorem isInH2DirichletOn_zero (a b : ℝ) : IsInH2DirichletOn a b 0 :=
  ⟨isInH2IntervalOn_zero a b, rfl, rfl⟩

theorem IsInH2DirichletOn.add (hab : a < b) (hu : IsInH2DirichletOn a b u)
    (hv : IsInH2DirichletOn a b v) : IsInH2DirichletOn a b (u + v) :=
  ⟨hu.1.add hab hv.1, by simp [hu.2.1, hv.2.1], by simp [hu.2.2, hv.2.2]⟩

theorem IsInH2DirichletOn.neg (hab : a < b) (hu : IsInH2DirichletOn a b u) :
    IsInH2DirichletOn a b (-u) := ⟨hu.1.neg hab, by simp [hu.2.1], by simp [hu.2.2]⟩

theorem IsInH2DirichletOn.sub (hab : a < b) (hu : IsInH2DirichletOn a b u)
    (hv : IsInH2DirichletOn a b v) : IsInH2DirichletOn a b (u - v) :=
  ⟨hu.1.sub hab hv.1, by simp [hu.2.1, hv.2.1], by simp [hu.2.2, hv.2.2]⟩

theorem IsInH2DirichletOn.const_smul (hab : a < b) (hu : IsInH2DirichletOn a b u) (c : ℂ) :
    IsInH2DirichletOn a b (c • u) := ⟨hu.1.const_smul hab c, by simp [hu.2.1], by simp [hu.2.2]⟩

/-- The complex vector subspace `H²(a, b; ℂ) ∩ H₀¹(a, b; ℂ)` (`a < b`). -/
def h2DirichletOnSubmodule (a b : ℝ) (hab : a < b) : Submodule ℂ (ℝ → ℂ) where
  carrier := {u | IsInH2DirichletOn a b u}
  zero_mem' := isInH2DirichletOn_zero a b
  add_mem' hu hv := hu.add hab hv
  smul_mem' c _ hu := hu.const_smul hab c

theorem h2DirichletOnSubmodule_def (a b : ℝ) (hab : a < b) :
    (h2DirichletOnSubmodule a b hab : Set (ℝ → ℂ)) = {u | IsInH2DirichletOn a b u} := rfl

@[simp, grind =] theorem mem_h2DirichletOnSubmodule_iff (hab : a < b) :
    u ∈ h2DirichletOnSubmodule a b hab ↔ IsInH2DirichletOn a b u := Iff.rfl

/-- Integration by parts for `-u''` paired against `v ∈ H₀¹(a, b; ℂ)` (`a < b`). -/
theorem integral_neg_deriv2_mul_star_of_h2Dirichlet (hab : a < b)
    (hu : IsInH2IntervalOn a b u) (hv : TauCeti.IsInH1ZeroInterval a b v) :
    ∫ t in a..b, (-deriv (deriv u) t) * star (v t) = ∫ t in a..b, deriv u t * star (deriv v t) := by
  have hibp := integral_deriv2_mul_star_eq_sub hab hu hv.isInH1Interval
  rw [hv.left_eq_zero, hv.right_eq_zero, star_zero, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hneg : ∫ t in a..b, (-deriv (deriv u) t) * star (v t) =
      -∫ t in a..b, deriv (deriv u) t * star (v t) := by
    simp only [neg_mul, intervalIntegral.integral_neg]
  rw [hneg, hibp, neg_neg]

/-- Membership predicate for the zero-mean Neumann Laplacian domain on `[a, b]`:
`u ∈ H²(a, b; ℂ)`, `∫ t in a..b, u t = 0`, and `derivWithin u (Icc a b)` vanishes at `a` and `b`. -/
def IsInH2ZeroMeanNeumannOn (a b : ℝ) (u : ℝ → ℂ) : Prop :=
  IsInH2IntervalOn a b u ∧ ∫ t in a..b, u t = 0 ∧
    derivWithin u (Icc a b) a = 0 ∧ derivWithin u (Icc a b) b = 0

theorem isInH2ZeroMeanNeumannOn_def (a b : ℝ) (u : ℝ → ℂ) :
    IsInH2ZeroMeanNeumannOn a b u = (IsInH2IntervalOn a b u ∧ ∫ t in a..b, u t = 0 ∧
      derivWithin u (Icc a b) a = 0 ∧ derivWithin u (Icc a b) b = 0) := rfl

@[grind =] theorem isInH2ZeroMeanNeumannOn_iff :
    IsInH2ZeroMeanNeumannOn a b u ↔ IsInH2IntervalOn a b u ∧ ∫ t in a..b, u t = 0 ∧
      derivWithin u (Icc a b) a = 0 ∧ derivWithin u (Icc a b) b = 0 := Iff.rfl

theorem IsInH2ZeroMeanNeumannOn.isInH2IntervalOn (hu : IsInH2ZeroMeanNeumannOn a b u) :
    IsInH2IntervalOn a b u := hu.1

theorem IsInH2ZeroMeanNeumannOn.integral_eq_zero (hu : IsInH2ZeroMeanNeumannOn a b u) :
    ∫ t in a..b, u t = 0 := hu.2.1

theorem IsInH2ZeroMeanNeumannOn.isInZeroMeanL2Interval (hu : IsInH2ZeroMeanNeumannOn a b u) :
    TauCeti.IsInZeroMeanL2Interval a b u :=
  TauCeti.isInZeroMeanL2Interval_iff.2 ⟨hu.1.1.isInL2Interval, hu.2.1⟩

theorem IsInH2ZeroMeanNeumannOn.derivWithin_left_eq_zero (hu : IsInH2ZeroMeanNeumannOn a b u) :
    derivWithin u (Icc a b) a = 0 := hu.2.2.1

theorem IsInH2ZeroMeanNeumannOn.derivWithin_right_eq_zero (hu : IsInH2ZeroMeanNeumannOn a b u) :
    derivWithin u (Icc a b) b = 0 := hu.2.2.2

theorem IsInH2ZeroMeanNeumannOn.congr_on_Icc (hab : a ≤ b) (hu : IsInH2ZeroMeanNeumannOn a b u)
    (huv : EqOn u v (Icc a b)) : IsInH2ZeroMeanNeumannOn a b v := by
  have hint : ∫ t in a..b, v t = 0 := by
    rw [← hu.2.1]
    exact intervalIntegral_congr_Ioo hab fun t ht ↦ (huv (Ioo_subset_Icc_self ht)).symm
  have hd : ∀ t ∈ Icc a b, derivWithin v (Icc a b) t = derivWithin u (Icc a b) t :=
    fun t ht ↦ derivWithin_congr huv.symm (huv ht).symm
  exact ⟨hu.1.congr_on_Icc huv, hint,
    (hd a ⟨le_rfl, hab⟩).trans hu.2.2.1, (hd b ⟨hab, le_rfl⟩).trans hu.2.2.2⟩

theorem isInH2ZeroMeanNeumannOn_zero (a b : ℝ) : IsInH2ZeroMeanNeumannOn a b 0 :=
  ⟨isInH2IntervalOn_zero a b, by simp,
    congrFun (derivWithin_const (Icc a b) (0 : ℂ)) a,
    congrFun (derivWithin_const (Icc a b) (0 : ℂ)) b⟩

theorem IsInH2ZeroMeanNeumannOn.add (hab : a < b) (hu : IsInH2ZeroMeanNeumannOn a b u)
    (hv : IsInH2ZeroMeanNeumannOn a b v) : IsInH2ZeroMeanNeumannOn a b (u + v) := by
  have hd : ∀ t ∈ Icc a b, derivWithin (u + v) (Icc a b) t =
      derivWithin u (Icc a b) t + derivWithin v (Icc a b) t := fun t ht ↦
    ((hu.1.hasDerivWithinAt hab ht).add (hv.1.hasDerivWithinAt hab ht)).derivWithin
      (uniqueDiffOn_Icc hab t ht)
  exact ⟨hu.1.add hab hv.1,
    (hu.isInZeroMeanL2Interval.add hab.le hv.isInZeroMeanL2Interval).integral_eq_zero,
    by simp [hd a ⟨le_rfl, hab.le⟩, hu.2.2.1, hv.2.2.1],
    by simp [hd b ⟨hab.le, le_rfl⟩, hu.2.2.2, hv.2.2.2]⟩

theorem IsInH2ZeroMeanNeumannOn.neg (hab : a < b) (hu : IsInH2ZeroMeanNeumannOn a b u) :
    IsInH2ZeroMeanNeumannOn a b (-u) := by
  have hd : ∀ t ∈ Icc a b, derivWithin (-u) (Icc a b) t = -derivWithin u (Icc a b) t :=
    fun t ht ↦ (hu.1.hasDerivWithinAt hab ht).neg.derivWithin (uniqueDiffOn_Icc hab t ht)
  exact ⟨hu.1.neg hab, hu.isInZeroMeanL2Interval.neg.integral_eq_zero,
    by simp [hd a ⟨le_rfl, hab.le⟩, hu.2.2.1], by simp [hd b ⟨hab.le, le_rfl⟩, hu.2.2.2]⟩

theorem IsInH2ZeroMeanNeumannOn.sub (hab : a < b) (hu : IsInH2ZeroMeanNeumannOn a b u)
    (hv : IsInH2ZeroMeanNeumannOn a b v) : IsInH2ZeroMeanNeumannOn a b (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hab (hv.neg hab)

theorem IsInH2ZeroMeanNeumannOn.const_smul (hab : a < b)
    (hu : IsInH2ZeroMeanNeumannOn a b u) (c : ℂ) : IsInH2ZeroMeanNeumannOn a b (c • u) := by
  have hd : ∀ t ∈ Icc a b, derivWithin (c • u) (Icc a b) t = c • derivWithin u (Icc a b) t :=
    fun t ht ↦ ((hu.1.hasDerivWithinAt hab ht).const_smul c).derivWithin (uniqueDiffOn_Icc hab t ht)
  exact ⟨hu.1.const_smul hab c, (hu.isInZeroMeanL2Interval.const_smul c).integral_eq_zero,
    by simp [hd a ⟨le_rfl, hab.le⟩, hu.2.2.1], by simp [hd b ⟨hab.le, le_rfl⟩, hu.2.2.2]⟩

/-- The complex vector subspace `{u ∈ H²(a, b; ℂ) ∩ L²_*(a, b; ℂ) | u'(a) = u'(b) = 0}` (`a < b`).
-/
def h2ZeroMeanNeumannOnSubmodule (a b : ℝ) (hab : a < b) : Submodule ℂ (ℝ → ℂ) where
  carrier := {u | IsInH2ZeroMeanNeumannOn a b u}
  zero_mem' := isInH2ZeroMeanNeumannOn_zero a b
  add_mem' hu hv := hu.add hab hv
  smul_mem' c _ hu := hu.const_smul hab c

theorem h2ZeroMeanNeumannOnSubmodule_def (a b : ℝ) (hab : a < b) :
    (h2ZeroMeanNeumannOnSubmodule a b hab : Set (ℝ → ℂ)) =
      {u | IsInH2ZeroMeanNeumannOn a b u} := rfl

@[simp, grind =] theorem mem_h2ZeroMeanNeumannOnSubmodule_iff (hab : a < b) :
    u ∈ h2ZeroMeanNeumannOnSubmodule a b hab ↔ IsInH2ZeroMeanNeumannOn a b u := Iff.rfl

/-- For `u ∈ IsInH2ZeroMeanNeumannOn a b` (`a < b`), `-deriv (deriv u)` belongs to `L²_*(a, b; ℂ)`.
-/
theorem IsInH2ZeroMeanNeumannOn.isInZeroMeanL2Interval_neg_deriv2 (hab : a < b)
    (hu : IsInH2ZeroMeanNeumannOn a b u) :
    TauCeti.IsInZeroMeanL2Interval a b (-deriv (deriv u)) := by
  refine TauCeti.isInZeroMeanL2Interval_iff.2 ⟨hu.1.isInL2Interval_deriv2.neg, ?_⟩
  change ∫ t in a..b, -deriv (deriv u) t = 0
  rw [intervalIntegral.integral_neg,
    hu.1.integral_deriv2_eq_sub ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩,
    hu.2.2.2, hu.2.2.1, sub_self, neg_zero]

/-- Integration by parts for `-u''` when `u ∈ IsInH2ZeroMeanNeumannOn a b` and `v ∈ H¹(a, b; ℂ)`.
-/
theorem integral_neg_deriv2_mul_star_of_h2ZeroMeanNeumann (hab : a < b)
    (hu : IsInH2ZeroMeanNeumannOn a b u) (hv : TauCeti.IsInH1Interval a b v) :
    ∫ t in a..b, (-deriv (deriv u) t) * star (v t) = ∫ t in a..b, deriv u t * star (deriv v t) := by
  have hibp := integral_deriv2_mul_star_eq_sub hab hu.1 hv
  rw [hu.2.2.2, hu.2.2.1, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hneg : ∫ t in a..b, (-deriv (deriv u) t) * star (v t) =
      -∫ t in a..b, deriv (deriv u) t * star (v t) := by
    simp only [neg_mul, intervalIntegral.integral_neg]
  rw [hneg, hibp, neg_neg]

end Predicates

end SecondOrderSobolev

/-! ### 3. Continuous Canonical Representatives and Unbounded Laplacians -/

section Operators

/-- Canonical zero-extended continuous representative on `[a, b]` (`a < b`) of an `intervalL2 a b`
element admitting a continuous representative on `Icc a b`. -/
def continuousRepOnIcc {a b : ℝ} (_hab : a < b) {u : intervalL2 a b}
    (hu : ∃ rep : ℝ → ℂ, ContinuousOn rep (Icc a b) ∧
      (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep) : ℝ → ℂ :=
  indicator (Icc a b) (Classical.choose hu)

theorem continuousRepOnIcc_continuousOn {a b : ℝ} (hab : a < b) {u : intervalL2 a b}
    (hu : ∃ rep : ℝ → ℂ, ContinuousOn rep (Icc a b) ∧
      (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep) :
    ContinuousOn (continuousRepOnIcc hab hu) (Icc a b) :=
  (Classical.choose_spec hu).1.congr fun _ ht ↦ indicator_of_mem ht _

theorem continuousRepOnIcc_ae_eq {a b : ℝ} (hab : a < b) {u : intervalL2 a b}
    (hu : ∃ rep : ℝ → ℂ, ContinuousOn rep (Icc a b) ∧
      (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep) :
    (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] continuousRepOnIcc hab hu := by
  refine (Classical.choose_spec hu).2.trans ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun _ ht ↦ (indicator_of_mem (Ioo_subset_Icc_self ht) _).symm

theorem continuousRepOnIcc_eqOn_of_ae_eq {a b : ℝ} (hab : a < b) {u : intervalL2 a b}
    (hu : ∃ rep : ℝ → ℂ, ContinuousOn rep (Icc a b) ∧ (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep)
    {rep : ℝ → ℂ} (hrep : ContinuousOn rep (Icc a b))
    (hae : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep) :
    EqOn (continuousRepOnIcc hab hu) rep (Icc a b) :=
  eqOn_Icc_of_ae_eq_Ioo hab (continuousRepOnIcc_continuousOn hab hu) hrep
    ((continuousRepOnIcc_ae_eq hab hu).symm.trans hae)

theorem continuousRepOnIcc_add {a b : ℝ} (hab : a < b) {u v : intervalL2 a b}
    (hu : ∃ rep : ℝ → ℂ, ContinuousOn rep (Icc a b) ∧ (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep)
    (hv : ∃ rep : ℝ → ℂ, ContinuousOn rep (Icc a b) ∧ (v : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep)
    (huv : ∃ rep : ℝ → ℂ, ContinuousOn rep (Icc a b) ∧
      ((u + v : intervalL2 a b) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep) :
    continuousRepOnIcc hab huv = continuousRepOnIcc hab hu + continuousRepOnIcc hab hv := by
  ext t
  by_cases ht : t ∈ Icc a b
  · refine eqOn_Icc_of_ae_eq_Ioo hab (continuousRepOnIcc_continuousOn hab huv)
      ((continuousRepOnIcc_continuousOn hab hu).add (continuousRepOnIcc_continuousOn hab hv)) ?_ ht
    filter_upwards [continuousRepOnIcc_ae_eq hab huv, Lp.coeFn_add u v,
      continuousRepOnIcc_ae_eq hab hu, continuousRepOnIcc_ae_eq hab hv] with s h1 h2 h3 h4
    rw [← h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
  · simp [continuousRepOnIcc, indicator_of_notMem ht]

theorem continuousRepOnIcc_smul {a b : ℝ} (hab : a < b) (c : ℂ) {u : intervalL2 a b}
    (hu : ∃ rep : ℝ → ℂ, ContinuousOn rep (Icc a b) ∧ (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep)
    (hcu : ∃ rep : ℝ → ℂ, ContinuousOn rep (Icc a b) ∧
      ((c • u : intervalL2 a b) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep) :
    continuousRepOnIcc hab hcu = c • continuousRepOnIcc hab hu := by
  ext t
  by_cases ht : t ∈ Icc a b
  · refine eqOn_Icc_of_ae_eq_Ioo hab (continuousRepOnIcc_continuousOn hab hcu)
      ((continuousRepOnIcc_continuousOn hab hu).const_smul c) ?_ ht
    filter_upwards [continuousRepOnIcc_ae_eq hab hcu, Lp.coeFn_smul c u,
      continuousRepOnIcc_ae_eq hab hu] with s h1 h2 h3
    rw [← h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h3]
  · simp [continuousRepOnIcc, indicator_of_notMem ht]

private lemma deriv2_add_ae_Ioo {a b : ℝ} (hab : a < b) {u v : ℝ → ℂ}
    (hu : IsInH2IntervalOn a b u) (hv : IsInH2IntervalOn a b v) :
    deriv (deriv (u + v)) =ᵐ[volume.restrict (Ioo a b)] deriv (deriv u) + deriv (deriv v) := by
  have h1 : ∀ t ∈ Ioo a b, deriv (u + v) t = deriv u t + deriv v t := fun t ht ↦ by
    have hd := ((hu.hasDerivAt hab ht).add (hv.hasDerivAt hab ht)).deriv
    rwa [derivWithin_Icc_eq_deriv_of_mem ht, derivWithin_Icc_eq_deriv_of_mem ht] at hd
  filter_upwards [ae_restrict_of_ae (hu.2.ae_hasDerivAt hab.le) (s := Ioo a b),
    ae_restrict_of_ae (hv.2.ae_hasDerivAt hab.le) (s := Ioo a b),
    ae_restrict_mem measurableSet_Ioo] with t htu htv ht
  have hI : t ∈ uIoc a b := by rw [uIoc_of_le hab.le]; exact Ioo_subset_Ioc_self ht
  have h2 := Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ h1 s hs
  have h3 := Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ show
      (fun r ↦ deriv u r + deriv v r) s = (derivWithin u (Icc a b) + derivWithin v (Icc a b)) s by
        simp only [Pi.add_apply, derivWithin_Icc_eq_deriv_of_mem hs]
  rw [h2, h3, ((htu hI).add (htv hI)).deriv]
  simp only [Pi.add_apply, deriv_derivWithin_Icc_eq_deriv2_of_mem ht]

private lemma deriv2_smul_ae_Ioo {a b : ℝ} (hab : a < b) {u : ℝ → ℂ}
    (hu : IsInH2IntervalOn a b u) (c : ℂ) :
    deriv (deriv (c • u)) =ᵐ[volume.restrict (Ioo a b)] c • deriv (deriv u) := by
  have h1 : ∀ t ∈ Ioo a b, deriv (c • u) t = c • deriv u t := fun t ht ↦ by
    have hd := ((hu.hasDerivAt hab ht).const_smul c).deriv
    rwa [derivWithin_Icc_eq_deriv_of_mem ht] at hd
  filter_upwards [ae_restrict_of_ae (hu.2.ae_hasDerivAt hab.le) (s := Ioo a b),
    ae_restrict_mem measurableSet_Ioo] with t htu ht
  have hI : t ∈ uIoc a b := by rw [uIoc_of_le hab.le]; exact Ioo_subset_Ioc_self ht
  have h2 := Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ h1 s hs
  have h3 := Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ show
      (fun r ↦ c • deriv u r) s = (c • derivWithin u (Icc a b)) s by
        simp only [Pi.smul_apply, derivWithin_Icc_eq_deriv_of_mem hs]
  rw [h2, h3, ((htu hI).const_smul c).deriv]
  simp only [Pi.smul_apply, deriv_derivWithin_Icc_eq_deriv2_of_mem ht]

/-- Hilbert-space domain of the 1D Dirichlet Laplacian on `intervalL2 a b` (`a < b`):
classes in `L²(a, b; ℂ)` admitting a representative in `H²(a, b; ℂ) ∩ H₀¹(a, b; ℂ)`. -/
def dirichletLaplacian1DDomain (a b : ℝ) (hab : a < b) : Submodule ℂ (intervalL2 a b) where
  carrier := {u : intervalL2 a b | ∃ rep : ℝ → ℂ, IsInH2DirichletOn a b rep ∧
    (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep}
  zero_mem' := ⟨0, isInH2DirichletOn_zero a b, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo a b))⟩
  add_mem' {u v} hu hv := by
    obtain ⟨ru, hru, haeu⟩ := hu; obtain ⟨rv, hrv, haev⟩ := hv
    refine ⟨ru + rv, hru.add hab hrv, ?_⟩
    filter_upwards [Lp.coeFn_add u v, haeu, haev] with t ht htu htv
    rw [ht, Pi.add_apply, Pi.add_apply, htu, htv]
  smul_mem' c {u} hu := by
    obtain ⟨ru, hru, haeu⟩ := hu
    refine ⟨c • ru, hru.const_smul hab c, ?_⟩
    filter_upwards [Lp.coeFn_smul c u, haeu] with t ht htu
    rw [ht, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, htu]

/-- Canonical continuous representative (zero-extended outside `[a, b]`) on
`dirichletLaplacian1DDomain a b hab`. -/
def dirichletDomainRep {a b : ℝ} (hab : a < b) {u : intervalL2 a b}
    (hu : u ∈ dirichletLaplacian1DDomain a b hab) : ℝ → ℂ :=
  continuousRepOnIcc hab ⟨Classical.choose hu, (Classical.choose_spec hu).1.1.continuousOn,
    (Classical.choose_spec hu).2⟩

theorem dirichletDomainRep_isInH2DirichletOn {a b : ℝ} (hab : a < b) {u : intervalL2 a b}
    (hu : u ∈ dirichletLaplacian1DDomain a b hab) :
    IsInH2DirichletOn a b (dirichletDomainRep hab hu) := by
  obtain ⟨rep, hrep, hae⟩ := hu
  exact hrep.congr_on_Icc hab.le
    (continuousRepOnIcc_eqOn_of_ae_eq hab _ hrep.1.continuousOn hae).symm

theorem toIntervalL2_neg_deriv2_add {a b : ℝ} (hab : a < b) {f g h : ℝ → ℂ}
    (hf : IsInH2IntervalOn a b f) (hg : IsInH2IntervalOn a b g) (hh : IsInH2IntervalOn a b h)
    (hsum : h = f + g) :
    toIntervalL2 (-deriv (deriv h)) hh.isInL2Interval_deriv2.neg =
      toIntervalL2 (-deriv (deriv f)) hf.isInL2Interval_deriv2.neg +
        toIntervalL2 (-deriv (deriv g)) hg.isInL2Interval_deriv2.neg := by
  rw [← toIntervalL2_add]
  refine toIntervalL2_congr_ae _ _ ?_
  filter_upwards [(deriv2_add_ae_Ioo hab hf hg).neg] with t ht
  simp only [Pi.neg_apply, Pi.add_apply] at ht ⊢; rw [hsum, ht]; ring

theorem toIntervalL2_neg_deriv2_smul {a b : ℝ} (hab : a < b) (c : ℂ) {f h : ℝ → ℂ}
    (hf : IsInH2IntervalOn a b f) (hh : IsInH2IntervalOn a b h) (hsmul : h = c • f) :
    toIntervalL2 (-deriv (deriv h)) hh.isInL2Interval_deriv2.neg =
      c • toIntervalL2 (-deriv (deriv f)) hf.isInL2Interval_deriv2.neg := by
  rw [← toIntervalL2_const_smul]
  refine toIntervalL2_congr_ae _ _ ?_
  filter_upwards [(deriv2_smul_ae_Ioo hab hf c).neg] with t ht
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at ht ⊢; rw [hsmul, ht]; ring

/-- The unbounded 1D Dirichlet Laplacian $A = -\partial_{xx}$ on $L^2(a, b; \mathbb{C})$ with
domain $H^2(a, b; \mathbb{C}) \cap H_0^1(a, b; \mathbb{C})$. -/
def dirichletLaplacian1D (a b : ℝ) (hab : a < b) : intervalL2 a b →ₗ.[ℂ] intervalL2 a b where
  domain := dirichletLaplacian1DDomain a b hab
  toFun :=
    { toFun := fun u ↦ toIntervalL2 (-deriv (deriv (dirichletDomainRep hab u.property)))
        (dirichletDomainRep_isInH2DirichletOn hab u.property).1.isInL2Interval_deriv2.neg
      map_add' := fun u v ↦ toIntervalL2_neg_deriv2_add hab
        (dirichletDomainRep_isInH2DirichletOn hab u.property).1
        (dirichletDomainRep_isInH2DirichletOn hab v.property).1
        (dirichletDomainRep_isInH2DirichletOn hab (u + v).property).1
        (continuousRepOnIcc_add hab _ _ _)
      map_smul' := fun c u ↦ toIntervalL2_neg_deriv2_smul hab c
        (dirichletDomainRep_isInH2DirichletOn hab u.property).1
        (dirichletDomainRep_isInH2DirichletOn hab (c • u).property).1
        (continuousRepOnIcc_smul hab c _ _) }

/-- Canonical continuous representative (zero-extended outside `[a, b]`) of an element
`u : (dirichletLaplacian1D a b hab).domain`. -/
def dirichletRep {a b : ℝ} (hab : a < b) (u : (dirichletLaplacian1D a b hab).domain) : ℝ → ℂ :=
  dirichletDomainRep hab u.property

theorem dirichletRep_ae_eq {a b : ℝ} (hab : a < b) (u : (dirichletLaplacian1D a b hab).domain) :
    ((u : intervalL2 a b) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] dirichletRep hab u :=
  continuousRepOnIcc_ae_eq hab _

theorem dirichletRep_eqOn_of_ae_eq {a b : ℝ} (hab : a < b)
    (u : (dirichletLaplacian1D a b hab).domain) {rep : ℝ → ℂ} (hrep : ContinuousOn rep (Icc a b))
    (hae : ((u : intervalL2 a b) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep) :
    EqOn (dirichletRep hab u) rep (Icc a b) :=
  continuousRepOnIcc_eqOn_of_ae_eq hab _ hrep hae

/-- `dirichletRep hab u` satisfies `IsInH2DirichletOn a b`. -/
theorem dirichletRep_isInH2DirichletOn {a b : ℝ} (hab : a < b)
    (u : (dirichletLaplacian1D a b hab).domain) : IsInH2DirichletOn a b (dirichletRep hab u) :=
  dirichletDomainRep_isInH2DirichletOn hab u.property

theorem dirichletLaplacian1D_domain (a b : ℝ) (hab : a < b) :
    (dirichletLaplacian1D a b hab).domain = dirichletLaplacian1DDomain a b hab := rfl

@[simp, grind =] theorem mem_dirichletLaplacian1D_domain_iff {a b : ℝ} (hab : a < b)
    {u : intervalL2 a b} : u ∈ (dirichletLaplacian1D a b hab).domain ↔
      ∃ rep : ℝ → ℂ, IsInH2DirichletOn a b rep ∧
        (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep := Iff.rfl

private lemma deriv2_ae_eq_of_eqOn_Icc {a b : ℝ} {f g : ℝ → ℂ} (heqOn : EqOn f g (Icc a b)) :
    deriv (deriv f) =ᵐ[volume.restrict (Ioo a b)] deriv (deriv g) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t ht ↦ Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦ heqOn (Ioo_subset_Icc_self hr)

/-- Exact action of `dirichletLaplacian1D` in terms of any `IsInH2DirichletOn` representative
`rep` of `u`. -/
theorem dirichletLaplacian1D_apply_eq {a b : ℝ} (hab : a < b)
    {u : intervalL2 a b} (hu : u ∈ (dirichletLaplacian1D a b hab).domain)
    {rep : ℝ → ℂ} (hrep : IsInH2DirichletOn a b rep)
    (hae : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep) :
    dirichletLaplacian1D a b hab ⟨u, hu⟩ =
      toIntervalL2 (-deriv (deriv rep)) hrep.1.isInL2Interval_deriv2.neg := by
  change toIntervalL2 (-deriv (deriv (dirichletRep hab ⟨u, hu⟩)))
    (dirichletRep_isInH2DirichletOn hab ⟨u, hu⟩).1.isInL2Interval_deriv2.neg = _
  exact toIntervalL2_congr_ae _ hrep.1.isInL2Interval_deriv2.neg
    (deriv2_ae_eq_of_eqOn_Icc (dirichletRep_eqOn_of_ae_eq hab ⟨u, hu⟩ hrep.1.continuousOn hae)).neg

/-- Any `rep` satisfying `IsInH2DirichletOn a b rep` embeds into
`(dirichletLaplacian1D a b hab).domain`. -/
theorem mem_dirichletLaplacian1D_domain_of_isInH2DirichletOn {a b : ℝ} (hab : a < b)
    {rep : ℝ → ℂ} (hrep : IsInH2DirichletOn a b rep) :
    toIntervalL2 rep hrep.1.1.isInL2Interval ∈ (dirichletLaplacian1D a b hab).domain :=
  ⟨rep, hrep, coeFn_toIntervalL2_ae hrep.1.1.isInL2Interval⟩

/-- Evaluation of `dirichletLaplacian1D` on `toIntervalL2` of an `IsInH2DirichletOn` function. -/
theorem dirichletLaplacian1D_apply_toIntervalL2 {a b : ℝ} (hab : a < b)
    {rep : ℝ → ℂ} (hrep : IsInH2DirichletOn a b rep) :
    dirichletLaplacian1D a b hab
        ⟨toIntervalL2 rep hrep.1.1.isInL2Interval,
          mem_dirichletLaplacian1D_domain_of_isInH2DirichletOn hab hrep⟩ =
      toIntervalL2 (-deriv (deriv rep)) hrep.1.isInL2Interval_deriv2.neg :=
  dirichletLaplacian1D_apply_eq hab _ hrep (coeFn_toIntervalL2_ae _)

/-- Almost-everywhere representative of `dirichletLaplacian1D a b hab u` on `Ioo a b`. -/
theorem dirichletLaplacian1D_apply_ae {a b : ℝ} (hab : a < b)
    (u : (dirichletLaplacian1D a b hab).domain) :
    (dirichletLaplacian1D a b hab u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)]
      -deriv (deriv (dirichletRep hab u)) :=
  coeFn_toIntervalL2_ae (dirichletRep_isInH2DirichletOn hab u).1.isInL2Interval_deriv2.neg

/-- Hilbert-space domain of the 1D zero-mean Neumann Laplacian on `intervalZeroMeanL2 a b hab`
(`a < b`): zero-mean `L²` classes admitting a representative in `IsInH2ZeroMeanNeumannOn a b`. -/
def neumannZeroMeanLaplacian1DDomain (a b : ℝ) (hab : a < b) :
    Submodule ℂ (intervalZeroMeanL2 a b hab) where
  carrier := {v : intervalZeroMeanL2 a b hab |
    ∃ rep : ℝ → ℂ, IsInH2ZeroMeanNeumannOn a b rep ∧
      ((v : intervalL2 a b) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep}
  zero_mem' := ⟨0, isInH2ZeroMeanNeumannOn_zero a b, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo a b))⟩
  add_mem' {u v} hu hv := by
    obtain ⟨ru, hru, haeu⟩ := hu; obtain ⟨rv, hrv, haev⟩ := hv
    refine ⟨ru + rv, hru.add hab hrv, ?_⟩
    change (((u : intervalL2 a b) + (v : intervalL2 a b) : intervalL2 a b) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioo a b)] (ru + rv)
    filter_upwards [Lp.coeFn_add (u : intervalL2 a b) (v : intervalL2 a b), haeu, haev] with
      t ht htu htv
    rw [ht, Pi.add_apply, Pi.add_apply, htu, htv]
  smul_mem' c {v} hv := by
    obtain ⟨rv, hrv, haev⟩ := hv
    refine ⟨c • rv, hrv.const_smul hab c, ?_⟩
    change ((c • (v : intervalL2 a b) : intervalL2 a b) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioo a b)] (c • rv)
    filter_upwards [Lp.coeFn_smul c (v : intervalL2 a b), haev] with t ht htv
    rw [ht, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, htv]

/-- Canonical continuous representative (zero-extended outside `[a, b]`) on
`neumannZeroMeanLaplacian1DDomain a b hab`. -/
def neumannZeroMeanDomainRep {a b : ℝ} (hab : a < b) {v : intervalZeroMeanL2 a b hab}
    (hv : v ∈ neumannZeroMeanLaplacian1DDomain a b hab) : ℝ → ℂ :=
  continuousRepOnIcc hab ⟨Classical.choose hv, (Classical.choose_spec hv).1.1.continuousOn,
    (Classical.choose_spec hv).2⟩

theorem neumannZeroMeanDomainRep_isInH2ZeroMeanNeumannOn {a b : ℝ} (hab : a < b)
    {v : intervalZeroMeanL2 a b hab} (hv : v ∈ neumannZeroMeanLaplacian1DDomain a b hab) :
    IsInH2ZeroMeanNeumannOn a b (neumannZeroMeanDomainRep hab hv) := by
  obtain ⟨rep, hrep, hae⟩ := hv
  exact hrep.congr_on_Icc hab.le
    (continuousRepOnIcc_eqOn_of_ae_eq hab _ hrep.1.continuousOn hae).symm

/-- The unbounded 1D zero-mean Neumann Laplacian $A_* = -\partial_{xx}$ on
`intervalZeroMeanL2 a b hab` with domain
$\{v \in H^2(a, b; \mathbb{C}) \cap L^2_*(a, b; \mathbb{C}) : v_x(a) = v_x(b) = 0\}$. -/
def neumannZeroMeanLaplacian1D (a b : ℝ) (hab : a < b) :
    intervalZeroMeanL2 a b hab →ₗ.[ℂ] intervalZeroMeanL2 a b hab where
  domain := neumannZeroMeanLaplacian1DDomain a b hab
  toFun :=
    { toFun := fun v ↦
        toIntervalZeroMeanL2 hab (-deriv (deriv (neumannZeroMeanDomainRep hab v.property)))
          ((neumannZeroMeanDomainRep_isInH2ZeroMeanNeumannOn hab
            v.property).isInZeroMeanL2Interval_neg_deriv2 hab)
      map_add' := fun u v ↦ Subtype.ext <| by
        change toIntervalL2 (-deriv (deriv (neumannZeroMeanDomainRep hab (u + v).property)))
            (neumannZeroMeanDomainRep_isInH2ZeroMeanNeumannOn hab
              (u + v).property).1.isInL2Interval_deriv2.neg =
          toIntervalL2 (-deriv (deriv (neumannZeroMeanDomainRep hab u.property)))
            (neumannZeroMeanDomainRep_isInH2ZeroMeanNeumannOn hab
                u.property).1.isInL2Interval_deriv2.neg +
          toIntervalL2 (-deriv (deriv (neumannZeroMeanDomainRep hab v.property)))
            (neumannZeroMeanDomainRep_isInH2ZeroMeanNeumannOn hab
                v.property).1.isInL2Interval_deriv2.neg
        exact toIntervalL2_neg_deriv2_add hab
          (neumannZeroMeanDomainRep_isInH2ZeroMeanNeumannOn hab u.property).1
          (neumannZeroMeanDomainRep_isInH2ZeroMeanNeumannOn hab v.property).1
          (neumannZeroMeanDomainRep_isInH2ZeroMeanNeumannOn hab (u + v).property).1
          (continuousRepOnIcc_add hab _ _ _)
      map_smul' := fun c v ↦ Subtype.ext <| by
        change toIntervalL2 (-deriv (deriv (neumannZeroMeanDomainRep hab (c • v).property)))
            (neumannZeroMeanDomainRep_isInH2ZeroMeanNeumannOn hab
              (c • v).property).1.isInL2Interval_deriv2.neg =
          c • toIntervalL2 (-deriv (deriv (neumannZeroMeanDomainRep hab v.property)))
            (neumannZeroMeanDomainRep_isInH2ZeroMeanNeumannOn hab
                v.property).1.isInL2Interval_deriv2.neg
        exact toIntervalL2_neg_deriv2_smul hab c
          (neumannZeroMeanDomainRep_isInH2ZeroMeanNeumannOn hab v.property).1
          (neumannZeroMeanDomainRep_isInH2ZeroMeanNeumannOn hab (c • v).property).1
          (continuousRepOnIcc_smul hab c _ _) }

/-- Canonical continuous representative (zero-extended outside `[a, b]`) of an element
`v : (neumannZeroMeanLaplacian1D a b hab).domain`. -/
def neumannZeroMeanRep {a b : ℝ} (hab : a < b)
    (v : (neumannZeroMeanLaplacian1D a b hab).domain) : ℝ → ℂ :=
  neumannZeroMeanDomainRep hab v.property

theorem neumannZeroMeanRep_ae_eq {a b : ℝ} (hab : a < b)
    (v : (neumannZeroMeanLaplacian1D a b hab).domain) :
    (((v : intervalZeroMeanL2 a b hab) : intervalL2 a b) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioo a b)] neumannZeroMeanRep hab v :=
  continuousRepOnIcc_ae_eq hab _

theorem neumannZeroMeanRep_eqOn_of_ae_eq {a b : ℝ} (hab : a < b)
    (v : (neumannZeroMeanLaplacian1D a b hab).domain) {rep : ℝ → ℂ}
    (hrep : ContinuousOn rep (Icc a b))
    (hae : (((v : intervalZeroMeanL2 a b hab) : intervalL2 a b) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioo a b)] rep) : EqOn (neumannZeroMeanRep hab v) rep (Icc a b) :=
  continuousRepOnIcc_eqOn_of_ae_eq hab _ hrep hae

/-- `neumannZeroMeanRep hab v` satisfies `IsInH2ZeroMeanNeumannOn a b`. -/
theorem neumannZeroMeanRep_isInH2ZeroMeanNeumannOn {a b : ℝ} (hab : a < b)
    (v : (neumannZeroMeanLaplacian1D a b hab).domain) :
    IsInH2ZeroMeanNeumannOn a b (neumannZeroMeanRep hab v) :=
  neumannZeroMeanDomainRep_isInH2ZeroMeanNeumannOn hab v.property

theorem neumannZeroMeanLaplacian1D_domain (a b : ℝ) (hab : a < b) :
    (neumannZeroMeanLaplacian1D a b hab).domain = neumannZeroMeanLaplacian1DDomain a b hab := rfl

@[simp, grind =] theorem mem_neumannZeroMeanLaplacian1D_domain_iff {a b : ℝ} (hab : a < b)
    {v : intervalZeroMeanL2 a b hab} : v ∈ (neumannZeroMeanLaplacian1D a b hab).domain ↔
      ∃ rep : ℝ → ℂ, IsInH2ZeroMeanNeumannOn a b rep ∧
        ((v : intervalL2 a b) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep := Iff.rfl

/-- Exact action of `neumannZeroMeanLaplacian1D` in terms of any `IsInH2ZeroMeanNeumannOn`
representative `rep` of `v`. -/
theorem neumannZeroMeanLaplacian1D_apply_eq {a b : ℝ} (hab : a < b)
    {v : intervalZeroMeanL2 a b hab} (hv : v ∈ (neumannZeroMeanLaplacian1D a b hab).domain)
    {rep : ℝ → ℂ} (hrep : IsInH2ZeroMeanNeumannOn a b rep)
    (hae : ((v : intervalL2 a b) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep) :
    neumannZeroMeanLaplacian1D a b hab ⟨v, hv⟩ =
      toIntervalZeroMeanL2 hab (-deriv (deriv rep))
        (hrep.isInZeroMeanL2Interval_neg_deriv2 hab) := by
  apply Subtype.ext
  change toIntervalL2 (-deriv (deriv (neumannZeroMeanRep hab ⟨v, hv⟩)))
    (neumannZeroMeanRep_isInH2ZeroMeanNeumannOn hab ⟨v, hv⟩).1.isInL2Interval_deriv2.neg =
    toIntervalL2 (-deriv (deriv rep)) hrep.1.isInL2Interval_deriv2.neg
  exact toIntervalL2_congr_ae _ hrep.1.isInL2Interval_deriv2.neg
    (deriv2_ae_eq_of_eqOn_Icc
      (neumannZeroMeanRep_eqOn_of_ae_eq hab ⟨v, hv⟩ hrep.1.continuousOn hae)).neg

/-- Any `rep` satisfying `IsInH2ZeroMeanNeumannOn a b rep` embeds into
`(neumannZeroMeanLaplacian1D a b hab).domain`. -/
theorem mem_neumannZeroMeanLaplacian1D_domain_of_isInH2ZeroMeanNeumannOn {a b : ℝ} (hab : a < b)
    {rep : ℝ → ℂ} (hrep : IsInH2ZeroMeanNeumannOn a b rep) :
    toIntervalZeroMeanL2 hab rep hrep.isInZeroMeanL2Interval ∈
      (neumannZeroMeanLaplacian1D a b hab).domain :=
  ⟨rep, hrep, coeFn_toIntervalZeroMeanL2_ae hab hrep.isInZeroMeanL2Interval⟩

/-- Evaluation of `neumannZeroMeanLaplacian1D` on `toIntervalZeroMeanL2` of an
`IsInH2ZeroMeanNeumannOn` function. -/
theorem neumannZeroMeanLaplacian1D_apply_toIntervalZeroMeanL2 {a b : ℝ} (hab : a < b)
    {rep : ℝ → ℂ} (hrep : IsInH2ZeroMeanNeumannOn a b rep) :
    neumannZeroMeanLaplacian1D a b hab
        ⟨toIntervalZeroMeanL2 hab rep hrep.isInZeroMeanL2Interval,
          mem_neumannZeroMeanLaplacian1D_domain_of_isInH2ZeroMeanNeumannOn hab hrep⟩ =
      toIntervalZeroMeanL2 hab (-deriv (deriv rep)) (hrep.isInZeroMeanL2Interval_neg_deriv2 hab) :=
  neumannZeroMeanLaplacian1D_apply_eq hab _ hrep (coeFn_toIntervalZeroMeanL2_ae hab _)

/-- Almost-everywhere representative of `neumannZeroMeanLaplacian1D a b hab v` on `Ioo a b`. -/
theorem coe_neumannZeroMeanLaplacian1D_apply_ae {a b : ℝ} (hab : a < b)
    (v : (neumannZeroMeanLaplacian1D a b hab).domain) :
    (((neumannZeroMeanLaplacian1D a b hab v : intervalZeroMeanL2 a b hab) :
      intervalL2 a b) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)]
      -deriv (deriv (neumannZeroMeanRep hab v)) :=
  coeFn_toIntervalZeroMeanL2_ae hab
    ((neumannZeroMeanRep_isInH2ZeroMeanNeumannOn hab v).isInZeroMeanL2Interval_neg_deriv2 hab)

end Operators

/-! ### 4. Symmetry, Nonnegativity, Green's-Function Surjectivity, and Self-Adjointness -/

section SelfAdjointness

private lemma inner_dirichlet_pair_eq {a b : ℝ} (hab : a < b)
    (u v : (dirichletLaplacian1D a b hab).domain) :
    ⟪(u : intervalL2 a b), dirichletLaplacian1D a b hab v⟫_ℂ =
      ∫ t in a..b, star (deriv (dirichletRep hab u) t) * deriv (dirichletRep hab v) t := by
  have hu := dirichletRep_isInH2DirichletOn hab u
  have hv := dirichletRep_isInH2DirichletOn hab v
  have h1 : ⟪(u : intervalL2 a b), dirichletLaplacian1D a b hab v⟫_ℂ =
      ∫ t in a..b, (-deriv (deriv (dirichletRep hab v)) t) * star (dirichletRep hab u t) := by
    rw [intervalL2_inner_eq_intervalIntegral hab.le]
    exact intervalIntegral_congr_ae_Ioo hab.le (by
      filter_upwards [dirichletRep_ae_eq hab u, dirichletLaplacian1D_apply_ae hab v] with t h1 h2
      rw [h1, h2, Pi.neg_apply, mul_comm])
  rw [h1, integral_neg_deriv2_mul_star_of_h2Dirichlet hab hv.1 hu.isInH1ZeroInterval]
  exact intervalIntegral_congr_Ioo hab.le fun t _ ↦ mul_comm _ _

/-- Quadratic form identity for `dirichletLaplacian1D`:
`⟪u, A u⟫_ℂ = ∫ t in a..b, ‖deriv (dirichletRep hab u) t‖ ^ 2`. -/
theorem inner_dirichletLaplacian1D_eq {a b : ℝ} (hab : a < b)
    (u : (dirichletLaplacian1D a b hab).domain) :
    ⟪(u : intervalL2 a b), dirichletLaplacian1D a b hab u⟫_ℂ =
      ((∫ t in a..b, ‖deriv (dirichletRep hab u) t‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_dirichlet_pair_eq hab u u, ← intervalIntegral.integral_ofReal]
  exact intervalIntegral_congr_Ioo hab.le fun t _ ↦ by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- `dirichletLaplacian1D a b hab` is symmetric (`IsFormalAdjoint A A`). -/
theorem isFormalAdjoint_dirichletLaplacian1D (a b : ℝ) (hab : a < b) :
    (dirichletLaplacian1D a b hab).IsFormalAdjoint (dirichletLaplacian1D a b hab) := fun u v ↦ by
  rw [← inner_conj_symm (dirichletLaplacian1D a b hab u) (v : intervalL2 a b),
    inner_dirichlet_pair_eq hab v u, inner_dirichlet_pair_eq hab u v,
    starRingEnd_apply, ← intervalIntegral_conj_eq hab.le]
  exact intervalIntegral_congr_Ioo hab.le fun t _ ↦ by rw [star_mul', star_star, mul_comm]

/-- `dirichletLaplacian1D a b hab` is nonnegative (`IsNonnegative`). -/
theorem isNonnegative_dirichletLaplacian1D (a b : ℝ) (hab : a < b) :
    (dirichletLaplacian1D a b hab).IsNonnegative :=
  (LinearPMap.isNonnegative_iff _).2 fun u ↦ by
    rw [inner_dirichletLaplacian1D_eq hab u, RCLike.re_to_complex, Complex.ofReal_re]
    exact intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _

private lemma inner_neumannZeroMean_pair_eq {a b : ℝ} (hab : a < b)
    (u v : (neumannZeroMeanLaplacian1D a b hab).domain) :
    ⟪(u : intervalZeroMeanL2 a b hab), neumannZeroMeanLaplacian1D a b hab v⟫_ℂ =
      ∫ t in a..b, star (deriv (neumannZeroMeanRep hab u) t) *
        deriv (neumannZeroMeanRep hab v) t := by
  have hu := neumannZeroMeanRep_isInH2ZeroMeanNeumannOn hab u
  have hv := neumannZeroMeanRep_isInH2ZeroMeanNeumannOn hab v
  have h1 : ⟪(u : intervalZeroMeanL2 a b hab), neumannZeroMeanLaplacian1D a b hab v⟫_ℂ =
      ∫ t in a..b, (-deriv (deriv (neumannZeroMeanRep hab v)) t) *
        star (neumannZeroMeanRep hab u t) := by
    rw [intervalZeroMeanL2_inner_eq_intervalIntegral hab]
    exact intervalIntegral_congr_ae_Ioo hab.le (by
      filter_upwards [neumannZeroMeanRep_ae_eq hab u,
        coe_neumannZeroMeanLaplacian1D_apply_ae hab v] with t h1 h2
      rw [h1, h2, Pi.neg_apply, mul_comm])
  rw [h1, integral_neg_deriv2_mul_star_of_h2ZeroMeanNeumann hab hv hu.1.1]
  exact intervalIntegral_congr_Ioo hab.le fun t _ ↦ mul_comm _ _

/-- Quadratic form identity for `neumannZeroMeanLaplacian1D`:
`⟪v, A_* v⟫_ℂ = ∫ t in a..b, ‖deriv (neumannZeroMeanRep hab v) t‖ ^ 2`. -/
theorem inner_neumannZeroMeanLaplacian1D_eq {a b : ℝ} (hab : a < b)
    (v : (neumannZeroMeanLaplacian1D a b hab).domain) :
    ⟪(v : intervalZeroMeanL2 a b hab), neumannZeroMeanLaplacian1D a b hab v⟫_ℂ =
      ((∫ t in a..b, ‖deriv (neumannZeroMeanRep hab v) t‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_neumannZeroMean_pair_eq hab v v, ← intervalIntegral.integral_ofReal]
  exact intervalIntegral_congr_Ioo hab.le fun t _ ↦ by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- `neumannZeroMeanLaplacian1D a b hab` is symmetric (`IsFormalAdjoint A_* A_*`). -/
theorem isFormalAdjoint_neumannZeroMeanLaplacian1D (a b : ℝ) (hab : a < b) :
    (neumannZeroMeanLaplacian1D a b hab).IsFormalAdjoint
      (neumannZeroMeanLaplacian1D a b hab) := fun u v ↦ by
  rw [← inner_conj_symm (neumannZeroMeanLaplacian1D a b hab u) (v : intervalZeroMeanL2 a b hab),
    inner_neumannZeroMean_pair_eq hab v u, inner_neumannZeroMean_pair_eq hab u v,
    starRingEnd_apply, ← intervalIntegral_conj_eq hab.le]
  exact intervalIntegral_congr_Ioo hab.le fun t _ ↦ by rw [star_mul', star_star, mul_comm]

/-- `neumannZeroMeanLaplacian1D a b hab` is nonnegative (`IsNonnegative`). -/
theorem isNonnegative_neumannZeroMeanLaplacian1D (a b : ℝ) (hab : a < b) :
    (neumannZeroMeanLaplacian1D a b hab).IsNonnegative :=
  (LinearPMap.isNonnegative_iff _).2 fun v ↦ by
    rw [inner_neumannZeroMeanLaplacian1D_eq hab v, RCLike.re_to_complex, Complex.ofReal_re]
    exact intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _

private lemma isInH1Interval_primitive_left {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval a b f) : TauCeti.IsInH1Interval a b (fun t ↦ ∫ s in a..t, f s) ∧
      deriv (fun t ↦ ∫ s in a..t, f s) =ᵐ[volume.restrict (Ioo a b)] f := by
  have hint_uIcc : IntegrableOn f (uIcc a b) volume := by
    rw [uIcc_of_le hab.le, integrableOn_Icc_iff_integrableOn_Ioo]; exact hf.integrableOn
  have hcont : ContinuousOn (fun t ↦ ∫ s in a..t, f s) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval (a := a) (b := b) hint_uIcc
  have h1 : TauCeti.IsInH1Interval a b (fun t ↦ ∫ s in a..t, f s) :=
    TauCeti.isInH1Interval_of_integral_eq_sub hcont (TauCeti.isInL2Interval_iff.1 hf)
      fun t _ ↦ by simp only [intervalIntegral.integral_same, sub_zero]
  exact ⟨h1, (h1.ae_eq_deriv
    (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hf.integrableOn)).symm⟩

private lemma deriv_const_sub_ae_Ioo {a b : ℝ} (hab : a < b) (c : ℂ) {F f : ℝ → ℂ}
    (hF : TauCeti.IsInH1Interval a b F) (hF' : deriv F =ᵐ[volume.restrict (Ioo a b)] f) :
    deriv (fun t ↦ c - F t) =ᵐ[volume.restrict (Ioo a b)] -f := by
  filter_upwards [ae_restrict_of_ae (hF.ae_hasDerivAt hab.le) (s := Ioo a b), hF',
    ae_restrict_mem measurableSet_Ioo] with t htF htf htI
  have hI : t ∈ uIoc a b := by rw [uIoc_of_le hab.le]; exact Ioo_subset_Ioc_self htI
  have hsub := ((hasDerivAt_const t c).sub (htF hI)).deriv
  rw [zero_sub] at hsub; exact hsub.trans (congrArg Neg.neg htf)

private lemma deriv2_eq_neg_of_eqOn {a b : ℝ} {rep g f : ℝ → ℂ}
    (heqOn : EqOn (derivWithin rep (Icc a b)) g (Icc a b))
    (hg_deriv : deriv g =ᵐ[volume.restrict (Ioo a b)] -f) :
    deriv (deriv rep) =ᵐ[volume.restrict (Ioo a b)] -f := by
  have hloc : deriv (deriv rep) =ᵐ[volume.restrict (Ioo a b)] deriv g := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun t ht ↦ Filter.EventuallyEq.deriv_eq <|
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
        (derivWithin_Icc_eq_deriv_of_mem hs).symm.trans (heqOn (Ioo_subset_Icc_self hs))
  exact hloc.trans hg_deriv

private lemma integral_sub_inv_length_mul_eq_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume a b) :
    ∫ t in a..b, (f t - (((b - a)⁻¹ : ℝ) : ℂ) * ∫ s in a..b, f s) = 0 := by
  rw [intervalIntegral.integral_sub hf intervalIntegrable_const, intervalIntegral.integral_const,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (sub_pos.2 hab).ne',
    Complex.ofReal_one, one_mul, sub_self]

/-- **Green's-function surjectivity for `dirichletLaplacian1D` at `μ = 0`.** -/
theorem surjective_dirichletLaplacian1D (a b : ℝ) (hab : a < b) :
    Function.Surjective (dirichletLaplacian1D a b hab).toFun := by
  intro y
  have hy : TauCeti.IsInL2Interval a b (y : ℝ → ℂ) := intervalL2_isInL2Interval y
  obtain ⟨hF₁_h1, hF₁_deriv⟩ := isInH1Interval_primitive_left hab hy
  let c : ℂ := (((b - a)⁻¹ : ℝ) : ℂ) * ∫ t in a..b, ∫ s in a..t, (y : ℝ → ℂ) s
  let g : ℝ → ℂ := fun t ↦ c - ∫ s in a..t, (y : ℝ → ℂ) s
  have hg_h1 : TauCeti.IsInH1Interval a b g := (TauCeti.isInH1Interval_const a b c).sub hF₁_h1
  have hg_deriv := deriv_const_sub_ae_Ioo hab c hF₁_h1 hF₁_deriv
  let rep : ℝ → ℂ := fun t ↦ ∫ s in a..t, g s
  obtain ⟨hrep_h1, hrep_deriv⟩ := isInH1Interval_primitive_left hab hg_h1.isInL2Interval
  obtain ⟨hrep_h2, heqOn⟩ := isInH2IntervalOn_of_deriv_ae_eq hab hrep_h1 hg_h1 hrep_deriv.symm
  have hrep_b : rep b = 0 := by
    have h0 :=
      integral_sub_inv_length_mul_eq_zero hab (hF₁_h1.isInL2Interval.intervalIntegrable hab.le)
    simpa only [rep, g, c, intervalIntegral.integral_neg, neg_eq_zero] using by
      rw [show (fun s ↦ c - ∫ r in a..s, (y : ℝ → ℂ) r) =
          fun s ↦ -((∫ r in a..s, (y : ℝ → ℂ) r) - c) from funext fun _ ↦ by ring,
        intervalIntegral.integral_neg, h0, neg_zero]
  have hdir : IsInH2DirichletOn a b rep := ⟨hrep_h2, by simp [rep], hrep_b⟩
  refine ⟨⟨toIntervalL2 rep hrep_h1.isInL2Interval,
    mem_dirichletLaplacian1D_domain_of_isInH2DirichletOn hab hdir⟩, ?_⟩
  rw [LinearPMap.toFun_eq_coe, dirichletLaplacian1D_apply_toIntervalL2 hab hdir]
  refine Lp.ext ?_
  filter_upwards [coeFn_toIntervalL2_ae hdir.1.isInL2Interval_deriv2.neg,
    deriv2_eq_neg_of_eqOn heqOn hg_deriv] with t ht ht2
  rw [ht, Pi.neg_apply, ht2, Pi.neg_apply, neg_neg]

/-- **Green's-function surjectivity for `neumannZeroMeanLaplacian1D` at `μ = 0`.** -/
theorem surjective_neumannZeroMeanLaplacian1D (a b : ℝ) (hab : a < b) :
    Function.Surjective (neumannZeroMeanLaplacian1D a b hab).toFun := by
  intro y
  have hy : TauCeti.IsInL2Interval a b ((y : intervalL2 a b) : ℝ → ℂ) :=
    intervalL2_isInL2Interval (y : intervalL2 a b)
  have hy_mean : ∫ t in a..b, ((y : intervalL2 a b) : ℝ → ℂ) t = 0 := y.property
  obtain ⟨hF₁_h1, hF₁_deriv⟩ := isInH1Interval_primitive_left hab hy
  let g : ℝ → ℂ := fun t ↦ 0 - ∫ s in a..t, ((y : intervalL2 a b) : ℝ → ℂ) s
  have hg_h1 : TauCeti.IsInH1Interval a b g := (TauCeti.isInH1Interval_const a b 0).sub hF₁_h1
  have hg_deriv := deriv_const_sub_ae_Ioo hab 0 hF₁_h1 hF₁_deriv
  let w : ℝ → ℂ := fun t ↦ ∫ s in a..t, g s
  obtain ⟨hw_h1, hw_deriv⟩ := isInH1Interval_primitive_left hab hg_h1.isInL2Interval
  let c₀ : ℂ := (((b - a)⁻¹ : ℝ) : ℂ) * ∫ t in a..b, w t
  let rep : ℝ → ℂ := fun t ↦ w t - c₀
  have hrep_h1 : TauCeti.IsInH1Interval a b rep := hw_h1.sub (TauCeti.isInH1Interval_const a b c₀)
  have hrep_deriv : deriv rep =ᵐ[volume.restrict (Ioo a b)] g := by
    have hsub : deriv rep =ᵐ[volume.restrict (Ioo a b)] deriv w := by
      filter_upwards [ae_restrict_of_ae (hw_h1.ae_hasDerivAt hab.le) (s := Ioo a b),
        ae_restrict_mem measurableSet_Ioo] with t htw htI
      have hI : t ∈ uIoc a b := by rw [uIoc_of_le hab.le]; exact Ioo_subset_Ioc_self htI
      have hd := ((htw hI).sub (hasDerivAt_const t c₀)).deriv
      change deriv rep t = deriv w t - 0 at hd; simpa only [sub_zero] using hd
    exact hsub.trans hw_deriv
  obtain ⟨hrep_h2, heqOn⟩ := isInH2IntervalOn_of_deriv_ae_eq hab hrep_h1 hg_h1 hrep_deriv.symm
  have hrep_mean : ∫ t in a..b, rep t = 0 :=
    integral_sub_inv_length_mul_eq_zero hab (hw_h1.isInL2Interval.intervalIntegrable hab.le)
  have hneu : IsInH2ZeroMeanNeumannOn a b rep :=
    ⟨hrep_h2, hrep_mean, (heqOn ⟨le_rfl, hab.le⟩).trans (by simp [g]),
      (heqOn ⟨hab.le, le_rfl⟩).trans (by simp [g, hy_mean])⟩
  refine ⟨⟨toIntervalZeroMeanL2 hab rep hneu.isInZeroMeanL2Interval,
    mem_neumannZeroMeanLaplacian1D_domain_of_isInH2ZeroMeanNeumannOn hab hneu⟩, ?_⟩
  rw [LinearPMap.toFun_eq_coe, neumannZeroMeanLaplacian1D_apply_toIntervalZeroMeanL2 hab hneu]
  apply Subtype.ext; rw [coe_toIntervalZeroMeanL2]; refine Lp.ext ?_
  filter_upwards [coeFn_toIntervalL2_ae (hneu.isInZeroMeanL2Interval_neg_deriv2 hab).isInL2Interval,
    deriv2_eq_neg_of_eqOn heqOn hg_deriv] with t ht ht2
  rw [ht, Pi.neg_apply, ht2, Pi.neg_apply, neg_neg]

/-- **Self-adjointness of `dirichletLaplacian1D a b hab`** via
`LinearPMap.isSelfAdjoint_of_surjective_sub_smul` at `μ = 0`. -/
theorem isSelfAdjoint_dirichletLaplacian1D (a b : ℝ) (hab : a < b) :
    IsSelfAdjoint (dirichletLaplacian1D a b hab) :=
  LinearPMap.isSelfAdjoint_of_surjective_sub_smul (isFormalAdjoint_dirichletLaplacian1D a b hab)
    (μ := 0) fun y ↦ let ⟨x, hx⟩ := surjective_dirichletLaplacian1D a b hab y
      ⟨x, by simpa using (hx : dirichletLaplacian1D a b hab x = y)⟩

/-- `dirichletLaplacian1D a b hab` has dense domain in `intervalL2 a b`. -/
theorem dense_dirichletLaplacian1D_domain (a b : ℝ) (hab : a < b) :
    Dense ((dirichletLaplacian1D a b hab).domain : Set (intervalL2 a b)) :=
  (isSelfAdjoint_dirichletLaplacian1D a b hab).dense_domain

/-- `dirichletLaplacian1D a b hab` is a closed unbounded operator. -/
theorem isClosed_dirichletLaplacian1D (a b : ℝ) (hab : a < b) :
    (dirichletLaplacian1D a b hab).IsClosed := (isSelfAdjoint_dirichletLaplacian1D a b hab).isClosed

/-- **Self-adjointness of `neumannZeroMeanLaplacian1D a b hab`** via
`LinearPMap.isSelfAdjoint_of_surjective_sub_smul` at `μ = 0`. -/
theorem isSelfAdjoint_neumannZeroMeanLaplacian1D (a b : ℝ) (hab : a < b) :
    IsSelfAdjoint (neumannZeroMeanLaplacian1D a b hab) :=
  LinearPMap.isSelfAdjoint_of_surjective_sub_smul
    (isFormalAdjoint_neumannZeroMeanLaplacian1D a b hab) (μ := 0) fun y ↦
      let ⟨x, hx⟩ := surjective_neumannZeroMeanLaplacian1D a b hab y
      ⟨x, by simpa using (hx : neumannZeroMeanLaplacian1D a b hab x = y)⟩

/-- `neumannZeroMeanLaplacian1D a b hab` has dense domain in `intervalZeroMeanL2 a b hab`. -/
theorem dense_neumannZeroMeanLaplacian1D_domain (a b : ℝ) (hab : a < b) :
    Dense ((neumannZeroMeanLaplacian1D a b hab).domain : Set (intervalZeroMeanL2 a b hab)) :=
  (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab).dense_domain

/-- `neumannZeroMeanLaplacian1D a b hab` is a closed unbounded operator. -/
theorem isClosed_neumannZeroMeanLaplacian1D (a b : ℝ) (hab : a < b) :
    (neumannZeroMeanLaplacian1D a b hab).IsClosed :=
  (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab).isClosed

private lemma norm_integral_mul_le_intervalL2 {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval a b f) (hg : TauCeti.IsInL2Interval a b g) :
    ‖∫ t in a..b, f t * g t‖ ≤
      Real.sqrt (∫ t in a..b, ‖f t‖ ^ 2) * Real.sqrt (∫ t in a..b, ‖g t‖ ^ 2) := by
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (toIntervalL2 _ hf.star) (toIntervalL2 _ hg)
  rw [toIntervalL2_inner hab hf.star hg] at h1; simp only [star_star] at h1
  have hn1 : ‖toIntervalL2 _ hf.star‖ = Real.sqrt (∫ t in a..b, ‖f t‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), toIntervalL2_norm_sq hab]; simp only [norm_star]
  have hn2 : ‖toIntervalL2 _ hg‖ = Real.sqrt (∫ t in a..b, ‖g t‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), toIntervalL2_norm_sq hab]
  rwa [hn1, hn2] at h1

private lemma integral_norm_sq_le_sq_length_mul_of_le_integral_norm {a b : ℝ} (hab : a < b)
    {u : ℝ → ℂ} (hu1 : TauCeti.IsInH1Interval a b u)
    (hpt : ∀ t ∈ Icc a b, ‖u t‖ ≤ ∫ s in a..b, ‖deriv u s‖) :
    ∫ t in a..b, ‖u t‖ ^ 2 ≤ (b - a) ^ 2 * ∫ t in a..b, ‖deriv u t‖ ^ 2 := by
  have hcs := norm_integral_mul_le_intervalL2 hab.le
    (TauCeti.isInL2Interval_of_continuousOn (w := fun _ : ℝ ↦ (1 : ℂ)) continuousOn_const)
    (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.2
      ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable
        hu1.memLp_deriv.aestronglyMeasurable.norm,
        by simpa only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using
          (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
            (TauCeti.isInL2Interval_iff.2 hu1.memLp_deriv)).2⟩)
  simp only [one_mul, norm_one, one_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
  rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ norm_nonneg _)] at hcs
  have hnn : 0 ≤ ∫ s in a..b, ‖deriv u s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hsq : ∀ t ∈ Icc a b, ‖u t‖ ^ 2 ≤ (b - a) * ∫ s in a..b, ‖deriv u s‖ ^ 2 := fun t ht ↦ by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) ((hpt t ht).trans hcs) 2
    rwa [mul_pow, Real.sq_sqrt (sub_pos.2 hab).le, Real.sq_sqrt hnn] at h2
  have hmono := intervalIntegral.integral_mono_on hab.le
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1 hu1.isInL2Interval).2)
    intervalIntegrable_const hsq
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith [show (b - a) * ((b - a) * ∫ t in a..b, ‖deriv u t‖ ^ 2) =
    (b - a) ^ 2 * ∫ t in a..b, ‖deriv u t‖ ^ 2 from by ring]

private lemma zero_mem_resolventSet_of_poincare {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {a b : ℝ} (hab : a < b)
    (hpoinc : ∀ x : A.domain, ‖(x : H)‖ ^ 2 ≤ (b - a) ^ 2 * (RCLike.re ⟪(x : H), A x⟫_ℂ)) :
    (0 : ℂ) ∈ A.continuousResolventSet := by
  have hba : 0 < b - a := sub_pos.2 hab
  refine hA.mem_continuousResolventSet_of_norm_le (by positivity : 0 < ((b - a) ^ 2)⁻¹) fun x ↦ ?_
  rw [zero_smul, zero_sub, norm_neg]
  have hcs : RCLike.re ⟪(x : H), A x⟫_ℂ ≤ ‖(x : H)‖ * ‖A x‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hmul : ‖(x : H)‖ ^ 2 ≤ (b - a) ^ 2 * (‖(x : H)‖ * ‖A x‖) :=
    (hpoinc x).trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
  by_cases hx0 : ‖(x : H)‖ = 0
  · rw [hx0, mul_zero]; exact norm_nonneg _
  · have hxpos : 0 < ‖(x : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
    have h1 : ‖(x : H)‖ ≤ (b - a) ^ 2 * ‖A x‖ := by nlinarith
    exact (inv_mul_le_iff₀ (pow_pos hba 2)).2 h1

/-- `(0 : ℂ)` lies in the resolvent set of `dirichletLaplacian1D a b hab`. -/
theorem zero_mem_resolventSet_dirichletLaplacian1D (a b : ℝ) (hab : a < b) :
    (0 : ℂ) ∈ (dirichletLaplacian1D a b hab).continuousResolventSet := by
  refine zero_mem_resolventSet_of_poincare
    (isSelfAdjoint_dirichletLaplacian1D a b hab) hab fun u ↦ ?_
  have hu := dirichletRep_isInH2DirichletOn hab u
  have hnorm : ‖(u : intervalL2 a b)‖ ^ 2 = ∫ t in a..b, ‖dirichletRep hab u t‖ ^ 2 := by
    rw [intervalL2_norm_sq_eq_intervalIntegral hab.le]
    exact intervalIntegral_congr_ae_Ioo hab.le
      ((dirichletRep_ae_eq hab u).mono fun t ht ↦ by dsimp only; rw [ht])
  have hinner : RCLike.re ⟪(u : intervalL2 a b), dirichletLaplacian1D a b hab u⟫_ℂ =
      ∫ t in a..b, ‖deriv (dirichletRep hab u) t‖ ^ 2 := by
    rw [inner_dirichletLaplacian1D_eq hab u, RCLike.re_to_complex, Complex.ofReal_re]
  rw [hnorm, hinner]
  refine integral_norm_sq_le_sq_length_mul_of_le_integral_norm hab hu.1.1 fun t ht ↦ ?_
  have hftc := hu.1.1.integral_deriv_eq_sub ⟨le_rfl, hab.le⟩ ht
  rw [hu.left_eq_zero, sub_zero] at hftc; rw [← hftc]
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hab.le]
  exact setIntegral_mono_set (hu.1.1.intervalIntegrable_deriv hab.le).norm.1
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ hs ↦ Ioc_subset_Ioc_right ht.2 hs)

/-- `(0 : ℂ)` lies in the resolvent set of `neumannZeroMeanLaplacian1D a b hab`. -/
theorem zero_mem_resolventSet_neumannZeroMeanLaplacian1D (a b : ℝ) (hab : a < b) :
    (0 : ℂ) ∈ (neumannZeroMeanLaplacian1D a b hab).continuousResolventSet := by
  have hba : 0 < b - a := sub_pos.2 hab
  refine zero_mem_resolventSet_of_poincare
    (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab) hab fun v ↦ ?_
  have hv := neumannZeroMeanRep_isInH2ZeroMeanNeumannOn hab v
  have hnorm : ‖(v : intervalZeroMeanL2 a b hab)‖ ^ 2 =
      ∫ t in a..b, ‖neumannZeroMeanRep hab v t‖ ^ 2 := by
    change ‖((v : intervalZeroMeanL2 a b hab) : intervalL2 a b)‖ ^ 2 = _
    rw [intervalL2_norm_sq_eq_intervalIntegral hab.le]
    exact intervalIntegral_congr_ae_Ioo hab.le
      ((neumannZeroMeanRep_ae_eq hab v).mono fun t ht ↦ by dsimp only; rw [ht])
  have hinner :
      RCLike.re ⟪(v : intervalZeroMeanL2 a b hab), neumannZeroMeanLaplacian1D a b hab v⟫_ℂ =
      ∫ t in a..b, ‖deriv (neumannZeroMeanRep hab v) t‖ ^ 2 := by
    rw [inner_neumannZeroMeanLaplacian1D_eq hab v, RCLike.re_to_complex, Complex.ofReal_re]
  rw [hnorm, hinner]
  refine integral_norm_sq_le_sq_length_mul_of_le_integral_norm hab hv.1.1 fun t ht ↦ ?_
  have hint_d := (hv.1.1.intervalIntegrable_deriv hab.le).norm
  have hdiff : ∀ s ∈ Icc a b, ‖neumannZeroMeanRep hab v t - neumannZeroMeanRep hab v s‖ ≤
      ∫ r in a..b, ‖deriv (neumannZeroMeanRep hab v) r‖ := fun s hs ↦ by
    rw [← hv.1.1.integral_deriv_eq_sub hs ht]
    rcases le_total s t with hst | hts
    · refine (intervalIntegral.norm_integral_le_integral_norm hst).trans ?_
      rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hab.le]
      exact setIntegral_mono_set hint_d.1 (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ hr ↦ ⟨hs.1.trans_lt hr.1, hr.2.trans ht.2⟩)
    · rw [← norm_neg, ← intervalIntegral.integral_symm]
      refine (intervalIntegral.norm_integral_le_integral_norm hts).trans ?_
      rw [intervalIntegral.integral_of_le hts, intervalIntegral.integral_of_le hab.le]
      exact setIntegral_mono_set hint_d.1 (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ hr ↦ ⟨ht.1.trans_lt hr.1, hr.2.trans hs.2⟩)
  have hv_id : (((b - a : ℝ) : ℂ)) * neumannZeroMeanRep hab v t =
      ∫ s in a..b, (neumannZeroMeanRep hab v t - neumannZeroMeanRep hab v s) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hv.1.1.isInL2Interval.intervalIntegrable hab.le),
      hv.2.1, sub_zero, intervalIntegral.integral_const, Complex.real_smul]
  have h1 : (b - a) * ‖neumannZeroMeanRep hab v t‖ =
      ‖∫ s in a..b, (neumannZeroMeanRep hab v t - neumannZeroMeanRep hab v s)‖ := by
    rw [← hv_id, norm_mul, Complex.norm_real, Real.norm_of_nonneg hba.le]
  have h2 := (intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab.le (f := fun s ↦
    neumannZeroMeanRep hab v t - neumannZeroMeanRep hab v s)).trans <|
    intervalIntegral.integral_mono_on hab.le
      ((intervalIntegrable_const (c := neumannZeroMeanRep hab v t)).sub
        (hv.1.1.isInL2Interval.intervalIntegrable hab.le)).norm intervalIntegrable_const hdiff
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  exact le_of_mul_le_mul_left (h1 ▸ h2) hba

end SelfAdjointness

/-! ### 5. Concrete Domain and Action Witnesses -/

section Witnesses

/-- `TauCeti.intervalArch a b` belongs to `IsInH2DirichletOn a b` whenever `a < b`. -/
theorem isInH2DirichletOn_intervalArch {a b : ℝ} (hab : a < b) :
    IsInH2DirichletOn a b (TauCeti.intervalArch a b) := by
  refine ⟨isInH2IntervalOn_of_contDiff hab ?_, by simp, by simp⟩
  rw [show TauCeti.intervalArch a b = fun t : ℝ ↦ (((t - a) * (b - t) : ℝ) : ℂ) from
    funext fun t ↦ TauCeti.intervalArch_apply a b t]
  exact Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ 2 fun t : ℝ ↦ (t - a) * (b - t) by fun_prop)

/-- Positive domain and action witness for `dirichletLaplacian1D`: the quadratic arch
`(t - a) * (b - t)` lies in `(dirichletLaplacian1D a b hab).domain` and maps to constant `2`. -/
theorem dirichletLaplacian1D_intervalArch {a b : ℝ} (hab : a < b) :
    ∃ (u : (dirichletLaplacian1D a b hab).domain),
      ((u : intervalL2 a b) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] TauCeti.intervalArch a b ∧
      dirichletLaplacian1D a b hab u = toIntervalL2 (fun _ ↦ (2 : ℂ))
        (TauCeti.isInL2Interval_of_continuousOn continuousOn_const) := by
  have harch := isInH2DirichletOn_intervalArch hab
  refine ⟨⟨toIntervalL2 (TauCeti.intervalArch a b) harch.1.1.isInL2Interval,
    mem_dirichletLaplacian1D_domain_of_isInH2DirichletOn hab harch⟩,
    coeFn_toIntervalL2_ae harch.1.1.isInL2Interval, ?_⟩
  rw [dirichletLaplacian1D_apply_toIntervalL2 hab harch]
  refine toIntervalL2_congr_ae harch.1.isInL2Interval_deriv2.neg _ ?_
  have hd : deriv (TauCeti.intervalArch a b) = fun s : ℝ ↦ (((a + b - 2 * s : ℝ) : ℂ)) := funext
    fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s - a) * (b - s)) (a + b - 2 * t) t := by
        convert ((hasDerivAt_id' t).sub_const a).fun_mul ((hasDerivAt_id' t).const_sub b) using 1
        ring
      rw [show TauCeti.intervalArch a b = fun s : ℝ ↦ (((s - a) * (b - s) : ℝ) : ℂ) from
        funext fun s ↦ TauCeti.intervalArch_apply a b s]
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).deriv
  refine Eventually.of_forall fun t ↦ ?_
  have h2 : HasDerivAt (fun s : ℝ ↦ a + b - 2 * s) (-2 : ℝ) t := by
    convert (hasDerivAt_const t (a + b)).sub ((hasDerivAt_id' t).const_mul (2 : ℝ)) using 1; ring
  rw [Pi.neg_apply, hd]
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg,
    Complex.ofReal_ofNat, neg_neg] using congrArg Neg.neg
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h2).deriv

/-- Negative domain witness: the constant function `1` in `intervalL2 a b` does not lie in
`(dirichletLaplacian1D a b hab).domain`. -/
theorem const_one_notMem_dirichletLaplacian1D_domain {a b : ℝ} (hab : a < b) :
    toIntervalL2 (fun _ ↦ (1 : ℂ)) (TauCeti.isInL2Interval_of_continuousOn continuousOn_const) ∉
      (dirichletLaplacian1D a b hab).domain := by
  rw [mem_dirichletLaplacian1D_domain_iff]; rintro ⟨rep, hrep, hae⟩
  have heq : EqOn rep (fun _ : ℝ ↦ (1 : ℂ)) (Icc a b) := eqOn_Icc_of_ae_eq_Ioo hab
    hrep.1.continuousOn continuousOn_const ((coeFn_toIntervalL2_ae _).symm.trans hae).symm
  have h1 : rep a = 1 := heq ⟨le_rfl, hab.le⟩
  rw [hrep.left_eq_zero] at h1; exact zero_ne_one h1

end Witnesses

end IntervalLaplacian
