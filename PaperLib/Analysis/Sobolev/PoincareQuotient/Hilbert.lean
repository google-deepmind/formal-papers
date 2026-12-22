module

public import PaperLib.Analysis.Sobolev.PoincareQuotient.Basic
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Zero-Mean Splitting, `H¹(Ω)` Orthogonality, and Neumann Lax–Milgram Theory

On an open set `Ω ⊆ E` with finite Haar measure `μ(Ω) < ∞`, the topological direct sum
`W^{1,p}(Ω, μ) = ℝ ⊕ W^{1,p}_0̄(Ω, μ)` yields canonical continuous linear equivalences
`quotientEquivZeroMean`, `equivProdZeroMean`, `constSubmoduleEquiv`, and
`equivRealProdZeroMean` separating every function into its domain average and zero-mean part.

At `p = 2` (`H¹(Ω, μ)`), `constSubmodule` and `zeroMeanSubmodule` are exact orthogonal
complements, making `quotientEquivZeroMeanₗᵢ : H¹(Ω, μ) ⧸ ℝ ≃ₗᵢ[ℝ] H¹_0̄(Ω, μ)` a linear
isometry equivalence and relating orthogonal projection to domain averaging. On both the zero-mean
subspace and the quotient modulo constants, coercivity of the Neumann Dirichlet form yields the
Lax–Milgram weak-Laplacian isomorphisms `zeroMeanNeumannCLE` and `quotientNeumannCLE`,
together with the Fredholm compatibility characterization `T (W1p.const 1) = 0`.

## Main declarations

- `Sobolev.PoincareQuotient.quotientEquivZeroMean`,
  `Sobolev.PoincareQuotient.equivProdZeroMean`, `Sobolev.PoincareQuotient.constSubmoduleEquiv`,
  `Sobolev.PoincareQuotient.equivRealProdZeroMean`: continuous linear splitting of `W^{1,p}(Ω, μ)`
  (`1 ≤ p ≤ ∞`) into constants and zero-mean functions.
- `Sobolev.PoincareQuotient.inner_eq_setIntegral`,
  `Sobolev.PoincareQuotient.inner_const_eq_mul_setIntegral`,
  `Sobolev.PoincareQuotient.norm_const_two`,
  `Sobolev.PoincareQuotient.orthogonal_constSubmodule_eq_zeroMeanSubmodule`,
  `Sobolev.PoincareQuotient.starProjection_constSubmodule_eq`,
  `Sobolev.PoincareQuotient.starProjection_zeroMeanSubmodule_eq`,
  `Sobolev.PoincareQuotient.norm_sq_eq_const_add_zeroMean`,
  `Sobolev.PoincareQuotient.norm_sq_eq_mean_sq_add_zeroMean`: orthogonal decomposition of
  `H¹(Ω, μ)`.
- `Sobolev.PoincareQuotient.quotientEquivZeroMeanₗᵢ`,
  `Sobolev.PoincareQuotient.norm_mk_eq_norm_sub_mean`: isometric identification of
  `H¹(Ω, μ) ⧸ ℝ` with zero-mean functions.
- `Sobolev.PoincareQuotient.zeroMeanDirichletForm`,
  `Sobolev.PoincareQuotient.quotientDirichletForm`,
  `Sobolev.PoincareQuotient.zeroMeanNeumannCLE`, `Sobolev.PoincareQuotient.quotientNeumannCLE`,
  `Sobolev.PoincareQuotient.exists_neumann_weakSolution_iff`,
  `Sobolev.PoincareQuotient.existsUnique_neumann_weakSolution_zeroMean`,
  `Sobolev.PoincareQuotient.existsUnique_neumann_weakSolution_of_mean_eq`: coercivity criteria,
  Lax–Milgram Neumann Laplacian equivalences, and compatibility condition `T 1 = 0`.

## References

* Natasha S. Sharma, Giordano Tierra, *Unconditionally Energy Stable Second Order Numerical
  Scheme for a Microemulsion model*, arXiv:2503.23516 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace Sobolev.PoincareQuotient

section GeneralSplitting

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [IsFiniteMeasure (mu.restrict (Omega : Set E))]

/-- Canonical continuous linear equivalence `W^{1,p}(Ω, μ) ⧸ ℝ ≃L[ℝ] W^{1,p}_0̄(Ω, μ)`
identification with zero-mean Sobolev functions whenever `0 < μ(Ω) < ∞`. -/
def quotientEquivZeroMean (hOmega : mu (Omega : Set E) ≠ 0) :
    (W1p mu Omega p ⧸ constSubmodule mu Omega p) ≃L[ℝ]
      zeroMeanSubmodule mu Omega p :=
  (constSubmodule mu Omega p).quotientEquivOfIsTopCompl
    (zeroMeanSubmodule mu Omega p)
    (isTopCompl_constSubmodule_zeroMeanSubmodule hOmega)

/-- Explicit `quotientEquivOfIsTopCompl` formula for `quotientEquivZeroMean`. -/
theorem quotientEquivZeroMean_def (hOmega : mu (Omega : Set E) ≠ 0) :
    quotientEquivZeroMean (mu := mu) (Omega := Omega) (p := p) hOmega =
      (constSubmodule mu Omega p).quotientEquivOfIsTopCompl
        (zeroMeanSubmodule mu Omega p)
        (isTopCompl_constSubmodule_zeroMeanSubmodule hOmega) :=
  rfl

/-- Inverse evaluation formula `quotientEquivZeroMean.symm w = [w]`. -/
@[simp, grind =]
theorem quotientEquivZeroMean_symm_apply (hOmega : mu (Omega : Set E) ≠ 0)
    (w : zeroMeanSubmodule mu Omega p) :
    (quotientEquivZeroMean hOmega).symm w = Submodule.Quotient.mk (w : W1p mu Omega p) := by
  rw [quotientEquivZeroMean_def, Submodule.quotientEquivOfIsTopCompl_symm_apply]
  rfl

/-- Evaluation formula `quotientEquivZeroMean [u] = u - W1p.const (meanL u)`. -/
@[simp, grind =]
theorem quotientEquivZeroMean_mk (hOmega : mu (Omega : Set E) ≠ 0) (u : W1p mu Omega p) :
    quotientEquivZeroMean hOmega (Submodule.Quotient.mk u) =
      ⟨u - W1p.const (meanL u), sub_const_mean_mem_zeroMeanSubmodule hOmega u⟩ := by
  rw [← (quotientEquivZeroMean hOmega).eq_symm_apply, quotientEquivZeroMean_symm_apply,
    eq_comm, Submodule.Quotient.eq]
  change (u - W1p.const (meanL u)) - u ∈ constSubmodule mu Omega p
  rw [show (u - W1p.const (meanL u)) - u = W1p.const (-meanL u) by
    rw [const_neg]
    abel]
  exact const_mem_constSubmodule _

/-- Continuous linear direct sum equivalence between `(constSubmodule × zeroMeanSubmodule)`
and `W^{1,p}(Ω, μ)` whenever `0 < μ(Ω) < ∞`. -/
def equivProdZeroMean (hOmega : mu (Omega : Set E) ≠ 0) :
    (constSubmodule mu Omega p × zeroMeanSubmodule mu Omega p) ≃L[ℝ]
      W1p mu Omega p :=
  (constSubmodule mu Omega p).prodEquivOfIsTopCompl
    (zeroMeanSubmodule mu Omega p)
    (isTopCompl_constSubmodule_zeroMeanSubmodule hOmega)

/-- Explicit `prodEquivOfIsTopCompl` formula for `equivProdZeroMean`. -/
theorem equivProdZeroMean_def (hOmega : mu (Omega : Set E) ≠ 0) :
    equivProdZeroMean (mu := mu) (Omega := Omega) (p := p) hOmega =
      (constSubmodule mu Omega p).prodEquivOfIsTopCompl
        (zeroMeanSubmodule mu Omega p)
        (isTopCompl_constSubmodule_zeroMeanSubmodule hOmega) :=
  rfl

/-- Forward evaluation formula `equivProdZeroMean (c, w) = c + w`. -/
@[simp, grind =]
theorem equivProdZeroMean_apply (hOmega : mu (Omega : Set E) ≠ 0)
    (pw : constSubmodule mu Omega p × zeroMeanSubmodule mu Omega p) :
    equivProdZeroMean hOmega pw = (pw.1 : W1p mu Omega p) + pw.2 :=
  rfl

/-- Inverse evaluation formula `equivProdZeroMean.symm u = (mean u, u - mean u)`. -/
@[simp, grind =]
theorem equivProdZeroMean_symm_apply (hOmega : mu (Omega : Set E) ≠ 0)
    (u : W1p mu Omega p) :
    (equivProdZeroMean hOmega).symm u =
      (⟨W1p.const (meanL u), const_mem_constSubmodule _⟩,
        ⟨u - W1p.const (meanL u), sub_const_mean_mem_zeroMeanSubmodule hOmega u⟩) := by
  refine (equivProdZeroMean hOmega).symm_apply_eq.mpr ?_
  rw [equivProdZeroMean_apply]
  dsimp only
  rw [sub_eq_add_neg, add_left_comm, add_neg_cancel, add_zero]

/-- Continuous linear equivalence between `ℝ` and `constSubmodule mu Omega p` when
`0 < μ(Ω) < ∞`. -/
def constSubmoduleEquiv (hOmega : mu (Omega : Set E) ≠ 0) :
    ℝ ≃L[ℝ] constSubmodule mu Omega p where
  toFun c := ⟨W1p.const c, const_mem_constSubmodule c⟩
  invFun v := meanL (v : W1p mu Omega p)
  map_add' a b := Subtype.ext (const_add a b)
  map_smul' a b := Subtype.ext (by
    dsimp only
    rw [RingHom.id_apply, Submodule.coe_smul, smul_eq_mul, const_smul])
  left_inv c := meanL_const hOmega c
  right_inv v := by
    obtain ⟨c, hc⟩ := (mem_constSubmodule_iff (v : W1p mu Omega p)).mp v.property
    ext1
    dsimp only
    rw [← hc, meanL_const hOmega]
  continuous_toFun := ((constL (mu := mu) (Omega := Omega) (p := p)).codRestrict
    (constSubmodule mu Omega p) const_mem_constSubmodule).continuous
  continuous_invFun := ((meanL (mu := mu) (Omega := Omega) (p := p)).comp
    (constSubmodule mu Omega p).subtypeL).continuous

/-- Explicit codomain-restricted formula for `constSubmoduleEquiv`. -/
theorem constSubmoduleEquiv_def (hOmega : mu (Omega : Set E) ≠ 0) :
    (constSubmoduleEquiv (mu := mu) (Omega := Omega) (p := p) hOmega :
        ℝ → constSubmodule mu Omega p) =
      fun c ↦ ⟨W1p.const c, const_mem_constSubmodule c⟩ :=
  rfl

/-- Forward evaluation formula `constSubmoduleEquiv hOmega c = W1p.const c` inside `W^{1,p}`.
-/
@[simp, grind =]
theorem constSubmoduleEquiv_apply (hOmega : mu (Omega : Set E) ≠ 0) (c : ℝ) :
    ((constSubmoduleEquiv (mu := mu) (Omega := Omega) (p := p) hOmega c :
        constSubmodule mu Omega p) : W1p mu Omega p) = W1p.const c :=
  rfl

/-- Inverse evaluation formula `constSubmoduleEquiv.symm v = meanL v`. -/
@[simp, grind =]
theorem constSubmoduleEquiv_symm_apply (hOmega : mu (Omega : Set E) ≠ 0)
    (v : constSubmodule mu Omega p) :
    (constSubmoduleEquiv hOmega).symm v = meanL (v : W1p mu Omega p) :=
  rfl

/-- Continuous linear direct sum equivalence `ℝ × zeroMeanSubmodule mu Omega p ≃L[ℝ] W1p`
whenever `0 < μ(Ω) < ∞`. -/
def equivRealProdZeroMean (hOmega : mu (Omega : Set E) ≠ 0) :
    (ℝ × zeroMeanSubmodule mu Omega p) ≃L[ℝ] W1p mu Omega p :=
  ((constSubmoduleEquiv (mu := mu) (Omega := Omega) (p := p) hOmega).prodCongr
    (ContinuousLinearEquiv.refl ℝ (zeroMeanSubmodule mu Omega p))).trans
    (equivProdZeroMean hOmega)

/-- Explicit composition formula for `equivRealProdZeroMean`. -/
theorem equivRealProdZeroMean_def (hOmega : mu (Omega : Set E) ≠ 0) :
    equivRealProdZeroMean (mu := mu) (Omega := Omega) (p := p) hOmega =
      ((constSubmoduleEquiv (mu := mu) (Omega := Omega) (p := p) hOmega).prodCongr
        (ContinuousLinearEquiv.refl ℝ (zeroMeanSubmodule mu Omega p))).trans
        (equivProdZeroMean hOmega) :=
  rfl

/-- Forward evaluation `equivRealProdZeroMean hOmega (c, w) = W1p.const c + w`. -/
@[simp, grind =]
theorem equivRealProdZeroMean_apply (hOmega : mu (Omega : Set E) ≠ 0)
    (cw : ℝ × zeroMeanSubmodule mu Omega p) :
    equivRealProdZeroMean hOmega cw = W1p.const cw.1 + (cw.2 : W1p mu Omega p) := by
  simp only [equivRealProdZeroMean_def, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply,
    equivProdZeroMean_apply, constSubmoduleEquiv_apply]

/-- Inverse evaluation `equivRealProdZeroMean.symm u = (mean u, u - mean u)`. -/
@[simp, grind =]
theorem equivRealProdZeroMean_symm_apply (hOmega : mu (Omega : Set E) ≠ 0)
    (u : W1p mu Omega p) :
    (equivRealProdZeroMean hOmega).symm u =
      (meanL u,
        ⟨u - W1p.const (meanL u), sub_const_mean_mem_zeroMeanSubmodule hOmega u⟩) := by
  refine (equivRealProdZeroMean hOmega).symm_apply_eq.mpr ?_
  rw [equivRealProdZeroMean_apply]
  dsimp only
  rw [sub_eq_add_neg, add_left_comm, add_neg_cancel, add_zero]

end GeneralSplitting

section HilbertOrthogonal

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}

/-- Explicit integral formula for the Hilbert inner product on `H¹(Ω, μ) = W^{1,2}(Ω, μ)`. -/
theorem inner_eq_setIntegral (u v : W1p mu Omega 2) :
    ⟪u, v⟫_ℝ =
      (∫ x in (Omega : Set E), W1p.value u x * W1p.value v x ∂mu) +
        ∫ x in (Omega : Set E), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂mu := by
  rw [W1p.inner_eq_inner_value_add_inner_gradient, W1p.inner_value_eq_setIntegral, L2.inner_def]

variable [IsFiniteMeasure (mu.restrict (Omega : Set E))]

/-- Inner product of a constant function `W1p.const c` with `u ∈ H¹(Ω, μ)`. -/
theorem inner_const_eq_mul_setIntegral [FiniteDimensional ℝ E] (c : ℝ) (u : W1p mu Omega 2) :
    ⟪(W1p.const c : W1p mu Omega 2), u⟫_ℝ =
      c * ∫ x in (Omega : Set E), W1p.value u x ∂mu := by
  rw [inner_eq_setIntegral, ← L2.inner_def, W1p.gradient_const, inner_zero_left, add_zero,
    ← integral_const_mul, W1p.value_const]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 (mu.restrict Omega) c] with x hx
  rw [hx, Function.const_apply]

variable [FiniteDimensional ℝ E]

/-- `zeroMeanSubmodule mu Omega p` is a complete normed space. -/
instance instCompleteSpaceZeroMeanSubmodule {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    CompleteSpace (zeroMeanSubmodule mu Omega p) :=
  instIsClosedZeroMeanSubmodule.completeSpace_coe

/-- `constSubmodule mu Omega p` is a complete normed space. -/
instance instCompleteSpaceConstSubmodule {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    CompleteSpace (constSubmodule mu Omega p) :=
  instIsClosedConstSubmodule.completeSpace_coe

/-- Exact `H¹` norm of a constant function `W1p.const c : W^{1,2}(Ω, μ)`. -/
theorem norm_const_two (c : ℝ) :
    ‖(W1p.const c : W1p mu Omega 2)‖ = |c| * Real.sqrt (mu.real (Omega : Set E)) := by
  rw [norm_const,
    Lp.norm_const' (μ := mu.restrict (Omega : Set E)) (p := 2) (c := c)
      (by norm_num) (by norm_num),
    Real.norm_eq_abs, measureReal_restrict_apply_univ]
  have hpow : (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [hpow, Real.sqrt_eq_rpow]

/-- In `H¹(Ω, μ)` (`0 < μ(Ω) < ∞`), the orthogonal complement of `constSubmodule` equals
`zeroMeanSubmodule`. -/
theorem orthogonal_constSubmodule_eq_zeroMeanSubmodule (hOmega : mu (Omega : Set E) ≠ 0) :
    (constSubmodule mu Omega 2)ᗮ = zeroMeanSubmodule mu Omega 2 := by
  ext u
  rw [Submodule.mem_orthogonal, mem_zeroMeanSubmodule_iff_setIntegral_eq_zero hOmega]
  constructor
  · intro hu
    have h1 := hu (W1p.const 1) (const_mem_constSubmodule 1)
    rwa [inner_const_eq_mul_setIntegral, one_mul] at h1
  · intro hu v hv
    obtain ⟨c, rfl⟩ := (mem_constSubmodule_iff v).mp hv
    rw [inner_const_eq_mul_setIntegral, hu, mul_zero]

/-- Orthogonal projection onto `constSubmodule mu Omega 2` is the domain average. -/
@[simp]
theorem starProjection_constSubmodule_eq (hOmega : mu (Omega : Set E) ≠ 0)
    (u : W1p mu Omega 2) :
    (constSubmodule mu Omega 2).starProjection u = W1p.const (meanL u) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (const_mem_constSubmodule _) ?_
  rw [orthogonal_constSubmodule_eq_zeroMeanSubmodule hOmega]
  exact sub_const_mean_mem_zeroMeanSubmodule hOmega u

/-- Orthogonal projection onto `zeroMeanSubmodule mu Omega 2` subtracts the domain mean. -/
@[simp]
theorem starProjection_zeroMeanSubmodule_eq (hOmega : mu (Omega : Set E) ≠ 0)
    (u : W1p mu Omega 2) :
    (zeroMeanSubmodule mu Omega 2).starProjection u = u - W1p.const (meanL u) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (sub_const_mean_mem_zeroMeanSubmodule hOmega u) ?_
  have horth : (zeroMeanSubmodule mu Omega 2)ᗮ = constSubmodule mu Omega 2 := by
    rw [← orthogonal_constSubmodule_eq_zeroMeanSubmodule hOmega,
      Submodule.orthogonal_orthogonal]
  rw [horth, sub_sub_cancel]
  exact const_mem_constSubmodule _

/-- Pythagorean `H¹` norm decomposition `‖u‖² = ‖W1p.const (mean u)‖² + ‖u - W1p.const (mean u)‖²`.
-/
theorem norm_sq_eq_const_add_zeroMean (hOmega : mu (Omega : Set E) ≠ 0)
    (u : W1p mu Omega 2) :
    ‖u‖ ^ 2 =
      ‖(W1p.const (meanL u) : W1p mu Omega 2)‖ ^ 2 + ‖u - W1p.const (meanL u)‖ ^ 2 := by
  have hpyth := (constSubmodule mu Omega 2).norm_sq_eq_add_norm_sq_starProjection u
  rw [starProjection_constSubmodule_eq hOmega,
    (constSubmodule mu Omega 2).starProjection_orthogonal_val,
    starProjection_constSubmodule_eq hOmega] at hpyth
  exact hpyth

/-- Quantitative Pythagorean `H¹` norm identity in terms of `(meanL u)²` and zero-mean norm. -/
theorem norm_sq_eq_mean_sq_add_zeroMean (hOmega : mu (Omega : Set E) ≠ 0)
    (u : W1p mu Omega 2) :
    ‖u‖ ^ 2 =
      mu.real (Omega : Set E) * (meanL u) ^ 2 + ‖u - W1p.const (meanL u)‖ ^ 2 := by
  rw [norm_sq_eq_const_add_zeroMean hOmega u, norm_const_two, mul_pow, sq_abs,
    Real.sq_sqrt measureReal_nonneg, mul_comm (mu.real (Omega : Set E))]

/-- Isometric isomorphism `H¹(Ω, μ) ⧸ ℝ ≃ₗᵢ[ℝ] H¹_0̄(Ω, μ)` when `0 < μ(Ω) < ∞`. -/
def quotientEquivZeroMeanₗᵢ (hOmega : mu (Omega : Set E) ≠ 0) :
    (W1p mu Omega 2 ⧸ constSubmodule mu Omega 2) ≃ₗᵢ[ℝ]
      zeroMeanSubmodule mu Omega 2 :=
  (constSubmodule mu Omega 2).quotientEquivOrthogonal.trans
    (LinearIsometryEquiv.ofEq _ _ (orthogonal_constSubmodule_eq_zeroMeanSubmodule hOmega))

/-- Explicit orthogonal-complement formula for `quotientEquivZeroMeanₗᵢ`. -/
theorem quotientEquivZeroMeanₗᵢ_def (hOmega : mu (Omega : Set E) ≠ 0) :
    quotientEquivZeroMeanₗᵢ (mu := mu) (Omega := Omega) hOmega =
      (constSubmodule mu Omega 2).quotientEquivOrthogonal.trans
        (LinearIsometryEquiv.ofEq _ _
          (orthogonal_constSubmodule_eq_zeroMeanSubmodule hOmega)) :=
  rfl

/-- Inverse evaluation formula `quotientEquivZeroMeanₗᵢ.symm w = [w]`. -/
@[simp, grind =]
theorem quotientEquivZeroMeanₗᵢ_symm_apply (hOmega : mu (Omega : Set E) ≠ 0)
    (w : zeroMeanSubmodule mu Omega 2) :
    (quotientEquivZeroMeanₗᵢ hOmega).symm w = Submodule.Quotient.mk (w : W1p mu Omega 2) := by
  rw [quotientEquivZeroMeanₗᵢ_def, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.ofEq_symm]
  have hw_orth : (w : W1p mu Omega 2) ∈ (constSubmodule mu Omega 2)ᗮ := by
    rw [orthogonal_constSubmodule_eq_zeroMeanSubmodule hOmega]
    exact w.property
  exact Submodule.quotientEquivOrthogonal_symm_eq_mk _ _ hw_orth

/-- Forward evaluation formula `quotientEquivZeroMeanₗᵢ [u] = u - W1p.const (meanL u)`. -/
@[simp, grind =]
theorem quotientEquivZeroMeanₗᵢ_mk (hOmega : mu (Omega : Set E) ≠ 0) (u : W1p mu Omega 2) :
    quotientEquivZeroMeanₗᵢ hOmega (Submodule.Quotient.mk u) =
      ⟨u - W1p.const (meanL u), sub_const_mean_mem_zeroMeanSubmodule hOmega u⟩ := by
  rw [← (quotientEquivZeroMeanₗᵢ hOmega).eq_symm_apply,
    quotientEquivZeroMeanₗᵢ_symm_apply, eq_comm, Submodule.Quotient.eq]
  change (u - W1p.const (meanL u)) - u ∈ constSubmodule mu Omega 2
  rw [show (u - W1p.const (meanL u)) - u = W1p.const (-meanL u) by
    rw [const_neg]
    abel]
  exact const_mem_constSubmodule _

/-- Exact quotient norm identity `‖[u]‖ = ‖u - W1p.const (meanL u)‖` in `H¹(Ω, μ) ⧸ ℝ`. -/
@[simp, grind =]
theorem norm_mk_eq_norm_sub_mean (hOmega : mu (Omega : Set E) ≠ 0) (u : W1p mu Omega 2) :
    ‖(Submodule.Quotient.mk u : W1p mu Omega 2 ⧸ constSubmodule mu Omega 2)‖ =
      ‖u - W1p.const (meanL u)‖ := by
  rw [← (quotientEquivZeroMeanₗᵢ hOmega).norm_map, quotientEquivZeroMeanₗᵢ_mk,
    ← Submodule.norm_coe]

end HilbertOrthogonal

section NeumannLaxMilgram

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E]

/-- Continuous symmetric Neumann Dirichlet gradient bilinear form on `H¹_0̄(Ω, μ)` (`zeroMean`).
-/
def zeroMeanDirichletForm (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    [IsFiniteMeasure (mu.restrict (Omega : Set E))] :
    zeroMeanSubmodule mu Omega 2 →L[ℝ] zeroMeanSubmodule mu Omega 2 →L[ℝ] ℝ :=
  (innerSL ℝ (E := Lp E 2 (mu.restrict Omega))).bilinearComp
    ((W1p.gradient (mu := mu) (Omega := Omega) (p := 2)).comp
      (zeroMeanSubmodule mu Omega 2).subtypeL)
    ((W1p.gradient (mu := mu) (Omega := Omega) (p := 2)).comp
      (zeroMeanSubmodule mu Omega 2).subtypeL)

/-- Explicit bilinear-composition formula for `zeroMeanDirichletForm`. -/
theorem zeroMeanDirichletForm_def (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    [IsFiniteMeasure (mu.restrict (Omega : Set E))] :
    zeroMeanDirichletForm mu Omega =
      (innerSL ℝ (E := Lp E 2 (mu.restrict Omega))).bilinearComp
        ((W1p.gradient (mu := mu) (Omega := Omega) (p := 2)).comp
          (zeroMeanSubmodule mu Omega 2).subtypeL)
        ((W1p.gradient (mu := mu) (Omega := Omega) (p := 2)).comp
          (zeroMeanSubmodule mu Omega 2).subtypeL) :=
  rfl

section ZeroMeanDirichletFormAPI

variable {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
  [IsFiniteMeasure (mu.restrict (Omega : Set E))]

private lemma isCoercive_of_norm_sq_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {C : ℝ} (hC : 0 < C) (h : ∀ u : V, C * ‖u‖ ^ 2 ≤ B u u) :
    IsCoercive B := by
  refine ⟨C, hC, fun u ↦ ?_⟩
  rw [mul_assoc, ← sq]
  exact h u

/-- Integral evaluation formula for `zeroMeanDirichletForm mu Omega u v`. -/
@[simp, grind =]
theorem zeroMeanDirichletForm_apply (u v : zeroMeanSubmodule mu Omega 2) :
    zeroMeanDirichletForm mu Omega u v =
      ∫ x in (Omega : Set E), ⟪W1p.gradient (u : W1p mu Omega 2) x,
        W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  rw [zeroMeanDirichletForm_def, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Submodule.subtypeL_apply, L2.inner_def]

/-- Diagonal identity `zeroMeanDirichletForm mu Omega u u = ‖∇u‖_{L²}²`. -/
theorem zeroMeanDirichletForm_apply_self (u : zeroMeanSubmodule mu Omega 2) :
    zeroMeanDirichletForm mu Omega u u = ‖W1p.gradient (u : W1p mu Omega 2)‖ ^ 2 := by
  rw [zeroMeanDirichletForm_def, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    real_inner_self_eq_norm_sq]

/-- Diagonal upper bound `zeroMeanDirichletForm mu Omega u u ≤ ‖u‖²`. -/
theorem zeroMeanDirichletForm_apply_self_le (u : zeroMeanSubmodule mu Omega 2) :
    zeroMeanDirichletForm mu Omega u u ≤ ‖u‖ ^ 2 := by
  rw [zeroMeanDirichletForm_apply_self, ← Submodule.norm_coe u,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  linarith [sq_nonneg ‖W1p.value (u : W1p mu Omega 2)‖]

/-- Coercivity of `zeroMeanDirichletForm` from a zero-mean Sobolev Poincaré lower bound
`c ‖u‖ ≤ ‖∇u‖` (`c > 0`). -/
theorem isCoercive_zeroMeanDirichletForm_of_pos_mul_norm {c : ℝ} (hc : 0 < c)
    (hle : ∀ u ∈ zeroMeanSubmodule mu Omega 2, c * ‖u‖ ≤ ‖W1p.gradient u‖) :
    IsCoercive (zeroMeanDirichletForm mu Omega) := by
  refine isCoercive_of_norm_sq_le (sq_pos_of_pos hc) fun u ↦ ?_
  rw [zeroMeanDirichletForm_apply_self, ← Submodule.norm_coe u, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg _)) (hle u.val u.property) 2

/-- Coercivity of `zeroMeanDirichletForm` from an `L²` zero-mean Poincaré inequality
`‖W1p.value u‖ ≤ C * ‖∇u‖`. -/
theorem isCoercive_zeroMeanDirichletForm_of_value_le_gradient {C : ℝ}
    (hle : ∀ u ∈ zeroMeanSubmodule mu Omega 2,
      ‖W1p.value u‖ ≤ C * ‖W1p.gradient u‖) :
    IsCoercive (zeroMeanDirichletForm mu Omega) := by
  have hpos : 0 < 1 + C ^ 2 := by positivity
  refine isCoercive_of_norm_sq_le (inv_pos.mpr hpos) fun u ↦ ?_
  rw [zeroMeanDirichletForm_apply_self, ← Submodule.norm_coe u,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, inv_mul_le_iff₀ hpos]
  have hsq : ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 ≤
      (C * ‖W1p.gradient (u : W1p mu Omega 2)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hle u.val u.property) 2
  nlinarith [sq_nonneg ‖W1p.gradient (u : W1p mu Omega 2)‖]

section FiniteDim

variable [FiniteDimensional ℝ E]

/-- Coercivity of `zeroMeanDirichletForm` whenever `Ω` is preconnected and `W1p.value` is
compact. -/
theorem isCoercive_zeroMeanDirichletForm_of_isCompactOperator
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hconn : IsPreconnected (Omega : Set E)) :
    IsCoercive (zeroMeanDirichletForm mu Omega) := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_norm_le_norm_gradient_zeroMean hK hconn
  exact isCoercive_zeroMeanDirichletForm_of_pos_mul_norm hc hle

/-- **Zero-mean Neumann Lax–Milgram isomorphism**
`H¹_0̄(Ω, μ) ≃L[ℝ] StrongDual ℝ (H¹_0̄(Ω, μ))` from any coercivity proof on
`zeroMeanDirichletForm`. -/
def zeroMeanNeumannCLE (hcoerc : IsCoercive (zeroMeanDirichletForm mu Omega)) :
    zeroMeanSubmodule mu Omega 2 ≃L[ℝ]
      StrongDual ℝ (zeroMeanSubmodule mu Omega 2) :=
  hcoerc.continuousLinearEquivOfBilin.trans
    (InnerProductSpace.toDual ℝ (zeroMeanSubmodule mu Omega 2)).toContinuousLinearEquiv

/-- Explicit Lax–Milgram composition formula for `zeroMeanNeumannCLE`. -/
theorem zeroMeanNeumannCLE_def (hcoerc : IsCoercive (zeroMeanDirichletForm mu Omega)) :
    zeroMeanNeumannCLE hcoerc =
      hcoerc.continuousLinearEquivOfBilin.trans
        (InnerProductSpace.toDual ℝ
          (zeroMeanSubmodule mu Omega 2)).toContinuousLinearEquiv :=
  rfl

private lemma zeroMeanNeumannCLE_apply_raw
    (hcoerc : IsCoercive (zeroMeanDirichletForm mu Omega))
    (u v : zeroMeanSubmodule mu Omega 2) :
    zeroMeanNeumannCLE hcoerc u v = zeroMeanDirichletForm mu Omega u v := by
  rw [zeroMeanNeumannCLE_def, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, InnerProductSpace.toDual_apply_apply,
    hcoerc.continuousLinearEquivOfBilin_apply]

/-- Integral evaluation formula for `zeroMeanNeumannCLE hcoerc u v`. -/
@[simp, grind =]
theorem zeroMeanNeumannCLE_apply (hcoerc : IsCoercive (zeroMeanDirichletForm mu Omega))
    (u v : zeroMeanSubmodule mu Omega 2) :
    zeroMeanNeumannCLE hcoerc u v =
      ∫ x in (Omega : Set E), ⟪W1p.gradient (u : W1p mu Omega 2) x,
        W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  rw [zeroMeanNeumannCLE_apply_raw, zeroMeanDirichletForm_apply]

/-- Variational characterization of `(zeroMeanNeumannCLE hcoerc).symm`. -/
theorem zeroMeanNeumannCLE_symm_apply
    (hcoerc : IsCoercive (zeroMeanDirichletForm mu Omega))
    (T : StrongDual ℝ (zeroMeanSubmodule mu Omega 2))
    (v : zeroMeanSubmodule mu Omega 2) :
    ∫ x in (Omega : Set E),
        ⟪W1p.gradient ((zeroMeanNeumannCLE hcoerc).symm T : W1p mu Omega 2) x,
          W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu = T v := by
  rw [← zeroMeanNeumannCLE_apply hcoerc]
  exact DFunLike.congr_fun ((zeroMeanNeumannCLE hcoerc).apply_symm_apply T) v

/-- Unique zero-mean weak solution to the Neumann Poisson problem `-Δ u = T` on `H¹_0̄(Ω, μ)`
when `zeroMeanDirichletForm` is coercive. -/
theorem existsUnique_neumann_weakSolution_zeroMean
    (hcoerc : IsCoercive (zeroMeanDirichletForm mu Omega))
    (T : StrongDual ℝ (zeroMeanSubmodule mu Omega 2)) :
    ∃! u : zeroMeanSubmodule mu Omega 2,
      ∀ v : zeroMeanSubmodule mu Omega 2,
        ∫ x in (Omega : Set E), ⟪W1p.gradient (u : W1p mu Omega 2) x,
          W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu = T v := by
  refine ⟨(zeroMeanNeumannCLE hcoerc).symm T,
    zeroMeanNeumannCLE_symm_apply hcoerc T, fun u hu ↦ ?_⟩
  apply (zeroMeanNeumannCLE hcoerc).injective
  ext v
  rw [zeroMeanNeumannCLE_apply, hu v,
    (zeroMeanNeumannCLE hcoerc).apply_symm_apply]

end FiniteDim

end ZeroMeanDirichletFormAPI

section QuotientDirichletForm

variable [FiniteDimensional ℝ E]

/-- Continuous symmetric Neumann Dirichlet gradient bilinear form on the quotient
`H¹(Ω, μ) ⧸ ℝ`. -/
def quotientDirichletForm (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    [IsFiniteMeasure (mu.restrict (Omega : Set E))] :
    (W1p mu Omega 2 ⧸ constSubmodule mu Omega 2) →L[ℝ]
      (W1p mu Omega 2 ⧸ constSubmodule mu Omega 2) →L[ℝ] ℝ :=
  (innerSL ℝ (E := Lp E 2 (mu.restrict Omega))).bilinearComp
    (quotientGradientL (mu := mu) (Omega := Omega) (p := 2))
    (quotientGradientL (mu := mu) (Omega := Omega) (p := 2))

/-- Explicit bilinear-composition formula for `quotientDirichletForm`. -/
theorem quotientDirichletForm_def (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    [IsFiniteMeasure (mu.restrict (Omega : Set E))] :
    quotientDirichletForm mu Omega =
      (innerSL ℝ (E := Lp E 2 (mu.restrict Omega))).bilinearComp
        (quotientGradientL (mu := mu) (Omega := Omega) (p := 2))
        (quotientGradientL (mu := mu) (Omega := Omega) (p := 2)) :=
  rfl

variable {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
  [IsFiniteMeasure (mu.restrict (Omega : Set E))]

/-- Integral evaluation formula for `quotientDirichletForm mu Omega` on quotient classes. -/
@[simp, grind =]
theorem quotientDirichletForm_apply (u v : W1p mu Omega 2) :
    quotientDirichletForm mu Omega (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      ∫ x in (Omega : Set E), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂mu := by
  rw [quotientDirichletForm_def, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    quotientGradientL_mk, quotientGradientL_mk, L2.inner_def]

/-- Diagonal evaluation `quotientDirichletForm mu Omega q q = ‖quotientGradientL q‖²`. -/
theorem quotientDirichletForm_apply_self
    (q : W1p mu Omega 2 ⧸ constSubmodule mu Omega 2) :
    quotientDirichletForm mu Omega q q = ‖quotientGradientL q‖ ^ 2 := by
  rw [quotientDirichletForm_def, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq]

/-- Diagonal upper bound `quotientDirichletForm mu Omega q q ≤ ‖q‖²`. -/
theorem quotientDirichletForm_apply_self_le
    (q : W1p mu Omega 2 ⧸ constSubmodule mu Omega 2) :
    quotientDirichletForm mu Omega q q ≤ ‖q‖ ^ 2 := by
  rw [quotientDirichletForm_apply_self]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_quotientGradientL_apply_le q) 2

/-- Coercivity of `quotientDirichletForm` from a quotient coercivity bound `c ‖q‖ ≤ ‖∇q‖`.
-/
theorem isCoercive_quotientDirichletForm_of_pos_mul_norm {c : ℝ} (hc : 0 < c)
    (hle : ∀ q : W1p mu Omega 2 ⧸ constSubmodule mu Omega 2,
      c * ‖q‖ ≤ ‖quotientGradientL q‖) :
    IsCoercive (quotientDirichletForm mu Omega) := by
  refine isCoercive_of_norm_sq_le (sq_pos_of_pos hc) fun q ↦ ?_
  rw [quotientDirichletForm_apply_self, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg _)) (hle q) 2

/-- Coercivity of `quotientDirichletForm` whenever `Ω` is preconnected and `W1p.value` is
compact. -/
theorem isCoercive_quotientDirichletForm_of_isCompactOperator
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hconn : IsPreconnected (Omega : Set E)) :
    IsCoercive (quotientDirichletForm mu Omega) := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_norm_quotient_le_norm_gradient hK hconn
  exact isCoercive_quotientDirichletForm_of_pos_mul_norm hc hle

/-- **Quotient Neumann Lax–Milgram isomorphism**
`(H¹(Ω, μ) ⧸ ℝ) ≃L[ℝ] StrongDual ℝ (H¹(Ω, μ) ⧸ ℝ)`. -/
def quotientNeumannCLE (hcoerc : IsCoercive (quotientDirichletForm mu Omega)) :
    (W1p mu Omega 2 ⧸ constSubmodule mu Omega 2) ≃L[ℝ]
      StrongDual ℝ (W1p mu Omega 2 ⧸ constSubmodule mu Omega 2) :=
  hcoerc.continuousLinearEquivOfBilin.trans
    (InnerProductSpace.toDual ℝ
      (W1p mu Omega 2 ⧸ constSubmodule mu Omega 2)).toContinuousLinearEquiv

/-- Explicit Lax–Milgram composition formula for `quotientNeumannCLE`. -/
theorem quotientNeumannCLE_def (hcoerc : IsCoercive (quotientDirichletForm mu Omega)) :
    quotientNeumannCLE hcoerc =
      hcoerc.continuousLinearEquivOfBilin.trans
        (InnerProductSpace.toDual ℝ
          (W1p mu Omega 2 ⧸ constSubmodule mu Omega 2)).toContinuousLinearEquiv :=
  rfl

private lemma quotientNeumannCLE_apply_raw
    (hcoerc : IsCoercive (quotientDirichletForm mu Omega))
    (q r : W1p mu Omega 2 ⧸ constSubmodule mu Omega 2) :
    quotientNeumannCLE hcoerc q r = quotientDirichletForm mu Omega q r := by
  rw [quotientNeumannCLE_def, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, InnerProductSpace.toDual_apply_apply,
    hcoerc.continuousLinearEquivOfBilin_apply]

/-- Integral evaluation formula for `quotientNeumannCLE hcoerc [u] [v]`. -/
@[simp, grind =]
theorem quotientNeumannCLE_apply (hcoerc : IsCoercive (quotientDirichletForm mu Omega))
    (u v : W1p mu Omega 2) :
    quotientNeumannCLE hcoerc (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      ∫ x in (Omega : Set E), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂mu := by
  rw [quotientNeumannCLE_apply_raw, quotientDirichletForm_apply]

/-- Variational characterization of `(quotientNeumannCLE hcoerc).symm`. -/
theorem quotientNeumannCLE_symm_apply
    (hcoerc : IsCoercive (quotientDirichletForm mu Omega))
    (T : StrongDual ℝ (W1p mu Omega 2 ⧸ constSubmodule mu Omega 2))
    (v : W1p mu Omega 2) :
    quotientDirichletForm mu Omega ((quotientNeumannCLE hcoerc).symm T)
        (Submodule.Quotient.mk v) = T (Submodule.Quotient.mk v) := by
  rw [← quotientNeumannCLE_apply_raw hcoerc]
  exact DFunLike.congr_fun ((quotientNeumannCLE hcoerc).apply_symm_apply T) _

/-- Fredholm compatibility characterization of Neumann solvability on `H¹(Ω, μ)`:
there exists `u ∈ H¹(Ω, μ)` satisfying `∫_Ω ⟪∇u, ∇v⟫ = T v` for all `v ∈ H¹(Ω, μ)` if and only
if `T (W1p.const 1) = 0`. -/
theorem exists_neumann_weakSolution_iff
    (hcoerc : IsCoercive (zeroMeanDirichletForm mu Omega))
    (T : StrongDual ℝ (W1p mu Omega 2)) :
    (∃ u : W1p mu Omega 2, ∀ v : W1p mu Omega 2,
        ∫ x in (Omega : Set E), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂mu = T v) ↔
      T (W1p.const 1) = 0 := by
  constructor
  · rintro ⟨u, hu⟩
    have h0 := (hu (W1p.const 1)).symm
    rw [← L2.inner_def, W1p.gradient_const, inner_zero_right] at h0
    exact h0
  · intro hT1
    by_cases hOmega : mu (Omega : Set E) = 0
    · refine ⟨0, fun v ↦ ?_⟩
      have hres : mu.restrict (Omega : Set E) = 0 := Measure.restrict_eq_zero.mpr hOmega
      have hjet : Subsingleton (Sobolev1JetLp mu Omega 2) := ⟨fun f g ↦
        Lp.ext (measure_mono_null (Set.subset_univ _) (by simp [hres]))⟩
      have hW : Subsingleton (W1p mu Omega 2) :=
        Function.Injective.subsingleton Subtype.coe_injective
      rw [Subsingleton.elim v 0, map_zero, ← L2.inner_def, map_zero,
        inner_zero_right]
    · let T0 : StrongDual ℝ (zeroMeanSubmodule mu Omega 2) :=
        T.comp (zeroMeanSubmodule mu Omega 2).subtypeL
      obtain ⟨u0, hu0, -⟩ := existsUnique_neumann_weakSolution_zeroMean hcoerc T0
      refine ⟨u0, fun v ↦ ?_⟩
      let w : zeroMeanSubmodule mu Omega 2 :=
        ⟨v - W1p.const (meanL v), sub_const_mean_mem_zeroMeanSubmodule hOmega v⟩
      have hv_split : v = W1p.const (meanL v) + (w : W1p mu Omega 2) := by
        dsimp only [w]
        rw [sub_eq_add_neg, add_left_comm, add_neg_cancel, add_zero]
      have hw_grad : W1p.gradient (w : W1p mu Omega 2) = W1p.gradient v := by
        dsimp only [w]
        rw [map_sub, W1p.gradient_const, sub_zero]
      have hT_const : T (W1p.const (meanL v)) = 0 := by
        have hc : (W1p.const (meanL v) : W1p mu Omega 2) = meanL v • W1p.const 1 := by
          rw [← const_smul, mul_one]
        rw [hc, map_smul, smul_eq_mul, hT1, mul_zero]
      have hv_T : T v = T0 w := by
        conv_lhs => rw [hv_split]
        rw [map_add, hT_const, zero_add]
        rfl
      rw [hv_T, ← hw_grad]
      exact hu0 w

/-- Compactness-based Fredholm solvability characterization on preconnected domains with compact
value embedding `W1p.value`. -/
theorem exists_neumann_weakSolution_iff_of_isCompactOperator
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hconn : IsPreconnected (Omega : Set E)) (T : StrongDual ℝ (W1p mu Omega 2)) :
    (∃ u : W1p mu Omega 2, ∀ v : W1p mu Omega 2,
        ∫ x in (Omega : Set E), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂mu = T v) ↔
      T (W1p.const 1) = 0 :=
  exists_neumann_weakSolution_iff
    (isCoercive_zeroMeanDirichletForm_of_isCompactOperator hK hconn) T

/-- Unique weak solution with prescribed mean `m₀` to the Neumann Poisson problem `-Δ u = T` on
`H¹(Ω, μ)` (`0 < μ(Ω) < ∞`), under coercivity of `zeroMeanDirichletForm` and
`T (W1p.const 1) = 0`. -/
theorem existsUnique_neumann_weakSolution_of_mean_eq
    (hcoerc : IsCoercive (zeroMeanDirichletForm mu Omega))
    (hOmega : mu (Omega : Set E) ≠ 0) {T : StrongDual ℝ (W1p mu Omega 2)}
    (hT1 : T (W1p.const 1) = 0) (m0 : ℝ) :
    ∃! u : W1p mu Omega 2, meanL u = m0 ∧ ∀ v : W1p mu Omega 2,
      ∫ x in (Omega : Set E), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂mu = T v := by
  let T0 : StrongDual ℝ (zeroMeanSubmodule mu Omega 2) :=
    T.comp (zeroMeanSubmodule mu Omega 2).subtypeL
  obtain ⟨u0, hu0_sol, -⟩ := existsUnique_neumann_weakSolution_zeroMean hcoerc T0
  have hu_sol : ∀ v : W1p mu Omega 2,
      ∫ x in (Omega : Set E), ⟪W1p.gradient (W1p.const m0 + (u0 : W1p mu Omega 2)) x,
        W1p.gradient v x⟫_ℝ ∂mu = T v := by
    intro v
    have hgrad_sum : W1p.gradient (W1p.const m0 + (u0 : W1p mu Omega 2)) =
        W1p.gradient (u0 : W1p mu Omega 2) := by
      rw [map_add, W1p.gradient_const, zero_add]
    rw [hgrad_sum]
    let w : zeroMeanSubmodule mu Omega 2 :=
      ⟨v - W1p.const (meanL v), sub_const_mean_mem_zeroMeanSubmodule hOmega v⟩
    have hv_split : v = W1p.const (meanL v) + (w : W1p mu Omega 2) := by
      dsimp only [w]
      rw [sub_eq_add_neg, add_left_comm, add_neg_cancel, add_zero]
    have hw_grad : W1p.gradient (w : W1p mu Omega 2) = W1p.gradient v := by
      dsimp only [w]
      rw [map_sub, W1p.gradient_const, sub_zero]
    have hT_const : T (W1p.const (meanL v)) = 0 := by
      have hc : (W1p.const (meanL v) : W1p mu Omega 2) = meanL v • W1p.const 1 := by
        rw [← const_smul, mul_one]
      rw [hc, map_smul, smul_eq_mul, hT1, mul_zero]
    have hv_T : T v = T0 w := by
      conv_lhs => rw [hv_split]
      rw [map_add, hT_const, zero_add]
      rfl
    rw [hv_T, ← hw_grad]
    exact hu0_sol w
  have hu_mean : meanL (W1p.const m0 + (u0 : W1p mu Omega 2)) = m0 := by
    have hu0_zero : meanL (u0 : W1p mu Omega 2) = 0 := by
      rw [meanL_apply]
      exact (mem_zeroMeanSubmodule_iff (u0 : W1p mu Omega 2)).mp u0.property
    rw [map_add, meanL_const hOmega, hu0_zero, add_zero]
  refine ⟨W1p.const m0 + (u0 : W1p mu Omega 2), ⟨hu_mean, hu_sol⟩, fun u' ⟨hu'_mean, hu'_sol⟩ ↦ ?_⟩
  let d : zeroMeanSubmodule mu Omega 2 :=
    ⟨u' - (W1p.const m0 + (u0 : W1p mu Omega 2)), by
      change meanL (u' - (W1p.const m0 + (u0 : W1p mu Omega 2))) = 0
      rw [map_sub, hu'_mean, hu_mean, sub_self]⟩
  have hd_eq : d = 0 := by
    obtain ⟨B_pos_c, hc, hco⟩ := hcoerc
    have hgrad_zero : ∫ x in (Omega : Set E),
        ⟪W1p.gradient (d : W1p mu Omega 2) x,
          W1p.gradient (d : W1p mu Omega 2) x⟫_ℝ ∂mu = 0 := by
      have h1 := hu'_sol d
      have h2 := hu_sol d
      have hsub : W1p.gradient (d : W1p mu Omega 2) =
          W1p.gradient u' - W1p.gradient (W1p.const m0 + (u0 : W1p mu Omega 2)) := by
        dsimp only [d]
        rw [map_sub]
      calc ∫ x in (Omega : Set E), ⟪W1p.gradient (d : W1p mu Omega 2) x,
            W1p.gradient (d : W1p mu Omega 2) x⟫_ℝ ∂mu
          = ⟪W1p.gradient (d : W1p mu Omega 2), W1p.gradient (d : W1p mu Omega 2)⟫_ℝ :=
            (L2.inner_def _ _).symm
        _ = ⟪W1p.gradient u' - W1p.gradient (W1p.const m0 + (u0 : W1p mu Omega 2)),
              W1p.gradient (d : W1p mu Omega 2)⟫_ℝ := by rw [hsub]
        _ = ⟪W1p.gradient u', W1p.gradient (d : W1p mu Omega 2)⟫_ℝ -
              ⟪W1p.gradient (W1p.const m0 + (u0 : W1p mu Omega 2)),
                W1p.gradient (d : W1p mu Omega 2)⟫_ℝ := inner_sub_left _ _ _
        _ = T d - T d := by rw [L2.inner_def, L2.inner_def, h1, h2]
        _ = 0 := sub_self _
    have hnorm0 : ‖d‖ = 0 := by
      have hbd := hco d
      rw [zeroMeanDirichletForm_apply, hgrad_zero] at hbd
      by_contra hne
      have hpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hne)
      linarith [mul_pos (mul_pos hc hpos) hpos]
    exact norm_eq_zero.mp hnorm0
  exact sub_eq_zero.mp (congrArg Subtype.val hd_eq)

end QuotientDirichletForm

end NeumannLaxMilgram

end Sobolev.PoincareQuotient
