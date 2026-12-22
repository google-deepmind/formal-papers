module

public import PaperLib.Analysis.OperatorSemigroup.ComplexExtrapolation.Basic
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Operator.Dense

/-!
# Hilbert Extrapolation Duality and Diagonal Complex Multiplication Semigroups

Equips `ComplexExtrapolationSpace S hS` with its canonical complex Hilbert space structure when `X`
is a complex Hilbert space, develops the Hilbert-adjoint generator `S.complexAdjointGenerator hS`
and the continuous `ℂ`-linear extrapolation dual pairing `extrapDualPairing S hS ψ`, proves
exponential evolution along adjoint eigenvectors, constructs diagonal complex multiplication
semigroups `OperatorSemigroup.ofLpComplexMultiplication` on $\ell^p(\iota, \mathbb{C})$
($1 \le p < \infty$), and establishes parabolic and oscillatory non-surjectivity and spectral
dual-pairing witnesses on $\ell^2(\mathbb{N}, \mathbb{C})$.

## Main declarations

- **Hilbert extrapolation inner product**:
  `OperatorSemigroup.ComplexExtrapolationPre.instInnerProductSpace`,
  `OperatorSemigroup.ComplexExtrapolationSpace.instInnerProductSpace`,
  `OperatorSemigroup.ComplexExtrapolationSpace.inner_embedCLM`.
- **Hilbert adjoint & extrapolation dual pairing**:
  `TauCeti.Semigroups.StronglyContinuousSemigroup.complexAdjointGenerator`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.mem_complexAdjointGenerator_domain_iff`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.complexAdjointGenerator_apply_eq`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.isClosed_complexAdjointGenerator`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.mem_resolventSet_complexAdjointGenerator_of_mem`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.resolvent_complexAdjointGenerator_eq_adjoint`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.inner_apply_eq_exp_mul_of_adjoint_eigenvector`,
  `OperatorSemigroup.ComplexExtrapolationSpace.extrapDualPairing`,
  `OperatorSemigroup.ComplexExtrapolationSpace.extrapDualPairing_embedCLM`,
  `OperatorSemigroup.ComplexExtrapolationSpace.extrapDualPairing_extSemigroup_of_eigenvector`,
  `OperatorSemigroup.ComplexExtrapolationSpace.extrapDualPairing_extSemigroup_of_apply_eq_smul`.
- **Diagonal $\ell^p$ complex multiplication semigroup & witnesses**:
  `OperatorSemigroup.ofLpComplexMultiplication`,
  `OperatorSemigroup.isComplexLinear_ofLpComplexMultiplication`,
  `OperatorSemigroup.ofLpComplexMultiplication_hasGrowthBound`,
  `OperatorSemigroup.ofLpComplexMultiplication_mem_complexDomain_iff`,
  `OperatorSemigroup.ofLpComplexMultiplication_complexGenerator_single`,
  `OperatorSemigroup.ofLpComplexMultiplication_mem_complexAdjointGenerator_domain_iff`,
  `OperatorSemigroup.ofLpComplexMultiplication_complexAdjointGenerator_single`,
  `OperatorSemigroup.exists_lp_two_parabolic_complex_extrapolation_witness`,
  `OperatorSemigroup.exists_lp_two_oscillatory_complex_extrapolation_witness`.

## References

* B. Shklyar, *On Zero Controllability of Evolution Equations*, arXiv:0906.3303 (2009) (source
  licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped NNReal ENNReal InnerProductSpace LinearPMap

section HilbertExtrapolation

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

namespace OperatorSemigroup

open TauCeti.Semigroups

/-! ### 1. Hilbert space structure, Hilbert adjoint generator, and extrapolation dual pairing -/

namespace ComplexExtrapolationPre

variable {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}

/-- Complex inner-product structure on `ComplexExtrapolationPre S hS` defined by
`⟪x, y⟫_ℂ = ⟪R(λ₀, A_ℂ) x.toBase, R(λ₀, A_ℂ) y.toBase⟫_ℂ`, extending the existing complex normed
space structure. -/
instance instInnerProductSpace : InnerProductSpace ℂ (ComplexExtrapolationPre S hS) where
  inner x y :=
    ⟪LinearPMap.resolvent (S.complexGenerator hS)
        ((S.extrapolationShift : ℝ) : ℂ) x.toBase,
      LinearPMap.resolvent (S.complexGenerator hS)
        ((S.extrapolationShift : ℝ) : ℂ) y.toBase⟫_ℂ
  norm_sq_eq_re_inner x := by
    rw [ComplexExtrapolationPre.norm_def]
    exact norm_sq_eq_re_inner (𝕜 := ℂ)
      (LinearPMap.resolvent (S.complexGenerator hS) ((S.extrapolationShift : ℝ) : ℂ) x.toBase)
  conj_inner_symm x y := inner_conj_symm _ _
  add_left x y z := by
    change ⟪LinearPMap.resolvent (S.complexGenerator hS) _ (x + y).toBase, _⟫_ℂ = _
    rw [ComplexExtrapolationPre.toBase_add, map_add, inner_add_left]
  smul_left x y c := by
    change ⟪LinearPMap.resolvent (S.complexGenerator hS) _ (c • x).toBase, _⟫_ℂ = _
    rw [ComplexExtrapolationPre.toBase_smul, map_smul, inner_smul_left]

/-- Unfolding formula for the complex inner product on `ComplexExtrapolationPre S hS`. -/
theorem inner_def (x y : ComplexExtrapolationPre S hS) :
    ⟪x, y⟫_ℂ =
      ⟪LinearPMap.resolvent (S.complexGenerator hS)
          ((S.extrapolationShift : ℝ) : ℂ) x.toBase,
        LinearPMap.resolvent (S.complexGenerator hS)
          ((S.extrapolationShift : ℝ) : ℂ) y.toBase⟫_ℂ := rfl

end ComplexExtrapolationPre

namespace ComplexExtrapolationSpace

variable (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)

/-- When `X` is a complex Hilbert space, `ComplexExtrapolationSpace S hS` is a complex Hilbert
space via `UniformSpace.Completion.innerProductSpace`. -/
instance instInnerProductSpace : InnerProductSpace ℂ (ComplexExtrapolationSpace S hS) :=
  inferInstanceAs (InnerProductSpace ℂ (UniformSpace.Completion (ComplexExtrapolationPre S hS)))

-- Defeq coherence check: real module from `NormedSpace.complexToReal` matches `rclikeToReal`.
private theorem complexToReal_toModule_eq_rclikeToReal :
    (NormedSpace.complexToReal : NormedSpace ℝ (ComplexExtrapolationSpace S hS)).toModule =
      (InnerProductSpace.rclikeToReal ℂ (ComplexExtrapolationSpace S hS)).toModule := rfl

/-- On embedded vectors, the Hilbert inner product on `ComplexExtrapolationSpace S hS` equals
`⟪R(λ₀, A_ℂ) x, R(λ₀, A_ℂ) y⟫_ℂ`. -/
@[simp, grind =]
theorem inner_embedCLM (x y : X) :
    ⟪embedCLM S hS x, embedCLM S hS y⟫_ℂ =
      ⟪LinearPMap.resolvent (S.complexGenerator hS) ((S.extrapolationShift : ℝ) : ℂ) x,
        LinearPMap.resolvent (S.complexGenerator hS) ((S.extrapolationShift : ℝ) : ℂ) y⟫_ℂ := by
  have hx := embedCLM_eq_coe S hS x
  have hy := embedCLM_eq_coe S hS y
  have h1 : ⟪embedCLM S hS x, embedCLM S hS y⟫_ℂ =
      (UniformSpace.Completion.toInner.inner
        (embedCLM S hS x : UniformSpace.Completion (ComplexExtrapolationPre S hS))
        (embedCLM S hS y : UniformSpace.Completion (ComplexExtrapolationPre S hS))) := rfl
  rw [h1, hx, hy]
  exact (UniformSpace.Completion.inner_coe
    (ComplexExtrapolationPre.ofBaseCLM S hS x)
    (ComplexExtrapolationPre.ofBaseCLM S hS y)).trans <| by
    rw [ComplexExtrapolationPre.inner_def, ComplexExtrapolationPre.ofBaseCLM_toBase,
      ComplexExtrapolationPre.ofBaseCLM_toBase]

end ComplexExtrapolationSpace
end OperatorSemigroup

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

private theorem dense_complexGenerator_domain (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) :
    Dense ((S.complexGenerator hS).domain : Set X) := by
  rw [S.complexGenerator_domain hS]
  exact S.dense_complexDomain hS

/-- The unbounded **Hilbert adjoint generator** `A* : X →ₗ.[ℂ] X` of a complex-linear strongly
continuous semigroup `S` on a complex Hilbert space `X`, defined as `(S.complexGenerator hS)†`. -/
def complexAdjointGenerator (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    X →ₗ.[ℂ] X :=
  (S.complexGenerator hS).adjoint

/-- Definitional unfolding of `S.complexAdjointGenerator hS` as
`(S.complexGenerator hS).adjoint`. -/
theorem complexAdjointGenerator_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.complexAdjointGenerator hS = (S.complexGenerator hS).adjoint := by
  rw [complexAdjointGenerator]

/-- Pairing identity `⟪A_ℂ x, ψ⟫_ℂ = ⟪x, A* ψ⟫_ℂ` for `x ∈ dom(A_ℂ)` and `ψ ∈ dom(A*)`. -/
@[grind =]
theorem inner_complexGenerator_eq_inner_complexAdjointGenerator
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (x : (S.complexGenerator hS).domain) (ψ : (S.complexAdjointGenerator hS).domain) :
    ⟪S.complexGenerator hS x, (ψ : X)⟫_ℂ = ⟪(x : X), S.complexAdjointGenerator hS ψ⟫_ℂ :=
  (LinearPMap.adjoint_isFormalAdjoint (S.dense_complexGenerator_domain hS)).symm x ψ

/-- Conjugate-symmetric pairing identity `⟪A* ψ, x⟫_ℂ = ⟪ψ, A_ℂ x⟫_ℂ` for `ψ ∈ dom(A*)` and
`x ∈ dom(A_ℂ)`. -/
@[grind =]
theorem inner_complexAdjointGenerator_eq_inner_complexGenerator
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (ψ : (S.complexAdjointGenerator hS).domain) (x : (S.complexGenerator hS).domain) :
    ⟪S.complexAdjointGenerator hS ψ, (x : X)⟫_ℂ = ⟪(ψ : X), S.complexGenerator hS x⟫_ℂ :=
  LinearPMap.adjoint_isFormalAdjoint (S.dense_complexGenerator_domain hS) ψ x

/-- **Domain characterization of `S.complexAdjointGenerator hS`:** `ψ` lies in `dom(A*)` if and
only if there exists `η : X` such that `⟪A_ℂ x, ψ⟫_ℂ = ⟪x, η⟫_ℂ` for all `x ∈ dom(A_ℂ)`. -/
theorem mem_complexAdjointGenerator_domain_iff (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (ψ : X) :
    ψ ∈ (S.complexAdjointGenerator hS).domain ↔
      ∃ η : X, ∀ x : (S.complexGenerator hS).domain,
        ⟪S.complexGenerator hS x, ψ⟫_ℂ = ⟪(x : X), η⟫_ℂ := by
  refine ⟨fun hψ ↦ ⟨S.complexAdjointGenerator hS ⟨ψ, hψ⟩, fun x ↦
    S.inner_complexGenerator_eq_inner_complexAdjointGenerator hS x ⟨ψ, hψ⟩⟩, ?_⟩
  rintro ⟨η, hη⟩
  refine LinearPMap.mem_adjoint_domain_of_exists ψ ⟨η, fun x ↦ ?_⟩
  rw [← inner_conj_symm, ← hη x, inner_conj_symm]

/-- **Uniqueness of the Hilbert adjoint value** (by density of `dom(A_ℂ)`): if
`⟪A_ℂ x, ψ⟫_ℂ = ⟪x, η⟫_ℂ` for all `x ∈ dom(A_ℂ)`, then `S.complexAdjointGenerator hS ψ = η`. -/
theorem complexAdjointGenerator_apply_eq (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (ψ : (S.complexAdjointGenerator hS).domain) {η : X}
    (hη : ∀ x : (S.complexGenerator hS).domain,
      ⟪S.complexGenerator hS x, (ψ : X)⟫_ℂ = ⟪(x : X), η⟫_ℂ) :
    S.complexAdjointGenerator hS ψ = η := by
  refine LinearPMap.adjoint_apply_eq (S.dense_complexGenerator_domain hS) ψ fun x ↦ ?_
  rw [← inner_conj_symm, ← hη x, inner_conj_symm]

/-- `S.complexAdjointGenerator hS` is a closed unbounded `ℂ`-linear operator on `X`. -/
theorem isClosed_complexAdjointGenerator (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) : (S.complexAdjointGenerator hS).IsClosed :=
  LinearPMap.adjoint_isClosed (S.dense_complexGenerator_domain hS)

/-- **Hilbert-adjoint resolvent duality:** for every `μ ∈ ρ(A_ℂ)`, the bounded Hilbert adjoint
`(R(μ, A_ℂ))†` inverts `star μ • I - A*`. -/
theorem isResolventAt_complexAdjointGenerator_adjoint_resolvent
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {μ : ℂ}
    (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) :
    LinearPMap.IsResolventAt (S.complexAdjointGenerator hS) (star μ)
      (LinearPMap.resolvent (S.complexGenerator hS) μ).adjoint := by
  set R : X →L[ℂ] X := LinearPMap.resolvent (S.complexGenerator hS) μ
  have hpair (y : X) (x : (S.complexGenerator hS).domain) :
      ⟪S.complexGenerator hS x, R.adjoint y⟫_ℂ = ⟪(x : X), star μ • R.adjoint y - y⟫_ℂ := by
    have hRx : R (S.complexGenerator hS x) = μ • R (x : X) - (x : X) :=
      (LinearPMap.resolvent_apply_comm hμ x).trans (LinearPMap.apply_resolvent hμ (x : X))
    rw [ContinuousLinearMap.adjoint_inner_right, hRx, inner_sub_left, inner_smul_left,
      inner_sub_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, RCLike.star_def]
  have hmem (y : X) : R.adjoint y ∈ (S.complexAdjointGenerator hS).domain :=
    (S.mem_complexAdjointGenerator_domain_iff hS _).mpr ⟨star μ • R.adjoint y - y, hpair y⟩
  refine ⟨hmem, fun y ↦ ?_, fun ψ ↦ ?_⟩
  · rw [S.complexAdjointGenerator_apply_eq hS ⟨R.adjoint y, hmem y⟩ (hpair y), sub_sub_cancel]
  · refine ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_sub_left, inner_smul_left,
      RCLike.star_def, RCLike.conj_conj,
      S.inner_complexAdjointGenerator_eq_inner_complexGenerator hS ψ
        ⟨R y, LinearPMap.resolvent_mem_domain hμ y⟩,
      ← inner_smul_right, ← inner_sub_right, LinearPMap.smul_sub_apply_resolvent hμ y]

/-- Every `μ ∈ ρ(A_ℂ)` has `star μ ∈ ρ(A*)`. -/
theorem mem_resolventSet_complexAdjointGenerator_of_mem (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {μ : ℂ}
    (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) :
    star μ ∈ LinearPMap.continuousResolventSet (S.complexAdjointGenerator hS) :=
  (S.isResolventAt_complexAdjointGenerator_adjoint_resolvent hS hμ).mem_continuousResolventSet

/-- For every `μ ∈ ρ(A_ℂ)`, `R(star μ, A*) = R(μ, A_ℂ)†`. -/
theorem resolvent_complexAdjointGenerator_eq_adjoint (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {μ : ℂ}
    (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) :
    LinearPMap.resolvent (S.complexAdjointGenerator hS) (star μ) =
      (LinearPMap.resolvent (S.complexGenerator hS) μ).adjoint :=
  LinearPMap.resolvent_eq_of_isResolventAt
    (S.isResolventAt_complexAdjointGenerator_adjoint_resolvent hS hμ)

/-- Characterization of adjoint eigenvectors `A* ψ = star lam • ψ` via the dual pairing against
`A_ℂ`: `A* ψ = star lam • ψ` iff `⟪ψ, A_ℂ x⟫_ℂ = lam * ⟪ψ, x⟫_ℂ` for all `x ∈ dom(A_ℂ)`. -/
theorem complexAdjointGenerator_eq_star_smul_iff (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (ψ : (S.complexAdjointGenerator hS).domain) (lam : ℂ) :
    S.complexAdjointGenerator hS ψ = star lam • (ψ : X) ↔
      ∀ x : (S.complexGenerator hS).domain,
        ⟪(ψ : X), S.complexGenerator hS x⟫_ℂ = lam * ⟪(ψ : X), (x : X)⟫_ℂ := by
  constructor
  · intro heig x
    rw [← S.inner_complexAdjointGenerator_eq_inner_complexGenerator hS ψ x, heig,
      inner_smul_left, RCLike.star_def, RCLike.conj_conj]
  · intro hpair
    refine S.complexAdjointGenerator_apply_eq hS ψ fun x ↦ ?_
    rw [← inner_conj_symm, hpair x, map_mul, inner_conj_symm, inner_smul_right, RCLike.star_def]

/-- **Semigroup matrix-element evolution along an adjoint eigenvector:** if
`S.complexAdjointGenerator hS ψ = star lam • ψ`, then `⟪ψ, S t x⟫_ℂ = exp (lam * t) * ⟪ψ, x⟫_ℂ`
for every `t : ℝ≥0` and every `x : X`. -/
theorem inner_apply_eq_exp_mul_of_adjoint_eigenvector (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {ψ : (S.complexAdjointGenerator hS).domain} {lam : ℂ}
    (heig : S.complexAdjointGenerator hS ψ = star lam • (ψ : X)) (t : ℝ≥0) (x : X) :
    ⟪(ψ : X), S t x⟫_ℂ = Complex.exp (lam * (t : ℂ)) * ⟪(ψ : X), x⟫_ℂ := by
  have hpair := (S.complexAdjointGenerator_eq_star_smul_iff hS ψ lam).mp heig
  have hdom_eq : ∀ y : (S.complexGenerator hS).domain,
      ⟪(ψ : X), S t (y : X)⟫_ℂ = Complex.exp (lam * (t : ℂ)) * ⟪(ψ : X), (y : X)⟫_ℂ := by
    intro y
    let y0 : X := (y : X)
    have hyR : y0 ∈ S.domain :=
      (S.mem_complexDomain_iff hS _).mp ((S.complexGenerator_domain hS) ▸ y.property)
    let g : ℝ → ℂ := fun s ↦ ⟪(ψ : X), S.realOperator s y0⟫_ℂ
    let e : ℝ → ℂ := fun s ↦ Complex.exp (-(lam * (s : ℂ)))
    let h : ℝ → ℂ := fun s ↦ e s * g s
    have hg_cont : ContinuousOn g (Set.Icc 0 (t : ℝ)) :=
      (innerSL ℂ (ψ : X)).continuous.comp_continuousOn
        ((S.realOperator_continuousOn_Ici y0).mono Set.Icc_subset_Ici_self)
    have he_cont : Continuous e := by fun_prop
    have hh_cont : ContinuousOn h (Set.Icc 0 (t : ℝ)) := he_cont.continuousOn.mul hg_cont
    have he_deriv : ∀ s : ℝ, HasDerivAt e (e s * (-lam)) s := fun s ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
      have h2 : HasDerivAt (fun u : ℝ ↦ -(lam * (u : ℂ))) (-lam) s :=
        (((h1.const_mul lam).neg).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      exact h2.cexp
    have hh_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) (t : ℝ),
        HasDerivWithinAt h 0 (Set.Ioi s) s := fun s hs ↦ by
      have horb :=
        (S.realOperator_hasDerivWithinAt hs.1.le (S.realOperator_mem_domain hyR)).mono
          Set.Ioi_subset_Ici_self
      have hg_s : HasDerivWithinAt g (lam * g s) (Set.Ioi s) s := by
        have hcomp :=
          ((innerSL ℂ (ψ : X)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s horb
        have hs_mem : S.realOperator s y0 ∈ (S.complexGenerator hS).domain := by
          rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS]
          exact S.realOperator_mem_domain hyR
        have hval : ((innerSL ℂ (ψ : X)).restrictScalars ℝ)
            (S.generator ⟨S.realOperator s y0,
              S.generator_domain.symm ▸ S.realOperator_mem_domain hyR⟩) = lam * g s := by
          change ⟪(ψ : X), S.generator _⟫_ℂ = lam * g s
          rw [← S.complexGenerator_apply hS ⟨S.realOperator s y0, hs_mem⟩,
            hpair ⟨S.realOperator s y0, hs_mem⟩]
        exact (hcomp.congr (fun _ _ ↦ rfl) rfl).congr_deriv hval
      exact (((he_deriv s).hasDerivWithinAt (s := Set.Ioi s)).mul hg_s).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.coe_nonneg
      hh_cont hh_deriv (intervalIntegrable_const (c := (0 : ℂ)))
    rw [intervalIntegral.integral_zero] at hftc
    have hht : h (t : ℝ) = h 0 := sub_eq_zero.mp hftc.symm
    have h0 : h 0 = ⟪(ψ : X), y0⟫_ℂ := by simp [h, e, g]
    have ht : h (t : ℝ) = Complex.exp (-(lam * (t : ℂ))) * ⟪(ψ : X), S t y0⟫_ℂ := by
      simp [h, e, g, S.realOperator_coe]
    rw [ht, h0] at hht
    calc ⟪(ψ : X), S t y0⟫_ℂ
        = Complex.exp (lam * (t : ℂ)) *
            (Complex.exp (-(lam * (t : ℂ))) * ⟪(ψ : X), S t y0⟫_ℂ) := by
          rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      _ = Complex.exp (lam * (t : ℂ)) * ⟪(ψ : X), y0⟫_ℂ := by rw [hht]
  have hcl : IsClosed {w : X | ⟪(ψ : X), S t w⟫_ℂ = Complex.exp (lam * (t : ℂ)) * ⟪(ψ : X), w⟫_ℂ} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  exact (hcl.closure_subset_iff.mpr fun w hw ↦ hdom_eq ⟨w, hw⟩)
    (S.dense_complexGenerator_domain hS x)

end TauCeti.Semigroups.StronglyContinuousSemigroup

namespace OperatorSemigroup

open TauCeti.Semigroups

namespace ComplexExtrapolationSpace

variable (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)

/-- Continuous `ℂ`-linear **extrapolation dual pairing**
`extrapDualPairing S hS ψ : ComplexExtrapolationSpace S hS →L[ℂ] ℂ` associated to an adjoint-domain
vector `ψ : (S.complexAdjointGenerator hS).domain`, extending `x ↦ ⟪(ψ : X), x⟫_ℂ`. -/
def extrapDualPairing (ψ : (S.complexAdjointGenerator hS).domain) :
    ComplexExtrapolationSpace S hS →L[ℂ] ℂ :=
  (innerSL ℂ (star ((S.extrapolationShift : ℝ) : ℂ) • (ψ : X) -
    S.complexAdjointGenerator hS ψ)).comp
    (canonicalResolventLiComplex S hS).toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional unfolding of `extrapDualPairing S hS ψ`. -/
theorem extrapDualPairing_def (ψ : (S.complexAdjointGenerator hS).domain) :
    extrapDualPairing S hS ψ =
      (innerSL ℂ (star ((S.extrapolationShift : ℝ) : ℂ) • (ψ : X) -
        S.complexAdjointGenerator hS ψ)).comp
        (canonicalResolventLiComplex S hS).toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [extrapDualPairing]

@[grind =]
theorem extrapDualPairing_apply (ψ : (S.complexAdjointGenerator hS).domain)
    (z : ComplexExtrapolationSpace S hS) :
    extrapDualPairing S hS ψ z =
      ⟪star ((S.extrapolationShift : ℝ) : ℂ) • (ψ : X) - S.complexAdjointGenerator hS ψ,
        canonicalResolventLiComplex S hS z⟫_ℂ := by
  rw [extrapDualPairing]; rfl

/-- Operator norm of `extrapDualPairing S hS ψ`. -/
@[simp]
theorem norm_extrapDualPairing (ψ : (S.complexAdjointGenerator hS).domain) :
    ‖extrapDualPairing S hS ψ‖ =
      ‖star ((S.extrapolationShift : ℝ) : ℂ) • (ψ : X) - S.complexAdjointGenerator hS ψ‖ := by
  rw [extrapDualPairing_def, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
    innerSL_apply_norm]

/-- **Extension property of `extrapDualPairing`:** on every embedded vector `embedCLM S hS x`
(`x : X`), `extrapDualPairing S hS ψ (embedCLM S hS x) = ⟪(ψ : X), x⟫_ℂ`. -/
@[simp, grind =]
theorem extrapDualPairing_embedCLM (ψ : (S.complexAdjointGenerator hS).domain) (x : X) :
    extrapDualPairing S hS ψ (embedCLM S hS x) = ⟪(ψ : X), x⟫_ℂ := by
  have hlam0 := S.extrapolationShift_mem_resolventSet_complexGenerator hS
  rw [extrapDualPairing_apply, canonicalResolventLiComplex_apply_embedCLM, inner_sub_left,
    inner_smul_left, RCLike.star_def, RCLike.conj_conj,
    S.inner_complexAdjointGenerator_eq_inner_complexGenerator hS ψ
      ⟨LinearPMap.resolvent (S.complexGenerator hS) ((S.extrapolationShift : ℝ) : ℂ) x,
        LinearPMap.resolvent_mem_domain hlam0 x⟩,
    ← inner_smul_right, ← inner_sub_right, LinearPMap.smul_sub_apply_resolvent hlam0 x]

/-- **Spectral evolution of `extrapDualPairing` along `extSemigroup`:** if
`S.complexAdjointGenerator hS ψ = star lam • (ψ : X)`, then
`extrapDualPairing S hS ψ (extSemigroup S hS t z) = exp (lam * t) * extrapDualPairing S hS ψ z`
for all `t : ℝ≥0` and all `z : ComplexExtrapolationSpace S hS`. -/
theorem extrapDualPairing_extSemigroup_of_eigenvector
    {ψ : (S.complexAdjointGenerator hS).domain} {lam : ℂ}
    (heig : S.complexAdjointGenerator hS ψ = star lam • (ψ : X))
    (t : ℝ≥0) (z : ComplexExtrapolationSpace S hS) :
    extrapDualPairing S hS ψ (extSemigroup S hS t z) =
      Complex.exp (lam * (t : ℂ)) * extrapDualPairing S hS ψ z := by
  have hfun : (fun w : ComplexExtrapolationSpace S hS ↦
        extrapDualPairing S hS ψ (extSemigroup S hS t w)) =
      fun w ↦ Complex.exp (lam * (t : ℂ)) * extrapDualPairing S hS ψ w := by
    refine (denseRange_embedCLM S hS).equalizer (by fun_prop) (by fun_prop) <| funext fun x ↦ ?_
    simp only [Function.comp_apply, extSemigroup_apply_embedCLM, extrapDualPairing_embedCLM]
    exact S.inner_apply_eq_exp_mul_of_adjoint_eigenvector hS heig t x
  exact congrFun hfun z

/-- Conjugate-parameter form of `extrapDualPairing_extSemigroup_of_eigenvector`: if
`S.complexAdjointGenerator hS ψ = μ • (ψ : X)`, then
`extrapDualPairing S hS ψ (extSemigroup S hS t z)` equals
`exp (star μ * t) * extrapDualPairing S hS ψ z`. -/
theorem extrapDualPairing_extSemigroup_of_apply_eq_smul
    {ψ : (S.complexAdjointGenerator hS).domain} {μ : ℂ}
    (heig : S.complexAdjointGenerator hS ψ = μ • (ψ : X))
    (t : ℝ≥0) (z : ComplexExtrapolationSpace S hS) :
    extrapDualPairing S hS ψ (extSemigroup S hS t z) =
      Complex.exp (star μ * (t : ℂ)) * extrapDualPairing S hS ψ z :=
  extrapDualPairing_extSemigroup_of_eigenvector S hS (by simpa using heig) t z

end ComplexExtrapolationSpace
end OperatorSemigroup
end HilbertExtrapolation

/-! ### 2. Diagonal `ℓ^p` complex multiplication semigroup and `ℓ^2` eigenvectors -/

namespace OperatorSemigroup

open TauCeti.Semigroups

section LpComplexMultiplication

/-- Helper packaging a strongly continuous family of `ℂ`-linear operators `F : ℝ≥0 → X →L[ℂ] X`
into a `StronglyContinuousSemigroup X` over `NormedSpace.complexToReal`. -/
private def ofComplexCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : ℝ≥0 → X →L[ℂ] X) (h0 : F 0 = ContinuousLinearMap.id ℂ X)
    (hadd : ∀ s t, F (s + t) = (F s).comp (F t))
    (hcont : ∀ x, ContinuousAt (fun t ↦ F t x) 0) :
    StronglyContinuousSemigroup X where
  toFun t := (F t).restrictScalars ℝ
  map_zero' := by ext x; simp [h0]
  map_add' s t := by ext x; simp [hadd]
  continuousAt_zero' := hcont

private theorem isComplexLinear_ofComplexCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : ℝ≥0 → X →L[ℂ] X) (h0 : F 0 = ContinuousLinearMap.id ℂ X)
    (hadd : ∀ s t, F (s + t) = (F s).comp (F t))
    (hcont : ∀ x, ContinuousAt (fun t ↦ F t x) 0) :
    (ofComplexCLM F h0 hadd hcont).IsComplexLinear :=
  (ofComplexCLM F h0 hadd hcont).isComplexLinear_iff.mpr fun t c x ↦ (F t).map_smul c x

private theorem hasGrowthBound_ofComplexCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : ℝ≥0 → X →L[ℂ] X) (h0 : F 0 = ContinuousLinearMap.id ℂ X)
    (hadd : ∀ s t, F (s + t) = (F s).comp (F t))
    (hcont : ∀ x, ContinuousAt (fun t ↦ F t x) 0)
    {γ M : ℝ} (hM : 1 ≤ M) (hb : ∀ t : ℝ≥0, ‖F t‖ ≤ M * Real.exp (γ * (t : ℝ))) :
    (ofComplexCLM F h0 hadd hcont).HasGrowthBound γ M :=
  StronglyContinuousSemigroup.hasGrowthBound_of_bound hM fun t ht ↦ by
    rw [(ofComplexCLM F h0 hadd hcont).realOperator_def]
    have hnorm : ‖(ofComplexCLM F h0 hadd hcont) t.toNNReal‖ = ‖F t.toNNReal‖ :=
      ContinuousLinearMap.norm_restrictScalars (F t.toNNReal)
    rw [hnorm]
    simpa only [Real.coe_toNNReal t ht] using hb t.toNNReal

section GeneralLp

variable {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem lp_complex_exp_norm_le {lam : ι → ℂ} {γ : ℝ} (hγ : ∀ i, (lam i).re ≤ γ)
    (t : ℝ≥0) (i : ι) :
    ‖Complex.exp (lam i * (t : ℂ)) • ContinuousLinearMap.id ℂ ℂ‖ ≤ Real.exp (γ * (t : ℝ)) := by
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (lam i * (t : ℂ)).re = (lam i).re * (t : ℝ) := by simp [Complex.mul_re]
  rw [hre]
  exact mul_le_mul_of_nonneg_right (hγ i) t.coe_nonneg

private def lpComplexMulCLM (lam : ι → ℂ) (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ) (t : ℝ≥0) :
    lp (fun _ : ι ↦ ℂ) p →L[ℂ] lp (fun _ : ι ↦ ℂ) p :=
  lp.mapCLM p (fun i ↦ Complex.exp (lam i * (t : ℂ)) • ContinuousLinearMap.id ℂ ℂ)
    (Real.exp_nonneg (hbdd.choose * (t : ℝ)))
    (lp_complex_exp_norm_le hbdd.choose_spec t)

private theorem lpComplexMulCLM_apply (lam : ι → ℂ) (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ)
    (t : ℝ≥0) (x : lp (fun _ : ι ↦ ℂ) p) (i : ι) :
    lpComplexMulCLM lam hbdd t x i = Complex.exp (lam i * (t : ℂ)) * x i := by
  simp [lpComplexMulCLM]

private theorem lpComplexMulCLM_norm_le_of_bound (lam : ι → ℂ)
    (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ) {γ : ℝ} (hγ : ∀ i, (lam i).re ≤ γ) (t : ℝ≥0) :
    ‖lpComplexMulCLM (p := p) lam hbdd t‖ ≤ Real.exp (γ * (t : ℝ)) := by
  have heq : lpComplexMulCLM (p := p) lam hbdd t =
      lp.mapCLM p (fun i ↦ Complex.exp (lam i * (t : ℂ)) • ContinuousLinearMap.id ℂ ℂ)
        (Real.exp_nonneg (γ * (t : ℝ))) (lp_complex_exp_norm_le hγ t) := by
    ext x i; simp [lpComplexMulCLM_apply]
  rw [heq]
  exact lp.norm_mapCLM_le p _ (Real.exp_nonneg _) (lp_complex_exp_norm_le hγ t)

private theorem lpComplexMulCLM_single [DecidableEq ι] (lam : ι → ℂ)
    (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ) (t : ℝ≥0) (i : ι) (a : ℂ) :
    lpComplexMulCLM (p := p) lam hbdd t (lp.single p i a) =
      lp.single p i (Complex.exp (lam i * (t : ℂ)) * a) := by
  ext j
  by_cases h : j = i
  · subst j; simp [lpComplexMulCLM_apply]
  · simp [lpComplexMulCLM_apply, lp.single_apply, h]

private theorem lpComplexMulCLM_zero (lam : ι → ℂ) (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ) :
    lpComplexMulCLM (p := p) lam hbdd 0 = ContinuousLinearMap.id ℂ _ := by
  ext x i; simp [lpComplexMulCLM_apply]

private theorem lpComplexMulCLM_add (lam : ι → ℂ) (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ)
    (s t : ℝ≥0) :
    lpComplexMulCLM (p := p) lam hbdd (s + t) =
      (lpComplexMulCLM lam hbdd s).comp (lpComplexMulCLM lam hbdd t) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, lpComplexMulCLM_apply, NNReal.coe_add,
    Complex.ofReal_add]
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring

private theorem lpComplexMulCLM_continuousAt_zero (hp : p ≠ ∞) (lam : ι → ℂ)
    (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ) (x : lp (fun _ : ι ↦ ℂ) p) :
    ContinuousAt (fun t : ℝ≥0 ↦ lpComplexMulCLM lam hbdd t x) 0 := by
  classical
  let D : Set (lp (fun _ : ι ↦ ℂ) p) :=
    {y | ∃ (s : Finset ι) (a : ι → ℂ), y = ∑ i ∈ s, lp.single p i (a i)}
  have hD : Dense D := fun y ↦
    mem_closure_of_tendsto (lp.hasSum_single hp y)
      (Eventually.of_forall fun s ↦ ⟨s, y, rfl⟩)
  have hsingle (i : ι) (a : ℂ) :
      ContinuousAt (fun t : ℝ≥0 ↦ lpComplexMulCLM (p := p) lam hbdd t (lp.single p i a)) 0 := by
    simp_rw [lpComplexMulCLM_single]
    exact (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ ℂ) p i).continuous.continuousAt.comp
      (by fun_prop)
  let γ₀ : ℝ := max hbdd.choose 0
  have hγ₀ : ∀ i, (lam i).re ≤ γ₀ := fun i ↦ (hbdd.choose_spec i).trans (le_max_left _ _)
  have hγ₀_nn : 0 ≤ γ₀ := le_max_right _ _
  have hev_bdd : ∀ᶠ t : ℝ≥0 in 𝓝 0, ‖lpComplexMulCLM (p := p) lam hbdd t‖ ≤ Real.exp γ₀ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ≥0) zero_lt_one] with t ht
    have ht1 : (t : ℝ) ≤ 1 := by
      have hdist : dist t 0 < 1 := Metric.mem_ball.mp ht
      simpa [NNReal.dist_eq, abs_of_nonneg t.coe_nonneg] using hdist.le
    exact (lpComplexMulCLM_norm_le_of_bound lam hbdd hγ₀ t).trans
      (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left ht1 hγ₀_nn).trans_eq (mul_one γ₀)))
  rw [ContinuousAt, lpComplexMulCLM_zero]
  refine ContinuousLinearMap.tendsto_apply_of_dense hD hev_bdd ?_ x
  rintro y ⟨s, a, rfl⟩
  simp_rw [map_sum]
  simpa only [lpComplexMulCLM_zero, ContinuousLinearMap.id_apply] using
    (tendsto_finsetSum s fun i _ ↦ (hsingle i (a i)).tendsto)

/-- **Diagonal complex multiplication semigroup on `ℓ^p(ι, ℂ)`** (`1 ≤ p < ∞`) for any complex
multiplier `lam : ι → ℂ` whose real parts are bounded above (`∃ γ : ℝ, ∀ i, (lam i).re ≤ γ`),
acting coordinatewise by `(S(t) x)_i = exp (lam i * t) * x i`. -/
def ofLpComplexMultiplication (hp : p ≠ ∞) (lam : ι → ℂ)
    (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ) :=
  ofComplexCLM (X := lp (fun _ : ι ↦ ℂ) p) (lpComplexMulCLM lam hbdd)
    (lpComplexMulCLM_zero lam hbdd) (lpComplexMulCLM_add lam hbdd)
    (lpComplexMulCLM_continuousAt_zero hp lam hbdd)

/-- Coordinatewise action of `ofLpComplexMultiplication` at nonnegative time `t : ℝ≥0`. -/
@[simp, grind =]
theorem ofLpComplexMultiplication_apply_apply_apply (hp : p ≠ ∞) (lam : ι → ℂ)
    (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ) (t : ℝ≥0) (x : lp (fun _ : ι ↦ ℂ) p) (i : ι) :
    ofLpComplexMultiplication hp lam hbdd t x i = Complex.exp (lam i * (t : ℂ)) * x i :=
  lpComplexMulCLM_apply lam hbdd t x i

/-- Coordinatewise action of `(ofLpComplexMultiplication hp lam hbdd).realOperator t` for
`t ≥ 0`. -/
theorem ofLpComplexMultiplication_realOperator_apply_apply (hp : p ≠ ∞) (lam : ι → ℂ)
    (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ) {t : ℝ} (ht : 0 ≤ t)
    (x : lp (fun _ : ι ↦ ℂ) p) (i : ι) :
    (ofLpComplexMultiplication hp lam hbdd).realOperator t x i =
      Complex.exp (lam i * (t : ℂ)) * x i := by
  rw [(ofLpComplexMultiplication hp lam hbdd).realOperator_def,
    ofLpComplexMultiplication_apply_apply_apply, Real.coe_toNNReal t ht]

/-- `ofLpComplexMultiplication hp lam hbdd` is complex linear. -/
theorem isComplexLinear_ofLpComplexMultiplication (hp : p ≠ ∞) (lam : ι → ℂ)
    (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ) :
    (ofLpComplexMultiplication hp lam hbdd).IsComplexLinear :=
  isComplexLinear_ofComplexCLM _ _ _ _

/-- For any real upper bound `γ` with `∀ i, (lam i).re ≤ γ`, `ofLpComplexMultiplication hp lam hbdd`
satisfies the exponential growth bound `(γ, 1)`. -/
theorem ofLpComplexMultiplication_hasGrowthBound (hp : p ≠ ∞) (lam : ι → ℂ)
    (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ) {γ : ℝ} (hγ : ∀ i, (lam i).re ≤ γ) :
    (ofLpComplexMultiplication hp lam hbdd).HasGrowthBound γ 1 :=
  hasGrowthBound_ofComplexCLM _ _ _ _ le_rfl fun t ↦ by
    simpa only [one_mul] using lpComplexMulCLM_norm_le_of_bound lam hbdd hγ t

private def lpComplexMulDomain (lam : ι → ℂ) : Submodule ℂ (lp (fun _ : ι ↦ ℂ) p) where
  carrier := {x | Memℓp (fun i ↦ lam i * x i) p}
  zero_mem' := by
    have h0 : (fun i : ι ↦ lam i * ((0 : lp (fun _ : ι ↦ ℂ) p) i)) = 0 := by ext i; simp
    rw [Set.mem_ofPred_eq, h0]
    exact zero_memℓp
  add_mem' := fun {x y} hx hy ↦ by
    have h : (fun i ↦ lam i * ((x + y : lp (fun _ : ι ↦ ℂ) p) i)) =
        (fun i ↦ lam i * x i) + (fun i ↦ lam i * y i) := by ext i; simp [mul_add]
    rw [Set.mem_ofPred_eq, h]
    exact hx.add hy
  smul_mem' := fun c {x} hx ↦ by
    have h : (fun i ↦ lam i * ((c • x : lp (fun _ : ι ↦ ℂ) p) i)) =
        c • (fun i ↦ lam i * x i) := by ext i; simp [smul_eq_mul]; ring
    rw [Set.mem_ofPred_eq, h]
    exact hx.const_smul c

private def lpComplexMulPMap (lam : ι → ℂ) :
    lp (fun _ : ι ↦ ℂ) p →ₗ.[ℂ] lp (fun _ : ι ↦ ℂ) p where
  domain := lpComplexMulDomain lam
  toFun :=
    { toFun := fun x ↦ ⟨fun i ↦ lam i * (x : lp (fun _ : ι ↦ ℂ) p) i, x.property⟩
      map_add' := fun x y ↦ by
        ext i
        change lam i * ((x + y : _) : lp (fun _ : ι ↦ ℂ) p) i =
          lam i * (x : lp (fun _ : ι ↦ ℂ) p) i + lam i * (y : lp (fun _ : ι ↦ ℂ) p) i
        simp [mul_add]
      map_smul' := fun c x ↦ by
        ext i
        change lam i * ((c • x : _) : lp (fun _ : ι ↦ ℂ) p) i =
          c * (lam i * (x : lp (fun _ : ι ↦ ℂ) p) i)
        simp [smul_eq_mul]; ring }

/-- On any vector in the complex generator domain of `ofLpComplexMultiplication`, the complex
generator acts coordinatewise by `lam i * x i`. -/
theorem ofLpComplexMultiplication_complexGenerator_apply_apply (hp : p ≠ ∞) (lam : ι → ℂ)
    (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ)
    (x : ((ofLpComplexMultiplication hp lam hbdd).complexGenerator
      (isComplexLinear_ofLpComplexMultiplication hp lam hbdd)).domain)
    (i : ι) :
    ((ofLpComplexMultiplication hp lam hbdd).complexGenerator
      (isComplexLinear_ofLpComplexMultiplication hp lam hbdd) x :
        lp (fun _ : ι ↦ ℂ) p) i =
      lam i * (x : lp (fun _ : ι ↦ ℂ) p) i := by
  let S := ofLpComplexMultiplication hp lam hbdd
  let hS := isComplexLinear_ofLpComplexMultiplication hp lam hbdd
  let x0 : lp (fun _ : ι ↦ ℂ) p := (x : lp (fun _ : ι ↦ ℂ) p)
  have hxR : x0 ∈ S.domain :=
    (S.mem_complexDomain_iff hS _).mp ((S.complexGenerator_domain hS) ▸ x.property)
  have htend_vec := S.generator_tendsto ⟨x0, hxR⟩
  have heval := ((lp.evalCLM ℂ (fun _ : ι ↦ ℂ) p i).continuous.tendsto _).comp htend_vec
  have hderiv : HasDerivAt (fun t : ℝ ↦ Complex.exp (lam i * (t : ℂ)) * x0 i)
      (lam i * x0 i) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ ↦ lam i * (t : ℂ)) (lam i) 0 :=
      ((h1.const_mul (lam i)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact ((h2.cexp).mul_const (x0 i)).congr_deriv (by simp)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
    (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht)
  have hslope' : Tendsto
      (fun t : ℝ ↦ (lp.evalCLM ℂ (fun _ : ι ↦ ℂ) p i)
        ((1 / t) • (S.realOperator t x0 - x0)))
      (𝓝[>] (0 : ℝ)) (𝓝 (lam i * x0 i)) := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [slope_def_module, sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_mul]
    change t⁻¹ • (Complex.exp (lam i * (t : ℂ)) * x0 i - x0 i) =
      (1 / t) • ((S.realOperator t x0) i - x0 i)
    rw [ofLpComplexMultiplication_realOperator_apply_apply hp lam hbdd ht.le, one_div]
  have hlim := tendsto_nhds_unique heval hslope'
  rw [S.complexGenerator_apply hS x]
  exact hlim

private theorem complexGenerator_ofLpComplexMultiplication_eq_pmap (hp : p ≠ ∞) (lam : ι → ℂ)
    (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ) :
    (ofLpComplexMultiplication hp lam hbdd).complexGenerator
      (isComplexLinear_ofLpComplexMultiplication hp lam hbdd) = lpComplexMulPMap lam := by
  let S := ofLpComplexMultiplication hp lam hbdd
  let hS := isComplexLinear_ofLpComplexMultiplication hp lam hbdd
  have hle : S.complexGenerator hS ≤ lpComplexMulPMap lam := by
    refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
    · have hfn : (fun i ↦ lam i * x i) = ⇑(S.complexGenerator hS ⟨x, hx⟩) := by
        ext i
        exact (ofLpComplexMultiplication_complexGenerator_apply_apply hp lam hbdd ⟨x, hx⟩ i).symm
      change Memℓp (fun i ↦ lam i * x i) p
      rw [hfn]; exact lp.memℓp _
    · ext i
      rw [ofLpComplexMultiplication_complexGenerator_apply_apply hp lam hbdd x i, hxy]; rfl
  let μ₀ : ℝ := max S.canonicalGrowthOmega hbdd.choose + 1
  have hμ₀_S : (μ₀ : ℂ) ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS) :=
    S.mem_continuousResolventSet_complexGenerator hS S.canonicalGrowthBound
      (by simp only [Complex.ofReal_re, μ₀]
          linarith [le_max_left S.canonicalGrowthOmega hbdd.choose])
  have hsub_ge : ∀ i, 1 ≤ ‖(μ₀ : ℂ) - lam i‖ := fun i ↦ by
    have hre : 1 ≤ ((μ₀ : ℂ) - lam i).re := by
      simp only [Complex.sub_re, Complex.ofReal_re, μ₀]
      linarith [hbdd.choose_spec i, le_max_right S.canonicalGrowthOmega hbdd.choose]
    exact hre.trans (Complex.re_le_norm _)
  have hinv_le : ∀ i, ‖((μ₀ : ℂ) - lam i)⁻¹ • ContinuousLinearMap.id ℂ ℂ‖ ≤ 1 := fun i ↦ by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_inv]
    exact inv_le_one_of_one_le₀ (hsub_ge i)
  let R₀ : lp (fun _ : ι ↦ ℂ) p →L[ℂ] lp (fun _ : ι ↦ ℂ) p :=
    lp.mapCLM p (fun i ↦ ((μ₀ : ℂ) - lam i)⁻¹ • ContinuousLinearMap.id ℂ ℂ) zero_le_one hinv_le
  have hR₀_apply : ∀ (y : lp (fun _ : ι ↦ ℂ) p) (i : ι), R₀ y i = ((μ₀ : ℂ) - lam i)⁻¹ * y i :=
    fun y i ↦ by simp [R₀]
  have hne : ∀ i, (μ₀ : ℂ) - lam i ≠ 0 := fun i h0 ↦ by
    have h1 := hsub_ge i; rw [h0, norm_zero] at h1; linarith
  have hmem_R₀ : ∀ y : lp (fun _ : ι ↦ ℂ) p, R₀ y ∈ (lpComplexMulPMap lam).domain := fun y ↦ by
    have hfn : (fun i ↦ lam i * R₀ y i) = ⇑((μ₀ : ℂ) • R₀ y - y) := by
      ext i
      simp only [hR₀_apply, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      field_simp [hne i]; ring
    change Memℓp (fun i ↦ lam i * R₀ y i) p
    rw [hfn]; exact lp.memℓp _
  have hres_pmap : LinearPMap.IsResolventAt (lpComplexMulPMap lam) (μ₀ : ℂ) R₀ :=
    { mem_domain := hmem_R₀
      smul_sub_apply := fun y ↦ by
        ext i
        change (μ₀ : ℂ) * R₀ y i - lam i * R₀ y i = y i
        rw [hR₀_apply, ← sub_mul, mul_inv_cancel_left₀ (hne i)]
      apply_smul_sub := fun x ↦ by
        ext i
        rw [hR₀_apply]
        change ((μ₀ : ℂ) - lam i)⁻¹ *
            ((μ₀ : ℂ) * (x : lp (fun _ : ι ↦ ℂ) p) i - lam i * (x : lp (fun _ : ι ↦ ℂ) p) i) =
          (x : lp (fun _ : ι ↦ ℂ) p) i
        rw [← sub_mul, inv_mul_cancel_left₀ (hne i)] }
  exact LinearPMap.eq_of_le_of_mem_continuousResolventSet hle hμ₀_S
    hres_pmap.mem_continuousResolventSet

/-- **Natural domain of `ofLpComplexMultiplication`:** `x` belongs to the complex generator domain
if and only if `Memℓp (fun i ↦ lam i * x i) p`. -/
@[grind =]
theorem ofLpComplexMultiplication_mem_complexDomain_iff (hp : p ≠ ∞) (lam : ι → ℂ)
    (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ) (x : lp (fun _ : ι ↦ ℂ) p) :
    x ∈ ((ofLpComplexMultiplication hp lam hbdd).complexGenerator
      (isComplexLinear_ofLpComplexMultiplication hp lam hbdd)).domain ↔
      Memℓp (fun i ↦ lam i * x i) p := by
  rw [complexGenerator_ofLpComplexMultiplication_eq_pmap]; rfl

/-- Every standard basis vector `lp.single p k a` lies in the complex generator domain of
`ofLpComplexMultiplication`. -/
theorem single_mem_complexGenerator_ofLpComplexMultiplication [DecidableEq ι] (hp : p ≠ ∞)
    (lam : ι → ℂ) (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ) (k : ι) (a : ℂ) :
    lp.single (E := fun _ : ι ↦ ℂ) p k a ∈
      ((ofLpComplexMultiplication hp lam hbdd).complexGenerator
        (isComplexLinear_ofLpComplexMultiplication hp lam hbdd)).domain := by
  rw [ofLpComplexMultiplication_mem_complexDomain_iff]
  have hfn : (fun i ↦ lam i * (lp.single (E := fun _ : ι ↦ ℂ) p k a : lp _ p) i) =
      ⇑(lp.single (E := fun _ : ι ↦ ℂ) p k (lam k * a)) := by
    ext i
    by_cases h : i = k
    · subst i; simp
    · simp [lp.single_apply, h]
  rw [hfn]; exact lp.memℓp _

/-- **Standard basis eigenvector of `complexGenerator`:** on `ℓ^p(ι, ℂ)`, `lp.single p k 1` is an
eigenvector of `(ofLpComplexMultiplication hp lam hbdd).complexGenerator` with eigenvalue
`lam k`. -/
theorem ofLpComplexMultiplication_complexGenerator_single [DecidableEq ι] (hp : p ≠ ∞)
    (lam : ι → ℂ) (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ) (k : ι) :
    (ofLpComplexMultiplication hp lam hbdd).complexGenerator
      (isComplexLinear_ofLpComplexMultiplication hp lam hbdd)
      ⟨lp.single p k 1,
        single_mem_complexGenerator_ofLpComplexMultiplication hp lam hbdd k 1⟩ =
      lam k • lp.single (E := fun _ : ι ↦ ℂ) p k (1 : ℂ) := by
  ext i
  rw [ofLpComplexMultiplication_complexGenerator_apply_apply]
  by_cases h : i = k
  · subst i; simp
  · simp [lp.single_apply, h]

end GeneralLp

section L2Adjoint

variable {ι : Type*}

/-- **Domain of the Hilbert adjoint generator of `ofLpComplexMultiplication` on `ℓ^2(ι, ℂ)`:**
`ψ ∈ dom(A*)` iff `Memℓp (fun i ↦ star (lam i) * ψ i) 2`. -/
@[simp, grind =]
theorem ofLpComplexMultiplication_mem_complexAdjointGenerator_domain_iff (lam : ι → ℂ)
    (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ) (ψ : lp (fun _ : ι ↦ ℂ) 2) :
    ψ ∈ ((ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam hbdd).complexAdjointGenerator
      (isComplexLinear_ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam hbdd)).domain ↔
      Memℓp (fun i ↦ star (lam i) * ψ i) 2 := by
  classical
  let S := ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam hbdd
  let hS := isComplexLinear_ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam hbdd
  rw [S.mem_complexAdjointGenerator_domain_iff hS]
  constructor
  · rintro ⟨η, hη⟩
    have hcoord : ∀ k : ι, η k = star (lam k) * ψ k := fun k ↦ by
      have hk := hη ⟨lp.single 2 k 1,
        single_mem_complexGenerator_ofLpComplexMultiplication
          (p := 2) ENNReal.ofNat_ne_top lam hbdd k 1⟩
      rw [ofLpComplexMultiplication_complexGenerator_single, inner_smul_left,
        lp.inner_single_left, lp.inner_single_left] at hk
      simp only [RCLike.inner_apply, map_one, mul_one, RCLike.star_def] at hk ⊢
      exact hk.symm
    have hfn : (fun i ↦ star (lam i) * ψ i) = ⇑η := funext fun i ↦ (hcoord i).symm
    rw [hfn]; exact lp.memℓp η
  · intro hmem
    let η : lp (fun _ : ι ↦ ℂ) 2 := ⟨fun i ↦ star (lam i) * ψ i, hmem⟩
    refine ⟨η, fun x ↦ ?_⟩
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun i ↦ ?_
    rw [ofLpComplexMultiplication_complexGenerator_apply_apply]
    simp only [η, lp.coe_mk, RCLike.inner_apply, map_mul, Complex.star_def]; ring

/-- Coordinatewise action `(A* ψ)_i = star (lam i) * ψ i` of the Hilbert adjoint generator on
`ℓ^2(ι, ℂ)`. -/
@[simp, grind =]
theorem ofLpComplexMultiplication_complexAdjointGenerator_apply_apply (lam : ι → ℂ)
    (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ)
    (ψ : ((ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam hbdd).complexAdjointGenerator
      (isComplexLinear_ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam hbdd)).domain)
    (i : ι) :
    ((ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam hbdd).complexAdjointGenerator
      (isComplexLinear_ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam hbdd) ψ :
        lp (fun _ : ι ↦ ℂ) 2) i =
      star (lam i) * (ψ : lp (fun _ : ι ↦ ℂ) 2) i := by
  let S := ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam hbdd
  let hS := isComplexLinear_ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam hbdd
  have hmem : Memℓp (fun j ↦ star (lam j) * (ψ : lp (fun _ : ι ↦ ℂ) 2) j) 2 :=
    (ofLpComplexMultiplication_mem_complexAdjointGenerator_domain_iff lam hbdd
      (ψ : lp (fun _ : ι ↦ ℂ) 2)).mp ψ.property
  let η : lp (fun _ : ι ↦ ℂ) 2 := ⟨fun j ↦ star (lam j) * (ψ : lp (fun _ : ι ↦ ℂ) 2) j, hmem⟩
  have heq : S.complexAdjointGenerator hS ψ = η := by
    refine S.complexAdjointGenerator_apply_eq hS ψ fun x ↦ ?_
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun j ↦ ?_
    rw [ofLpComplexMultiplication_complexGenerator_apply_apply]
    simp only [η, lp.coe_mk, RCLike.inner_apply, map_mul, Complex.star_def]; ring
  rw [heq]
  rfl

/-- Every standard basis vector `lp.single 2 k a` belongs to `dom(A*)` on `ℓ^2(ι, ℂ)`. -/
theorem single_mem_complexAdjointGenerator_ofLpComplexMultiplication [DecidableEq ι]
    (lam : ι → ℂ) (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ) (k : ι) (a : ℂ) :
    lp.single (E := fun _ : ι ↦ ℂ) 2 k a ∈
      ((ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam hbdd).complexAdjointGenerator
        (isComplexLinear_ofLpComplexMultiplication
          (p := 2) ENNReal.ofNat_ne_top lam hbdd)).domain := by
  rw [ofLpComplexMultiplication_mem_complexAdjointGenerator_domain_iff]
  have hfn : (fun i ↦ star (lam i) * (lp.single (E := fun _ : ι ↦ ℂ) 2 k a : lp _ 2) i) =
      ⇑(lp.single (E := fun _ : ι ↦ ℂ) 2 k (star (lam k) * a)) := by
    ext i
    by_cases h : i = k
    · subst i; simp
    · simp [lp.single_apply, h]
  rw [hfn]; exact lp.memℓp _

/-- **Standard basis eigenvector of `complexAdjointGenerator`:** on `ℓ^2(ι, ℂ)`, `lp.single 2 k 1`
is an eigenvector of `complexAdjointGenerator` with eigenvalue `star (lam k)`. -/
@[simp]
theorem ofLpComplexMultiplication_complexAdjointGenerator_single [DecidableEq ι]
    (lam : ι → ℂ) (hbdd : ∃ γ : ℝ, ∀ i, (lam i).re ≤ γ) (k : ι) :
    (ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam hbdd).complexAdjointGenerator
      (isComplexLinear_ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam hbdd)
      ⟨lp.single 2 k 1,
        single_mem_complexAdjointGenerator_ofLpComplexMultiplication lam hbdd k 1⟩ =
      star (lam k) • lp.single (E := fun _ : ι ↦ ℂ) 2 k (1 : ℂ) := by
  ext i
  rw [ofLpComplexMultiplication_complexAdjointGenerator_apply_apply]
  by_cases h : i = k
  · subst i; simp
  · simp [lp.single_apply, h]

end L2Adjoint
end LpComplexMultiplication

/-! ### 3. Concrete `ℓ^2(ℕ, ℂ)` non-vacuity and spectral dual-pairing witnesses -/

section ConcreteWitnesses

private theorem harmonicSeq_memℓp : Memℓp (fun n : ℕ ↦ ((n + 1 : ℂ))⁻¹) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hsum : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr
      (by simpa only [one_div] using Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine hsum.congr fun n ↦ ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnorm : ‖((n + 1 : ℂ))⁻¹‖ = ((n : ℝ) + 1)⁻¹ := by
    rw [norm_inv, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hn.le]
  rw [ENNReal.toReal_ofNat, Real.rpow_two, hnorm, inv_pow]; push_cast; rfl

private def harmonicSeqLpTwo : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n : ℕ ↦ ((n + 1 : ℂ))⁻¹, harmonicSeq_memℓp⟩

/-- **General singular extrapolation and spectral dual-pairing criterion on `ℓ^2(ℕ, ℂ)`:** for any
complex multiplier `lam : ℕ → ℂ` with real parts bounded above and any `v : ℓ^2(ℕ, ℂ)` outside the
complex generator domain whose coordinates are all nonzero, `embedCLM` is not surjective and for
every mode `k : ℕ` the extrapolated vector `z = (canonicalResolventLiComplex).symm v` lies outside
`range (embedCLM)` with nonzero `extrapDualPairing` against `lp.single 2 k 1` evolving as
`exp (lam k * t)`. -/
theorem lp_two_singular_extrap_witness_of_notMem (lam : ℕ → ℂ)
    (hbdd : ∃ γ : ℝ, ∀ n, (lam n).re ≤ γ) {v : lp (fun _ : ℕ ↦ ℂ) 2}
    (hv : v ∉
      ((ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam hbdd).complexGenerator
        (isComplexLinear_ofLpComplexMultiplication
          (p := 2) ENNReal.ofNat_ne_top lam hbdd)).domain)
    (hvk : ∀ k : ℕ, v k ≠ 0) :
    let S := ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam hbdd
    let hS := isComplexLinear_ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam hbdd
    ¬ Function.Surjective (ComplexExtrapolationSpace.embedCLM S hS) ∧
      ∀ k : ℕ,
        let ψk : (S.complexAdjointGenerator hS).domain :=
          ⟨lp.single 2 k 1,
            single_mem_complexAdjointGenerator_ofLpComplexMultiplication lam hbdd k 1⟩
        ∃ z : ComplexExtrapolationSpace S hS,
          z ∉ Set.range (ComplexExtrapolationSpace.embedCLM S hS) ∧
          ComplexExtrapolationSpace.extrapDualPairing S hS ψk z ≠ 0 ∧
          ∀ t : ℝ≥0,
            ComplexExtrapolationSpace.extrapDualPairing S hS ψk
              (ComplexExtrapolationSpace.extSemigroup S hS t z) =
              Complex.exp (lam k * (t : ℂ)) *
                ComplexExtrapolationSpace.extrapDualPairing S hS ψk z := by
  intro S hS
  have hnot_surj : ¬ Function.Surjective (ComplexExtrapolationSpace.embedCLM S hS) := by
    rw [ComplexExtrapolationSpace.surjective_embedCLM_iff_domain_eq_top]
    exact fun htop ↦ hv (htop ▸ Submodule.mem_top)
  refine ⟨hnot_surj, fun k ↦ ?_⟩
  intro ψk
  let z : ComplexExtrapolationSpace S hS :=
    (ComplexExtrapolationSpace.canonicalResolventLiComplex S hS).symm v
  have hz_not_range : z ∉ Set.range (ComplexExtrapolationSpace.embedCLM S hS) := by
    rintro ⟨x, hx⟩
    apply hv
    have hRz : ComplexExtrapolationSpace.canonicalResolventLiComplex S hS z = v :=
      LinearIsometryEquiv.apply_symm_apply _ _
    rw [← hRz, ← hx, ComplexExtrapolationSpace.canonicalResolventLiComplex_apply_embedCLM]
    exact LinearPMap.resolvent_mem_domain
      (S.extrapolationShift_mem_resolventSet_complexGenerator hS) x
  have heig : S.complexAdjointGenerator hS ψk = star (lam k) • (ψk : lp (fun _ : ℕ ↦ ℂ) 2) :=
    ofLpComplexMultiplication_complexAdjointGenerator_single lam hbdd k
  have hpair_ne : ComplexExtrapolationSpace.extrapDualPairing S hS ψk z ≠ 0 := by
    rw [ComplexExtrapolationSpace.extrapDualPairing_apply, heig]
    have hRz : ComplexExtrapolationSpace.canonicalResolventLiComplex S hS z = v :=
      LinearIsometryEquiv.apply_symm_apply _ _
    change ⟪star ((S.extrapolationShift : ℝ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1 -
        star (lam k) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1,
      ComplexExtrapolationSpace.canonicalResolventLiComplex S hS z⟫_ℂ ≠ 0
    rw [hRz, ← sub_smul, inner_smul_left, map_sub, RCLike.star_def, RCLike.conj_conj,
      RCLike.conj_conj, lp.inner_single_left]
    simp only [RCLike.inner_apply, map_one, mul_one]
    have hlam0_ne : ((S.extrapolationShift : ℝ) : ℂ) - lam k ≠ 0 := by
      intro hsub
      have heq_lam : ((S.extrapolationShift : ℝ) : ℂ) = lam k := sub_eq_zero.mp hsub
      let ek : (S.complexGenerator hS).domain :=
        ⟨lp.single 2 k 1,
          single_mem_complexGenerator_ofLpComplexMultiplication
            (p := 2) ENNReal.ofNat_ne_top lam hbdd k 1⟩
      have hek_eig : S.complexGenerator hS ek =
          ((S.extrapolationShift : ℝ) : ℂ) • (ek : lp (fun _ : ℕ ↦ ℂ) 2) := by
        rw [heq_lam]
        exact ofLpComplexMultiplication_complexGenerator_single
          (p := 2) ENNReal.ofNat_ne_top lam hbdd k
      have hek0 := LinearPMap.eq_zero_of_apply_eq_smul
        (S.extrapolationShift_mem_resolventSet_complexGenerator hS) ek hek_eig
      have hk0 := congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) 2 ↦ u k) (congrArg Subtype.val hek0)
      simp [ek] at hk0
    exact mul_ne_zero hlam0_ne (hvk k)
  exact ⟨z, hz_not_range, hpair_ne, fun t ↦
    ComplexExtrapolationSpace.extrapDualPairing_extSemigroup_of_eigenvector S hS heig t z⟩

private theorem harmonicSeqLpTwo_ne_zero (k : ℕ) : harmonicSeqLpTwo k ≠ 0 := by
  change ((k + 1 : ℂ))⁻¹ ≠ 0
  exact inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)

private def parabolicMul (n : ℕ) : ℂ := -((n + 1 : ℂ) ^ 2)

private theorem parabolicMul_re_nonpos (n : ℕ) : (parabolicMul n).re ≤ 0 := by
  have h : parabolicMul n = (-(((n : ℝ) + 1) ^ 2) : ℝ) := by dsimp [parabolicMul]; push_cast; ring
  rw [h, Complex.ofReal_re]
  linarith [sq_nonneg ((n : ℝ) + 1)]

private theorem parabolicMul_re_bdd : ∃ γ : ℝ, ∀ n, (parabolicMul n).re ≤ γ :=
  ⟨0, parabolicMul_re_nonpos⟩

/-- **Parabolic `ℓ^2(ℕ, ℂ)` extrapolation witness** (`lam n = -((n + 1 : ℂ) ^ 2)`): there exists a
diagonal parabolic contraction semigroup `S` on `ℓ^2(ℕ, ℂ)` (`hS : S.IsComplexLinear`) whose
embedding `embedCLM S hS` is not surjective and, for every mode `k : ℕ`, admits an adjoint
eigenvector `ψk` and a singular extrapolated vector `z ∉ range (embedCLM S hS)` with
`extrapDualPairing S hS ψk z ≠ 0` decaying as `exp (-((k + 1) ^ 2) * t)`. -/
theorem exists_lp_two_parabolic_complex_extrapolation_witness :
    ∃ (S : StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℂ) 2)) (hS : S.IsComplexLinear),
      S.HasGrowthBound 0 1 ∧
      ¬ Function.Surjective (ComplexExtrapolationSpace.embedCLM S hS) ∧
      ∀ k : ℕ, ∃ (ψk : (S.complexAdjointGenerator hS).domain)
        (z : ComplexExtrapolationSpace S hS),
        (ψk : lp (fun _ : ℕ ↦ ℂ) 2) = lp.single 2 k 1 ∧
        z ∉ Set.range (ComplexExtrapolationSpace.embedCLM S hS) ∧
        ComplexExtrapolationSpace.extrapDualPairing S hS ψk z ≠ 0 ∧
        ∀ t : ℝ≥0,
          ComplexExtrapolationSpace.extrapDualPairing S hS ψk
            (ComplexExtrapolationSpace.extSemigroup S hS t z) =
            Complex.exp (-((k + 1 : ℂ) ^ 2) * (t : ℂ)) *
              ComplexExtrapolationSpace.extrapDualPairing S hS ψk z := by
  have hv : harmonicSeqLpTwo ∉
      ((ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top
          parabolicMul parabolicMul_re_bdd).complexGenerator
        (isComplexLinear_ofLpComplexMultiplication
          (p := 2) ENNReal.ofNat_ne_top parabolicMul parabolicMul_re_bdd)).domain := by
    rw [ofLpComplexMultiplication_mem_complexDomain_iff,
      memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    intro hsum
    have htend := hsum.tendsto_atTop_zero
    have hge : ∀ n : ℕ, (1 : ℝ) ≤
        ‖parabolicMul n * harmonicSeqLpTwo n‖ ^ (2 : ℝ≥0∞).toReal := fun n ↦ by
      have hn_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hval : parabolicMul n * harmonicSeqLpTwo n = -((n : ℂ) + 1) := by
        change -(((n : ℂ) + 1) ^ 2) * ((n : ℂ) + 1)⁻¹ = -((n : ℂ) + 1)
        rw [sq, neg_mul, mul_assoc, mul_inv_cancel₀ hn_ne, mul_one]
      have hnorm : ‖-((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
        rw [norm_neg, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hval, ENNReal.toReal_ofNat, Real.rpow_two, hnorm]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [ge_of_tendsto htend (Eventually.of_forall hge)]
  obtain ⟨hns, hmodes⟩ :=
    lp_two_singular_extrap_witness_of_notMem parabolicMul parabolicMul_re_bdd hv
      harmonicSeqLpTwo_ne_zero
  refine ⟨_, _, ofLpComplexMultiplication_hasGrowthBound
    ENNReal.ofNat_ne_top parabolicMul parabolicMul_re_bdd parabolicMul_re_nonpos,
    hns, fun k ↦ ?_⟩
  obtain ⟨z, hz_nr, hz_ne, hz_ev⟩ := hmodes k
  exact ⟨_, z, rfl, hz_nr, hz_ne, hz_ev⟩

private def oscillatoryMul (n : ℕ) : ℂ := Complex.I * (n : ℂ)

private theorem oscillatoryMul_re_nonpos (n : ℕ) : (oscillatoryMul n).re ≤ 0 := by
  simp [oscillatoryMul]

private theorem oscillatoryMul_re_bdd : ∃ γ : ℝ, ∀ n, (oscillatoryMul n).re ≤ γ :=
  ⟨0, oscillatoryMul_re_nonpos⟩

/-- **Oscillatory `ℓ^2(ℕ, ℂ)` extrapolation witness** (`lam n = Complex.I * n`): there exists a
diagonal unitary-oscillatory semigroup `S` on `ℓ^2(ℕ, ℂ)` (`hS : S.IsComplexLinear`) whose
embedding `embedCLM S hS` is not surjective and, for every mode `k : ℕ`, admits an adjoint
eigenvector `ψk` and a singular extrapolated vector `z ∉ range (embedCLM S hS)` with
`extrapDualPairing S hS ψk z ≠ 0` oscillating as `exp (I * k * t)`. -/
theorem exists_lp_two_oscillatory_complex_extrapolation_witness :
    ∃ (S : StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℂ) 2)) (hS : S.IsComplexLinear),
      S.HasGrowthBound 0 1 ∧
      ¬ Function.Surjective (ComplexExtrapolationSpace.embedCLM S hS) ∧
      ∀ k : ℕ, ∃ (ψk : (S.complexAdjointGenerator hS).domain)
        (z : ComplexExtrapolationSpace S hS),
        (ψk : lp (fun _ : ℕ ↦ ℂ) 2) = lp.single 2 k 1 ∧
        z ∉ Set.range (ComplexExtrapolationSpace.embedCLM S hS) ∧
        ComplexExtrapolationSpace.extrapDualPairing S hS ψk z ≠ 0 ∧
        ∀ t : ℝ≥0,
          ComplexExtrapolationSpace.extrapDualPairing S hS ψk
            (ComplexExtrapolationSpace.extSemigroup S hS t z) =
            Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
              ComplexExtrapolationSpace.extrapDualPairing S hS ψk z := by
  have hv : harmonicSeqLpTwo ∉
      ((ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top
          oscillatoryMul oscillatoryMul_re_bdd).complexGenerator
        (isComplexLinear_ofLpComplexMultiplication
          (p := 2) ENNReal.ofNat_ne_top oscillatoryMul oscillatoryMul_re_bdd)).domain := by
    rw [ofLpComplexMultiplication_mem_complexDomain_iff,
      memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    intro hsum
    have htend := (hsum.tendsto_atTop_zero).comp (tendsto_add_atTop_nat 1)
    have hge : ∀ n : ℕ, (1 / 4 : ℝ) ≤
        ‖oscillatoryMul (n + 1) * harmonicSeqLpTwo (n + 1)‖ ^ (2 : ℝ≥0∞).toReal := fun n ↦ by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hnorm : ‖oscillatoryMul (n + 1) * harmonicSeqLpTwo (n + 1)‖ =
          ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
        change ‖Complex.I * (((n + 1 : ℕ) : ℂ)) * ((((n + 1 : ℕ) : ℂ) + 1))⁻¹‖ = _
        have hc1 : (((n + 1 : ℕ) : ℂ)) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        have hc2 : (((n + 1 : ℕ) : ℂ) + 1) = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hc2, hc1, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_inv,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hn1.le,
          Real.norm_of_nonneg hn2.le, div_eq_mul_inv]
      have hhalf : (1 / 2 : ℝ) ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
        rw [div_le_div_iff₀ zero_lt_two hn2]; linarith
      rw [ENNReal.toReal_ofNat, Real.rpow_two, hnorm]
      nlinarith
    linarith [ge_of_tendsto htend (Eventually.of_forall hge)]
  obtain ⟨hns, hmodes⟩ :=
    lp_two_singular_extrap_witness_of_notMem oscillatoryMul oscillatoryMul_re_bdd hv
      harmonicSeqLpTwo_ne_zero
  refine ⟨_, _, ofLpComplexMultiplication_hasGrowthBound
    ENNReal.ofNat_ne_top oscillatoryMul oscillatoryMul_re_bdd oscillatoryMul_re_nonpos,
    hns, fun k ↦ ?_⟩
  obtain ⟨z, hz_nr, hz_ne, hz_ev⟩ := hmodes k
  exact ⟨_, z, rfl, hz_nr, hz_ne, hz_ev⟩

end ConcreteWitnesses

end OperatorSemigroup

end
