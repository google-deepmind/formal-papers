/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorBV.Distribution
public import PaperLib.Analysis.OperatorBV.Symbol

import Mathlib.Algebra.Group.IsCommutative
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Distributional Nullspaces and Characterization of $\mathbb{C}$-Ellipticity

For finite-dimensional real inner product spaces `E`, real normed spaces `V` and `W`, an open set
`Ω : Opens E`, and a constant-coefficient symbol `A : E →L[ℝ] (V →L[ℝ] W)`, this module develops
distributional and polynomial nullspaces (`aNullspaceOn`, `aNullspace`, `aNullPolySpace`) and proves
the characterization of $\mathbb{C}$-ellipticity (finite-dimensionality of `aNullspace A`,
$\mathbb{C}$-ellipticity, and bounded-degree polynomial representation on every connected open set).

## Main declarations

* `OperatorBV.aNullspaceOn`, `OperatorBV.aNullspace`, `OperatorBV.aNullPolySpace`,
  `OperatorBV.contDiff_of_mem_aNullPolySpace`,
  `OperatorBV.analyticOnNhd_of_mem_aNullPolySpace`,
  `OperatorBV.ofFun_mem_aNullspaceOn_of_mem_aNullPolySpace`.
* `OperatorBV.IsCEllipticSymbol.exists_polyMap_of_mem_aNullspaceOn`,
  `OperatorBV.IsCEllipticSymbol.aNullPolySpace_le_polyMapSubmodule`,
  `OperatorBV.IsCEllipticSymbol.aNullPolySpaceEquivANullspaceOn`,
  `OperatorBV.IsCEllipticSymbol.aNullPolySpaceEquivANullspace`,
  `OperatorBV.IsCEllipticSymbol.finiteDimensional_aNullPolySpace`,
  `OperatorBV.IsCEllipticSymbol.finiteDimensional_aNullspace`,
  `OperatorBV.finiteDimensional_aNullspace_imp_isCEllipticSymbol`,
  `OperatorBV.tfae_finiteDimensional_aNullspace_isCElliptic_isPolynomialMapOfDegreeLE`,
  `OperatorBV.characterization_of_c_ellipticity`.
* Positive and negative nullspace witnesses:
  `OperatorBV.not_finiteDimensional_aNullspace_dbarSymbol`,
  `OperatorBV.finiteDimensional_aNullspace_fullGradSymbol`,
  `OperatorBV.finiteDimensional_aNullspace_symmGradSymbol`,
  `OperatorBV.finiteDimensional_aNullspace_traceFreeSymmGradSymbol`.

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter LineDeriv MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped BoundedContinuousFunction ContDiff Distributions InnerProductSpace IsMulCommutative
  Matrix Topology

namespace OperatorBV

/-! ### Section 1: Distributional and Polynomial Nullspaces -/

section NullspaceDefs

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The distributional nullspace of `firstOrderDist A Ω` on an open set `Ω : Opens E`. -/
def aNullspaceOn (A : E →L[ℝ] (V →L[ℝ] W)) (Ω : Opens E) : Submodule ℝ 𝓓'(Ω, V) :=
  LinearMap.ker (firstOrderDist A Ω).toLinearMap

/-- Definitional expansion of `aNullspaceOn`. -/
theorem aNullspaceOn_def (A : E →L[ℝ] (V →L[ℝ] W)) (Ω : Opens E) :
    aNullspaceOn A Ω = LinearMap.ker (firstOrderDist A Ω).toLinearMap := (rfl)

/-- Membership in `aNullspaceOn A Ω` is vanishing of `firstOrderDist A Ω u`. -/
@[simp, grind =] theorem mem_aNullspaceOn_iff (A : E →L[ℝ] (V →L[ℝ] W)) (Ω : Opens E)
    (u : 𝓓'(Ω, V)) : u ∈ aNullspaceOn A Ω ↔ firstOrderDist A Ω u = 0 := Iff.rfl

/-- The global distributional nullspace `N(A) = ker(firstOrderDist A ⊤)` on `E`. -/
def aNullspace (A : E →L[ℝ] (V →L[ℝ] W)) : Submodule ℝ 𝓓'((⊤ : Opens E), V) := aNullspaceOn A ⊤

/-- Definitional expansion of `aNullspace`. -/
theorem aNullspace_def (A : E →L[ℝ] (V →L[ℝ] W)) : aNullspace A = aNullspaceOn A ⊤ := (rfl)

/-- Membership in `aNullspace A` is vanishing of `firstOrderDist A ⊤ u`. -/
@[simp, grind =] theorem mem_aNullspace_iff (A : E →L[ℝ] (V →L[ℝ] W))
    (u : 𝓓'((⊤ : Opens E), V)) : u ∈ aNullspace A ↔ firstOrderDist A ⊤ u = 0 := Iff.rfl

/-- The vector space of polynomial maps `E → V` solving `firstOrderApply A f = 0`. -/
def aNullPolySpace (A : E →L[ℝ] (V →L[ℝ] W)) : Submodule ℝ (E → V) where
  carrier :=
    { f : E → V | (∃ l : ℕ, f ∈ polyMapSubmodule E V l) ∧ ∀ x : E, firstOrderApply A f x = 0 }
  zero_mem' := ⟨⟨0, Submodule.zero_mem _⟩, fun x ↦ by simp⟩
  add_mem' {f g} hf hg := by
    rcases hf with ⟨⟨l₁, hf₁⟩, hf₀⟩; rcases hg with ⟨⟨l₂, hg₂⟩, hg₀⟩
    refine ⟨⟨max l₁ l₂, Submodule.add_mem _ (polyMapSubmodule_mono (le_max_left _ _) hf₁)
      (polyMapSubmodule_mono (le_max_right _ _) hg₂)⟩, fun x ↦ ?_⟩
    rw [firstOrderApply_add A ((contDiff_of_mem_polyMapSubmodule hf₁).differentiable (by simp) x)
      ((contDiff_of_mem_polyMapSubmodule hg₂).differentiable (by simp) x), hf₀ x, hg₀ x, add_zero]
  smul_mem' c {f} hf := by
    rcases hf with ⟨⟨l, hfl⟩, hf₀⟩
    refine ⟨⟨l, Submodule.smul_mem _ c hfl⟩, fun x ↦ ?_⟩
    rw [firstOrderApply_smul A c
        ((contDiff_of_mem_polyMapSubmodule hfl).differentiable (by simp) x),
      hf₀ x, smul_zero]

/-- Membership characterization for `aNullPolySpace`. -/
@[simp, grind =] theorem mem_aNullPolySpace_iff (A : E →L[ℝ] (V →L[ℝ] W)) (f : E → V) :
    f ∈ aNullPolySpace A ↔
      (∃ l : ℕ, f ∈ polyMapSubmodule E V l) ∧ ∀ x : E, firstOrderApply A f x = 0 := Iff.rfl

/-- Every polynomial solution in `aNullPolySpace A` is `C^∞`. -/
theorem contDiff_of_mem_aNullPolySpace {A : E →L[ℝ] (V →L[ℝ] W)} {f : E → V}
    (hf : f ∈ aNullPolySpace A) : ContDiff ℝ ∞ f :=
  let ⟨_, hl⟩ := hf.1; contDiff_of_mem_polyMapSubmodule hl

/-- Every polynomial solution in `aNullPolySpace A` is real-analytic everywhere on `E`. -/
theorem analyticOnNhd_of_mem_aNullPolySpace {A : E →L[ℝ] (V →L[ℝ] W)} {f : E → V}
    (hf : f ∈ aNullPolySpace A) : AnalyticOnNhd ℝ f Set.univ :=
  let ⟨_, hl⟩ := hf.1; analyticOnNhd_of_mem_polyMapSubmodule hl

/-- Every `f ∈ aNullPolySpace A` induces a distributional solution in `aNullspaceOn A Ω`. -/
theorem ofFun_mem_aNullspaceOn_of_mem_aNullPolySpace [CompleteSpace V] [CompleteSpace W]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E →L[ℝ] (V →L[ℝ] W)) (Ω : Opens E) {f : E → V} (hf : f ∈ aNullPolySpace A) :
    Distribution.ofFun Ω f μ ⊤ ∈ aNullspaceOn A Ω := by
  rw [mem_aNullspaceOn_iff,
    firstOrderDist_ofFun_contDiffOn A
      ((contDiff_of_mem_aNullPolySpace hf).of_le (by simp)).contDiffOn,
    show firstOrderApply A f = 0 from funext hf.2, Distribution.ofFun_zero]

end NullspaceDefs

/-! ### Section 2: Characterization of $\mathbb{C}$-Ellipticity -/

section CEllipticNullspace

private theorem complexification_sum_re' {M ι : Type*} [AddCommGroup M] (s : Finset ι)
    (f : ι → Complexification M) : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum ({ toFun := Complexification.re, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    Complexification M →+ M) f s

private theorem complexification_sum_im' {M ι : Type*} [AddCommGroup M] (s : Finset ι)
    (f : ι → Complexification M) : (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im :=
  map_sum ({ toFun := Complexification.im, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    Complexification M →+ M) f s

private theorem complexification_ofReal_sum {M ι : Type*} [AddCommGroup M] (s : Finset ι)
    (f : ι → M) : Complexification.ofReal (∑ i ∈ s, f i) =
      ∑ i ∈ s, Complexification.ofReal (f i) :=
  map_sum ({ toFun := fun x : M ↦ Complexification.ofReal x
             map_zero' := by ext <;> simp
             map_add' := fun _ _ ↦ by ext <;> simp } : M →+ Complexification M) f s

private theorem complexification_ofReal_smul {M : Type*} [AddCommGroup M] [Module ℝ M]
    (r : ℝ) (y : M) : Complexification.ofReal (r • y) = (r : ℂ) • Complexification.ofReal y := by
  ext <;> simp

private theorem finsupp_sum_apply' {ι : Type*} (s : Finset ι) (f : ι → ι →₀ ℝ) (j : ι) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

private theorem ofFun_finset_sum' {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure E) {Ω : Opens E} {ι : Type*} (s : Finset ι) (f : ι → E → V)
    (hf : ∀ i ∈ s, LocallyIntegrableOn (f i) Ω μ) :
    Distribution.ofFun Ω (∑ i ∈ s, f i) μ ⊤ = ∑ i ∈ s, Distribution.ofFun Ω (f i) μ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Distribution.ofFun_zero]
  | @insert a s ha ih =>
    have hs : LocallyIntegrableOn (∑ i ∈ s, f i) Ω μ := by
      rw [show (∑ i ∈ s, f i) = fun x ↦ ∑ i ∈ s, f i x from funext fun _ ↦ Finset.sum_apply _ _ _]
      exact locallyIntegrableOn_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Distribution.ofFun_add (hf a (Finset.mem_insert_self a s)) hs,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem distribution_lineDerivCLM_comm' {E V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : Opens E} (v w : E)
    (u : 𝓓'(Ω, V)) :
    (Distribution.lineDerivCLM v : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V))
        ((Distribution.lineDerivCLM w : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) u) =
      (Distribution.lineDerivCLM w : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V))
        ((Distribution.lineDerivCLM v : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) u) := by
  ext φ; simp only [Distribution.lineDerivCLM_apply, neg_neg]
  change u (∂_{w} (∂_{v} φ)) = u (∂_{v} (∂_{w} φ)); rw [TestFunction.lineDerivOp_comm]

private theorem exists_multiIndex_eq_add_single' {d n : ℕ} {α : Fin d → ℕ}
    (hα : ∑ i, α i = n + 1) :
    ∃ (i : Fin d) (α' : Fin d → ℕ), (∑ j, α' j = n) ∧ α = α' + Pi.single i 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
    by_contra! hall; rw [Finset.sum_eq_zero fun i _ ↦ hall i] at hα; omega
  let α' : Fin d → ℕ := Function.update α i (α i - 1)
  have hα_eq : α = α' + Pi.single i 1 := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp only [α', Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
    · simp [α', hj]
  have hsum : ∑ j, α j = ∑ j, α' j + ∑ j, (Pi.single i 1 : Fin d → ℕ) j := by
    conv_lhs => rw [hα_eq]; exact Finset.sum_add_distrib
  have h1 : ∑ j, (Pi.single i 1 : Fin d → ℕ) j = 1 := by simp [Pi.single_apply]
  rw [h1] at hsum; exact ⟨i, α', by omega, hα_eq⟩

private theorem multiIndex_eq_zero_of_sum_eq_zero' {d : ℕ} {α : Fin d → ℕ} (hα : ∑ i, α i = 0) :
    α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
  (hα ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

private theorem eval_symbolMatrix_mulVec_eq_zero_iff
    {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (bV : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (bW : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W)
    (A : E →L[ℝ] (V →L[ℝ] W)) (z : Fin (Module.finrank ℝ E) → ℂ)
    (v : Fin (Module.finrank ℝ V) → ℂ) :
    complexSymbol A (∑ i, z i • Complexification.ofReal (stdOrthonormalBasis ℝ E i))
        (∑ j, v j • Complexification.ofReal (bV j)) = 0 ↔
      ((∑ i, (MvPolynomial.X i : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) •
          (LinearMap.toMatrix bV bW (A (stdOrthonormalBasis ℝ E i)).toLinearMap).map
            MvPolynomial.C).map (MvPolynomial.aeval z).toRingHom) *ᵥ v = 0 := by
  let bE := stdOrthonormalBasis ℝ E
  let M_mv : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ V))
      (MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) :=
    ∑ i, (MvPolynomial.X i : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) •
      (LinearMap.toMatrix bV bW (A (bE i)).toLinearMap).map MvPolynomial.C
  have hA_repr (i j) : Complexification.ofReal (A (bE i) (bV j)) =
      ∑ r : Fin (Module.finrank ℝ W),
        ((LinearMap.toMatrix bV bW (A (bE i)).toLinearMap r j : ℝ) : ℂ) •
          Complexification.ofReal (bW r) := by
    conv_lhs => rw [← bW.sum_repr (A (bE i) (bV j))]
    rw [complexification_ofReal_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [complexification_ofReal_smul, LinearMap.toMatrix_apply]; rfl
  have hcs : complexSymbol A (∑ i, z i • Complexification.ofReal (bE i))
        (∑ j, v j • Complexification.ofReal (bV j)) =
      ∑ r : Fin (Module.finrank ℝ W),
        ((M_mv.map (MvPolynomial.aeval z).toRingHom *ᵥ v) r) •
          Complexification.ofReal (bW r) := by
    rw [complexSymbol_sum_smul_ofReal]
    simp only [sum_apply, smul_apply, map_sum, map_smul, ContinuousLinearMap.complexify_ofReal,
      hA_repr, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, M_mv, Matrix.map_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Complex.coe_algebraMap,
      Finset.sum_mul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by congr 1; ring
  rw [hcs]; constructor
  · intro h0; ext r
    have hre := congrArg (fun u ↦ bW.repr u.re r) h0
    have him := congrArg (fun u ↦ bW.repr u.im r) h0
    simp only [complexification_sum_re', complexification_sum_im', Complexification.smul_re,
      Complexification.smul_im, Complexification.ofReal_re, Complexification.ofReal_im, smul_zero,
      sub_zero, add_zero, map_sum, map_smul, finsupp_sum_apply', smul_apply, smul_eq_mul,
      bW.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Complexification.zero_re, Complexification.zero_im, map_zero,
      zero_apply] at hre him
    exact Complex.ext hre him
  · intro hv
    have hv' : M_mv.map (MvPolynomial.aeval z).toRingHom *ᵥ v = 0 := hv
    simp_rw [hv']; simp

private theorem matrix_mul_actVec {N : ℕ} {R M : Type*} [CommSemiring R] [AddCommGroup M]
    [Module R M] (S : Subalgebra R (Module.End R M)) (P Q : Matrix (Fin N) (Fin N) S)
    (u : Fin N → M) (i : Fin N) :
    ∑ j : Fin N, S.val ((P * Q) i j) (u j) =
      ∑ k : Fin N, S.val (P i k) (∑ j : Fin N, S.val (Q k j) (u j)) := by
  simp only [Matrix.mul_apply, map_sum, map_mul, LinearMap.sum_apply, mul_apply_eq_comp]
  rw [Finset.sum_comm]

private theorem eval_monomial_eq_iteratedCoordDeriv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Opens E} (S : Subalgebra ℝ (Module.End ℝ 𝓓'(Ω, ℝ)))
    (ev : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ →+* S)
    (hX : ∀ i, S.val (ev (MvPolynomial.X i)) =
      (Distribution.lineDerivCLM (stdOrthonormalBasis ℝ E i) :
        𝓓'(Ω, ℝ) →L[ℝ] 𝓓'(Ω, ℝ)).toLinearMap) :
    ∀ (n : ℕ) (α : Fin (Module.finrank ℝ E) → ℕ), (∑ i, α i = n) →
      ∀ (u : 𝓓'(Ω, ℝ)), S.val (ev (∏ i, (MvPolynomial.X i) ^ (α i))) u = iteratedCoordDeriv α u
  | 0, α, hα, u => by have h0 := multiIndex_eq_zero_of_sum_eq_zero' hα; subst h0; simp
  | n + 1, α, hα, u => by
    obtain ⟨j, α', hα', hα_eq⟩ := exists_multiIndex_eq_add_single' hα
    have heq : ∏ i ∈ Finset.univ.erase j,
          (MvPolynomial.X i : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) ^
            ((α' + Pi.single j 1 : Fin (Module.finrank ℝ E) → ℕ) i) =
        ∏ i ∈ Finset.univ.erase j,
          (MvPolynomial.X i : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) ^ (α' i) :=
      Finset.prod_congr rfl fun i hi ↦ by have hne : i ≠ j := Finset.ne_of_mem_erase hi; simp [hne]
    have hprod : (∏ i, (MvPolynomial.X i : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) ^ (α i)) =
        MvPolynomial.X j * ∏ i, (MvPolynomial.X i) ^ (α' i) := by
      rw [hα_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ
          (fun i ↦ (MvPolynomial.X i : MvPolynomial _ ℝ) ^ (α' i)) (Finset.mem_univ j),
        Pi.add_apply, Pi.single_eq_same, pow_succ', heq]; ring
    rw [hprod, RingHom.map_mul, map_mul S.val, mul_apply_eq_comp, hX j,
      eval_monomial_eq_iteratedCoordDeriv S ev hX n α' hα' u, hα_eq,
      iteratedCoordDeriv_add_single]
    rfl

section CEllipticSection

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] [BorelSpace E]

/-- Connected-open polynomial nullspace representation: if `A` is
$\mathbb{C}$-elliptic, there exists a degree bound `l : ℕ` (independent of `Ω`, `μ`, `u`) such
that every solution `u ∈ aNullspaceOn A Ω` on a nonempty connected open set `Ω` agrees with a
polynomial map in `polyMapSubmodule E V l`. -/
theorem IsCEllipticSymbol.exists_polyMap_of_mem_aNullspaceOn
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A) :
    ∃ l : ℕ, ∀ (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E), IsConnected (Ω : Set E) →
      ∀ u ∈ aNullspaceOn A Ω, ∃ P ∈ polyMapSubmodule E V l, u = Distribution.ofFun Ω P μ ⊤ := by
  classical
  let d := Module.finrank ℝ E; let N := Module.finrank ℝ V; let k := Module.finrank ℝ W
  by_cases hN : N = 0
  · refine ⟨0, fun μ _ Ω _ u _ ↦ ⟨0, Submodule.zero_mem _, ?_⟩⟩
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hN
    ext φ; simp [Subsingleton.elim _ (0 : V)]
  by_cases hd : d = 0
  · refine ⟨0, fun μ _ Ω hΩ u _ ↦
      exists_mem_polyMapSubmodule_of_forall_iteratedCoordDeriv_eq_zero μ hΩ 0 u fun α hα ↦ ?_⟩
    have h0 : ∑ i : Fin (Module.finrank ℝ E), α i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by dsimp only [d] at hd; omega)
    omega
  let bE := stdOrthonormalBasis ℝ E; let bV := Module.finBasis ℝ V; let bW := Module.finBasis ℝ W
  let A_mat := fun i : Fin d ↦ LinearMap.toMatrix bV bW (A (bE i)).toLinearMap
  let M_mv : Matrix (Fin k) (Fin N) (MvPolynomial (Fin d) ℝ) :=
    ∑ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) • (A_mat i).map MvPolynomial.C
  let I : Ideal (MvPolynomial (Fin d) ℝ) :=
    Ideal.span (Set.range fun σ : Fin N ↪ Fin k ↦ (M_mv.submatrix σ id).det)
  have hzeroLocus : MvPolynomial.zeroLocus ℂ I ⊆ {(0 : Fin d → ℂ)} := by
    intro z hz; rw [Set.mem_singleton_iff]; by_contra hz0
    let ξ : Complexification E := ∑ i : Fin d, z i • Complexification.ofReal (bE i)
    have hξ0 : ξ ≠ 0 := fun h0 ↦ hz0 (funext fun i ↦ by
      have hre := congrArg (fun u ↦ ⟪bE i, u.re⟫_ℝ) h0
      have him := congrArg (fun u ↦ ⟪bE i, u.im⟫_ℝ) h0
      simp only [ξ, complexification_sum_re', complexification_sum_im', Complexification.smul_re,
        Complexification.smul_im, Complexification.ofReal_re, Complexification.ofReal_im, smul_zero,
        sub_zero, add_zero, inner_sum, real_inner_smul_right, Complexification.zero_re,
        Complexification.zero_im, inner_zero_right] at hre him
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [bE.inner_eq_zero hji.symm, mul_zero])
        (by simp), bE.inner_eq_one, mul_one] at hre him
      exact Complex.ext hre him)
    have hinj : Function.Injective (M_mv.map (MvPolynomial.aeval z).toRingHom).mulVec := by
      change Function.Injective (M_mv.map (MvPolynomial.aeval z).toRingHom).mulVecLin
      rw [injective_iff_map_eq_zero]; intro v hv
      have hev := (eval_symbolMatrix_mulVec_eq_zero_iff bV bW A z v).mpr
        (by simpa [Matrix.mulVecLin_apply] using hv)
      have hw0 : (∑ j : Fin N, v j • Complexification.ofReal (bV j)) = 0 :=
        (injective_iff_map_eq_zero (complexSymbol A ξ)).mp ((isCEllipticSymbol_iff A).mp hA ξ hξ0)
          _ hev
      ext j
      have hre := congrArg (fun u ↦ bV.repr u.re j) hw0
      have him := congrArg (fun u ↦ bV.repr u.im j) hw0
      simp only [complexification_sum_re', complexification_sum_im', Complexification.smul_re,
        Complexification.smul_im, Complexification.ofReal_re, Complexification.ofReal_im, smul_zero,
        sub_zero, add_zero, map_sum, map_smul, bV.repr_self, Complexification.zero_re,
        Complexification.zero_im, map_zero, zero_apply] at hre him
      have hsum_single (c : Fin N → ℝ) :
          (∑ x : Fin N, c x • (Finsupp.single x (1 : ℝ))) j = c j := by
        have hgen : ∀ s : Finset (Fin N),
            (∑ x ∈ s, c x • (Finsupp.single x (1 : ℝ))) j = if j ∈ s then c j else 0 := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, add_apply, smul_apply,
              Finsupp.single_apply, ih]
            by_cases haj : a = j
            · subst haj; simp [ha]
            · by_cases hjs : j ∈ s <;> simp [Ne.symm haj, hjs]
        simpa using hgen Finset.univ
      rw [hsum_single] at hre him
      exact Complex.ext hre him
    have hli : LinearIndependent ℂ ((M_mv.map (MvPolynomial.aeval z).toRingHom)ᵀ).row :=
      Matrix.mulVec_injective_iff.mp hinj
    rw [Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero] at hli
    obtain ⟨σ, hσ⟩ := hli
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose] at hσ
    have hdet0 :=
      (MvPolynomial.mem_zeroLocus_iff.mp hz) _ (Ideal.subset_span (Set.mem_range_self σ))
    change (MvPolynomial.aeval z).toRingHom ((M_mv.submatrix σ id).det) = 0 at hdet0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map] at hdet0
    exact hσ hdet0
  have hm_ex : ∀ i : Fin d, ∃ m : ℕ, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ m ∈ I := by
    intro i; change (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ∈ I.radical
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := ℝ) (K := ℂ),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro z hz; obtain rfl := Set.mem_singleton_iff.mp (hzeroLocus hz); simp
  choose m hm using hm_ex
  refine ⟨∑ i : Fin d, m i, fun μ _ Ω hΩ u hu ↦ ?_⟩
  rw [mem_aNullspaceOn_iff] at hu
  refine exists_mem_polyMapSubmodule_of_forall_iteratedCoordDeriv_eq_zero μ hΩ (∑ i, m i) u
    fun α hα ↦ ?_
  let R := Module.End ℝ 𝓓'(Ω, ℝ)
  let D : Fin d → R := fun i ↦
    (Distribution.lineDerivCLM (bE i) : 𝓓'(Ω, ℝ) →L[ℝ] 𝓓'(Ω, ℝ)).toLinearMap
  have hcomm : (Set.range D).Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; ext v φ
    exact congrArg (fun T : 𝓓'(Ω, ℝ) ↦ T φ) (distribution_lineDerivCLM_comm' (bE i) (bE j) v)
  let S := Algebra.adjoin ℝ (Set.range D)
  let _ : IsMulCommutative S := Algebra.isMulCommutative_adjoin ℝ hcomm
  let _ : CommRing S := { mul_comm := mul_comm }
  let evS : MvPolynomial (Fin d) ℝ →+* S :=
    (MvPolynomial.aeval (R := ℝ) (S₁ := S)
      fun i ↦ ⟨D i, Algebra.subset_adjoin (Set.mem_range_self i)⟩).toRingHom
  let u_vec : Fin N → 𝓓'(Ω, ℝ) :=
    fun j ↦ Distribution.mapCLM (bV.coord j).toContinuousLinearMap u
  have hM_ann (r : Fin k) : ∑ j : Fin N, S.val (evS (M_mv r j)) (u_vec j) = 0 := by
    have hcoord := congrArg (Distribution.mapCLM (bW.coord r).toContinuousLinearMap) hu
    rw [map_zero] at hcoord
    have hterm_dist (j : Fin N) : S.val (evS (M_mv r j)) (u_vec j) =
        ∑ i : Fin d, A_mat i r j • Distribution.lineDerivCLM (bE i) (u_vec j) := by
      have hM : evS (M_mv r j) = ∑ i : Fin d,
          ⟨D i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ * algebraMap ℝ S (A_mat i r j) := by
        dsimp only [evS]
        simp only [M_mv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
          map_sum, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
          MvPolynomial.aeval_C]
      rw [hM, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul S.val, mul_apply_eq_comp]
      change (D i) (algebraMap ℝ R (A_mat i r j) (u_vec j)) = _
      rw [Module.algebraMap_end_apply, map_smul]; rfl
    ext φ
    have hterm_L (j : Fin N) : (S.val (evS (M_mv r j)) (u_vec j)) φ =
        -∑ i : Fin d, A_mat i r j * bV.repr (u (∂_{bE i} φ)) j := by
      rw [hterm_dist j, ← Finset.sum_neg_distrib]
      dsimp only [u_vec]
      simp only [sum_apply, smul_apply, smul_eq_mul, Distribution.lineDerivCLM_apply,
        Distribution.mapCLM_apply, LinearMap.coe_toContinuousLinearMap',
        Module.Basis.coord_apply, mul_neg]
      rfl
    have hL : (∑ j : Fin N, S.val (evS (M_mv r j)) (u_vec j)) φ =
        -∑ i : Fin d, ∑ j : Fin N, A_mat i r j * bV.repr (u (∂_{bE i} φ)) j := by
      simp only [sum_apply, hterm_L, Finset.sum_neg_distrib]; rw [Finset.sum_comm]
    have hR : ∑ i : Fin d, ∑ j : Fin N, A_mat i r j * bV.repr (u (∂_{bE i} φ)) j =
        ∑ i : Fin d, bW.repr (A (bE i) (u (∂_{bE i} φ))) r := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ∑ j : Fin N, A_mat i r j * bV.repr (u (∂_{bE i} φ)) j =
        bW.coord r (A (bE i) (u (∂_{bE i} φ)))
      conv_rhs => rw [← bV.sum_repr (u (∂_{bE i} φ))]
      simp only [map_sum, map_smul, smul_eq_mul, A_mat, LinearMap.toMatrix_apply,
        ContinuousLinearMap.coe_coe, Module.Basis.coord_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hcφ := congrArg (fun T : 𝓓'(Ω, ℝ) ↦ T φ) hcoord
    simp only [firstOrderDist_def, sum_apply, ContinuousLinearMap.comp_apply, map_sum,
      Distribution.mapCLM_apply, Distribution.lineDerivCLM_apply, map_neg,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, zero_apply] at hcφ
    rw [hL, hR, ← Finset.sum_neg_distrib]; exact hcφ
  let J : Ideal (MvPolynomial (Fin d) ℝ) :=
    { carrier := { p | ∀ j : Fin N, S.val (evS p) (u_vec j) = 0 }
      zero_mem' := fun j ↦ by dsimp only [R]; simp
      add_mem' {p q} hp hq j := by
        change ∀ j, S.val (evS p) (u_vec j) = 0 at hp
        change ∀ j, S.val (evS q) (u_vec j) = 0 at hq
        dsimp only [R]; simp only [map_add]
        change (S.val (evS p)) (u_vec j) + (S.val (evS q)) (u_vec j) = 0
        rw [hp j, hq j, add_zero]
      smul_mem' s {p} hp j := by
        change ∀ j, S.val (evS p) (u_vec j) = 0 at hp
        simp only [smul_eq_mul, RingHom.map_mul, map_mul S.val, mul_apply_eq_comp]
        rw [hp j, map_zero] }
  have hI_le_J : I ≤ J := Ideal.span_le.mpr fun p hp j ↦ by
    obtain ⟨σ, rfl⟩ := hp
    let M_σ : Matrix (Fin N) (Fin N) S := (M_mv.submatrix σ id).map evS
    have hdiag : ∑ j' : Fin N, S.val ((M_σ.adjugate * M_σ) j j') (u_vec j') =
        S.val (evS ((M_mv.submatrix σ id).det)) (u_vec j) := by
      have hdet : M_σ.det = evS ((M_mv.submatrix σ id).det) := by
        dsimp only [M_σ]; rw [RingHom.map_det, RingHom.mapMatrix_apply]
      rw [Matrix.adjugate_mul, hdet, Finset.sum_eq_single j]
      · simp
      · intro j' _ hjj'; dsimp only [R]; simp [Matrix.smul_apply, hjj'.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hzero : ∑ j' : Fin N, S.val ((M_σ.adjugate * M_σ) j j') (u_vec j') = 0 := by
      rw [matrix_mul_actVec]; refine Finset.sum_eq_zero fun k' _ ↦ ?_
      have hcol : ∑ j' : Fin N, S.val (M_σ k' j') (u_vec j') = 0 := by
        dsimp only [M_σ]; exact hM_ann (σ k')
      rw [hcol, map_zero]
    exact hdiag.symm.trans hzero
  have hmono_I : (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (α i)) ∈ I := by
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, m i ≤ α i := by
      by_contra! hall
      have hsum : ∑ i : Fin d, (α i + 1) ≤ ∑ i : Fin d, m i :=
        Finset.sum_le_sum fun i _ ↦ hall i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at hsum
      have hα' : ∑ i : Fin d, α i = ∑ i : Fin d, m i + 1 := hα
      omega
    have hfact : (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (α i)) =
        ((MvPolynomial.X i₀ : MvPolynomial (Fin d) ℝ) ^ (α i₀ - m i₀) *
          ∏ i ∈ Finset.univ.erase i₀, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (α i)) *
          (MvPolynomial.X i₀ : MvPolynomial (Fin d) ℝ) ^ (m i₀) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        show (MvPolynomial.X i₀ : MvPolynomial (Fin d) ℝ) ^ (α i₀) =
          (MvPolynomial.X i₀) ^ (α i₀ - m i₀) * (MvPolynomial.X i₀) ^ (m i₀) from by
            rw [← pow_add, Nat.sub_add_cancel hi₀]]
      ring
    rw [hfact]; exact I.mul_mem_left _ (hm i₀)
  have hcoord_zero (j : Fin N) : iteratedCoordDeriv α (u_vec j) = 0 := by
    rw [← eval_monomial_eq_iteratedCoordDeriv S evS
      (fun i ↦ by dsimp only [evS, D, bE]; simp) (∑ i, α i) α rfl (u_vec j)]
    exact hI_le_J hmono_I j
  ext φ; rw [zero_apply, ← bV.sum_repr (iteratedCoordDeriv α u φ)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj := congrArg (fun T : 𝓓'(Ω, ℝ) ↦ T φ) (hcoord_zero j)
  dsimp only [u_vec] at hj; rw [iteratedCoordDeriv_mapCLM, Distribution.mapCLM_apply] at hj
  simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, zero_apply] at hj
  rw [hj, zero_smul]

/-- For a $\mathbb{C}$-elliptic symbol `A`, `aNullPolySpace A` has uniformly bounded polynomial
degree. -/
theorem IsCEllipticSymbol.aNullPolySpace_le_polyMapSubmodule
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A) :
    ∃ l : ℕ, aNullPolySpace A ≤ polyMapSubmodule E V l := by
  obtain ⟨l, hl⟩ := hA.exists_polyMap_of_mem_aNullspaceOn
  refine ⟨l, fun f hf ↦ ?_⟩
  obtain ⟨P, hP_mem, hP_eq⟩ := hl (volume : Measure E) ⊤ isConnected_univ _
    (ofFun_mem_aNullspaceOn_of_mem_aNullPolySpace volume A ⊤ hf)
  have hae := Distribution.ofFun_injective
    ((contDiff_of_mem_aNullPolySpace hf).continuous.continuousOn.locallyIntegrableOn
      (⊤ : Opens E).isOpen.measurableSet)
    ((contDiff_of_mem_polyMapSubmodule hP_mem).continuous.continuousOn.locallyIntegrableOn
      (⊤ : Opens E).isOpen.measurableSet) hP_eq
  rw [Opens.coe_top, Measure.restrict_univ] at hae
  rwa [Measure.eq_of_ae_eq hae (contDiff_of_mem_aNullPolySpace hf).continuous
    (contDiff_of_mem_polyMapSubmodule hP_mem).continuous]

/-- For a $\mathbb{C}$-elliptic symbol `A` and nonempty connected open set `Ω`, integration against
`μ` identifies `aNullPolySpace A` linearly with `aNullspaceOn A Ω`. -/
def IsCEllipticSymbol.aNullPolySpaceEquivANullspaceOn
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Opens E} (hΩ : IsConnected (Ω : Set E)) :
    aNullPolySpace A ≃ₗ[ℝ] aNullspaceOn A Ω :=
  let toLin : aNullPolySpace A →ₗ[ℝ] aNullspaceOn A Ω :=
    { toFun := fun f ↦ ⟨Distribution.ofFun Ω f.val μ ⊤,
        ofFun_mem_aNullspaceOn_of_mem_aNullPolySpace μ A Ω f.property⟩
      map_add' f g := Subtype.ext <| Distribution.ofFun_add
        ((contDiff_of_mem_aNullPolySpace f.property).continuous.continuousOn.locallyIntegrableOn
          Ω.isOpen.measurableSet)
        ((contDiff_of_mem_aNullPolySpace g.property).continuous.continuousOn.locallyIntegrableOn
          Ω.isOpen.measurableSet)
      map_smul' c f := Subtype.ext <| Distribution.ofFun_smul c }
  LinearEquiv.ofBijective toLin
    ⟨fun f g hfg ↦ by
      have hg_neg : LocallyIntegrableOn (-g.val) Ω μ :=
        (contDiff_of_mem_aNullPolySpace g.property).neg.continuous.continuousOn.locallyIntegrableOn
          Ω.isOpen.measurableSet
      have hsub : Distribution.ofFun Ω (f.val - g.val) μ ⊤ = 0 := by
        rw [sub_eq_add_neg, Distribution.ofFun_add
          ((contDiff_of_mem_aNullPolySpace f.property).continuous.continuousOn.locallyIntegrableOn
            Ω.isOpen.measurableSet) hg_neg, Distribution.ofFun_neg, ← sub_eq_add_neg,
          show Distribution.ofFun Ω f.val μ ⊤ = Distribution.ofFun Ω g.val μ ⊤ from
            congrArg Subtype.val hfg, sub_self]
      have hsub_loc : LocallyIntegrableOn (f.val - g.val) Ω μ :=
        (contDiff_of_mem_aNullPolySpace (Submodule.sub_mem _ f.property g.property)
          ).continuous.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
      have hae := Distribution.ofFun_injective hsub_loc locallyIntegrableOn_zero
        (hsub.trans Distribution.ofFun_zero.symm)
      obtain ⟨_, hl⟩ := (Submodule.sub_mem _ f.property g.property).1
      exact Subtype.ext (sub_eq_zero.mp (polyMap_eq_zero_of_ae_zero_of_isAddHaarMeasure hl
        (Ω.isOpen.measure_pos μ hΩ.nonempty).ne' hae)),
    fun u ↦ by
      obtain ⟨l, hl⟩ := hA.exists_polyMap_of_mem_aNullspaceOn
      obtain ⟨P, hP_mem, hP_eq⟩ := hl μ Ω hΩ u.val u.property
      have hAP_dist : Distribution.ofFun Ω (firstOrderApply A P) μ ⊤ = 0 := by
        rw [← firstOrderDist_ofFun_contDiffOn A
          ((contDiff_of_mem_polyMapSubmodule hP_mem).of_le (by simp)).contDiffOn, ← hP_eq]
        exact (mem_aNullspaceOn_iff A Ω u.val).mp u.property
      have hAP_loc : LocallyIntegrableOn (firstOrderApply A P) Ω μ :=
        (contDiff_of_mem_polyMapSubmodule (firstOrderApply_mem_polyMapSubmodule A hP_mem)
          ).continuous.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
      have hAP_ae := Distribution.ofFun_injective hAP_loc locallyIntegrableOn_zero
        (hAP_dist.trans Distribution.ofFun_zero.symm)
      have hAP_zero := polyMap_eq_zero_of_ae_zero_of_isAddHaarMeasure
        (firstOrderApply_mem_polyMapSubmodule A hP_mem)
        (Ω.isOpen.measure_pos μ hΩ.nonempty).ne' hAP_ae
      exact ⟨⟨P, ⟨l, hP_mem⟩, fun x ↦ congrFun hAP_zero x⟩, Subtype.ext hP_eq.symm⟩⟩

/-- For a $\mathbb{C}$-elliptic symbol `A`, `aNullPolySpace A` is linearly equivalent to
`aNullspace A`. -/
def IsCEllipticSymbol.aNullPolySpaceEquivANullspace
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A) :
    aNullPolySpace A ≃ₗ[ℝ] aNullspace A :=
  hA.aNullPolySpaceEquivANullspaceOn volume isConnected_univ

/-- For a $\mathbb{C}$-elliptic symbol `A`, `aNullPolySpace A` is finite-dimensional. -/
theorem IsCEllipticSymbol.finiteDimensional_aNullPolySpace
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A) :
    FiniteDimensional ℝ (aNullPolySpace A) := by
  obtain ⟨l, hl⟩ := hA.aNullPolySpace_le_polyMapSubmodule
  let _ : FiniteDimensional ℝ (polyMapSubmodule E V l) := finiteDimensional_polyMapSubmodule l
  exact Submodule.finiteDimensional_of_le hl

/-- For a $\mathbb{C}$-elliptic symbol `A`, `aNullspace A` is finite-dimensional. -/
theorem IsCEllipticSymbol.finiteDimensional_aNullspace
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A) : FiniteDimensional ℝ (aNullspace A) := by
  let _ := hA.finiteDimensional_aNullPolySpace
  exact hA.aNullPolySpaceEquivANullspace.finiteDimensional

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Finite-dimensionality criterion for $\mathbb{C}$-ellipticity: if `aNullspace A` is
finite-dimensional, then `A` is $\mathbb{C}$-elliptic. -/
theorem finiteDimensional_aNullspace_imp_isCEllipticSymbol [CompleteSpace V] [CompleteSpace W]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hfin : FiniteDimensional ℝ (aNullspace A)) :
    IsCEllipticSymbol A := by
  classical
  by_contra hCE; rw [isCEllipticSymbol_iff] at hCE; push Not at hCE
  obtain ⟨ξ, hξ, hinj⟩ := hCE; rw [injective_iff_map_eq_zero] at hinj; push Not at hinj
  obtain ⟨v₀, hv₀_eq, hv₀_ne⟩ := hinj
  let v : Complexification V := if v₀.re ≠ 0 then v₀ else Complex.I • v₀
  have hv_re : v.re ≠ 0 := by
    by_cases hre : v₀.re ≠ 0
    · simp [v, hre]
    · simp only [v, hre, ↓reduceIte, Complexification.smul_re, Complex.I_re, Complex.I_im,
        zero_smul, one_smul, zero_sub, neg_ne_zero]
      exact fun him ↦ hv₀_ne (Complexification.ext (not_not.mp hre) him)
  have hv_eq : complexSymbol A ξ v = 0 := by
    dsimp only [v]; split_ifs
    · exact hv₀_eq
    · rw [map_smul, hv₀_eq, smul_zero]
  let zPair (η : Complexification E) (x : E) : ℂ := ⟨⟪η.re, x⟫_ℝ, ⟪η.im, x⟫_ℝ⟩
  let x₀ : E := if ξ.re ≠ 0 then ξ.re else ξ.im
  have hx₀ : zPair ξ x₀ ≠ 0 := by
    dsimp only [x₀]; split_ifs with hre
    · intro h0; exact hre (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        simpa [zPair, real_inner_self_eq_norm_sq] using congrArg Complex.re h0)))
    · intro h0; exact hξ (Complexification.ext (not_not.mp hre) (norm_eq_zero.mp
        (sq_eq_zero_iff.mp (by
          simpa [zPair, real_inner_self_eq_norm_sq] using congrArg Complex.im h0))))
  let ζ : Complexification E := (zPair ξ x₀)⁻¹ • ξ
  have hζ_eq : complexSymbol A ζ v = 0 := by
    dsimp only [ζ]; rw [complexSymbol_smul, smul_apply, hv_eq, smul_zero]
  let zCLM : E →L[ℝ] ℂ :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((innerSL ℝ ζ.re).prod (innerSL ℝ ζ.im))
  have hzCLM_apply (x : E) : zCLM x = zPair ζ x := Complex.ext rfl rfl
  have hzCLM_x₀ : zCLM x₀ = 1 := by
    rw [hzCLM_apply]
    have hsm : zPair ζ x₀ = (zPair ξ x₀)⁻¹ * zPair ξ x₀ := by
      apply Complex.ext <;> simp [zPair, ζ, Complexification.smul_re, Complexification.smul_im,
        inner_sub_left, inner_add_left, real_inner_smul_left] ; ring
    rw [hsm, inv_mul_cancel₀ hx₀]
  let u : ℕ → E → V := fun k x ↦ ((zCLM x) ^ k).re • v.re - ((zCLM x) ^ k).im • v.im
  have hu_cd (k : ℕ) : ContDiff ℝ ∞ (u k) := by
    have hp : ContDiff ℝ ∞ (fun x : E ↦ (zCLM x) ^ k) := zCLM.contDiff.pow k
    exact ((Complex.reCLM.contDiff.comp hp).smul contDiff_const).sub
      ((Complex.imCLM.contDiff.comp hp).smul contDiff_const)
  have hu_sol (k : ℕ) (x : E) : firstOrderApply A (u k) x = 0 := by
    let c : ℂ := (k : ℂ) * (zCLM x) ^ (k - 1)
    have hpow : HasFDerivAt (fun y : E ↦ (zCLM y) ^ k) (c • zCLM) x := by
      simpa [c, nsmul_eq_mul] using (zCLM.hasFDerivAt (x := x)).pow k
    have hu_fd : HasFDerivAt (u k)
        ((Complex.reCLM.comp (c • zCLM)).smulRight v.re -
          (Complex.imCLM.comp (c • zCLM)).smulRight v.im) x :=
      ((Complex.reCLM.hasFDerivAt.comp x hpow).smul_const v.re).sub
        ((Complex.imCLM.hasFDerivAt.comp x hpow).smul_const v.im)
    let bE := stdOrthonormalBasis ℝ E
    rw [firstOrderApply_def, hu_fd.fderiv]
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Complex.mul_re,
      Complex.mul_im]
    have hterm (i : Fin (Module.finrank ℝ E)) :
        A (bE i) ((c.re * (zCLM (bE i)).re - c.im * (zCLM (bE i)).im) • v.re -
            (c.re * (zCLM (bE i)).im + c.im * (zCLM (bE i)).re) • v.im) =
          c.re • (⟪ζ.re, bE i⟫_ℝ • A (bE i) v.re - ⟪ζ.im, bE i⟫_ℝ • A (bE i) v.im) -
          c.im • (⟪ζ.im, bE i⟫_ℝ • A (bE i) v.re + ⟪ζ.re, bE i⟫_ℝ • A (bE i) v.im) := by
      have hzre : (zCLM (bE i)).re = ⟪ζ.re, bE i⟫_ℝ := by simp [hzCLM_apply, zPair]
      have hzim : (zCLM (bE i)).im = ⟪ζ.im, bE i⟫_ℝ := by simp [hzCLM_apply, zPair]
      rw [hzre, hzim, map_sub, map_smul, map_smul, sub_smul, add_smul, smul_sub, smul_add,
        smul_smul, smul_smul, smul_smul, smul_smul]; abel
    conv_lhs => arg 2; ext i; rw [hterm i]
    simp_rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
    have hsum_A (η : E) (w : V) : ∑ i, ⟪η, bE i⟫_ℝ • A (bE i) w = A η w := by
      conv_rhs => rw [← bE.sum_repr' η]
      simp [map_sum, map_smul, sum_apply, smul_apply, real_inner_comm η]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub, smul_add,
      hsum_A, hsum_A, hsum_A, hsum_A]
    have hcre : A ζ.re v.re - A ζ.im v.im = 0 := by simpa using congrArg Complexification.re hζ_eq
    have hcim : A ζ.im v.re + A ζ.re v.im = 0 := by
      simpa [add_comm] using congrArg Complexification.im hζ_eq
    rw [← smul_sub, ← smul_add, hcre, hcim, smul_zero, smul_zero, sub_self]
  let T : ℕ → aNullspace A := fun k ↦ ⟨Distribution.ofFun (⊤ : Opens E) (u k) volume ⊤, by
    rw [mem_aNullspace_iff,
      firstOrderDist_ofFun_contDiffOn A ((hu_cd k).of_le (by simp)).contDiffOn,
      show firstOrderApply A (u k) = 0 from funext (hu_sol k), Distribution.ofFun_zero]⟩
  let M_dim := Module.finrank ℝ (aNullspace A) + 1
  have hli : LinearIndependent ℝ (fun j : Fin M_dim ↦ T j.val) := by
    rw [Fintype.linearIndependent_iff]; intro c hc j₀
    have hsum_fn : (fun x ↦ ∑ j : Fin M_dim, c j • u j.val x) = ∑ j : Fin M_dim, c j • u j.val :=
      funext fun x ↦ (Finset.sum_apply x Finset.univ (fun j ↦ c j • u j.val)).symm
    have hval : Distribution.ofFun (⊤ : Opens E) (fun x ↦ ∑ j : Fin M_dim, c j • u j.val x)
        volume ⊤ = 0 := by
      have h0 := congrArg Subtype.val hc
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] at h0
      rw [hsum_fn, ofFun_finset_sum' volume Finset.univ (fun j ↦ c j • u j.val) fun j _ ↦
        ((hu_cd j.val).const_smul (c j)).continuous.continuousOn.locallyIntegrableOn
          (⊤ : Opens E).isOpen.measurableSet]
      simp_rw [Distribution.ofFun_smul]; exact h0
    have hsum_loc : LocallyIntegrableOn (fun x ↦ ∑ b : Fin M_dim, c b • u b.val x) (⊤ : Opens E)
        volume :=
      (ContDiff.sum fun b _ ↦ (hu_cd b.val).const_smul (c b)
        ).continuous.continuousOn.locallyIntegrableOn (⊤ : Opens E).isOpen.measurableSet
    have hae := Distribution.ofFun_injective hsum_loc locallyIntegrableOn_zero
      (hval.trans Distribution.ofFun_zero.symm)
    rw [Opens.coe_top, Measure.restrict_univ] at hae
    have hpt : (fun x ↦ ∑ j : Fin M_dim, c j • u j.val x) = 0 := Measure.eq_of_ae_eq hae
      (ContDiff.sum fun b _ ↦ (hu_cd b.val).const_smul (c b)).continuous continuous_zero
    let P : Polynomial ℝ := ∑ j : Fin M_dim, Polynomial.C (c j) * Polynomial.X ^ j.val
    have hP_eval (t : ℝ) : P.eval t = 0 := by
      have ht := congrFun hpt (t • x₀)
      have hz_t : zCLM (t • x₀) = (t : ℂ) := by
        rw [zCLM.map_smul, hzCLM_x₀, Complex.real_smul, mul_one]
      have hu_t (m : ℕ) : u m (t • x₀) = (t ^ m) • v.re := by
        simp only [u, hz_t, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
          zero_smul, sub_zero]
      simp only [hu_t, smul_smul, ← Finset.sum_smul, Pi.zero_apply] at ht
      have hmul : ∑ j : Fin M_dim, c j * t ^ j.val = 0 := (smul_eq_zero.mp ht).resolve_right hv_re
      change (Polynomial.evalRingHom t) P = 0; simpa [P, map_sum, map_mul] using hmul
    have hcf := congrArg (fun q : Polynomial ℝ ↦ q.coeff j₀.val)
      (Polynomial.eq_zero_of_infinite_isRoot P (Set.infinite_univ.mono fun t _ ↦ hP_eval t))
    change (Polynomial.lcoeff ℝ j₀.val) P = 0 at hcf
    simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcf
    rw [Finset.sum_eq_single j₀] at hcf
    · simpa using hcf
    · intro j _ hjj₀; simp [Fin.val_ne_of_ne hjj₀.symm]
    · intro hj; exact absurd (Finset.mem_univ j₀) hj
  have hle := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at hle; omega

/-- **Characterization of $\mathbb{C}$-ellipticity**:
finite-dimensional `aNullspace A` ↔ $\mathbb{C}$-elliptic `A` ↔ `aNullspace A` consists of
polynomial maps of uniformly bounded degree. -/
theorem tfae_finiteDimensional_aNullspace_isCElliptic_isPolynomialMapOfDegreeLE
    (A : E →L[ℝ] (V →L[ℝ] W)) :
    List.TFAE [
      FiniteDimensional ℝ (aNullspace A),
      IsCEllipticSymbol A,
      ∃ l : ℕ, ∀ u ∈ aNullspace A, ∃ P ∈ polyMapSubmodule E V l,
        u = Distribution.ofFun (⊤ : Opens E) P volume ⊤
    ] := by
  tfae_have 1 → 2 := finiteDimensional_aNullspace_imp_isCEllipticSymbol
  tfae_have 2 → 3 := fun hA ↦ by
    obtain ⟨l, hl⟩ := hA.exists_polyMap_of_mem_aNullspaceOn
    exact ⟨l, fun u hu ↦ hl volume ⊤ isConnected_univ u hu⟩
  tfae_have 3 → 1 := by
    rintro ⟨l, hl⟩
    let L : polyMapSubmodule E V l →ₗ[ℝ] 𝓓'((⊤ : Opens E), V) :=
      { toFun := fun P ↦ Distribution.ofFun (⊤ : Opens E) P.val volume ⊤
        map_add' P Q := Distribution.ofFun_add
          ((contDiff_of_mem_polyMapSubmodule P.property).continuous.continuousOn.locallyIntegrableOn
            (⊤ : Opens E).isOpen.measurableSet)
          ((contDiff_of_mem_polyMapSubmodule Q.property).continuous.continuousOn.locallyIntegrableOn
            (⊤ : Opens E).isOpen.measurableSet)
        map_smul' c P := Distribution.ofFun_smul c }
    have hle : aNullspace A ≤ LinearMap.range L := fun u hu ↦ by
      obtain ⟨P, hP, rfl⟩ := hl u hu; exact ⟨⟨P, hP⟩, rfl⟩
    let _ : FiniteDimensional ℝ (polyMapSubmodule E V l) := finiteDimensional_polyMapSubmodule l
    exact Submodule.finiteDimensional_of_le hle
  tfae_finish

/-- Connected-open characterization of $\mathbb{C}$-ellipticity. -/
theorem characterization_of_c_ellipticity (A : E →L[ℝ] (V →L[ℝ] W)) :
    List.TFAE [
      FiniteDimensional ℝ (aNullspace A),
      IsCEllipticSymbol A,
      ∃ l : ℕ, ∀ (Ω : Opens E), IsConnected (Ω : Set E) → ∀ u ∈ aNullspaceOn A Ω,
        ∃ P ∈ polyMapSubmodule E V l, u = Distribution.ofFun Ω P volume ⊤
    ] := by
  tfae_have 1 → 2 := finiteDimensional_aNullspace_imp_isCEllipticSymbol
  tfae_have 2 → 3 := fun hA ↦ by
    obtain ⟨l, hl⟩ := hA.exists_polyMap_of_mem_aNullspaceOn
    exact ⟨l, fun Ω hΩ u hu ↦ hl volume Ω hΩ u hu⟩
  tfae_have 3 → 1 := by
    rintro ⟨l, hl⟩
    let L : polyMapSubmodule E V l →ₗ[ℝ] 𝓓'((⊤ : Opens E), V) :=
      { toFun := fun P ↦ Distribution.ofFun (⊤ : Opens E) P.val volume ⊤
        map_add' P Q := Distribution.ofFun_add
          ((contDiff_of_mem_polyMapSubmodule P.property).continuous.continuousOn.locallyIntegrableOn
            (⊤ : Opens E).isOpen.measurableSet)
          ((contDiff_of_mem_polyMapSubmodule Q.property).continuous.continuousOn.locallyIntegrableOn
            (⊤ : Opens E).isOpen.measurableSet)
        map_smul' c P := Distribution.ofFun_smul c }
    have hle : aNullspace A ≤ LinearMap.range L := fun u hu ↦ by
      obtain ⟨P, hP, rfl⟩ := hl ⊤ isConnected_univ u hu; exact ⟨⟨P, hP⟩, rfl⟩
    let _ : FiniteDimensional ℝ (polyMapSubmodule E V l) := finiteDimensional_polyMapSubmodule l
    exact Submodule.finiteDimensional_of_le hle
  tfae_finish

end CEllipticSection

/-! ### Section 3: Concrete Finite-Dimensional and Infinite-Dimensional Witnesses -/

section Witnesses

/-- Negative witness: `dbarSymbol` has an infinite-dimensional distributional nullspace. -/
theorem not_finiteDimensional_aNullspace_dbarSymbol :
    ¬ FiniteDimensional ℝ (aNullspace dbarSymbol) :=
  fun hfin ↦ not_isCEllipticSymbol_dbarSymbol
    (((tfae_finiteDimensional_aNullspace_isCElliptic_isPolynomialMapOfDegreeLE
      dbarSymbol).out 1 2).mp hfin)

/-- Positive witness: `fullGradSymbol E V` has a finite-dimensional distributional nullspace. -/
theorem finiteDimensional_aNullspace_fullGradSymbol (E V : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace E] [BorelSpace E] : FiniteDimensional ℝ (aNullspace (fullGradSymbol E V)) :=
  (isCEllipticSymbol_fullGradSymbol E V).finiteDimensional_aNullspace

/-- Positive witness: `symmGradSymbol E` has a finite-dimensional distributional nullspace. -/
theorem finiteDimensional_aNullspace_symmGradSymbol (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : FiniteDimensional ℝ (aNullspace (symmGradSymbol E)) :=
  (isCEllipticSymbol_symmGradSymbol E).finiteDimensional_aNullspace

/-- Positive witness: in dimension `≥ 3`, `traceFreeSymmGradSymbol E` has a finite-dimensional
distributional nullspace. -/
theorem finiteDimensional_aNullspace_traceFreeSymmGradSymbol (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hE : 3 ≤ Module.finrank ℝ E) :
    FiniteDimensional ℝ (aNullspace (traceFreeSymmGradSymbol E)) :=
  (isCEllipticSymbol_traceFreeSymmGradSymbol E hE).finiteDimensional_aNullspace

end Witnesses

end CEllipticNullspace

end OperatorBV

end
