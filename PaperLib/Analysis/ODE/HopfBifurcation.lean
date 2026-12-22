module

public import PaperLib.Analysis.Bifurcation.Codimension
public import PaperLib.Analysis.Normed.ComplexificationSpectrum
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.Normed.Module.Complexification

import PaperLib.Analysis.ODE.HopfPeriodicBranch
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Poincaré–Andronov–Hopf Bifurcation for Finite-Dimensional Autonomous ODEs

This module proves the finite-dimensional **Poincaré–Andronov–Hopf Bifurcation Theorem** under
standard Lean axioms by combining perturbed simple complex eigenpair curves, characteristic
polynomial crossing-speed formulas, two-space real spectral splitting
`E = ker(A₀² + ω₀² I) ⊕ ran(A₀² + ω₀² I)`, and the Hadamard–Volterra periodic-orbit branch theorem
from `PaperLib.Analysis.ODE.HopfPeriodicBranch`.

## Main declarations

- `LinearMap.isSimpleRelativeEigenpair_id_of_isSimpleRoot`,
  `ContinuousLinearMap.charpoly_complexify`, `ODE.exists_simple_eigenpair_curve_of_isSimpleRoot`,
  `ODE.deriv_eigenvalue_curve_eq_neg_deriv_aeval_charpoly_div`.
- `ODE.exists_hopf_periodicOrbit_branch`, `ODE.exists_hopf_periodicOrbit_branch_of_charpoly`,
  `ODE.exists_hopf_periodicOrbit_branch_matrix`.
- `ODE.hopfNormalForm`, `ODE.exists_hopf_periodicOrbit_branch_normalForm`,
  `ODE.hopfNonTransverseField`, `ODE.hopfNonTransverseField_sharpness`.

## References

* Marat Rafikov, Alexandre Molter, João Inácio Moreira Bezerra, Elvira Rafikova, Maria Cristina
  Varriale, *Chaotic dynamics of the sugarcane borer-two parasitoid agroecosystem with
  seasonality*, arXiv:2211.00108 (2022) (source licensed under CC0 1.0).
-/

public section

open Filter NormedSpace Polynomial Set Topology
open scoped ContDiff

/-! ### 1. Simple Characteristic Roots, Complexification Charpoly, and Crossing Speed -/

section SimpleEigenpair

private lemma dvd_charpoly_of_invariant {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : Module.End K V} {S : Submodule K V} (hS : ∀ x ∈ S, f x ∈ S) :
    (f.restrict hS).charpoly ∣ f.charpoly := by
  classical
  obtain ⟨S', hcompl⟩ := Submodule.exists_isCompl S
  let b₁ := Module.Free.chooseBasis K S; let b₂ := Module.Free.chooseBasis K S'
  let e : (S × S') ≃ₗ[K] V := Submodule.prodEquivOfIsCompl S S' hcompl
  let b := (b₁.prod b₂).map e
  have hb_inl (j) : b (Sum.inl j) = (b₁ j : V) := by simp [b, e]
  have hpre (j) : e.symm (f (b₁ j : V)) = (⟨f (b₁ j : V), hS _ (b₁ j).property⟩, 0) :=
    e.injective (by rw [LinearEquiv.apply_symm_apply]; simp [e])
  have hzero (i j) : LinearMap.toMatrix b b f (Sum.inr i) (Sum.inl j) = 0 := by
    rw [LinearMap.toMatrix_apply, hb_inl]
    change ((b₁.prod b₂).repr (e.symm (f (b₁ j : V)))) (Sum.inr i) = 0; rw [hpre]; simp
  let M := LinearMap.toMatrix b b f
  have hM_eq : M = Matrix.fromBlocks (M.submatrix Sum.inl Sum.inl)
      (M.submatrix Sum.inl Sum.inr) 0 (M.submatrix Sum.inr Sum.inr) := by
    ext (i | i) (j | j) <;> simp [M, hzero]
  have hM₁₁ : M.submatrix Sum.inl Sum.inl = LinearMap.toMatrix b₁ b₁ (f.restrict hS) := by
    ext i j; simp only [M, Matrix.submatrix_apply, LinearMap.toMatrix_apply, hb_inl,
      LinearMap.restrict_apply]
    change ((b₁.prod b₂).repr (e.symm (f (b₁ j : V)))) (Sum.inl i) =
      (b₁.repr ⟨f (b₁ j : V), hS _ (b₁ j).property⟩) i
    rw [hpre]; simp
  refine ⟨(M.submatrix Sum.inr Sum.inr).charpoly, ?_⟩
  rw [← LinearMap.charpoly_toMatrix f b, ← LinearMap.charpoly_toMatrix (f.restrict hS) b₁, ← hM₁₁]
  simpa only [Matrix.charpoly_fromBlocks_zero₂₁] using congrArg Matrix.charpoly hM_eq

private lemma X_sq_dvd_charpoly_of_two_dim_nilpotent {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {f : Module.End ℂ V} {v₁ v₂ : V}
    (hli : LinearIndependent ℂ ![v₁, v₂]) (hv₁ : f v₁ = 0) (hv₂ : f v₂ = 0 ∨ f v₂ = v₁) :
    (X : ℂ[X]) ^ 2 ∣ f.charpoly := by
  let S : Submodule ℂ V := Submodule.span ℂ {v₁, v₂}
  have hmem₁ : v₁ ∈ S := Submodule.subset_span (by simp)
  have hmem₂ : v₂ ∈ S := Submodule.subset_span (by simp)
  have hinv : ∀ x ∈ S, f x ∈ S := fun x hx ↦ by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    rw [map_add, map_smul, map_smul, hv₁, smul_zero, zero_add]
    rcases hv₂ with h | h
    · rw [h, smul_zero]; exact S.zero_mem
    · rw [h]; exact S.smul_mem b hmem₁
  let w : Fin 2 → S := ![⟨v₁, hmem₁⟩, ⟨v₂, hmem₂⟩]
  have hw_li : LinearIndependent ℂ w := LinearIndependent.of_comp S.subtype
    (by convert hli using 1; ext i; fin_cases i <;> rfl)
  have hw_sp : ⊤ ≤ Submodule.span ℂ (Set.range w) := fun y _ ↦ by
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp y.property
    rw [show y = c • w 0 + d • w 1 from Subtype.ext (by simpa [w] using hcd.symm)]
    exact Submodule.add_mem _ (Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ d (Submodule.subset_span ⟨1, rfl⟩))
  let bS : Module.Basis (Fin 2) ℂ S := Module.Basis.mk hw_li hw_sp
  have hbS0 : bS 0 = ⟨v₁, hmem₁⟩ := by simp [bS, w]
  have hbS1 : bS 1 = ⟨v₂, hmem₂⟩ := by simp [bS, w]
  have hf0 : (f.restrict hinv) ⟨v₁, hmem₁⟩ = 0 := Subtype.ext hv₁
  have hupper : (LinearMap.toMatrix bS bS (f.restrict hinv)).IsUpperTriangular :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ absurd h (by decide),
      fun h ↦ absurd h (by decide)⟩, Fin.forall_fin_two.mpr
        ⟨fun _ ↦ by rw [LinearMap.toMatrix_apply, hbS0, hf0, LinearEquiv.map_zero]; rfl,
          fun h ↦ absurd h (by decide)⟩⟩
  have hdiag : ∀ i : Fin 2, LinearMap.toMatrix bS bS (f.restrict hinv) i i = 0 :=
    Fin.forall_fin_two.mpr
      ⟨by rw [LinearMap.toMatrix_apply, hbS0, hf0, LinearEquiv.map_zero]; rfl, by
        rw [LinearMap.toMatrix_apply, hbS1]; rcases hv₂ with h | h
        · rw [show (f.restrict hinv) ⟨v₂, hmem₂⟩ = 0 from Subtype.ext h, LinearEquiv.map_zero]
          rfl
        · rw [show (f.restrict hinv) ⟨v₂, hmem₂⟩ = bS 0 from Subtype.ext (by simp [hbS0, h]),
            bS.repr_self]; simp⟩
  have hcpS : (f.restrict hinv).charpoly = (X : ℂ[X]) ^ 2 := by
    rw [← LinearMap.charpoly_toMatrix (f.restrict hinv) bS,
      Matrix.charpoly_of_isUpperTriangular _ hupper]; simp [hdiag, sq]
  exact hcpS ▸ dvd_charpoly_of_invariant hinv

private lemma exists_ne_zero_eq_smul_of_eval_charpoly_eq_zero {W : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] {f : Module.End ℂ W} {μ : ℂ}
    (hroot : f.charpoly.eval μ = 0) : ∃ ψ : W, ψ ≠ 0 ∧ f ψ = μ • ψ := by
  let M : Module.End ℂ W := f - μ • 1
  let N : Module.End ℂ W := algebraMap ℂ (Module.End ℂ W) μ - f
  have hdetN0 : N.det = 0 := (LinearMap.eval_charpoly f μ).symm.trans hroot
  have hN_eq : N = -M := by ext x; simp [N, M, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]
  have hker_ne : LinearMap.ker M ≠ ⊥ := fun hbot ↦ by
    have hinj := LinearMap.ker_eq_bot.mp (by rw [hN_eq, LinearMap.ker_neg, hbot] :
      LinearMap.ker N = ⊥)
    let eN : W ≃ₗ[ℂ] W :=
      LinearEquiv.ofBijective N ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hunit : IsUnit N := (⟨N, eN.symm.toLinearMap, LinearMap.ext eN.apply_symm_apply,
      LinearMap.ext eN.symm_apply_apply⟩ : (Module.End ℂ W)ˣ).isUnit
    exact (hunit.map LinearMap.det).ne_zero hdetN0
  obtain ⟨ψ, hψ_ker, hψ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨ψ, hψ_ne, sub_eq_zero.mp (by simpa [M] using LinearMap.mem_ker.mp hψ_ker)⟩

private lemma aeval_charpoly_eq_zero_of_eq_smul {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {f : Module.End ℂ W} {ψ : W} {μ : ℂ}
    (hψ : ψ ≠ 0) (heig : f ψ = μ • ψ) : Polynomial.aeval μ f.charpoly = 0 := by
  have hpow (n : ℕ) : (f ^ n) ψ = μ ^ n • ψ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, heig, smul_smul, pow_succ]
  have haeval (p : ℂ[X]) : (Polynomial.aeval f p) ψ = Polynomial.aeval μ p • ψ := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq, add_smul]
    | monomial n a =>
      simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow n, smul_smul]
  have hch := congrArg (· ψ) (LinearMap.aeval_self_charpoly f)
  rw [haeval, LinearMap.zero_apply] at hch
  exact (smul_eq_zero.mp hch).resolve_right hψ

/-- If `μ : ℂ` is a simple root of the characteristic polynomial of `T : W →L[ℂ] W` on a
finite-dimensional complex normed space, then `T` admits a nonzero eigenvector `ψ₀` forming a
`Bifurcation.IsSimpleRelativeEigenpair` with respect to `ContinuousLinearMap.id`. -/
theorem LinearMap.isSimpleRelativeEigenpair_id_of_isSimpleRoot
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {T : W →L[ℂ] W} {μ : ℂ} (hroot : Polynomial.aeval μ (T : W →ₗ[ℂ] W).charpoly = 0)
    (hsimple : Polynomial.aeval μ (Polynomial.derivative (T : W →ₗ[ℂ] W).charpoly) ≠ 0) :
    ∃ ψ₀ : W, Bifurcation.IsSimpleRelativeEigenpair (ContinuousLinearMap.id ℂ W) T μ ψ₀ := by
  let M : Module.End ℂ W := (T : W →ₗ[ℂ] W) - μ • (1 : Module.End ℂ W)
  have hM_cp : M.charpoly = (T : W →ₗ[ℂ] W).charpoly.comp (X + C μ) :=
    LinearMap.charpoly_sub_smul (T : W →ₗ[ℂ] W) μ
  have hroot' : (T : W →ₗ[ℂ] W).charpoly.eval μ = 0 := by simpa [Polynomial.aeval_def] using hroot
  have hsimple' : (Polynomial.derivative (T : W →ₗ[ℂ] W).charpoly).eval μ ≠ 0 := by
    simpa [Polynomial.aeval_def] using hsimple
  have hM_not_Xsq : ¬ ((X : ℂ[X]) ^ 2 ∣ M.charpoly) := by
    rintro ⟨r, hr⟩
    have hderiv_eval : M.charpoly.derivative.eval 0 = 0 := by
      rw [congrArg Polynomial.derivative hr]; simp [Polynomial.derivative_mul]
    have hcomp_deriv : M.charpoly.derivative.eval 0 =
        (Polynomial.derivative (T : W →ₗ[ℂ] W).charpoly).eval μ := by
      rw [hM_cp, Polynomial.derivative_comp]; simp
    exact hsimple' (hcomp_deriv.symm.trans hderiv_eval)
  obtain ⟨ψ₀, hψ₀_ne, heig⟩ := exists_ne_zero_eq_smul_of_eval_charpoly_eq_zero hroot'
  have hMψ₀ : M ψ₀ = 0 := by simp [M, heig]
  have hker_eq : LinearMap.ker M = Submodule.span ℂ {ψ₀} := by
    refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hMψ₀)
    by_contra hnot
    have hli : LinearIndependent ℂ ![ψ₀, v] := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have hc1 : c 1 = 0 := by
        by_contra h1
        have := congrArg ((c 1)⁻¹ • ·) hc
        simp only [smul_add, smul_smul, inv_mul_cancel₀ h1, one_smul, smul_zero] at this
        have hv_eq : v = (-(c 1)⁻¹ * c 0) • ψ₀ := by
          rw [neg_mul, neg_smul]; exact eq_neg_of_add_eq_zero_right this
        exact hnot (Submodule.mem_span_singleton.mpr ⟨_, hv_eq.symm⟩)
      exact Fin.forall_fin_two.mpr ⟨(smul_eq_zero.mp (by simpa [hc1] using hc)).resolve_right
        hψ₀_ne, hc1⟩
    exact hM_not_Xsq (X_sq_dvd_charpoly_of_two_dim_nilpotent hli hMψ₀ (Or.inl hv))
  have hnot_ran : ψ₀ ∉ LinearMap.range M := by
    rintro ⟨w, hw⟩
    have hli : LinearIndependent ℂ ![ψ₀, w] := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have hc1 : c 1 = 0 := (smul_eq_zero.mp
        (by simpa [map_add, map_smul, hMψ₀, hw] using congrArg M hc)).resolve_right hψ₀_ne
      exact Fin.forall_fin_two.mpr ⟨(smul_eq_zero.mp (by simpa [hc1] using hc)).resolve_right
        hψ₀_ne, hc1⟩
    exact hM_not_Xsq (X_sq_dvd_charpoly_of_two_dim_nilpotent hli hMψ₀ (Or.inr hw))
  have hnegM : (μ • ContinuousLinearMap.id ℂ W - T).toLinearMap = -M := by ext x; simp [M]
  have hker_neg : LinearMap.ker (μ • ContinuousLinearMap.id ℂ W - T).toLinearMap =
      Submodule.span ℂ {ψ₀} := by rw [hnegM, LinearMap.ker_neg, hker_eq]
  have hran_neg : LinearMap.range (μ • ContinuousLinearMap.id ℂ W - T).toLinearMap =
      LinearMap.range M := by rw [hnegM, LinearMap.range_neg]
  refine ⟨ψ₀, (Bifurcation.isSimpleRelativeEigenpair_iff_not_mem_range _ _ _ _).mpr
    ⟨hψ₀_ne, by simpa using heig, hker_neg, hran_neg.symm ▸ hnot_ran, ?_⟩⟩
  have hdisj : Disjoint (LinearMap.range M) (Submodule.span ℂ {ψ₀}) := by
    rw [disjoint_iff, Submodule.eq_bot_iff]; intro v ⟨hv_ran, hv_sp⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_sp
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd
        (by simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_mem _ c⁻¹ hv_ran) hnot_ran
  have hfr : Module.finrank ℂ (LinearMap.range M ⊔ Submodule.span ℂ {ψ₀} : Submodule ℂ W) =
      Module.finrank ℂ W := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range M)
      (Submodule.span ℂ {ψ₀})
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
    rw [hadd, ← hker_eq, LinearMap.finrank_range_add_finrank_ker]
  rw [hran_neg]; simpa using Submodule.eq_top_of_finrank_eq hfr

/-- The characteristic polynomial of `A.complexify` for `A : E →L[ℝ] E` on a finite-dimensional
real normed space equals `Polynomial.map (algebraMap ℝ ℂ) A.toLinearMap.charpoly`. -/
theorem ContinuousLinearMap.charpoly_complexify
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [FiniteDimensional ℂ (TauCeti.Complexification E)] (A : E →L[ℝ] E) :
    A.complexify.toLinearMap.charpoly =
      Polynomial.map (algebraMap ℝ ℂ) A.toLinearMap.charpoly := by
  classical
  let b := Module.Free.chooseBasis ℝ E
  let bC := (b.baseChange ℂ).map (TauCeti.tensorEquivComplexification E)
  have hbC (k) : bC k = TauCeti.Complexification.ofReal (b k) := by simp [bC]
  have hmat : LinearMap.toMatrix bC bC A.complexify.toLinearMap =
      (LinearMap.toMatrix b b A.toLinearMap).map (algebraMap ℝ ℂ) := by
    ext i j
    have hA_bj : A.complexify (bC j) =
        ∑ k, (LinearMap.toMatrix b b A.toLinearMap k j : ℂ) • bC k := by
      rw [hbC j, ContinuousLinearMap.complexify_ofReal]
      have hexp : A (b j) = ∑ k, LinearMap.toMatrix b b A.toLinearMap k j • b k := by
        simp [LinearMap.toMatrix_apply]
      let fR : E →ₗ[ℝ] TauCeti.Complexification E :=
        { toFun := TauCeti.Complexification.ofReal, map_add' := fun _ _ ↦ by ext <;> simp,
          map_smul' := fun _ _ ↦ by ext <;> simp }
      change fR (A (b j)) = _; rw [hexp, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hbC k]; ext <;> simp [fR]
    have hterm (k) : (bC.repr ((LinearMap.toMatrix b b A.toLinearMap k j : ℂ) • bC k)) i =
        if i = k then (LinearMap.toMatrix b b A.toLinearMap k j : ℂ) else 0 := by
      rw [LinearEquiv.map_smul, bC.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_apply]
    rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hA_bj, map_sum,
      ← FunLike.evalLinearMap_apply (R := ℂ), map_sum]
    simp only [FunLike.evalLinearMap_apply, hterm]; simp
  rw [← LinearMap.charpoly_toMatrix A.complexify.toLinearMap bC,
    ← LinearMap.charpoly_toMatrix A.toLinearMap b, hmat, Matrix.charpoly_map]

namespace ODE

/-- **Perturbed complex eigenpair curve for a `C^k` family of real operators.**
Given a `C^k` (`1 ≤ k`) family `A : ℝ → E →L[ℝ] E` on an open neighborhood `U` of `μ₀` in `ℝ`
and a simple complex root `lam₀` of `(A μ₀).toLinearMap.charpoly`, there exist `r > 0` with
`Ioo (μ₀ - r) (μ₀ + r) ⊆ U` and `C^k` curves `lam : ℝ → ℂ`, `ψ : ℝ → TauCeti.Complexification E`
satisfying `lam μ₀ = lam₀`, `ψ μ₀ ≠ 0`, and `(A μ).complexify (ψ μ) = lam μ • ψ μ`. -/
theorem exists_simple_eigenpair_curve_of_isSimpleRoot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set ℝ} {A : ℝ → E →L[ℝ] E} {μ₀ : ℝ} {lam₀ : ℂ} {k : ℕ∞}
    (hU : IsOpen U) (hμ₀ : μ₀ ∈ U) (hk : 1 ≤ k) (hA : ContDiffOn ℝ k A U)
    (hroot : Polynomial.aeval lam₀ (A μ₀).toLinearMap.charpoly = 0)
    (hsimple : Polynomial.aeval lam₀ (Polynomial.derivative (A μ₀).toLinearMap.charpoly) ≠ 0) :
    ∃ (r : ℝ) (lam : ℝ → ℂ) (ψ : ℝ → TauCeti.Complexification E),
      0 < r ∧ Ioo (μ₀ - r) (μ₀ + r) ⊆ U ∧
      ContDiffOn ℝ k lam (Ioo (μ₀ - r) (μ₀ + r)) ∧ ContDiffOn ℝ k ψ (Ioo (μ₀ - r) (μ₀ + r)) ∧
      lam μ₀ = lam₀ ∧ ψ μ₀ ≠ 0 ∧
      Bifurcation.IsSimpleRelativeEigenpair
        (ContinuousLinearMap.id ℂ (TauCeti.Complexification E)) (A μ₀).complexify lam₀ (ψ μ₀) ∧
      ∀ μ ∈ Ioo (μ₀ - r) (μ₀ + r), (A μ).complexify (ψ μ) = lam μ • ψ μ := by
  let _ : FiniteDimensional ℂ (TauCeti.Complexification E) :=
    (TauCeti.Complexification.finiteDimensional_iff E).mpr inferInstance
  have := FiniteDimensional.completeSpace ℂ (TauCeti.Complexification E)
  have hrootC : Polynomial.aeval lam₀ (A μ₀).complexify.toLinearMap.charpoly = 0 := by
    rw [ContinuousLinearMap.charpoly_complexify, Polynomial.aeval_map_algebraMap]; exact hroot
  have hsimpleC : Polynomial.aeval lam₀
      (Polynomial.derivative (A μ₀).complexify.toLinearMap.charpoly) ≠ 0 := by
    rw [ContinuousLinearMap.charpoly_complexify, Polynomial.derivative_map,
      Polynomial.aeval_map_algebraMap]; exact hsimple
  obtain ⟨ψ₀, hsimp⟩ := LinearMap.isSimpleRelativeEigenpair_id_of_isSimpleRoot hrootC hsimpleC
  have hψ₀_ne : ψ₀ ≠ 0 := (Bifurcation.isSimpleRelativeEigenpair_iff _ _ _ _).mp hsimp |>.1
  obtain ⟨l, hl⟩ := Bifurcation.exists_complexDual_apply_eq_one hψ₀_ne
  let K : Set ℝ := (fun s : ℝ ↦ μ₀ + s) ⁻¹' U
  have hK_open : IsOpen K := hU.preimage (continuous_const.add continuous_id)
  have h0K : (0 : ℝ) ∈ K := by simpa [K] using hμ₀
  let T : ℝ → (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) :=
    fun s ↦ (A (μ₀ + s)).complexify
  have hT_cd : ContDiffOn ℝ k T K :=
    (((ContinuousLinearMap.complexifyₗᵢ E E).toContinuousLinearMap.contDiff.comp_contDiffOn
      (hA.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hs ↦ hs)).congr
      fun s _ ↦ by simp [T])
  have hT0 : T 0 = (A μ₀).complexify := by simp [T]
  obtain ⟨r, lamS, ψS, hr, hsubK, hlamS_cd, hψS_cd, hlamS0, hψS0, _, heigS⟩ :=
    Bifurcation.exists_contDiffOn_simple_relative_eigenpair_curve hK_open h0K hk hT_cd
      (hT0.symm ▸ hsimp) hl
  have hm {μ : ℝ} (hμ : μ ∈ Ioo (μ₀ - r) (μ₀ + r)) : μ - μ₀ ∈ Ioo (-r) r :=
    ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
  refine ⟨r, fun μ ↦ lamS (μ - μ₀), fun μ ↦ ψS (μ - μ₀), hr,
    fun μ hμ ↦ by simpa [K] using hsubK (hm hμ),
    hlamS_cd.comp (contDiff_id.sub contDiff_const).contDiffOn fun _ hμ ↦ hm hμ,
    hψS_cd.comp (contDiff_id.sub contDiff_const).contDiffOn fun _ hμ ↦ hm hμ,
    by simpa using hlamS0, by simpa [hψS0] using hψ₀_ne, by simpa [hψS0] using hsimp,
    fun μ hμ ↦ by simpa [T] using heigS (μ - μ₀) (hm hμ)⟩

private lemma differentiableAt_charpoly_coeff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : ℝ → E →L[ℝ] E} {μ₀ : ℝ} (hA : DifferentiableAt ℝ A μ₀) (k : ℕ) :
    DifferentiableAt ℝ (fun μ ↦ ((A μ).toLinearMap.charpoly).coeff k) μ₀ := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℝ E
  let b : Module.Basis ι ℝ E := Module.Free.chooseBasis ℝ E
  let entryCLM (i j : ι) : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap (b.coord i)).comp (ContinuousLinearMap.apply ℝ E (b j))
  have hentry (i j : ι) : DifferentiableAt ℝ
      (fun μ ↦ LinearMap.toMatrix b b (A μ).toLinearMap i j) μ₀ := by
    have hfun : (fun μ ↦ LinearMap.toMatrix b b (A μ).toLinearMap i j) =
        fun μ ↦ entryCLM i j (A μ) := by ext μ; simp [entryCLM, LinearMap.toMatrix_apply]
    exact hfun ▸ (entryCLM i j).differentiableAt.comp μ₀ hA
  have hmul {P Q : ℝ → ℝ[X]} (hP : ∀ m, DifferentiableAt ℝ (fun μ ↦ (P μ).coeff m) μ₀)
      (hQ : ∀ m, DifferentiableAt ℝ (fun μ ↦ (Q μ).coeff m) μ₀) (m : ℕ) :
      DifferentiableAt ℝ (fun μ ↦ (P μ * Q μ).coeff m) μ₀ := by
    simp only [Polynomial.coeff_mul]
    exact DifferentiableAt.fun_sum fun x _ ↦ (hP x.1).mul (hQ x.2)
  have hprod (s : Finset ι) (F : ι → ℝ → ℝ[X])
      (hF : ∀ a ∈ s, ∀ m, DifferentiableAt ℝ (fun μ ↦ (F a μ).coeff m) μ₀) :
      ∀ m, DifferentiableAt ℝ (fun μ ↦ (∏ a ∈ s, F a μ).coeff m) μ₀ := by
    induction s using Finset.induction with
    | empty => intro m; simp [differentiableAt_const]
    | insert a s ha ih =>
      intro m; simp only [Finset.prod_insert ha]
      exact hmul (hF a (Finset.mem_insert_self a s))
        (ih fun x hx ↦ hF x (Finset.mem_insert_of_mem hx)) m
  have hcm (i j : ι) (m : ℕ) : DifferentiableAt ℝ (fun μ ↦
      (Matrix.charmatrix (LinearMap.toMatrix b b (A μ).toLinearMap) i j).coeff m) μ₀ := by
    simp only [Matrix.charmatrix_apply, Polynomial.coeff_sub, Polynomial.coeff_C]
    refine (differentiableAt_const _).sub ?_
    by_cases hm : m = 0
    · subst hm; simpa using hentry i j
    · simp [hm, differentiableAt_const]
  have hcp : (fun μ ↦ ((A μ).toLinearMap.charpoly).coeff k) =
      fun μ ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (∏ i, Matrix.charmatrix (LinearMap.toMatrix b b (A μ).toLinearMap) (σ i) i).coeff k := by
    ext μ
    rw [← LinearMap.charpoly_toMatrix (A μ).toLinearMap b, Matrix.charpoly, Matrix.det_apply,
      ← Polynomial.lcoeff_apply (R := ℝ), map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [Units.smul_def, map_zsmul, Polynomial.lcoeff_apply, zsmul_eq_mul]
  rw [hcp]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    (hprod Finset.univ _ (fun i _ ↦ hcm (σ i) i) k).const_mul _

private lemma isBoundedBilinearMap_mul_complex :
    IsBoundedBilinearMap ℝ (fun p : ℂ × ℂ ↦ p.1 * p.2) where
  add_left _ _ _ := add_mul _ _ _
  smul_left r x y := by simp [Complex.real_smul, mul_assoc]
  add_right _ _ _ := mul_add _ _ _
  smul_right r x y := by simp [Complex.real_smul, mul_left_comm]
  bound := ⟨1, zero_lt_one, fun x y ↦ by simp⟩

private lemma hasDerivAt_complex_pow_curve {lam : ℝ → ℂ} {μ₀ : ℝ} {lam₀ : ℂ}
    (hlam : HasDerivAt lam (deriv lam μ₀) μ₀) (hlam0 : lam μ₀ = lam₀) :
    ∀ i : ℕ, HasDerivAt (fun μ ↦ lam μ ^ i) ((i : ℂ) * lam₀ ^ (i - 1) * deriv lam μ₀) μ₀
  | 0 => by simpa using hasDerivAt_const μ₀ (1 : ℂ)
  | i + 1 => by
    have ih := hasDerivAt_complex_pow_curve hlam hlam0 i
    have h := (isBoundedBilinearMap_mul_complex.hasFDerivAt
      (lam μ₀, lam μ₀ ^ i)).comp_hasDerivAt μ₀ (hlam.prodMk ih)
    rw [show (fun μ ↦ lam μ ^ (i + 1)) = fun μ ↦ lam μ * lam μ ^ i from
      funext fun μ ↦ pow_succ' (lam μ) i]
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    cases i with
    | zero => simp [hlam0]
    | succ j => simp [hlam0, pow_succ']; ring

/-- **Eigenvalue crossing-speed formula from the characteristic polynomial.**
If `A : ℝ → E →L[ℝ] E` is differentiable at `μ₀`, `lam₀` is a simple root of
`(A μ₀).toLinearMap.charpoly`, `lam : ℝ → ℂ` is differentiable at `μ₀` with `lam μ₀ = lam₀`, and
`ψ : ℝ → TauCeti.Complexification E` is continuous at `μ₀` with `ψ μ₀ ≠ 0` and
`(A μ).complexify (ψ μ) = lam μ • ψ μ` near `μ₀`, then
`deriv lam μ₀ = -(deriv (fun μ ↦ aeval lam₀ (A μ).toLinearMap.charpoly) μ₀) /
  aeval lam₀ (derivative (A μ₀).toLinearMap.charpoly)`. -/
theorem deriv_eigenvalue_curve_eq_neg_deriv_aeval_charpoly_div
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : ℝ → E →L[ℝ] E} {μ₀ : ℝ} {lam₀ : ℂ} {lam : ℝ → ℂ} {ψ : ℝ → TauCeti.Complexification E}
    (hA : DifferentiableAt ℝ A μ₀)
    (hsimple : Polynomial.aeval lam₀ (Polynomial.derivative (A μ₀).toLinearMap.charpoly) ≠ 0)
    (hlam : DifferentiableAt ℝ lam μ₀) (hψ : ContinuousAt ψ μ₀)
    (hlam0 : lam μ₀ = lam₀) (hψ0 : ψ μ₀ ≠ 0)
    (heig : ∀ᶠ μ in 𝓝 μ₀, (A μ).complexify (ψ μ) = lam μ • ψ μ) :
    deriv lam μ₀ =
      -(deriv (fun μ ↦ Polynomial.aeval lam₀ (A μ).toLinearMap.charpoly) μ₀) /
        Polynomial.aeval lam₀ (Polynomial.derivative (A μ₀).toLinearMap.charpoly) := by
  let _ : FiniteDimensional ℂ (TauCeti.Complexification E) :=
    (TauCeti.Complexification.finiteDimensional_iff E).mpr inferInstance
  set n := Module.finrank ℝ E
  let c (i : ℕ) (μ : ℝ) : ℝ := ((A μ).toLinearMap.charpoly).coeff i
  have hc_hd (i : ℕ) : HasDerivAt (c i) (deriv (c i) μ₀) μ₀ :=
    (differentiableAt_charpoly_coeff hA i).hasDerivAt
  have haeval_sum (z : ℂ) (μ : ℝ) : Polynomial.aeval z (A μ).toLinearMap.charpoly =
      ∑ i ∈ Finset.range (n + 1), c i μ • z ^ i := by
    have hdeg : (A μ).toLinearMap.charpoly.natDegree < n + 1 := by
      rw [LinearMap.charpoly_natDegree]; omega
    exact Polynomial.aeval_eq_sum_range' (R := ℝ) (S := ℂ) hdeg z
  have hd_fix : HasDerivAt (fun μ ↦ Polynomial.aeval lam₀ (A μ).toLinearMap.charpoly)
      (∑ i ∈ Finset.range (n + 1), deriv (c i) μ₀ • lam₀ ^ i) μ₀ := by
    simp_rw [haeval_sum lam₀]; exact HasDerivAt.fun_sum fun i _ ↦ (hc_hd i).smul_const (lam₀ ^ i)
  have hd_mov : HasDerivAt (fun μ ↦ Polynomial.aeval (lam μ) (A μ).toLinearMap.charpoly)
      (∑ i ∈ Finset.range (n + 1), (deriv (c i) μ₀ • lam₀ ^ i +
        c i μ₀ • ((i : ℂ) * lam₀ ^ (i - 1) * deriv lam μ₀))) μ₀ := by
    rw [show (fun μ ↦ Polynomial.aeval (lam μ) (A μ).toLinearMap.charpoly) =
      fun μ ↦ ∑ i ∈ Finset.range (n + 1), c i μ • lam μ ^ i from
        funext fun μ ↦ haeval_sum (lam μ) μ]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hsm := (hc_hd i).smul (hasDerivAt_complex_pow_curve hlam.hasDerivAt hlam0 i)
    exact (hsm.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp [hlam0, add_comm])
  have hzero_ev : (fun μ ↦ Polynomial.aeval (lam μ) (A μ).toLinearMap.charpoly) =ᶠ[𝓝 μ₀]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [heig, hψ.eventually_ne hψ0] with μ hμ_eig hμ_ne
    have hC := aeval_charpoly_eq_zero_of_eq_smul hμ_ne hμ_eig
    rwa [ContinuousLinearMap.charpoly_complexify, Polynomial.aeval_map_algebraMap] at hC
  have hsum0 : (∑ i ∈ Finset.range (n + 1), (deriv (c i) μ₀ • lam₀ ^ i +
      c i μ₀ • ((i : ℂ) * lam₀ ^ (i - 1) * deriv lam μ₀))) = 0 :=
    hd_mov.unique ((hasDerivAt_const μ₀ (0 : ℂ)).congr_of_eventuallyEq hzero_ev)
  have hderiv_poly : Polynomial.aeval lam₀ (Polynomial.derivative (A μ₀).toLinearMap.charpoly) =
      ∑ i ∈ Finset.range (n + 1), (c i μ₀ : ℂ) * ((i : ℂ) * lam₀ ^ (i - 1)) := by
    have hdeg : (A μ₀).toLinearMap.charpoly.natDegree < n + 1 := by
      rw [LinearMap.charpoly_natDegree]; omega
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (A μ₀).toLinearMap.charpoly hdeg]
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases i with
    | zero => simp [c]
    | succ j => simp [c, map_mul]
  rw [Finset.sum_add_distrib, ← hd_fix.deriv] at hsum0
  have hmul_pull : (∑ i ∈ Finset.range (n + 1),
      c i μ₀ • ((i : ℂ) * lam₀ ^ (i - 1) * deriv lam μ₀)) =
      Polynomial.aeval lam₀ (Polynomial.derivative (A μ₀).toLinearMap.charpoly) *
        deriv lam μ₀ := by
    rw [hderiv_poly, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Complex.real_smul]; ring
  rw [hmul_pull] at hsum0
  exact eq_div_of_mul_eq hsimple (by linear_combination hsum0)

end ODE

end SimpleEigenpair

/-! ### 2. Two-Space Spectral Splitting and Poincaré–Andronov–Hopf Bifurcation -/

section HopfBifurcation

namespace ODE

private lemma hopf_spectral_splitting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A₀ : E →L[ℝ] E} {ω₀ : ℝ} (hω₀ : 0 < ω₀) {ψ₀ : TauCeti.Complexification E}
    (hsimp : Bifurcation.IsSimpleRelativeEigenpair
      (ContinuousLinearMap.id ℂ (TauCeti.Complexification E)) A₀.complexify (Complex.I * ω₀) ψ₀)
    (hnonres : ∀ m : ℤ, m ≠ 1 → m ≠ -1 →
      Polynomial.aeval (Complex.I * (m : ℂ) * ω₀) A₀.toLinearMap.charpoly ≠ 0) :
    let M₀ : E →L[ℝ] E := A₀.comp A₀ + (ω₀ ^ 2) • ContinuousLinearMap.id ℝ E
    let W : Submodule ℝ E := LinearMap.range M₀.toLinearMap
    A₀ ψ₀.re = -ω₀ • ψ₀.im ∧ LinearIndependent ℝ ![ψ₀.re, ψ₀.im] ∧ ψ₀.re ≠ 0 ∧
    IsCompl (Submodule.span ℝ {ψ₀.re, ψ₀.im}) W ∧
    NormedSpace.exp ((2 * Real.pi / ω₀) • A₀) ψ₀.re = ψ₀.re ∧
    (∀ x : E, (NormedSpace.exp ((2 * Real.pi / ω₀) • A₀) - 1) x ∈ W) ∧
    ∃ eW : W ≃L[ℝ] W, ∀ w : W,
      (eW w : E) = (NormedSpace.exp ((2 * Real.pi / ω₀) • A₀) - 1) (w : E) := by
  have := FiniteDimensional.completeSpace ℝ E
  let _ : FiniteDimensional ℂ (TauCeti.Complexification E) :=
    (TauCeti.Complexification.finiteDimensional_iff E).mpr inferInstance
  rcases (Bifurcation.isSimpleRelativeEigenpair_iff _ _ _ _).mp hsimp with
    ⟨hψ₀_ne, -, heig, hkerC, hcomplC⟩
  dsimp only
  set u₀ := ψ₀.re; set v₀ := ψ₀.im; set T₀ := 2 * Real.pi / ω₀
  set M₀ : E →L[ℝ] E := A₀.comp A₀ + (ω₀ ^ 2) • ContinuousLinearMap.id ℝ E
  set P₀ : Submodule ℝ E := LinearMap.ker M₀.toLinearMap
  set W : Submodule ℝ E := LinearMap.range M₀.toLinearMap
  have hAu₀ : A₀ u₀ = -ω₀ • v₀ := by
    simpa [u₀, v₀] using congrArg TauCeti.Complexification.re heig
  have hAv₀ : A₀ v₀ = ω₀ • u₀ := by
    simpa [u₀, v₀] using congrArg TauCeti.Complexification.im heig
  have hli : LinearIndependent ℝ ![u₀, v₀] := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hAc := congrArg A₀ hc; rw [map_add, map_smul, map_smul, hAu₀, hAv₀, map_zero] at hAc
    have hω_smul : ω₀ • (c 1 • u₀ - c 0 • v₀) = 0 :=
      (by module : ω₀ • (c 1 • u₀ - c 0 • v₀) = c 0 • (-ω₀ • v₀) + c 1 • (ω₀ • u₀)).trans hAc
    have h2 : c 1 • u₀ - c 0 • v₀ = 0 := (smul_eq_zero.mp hω_smul).resolve_left hω₀.ne'
    have hsq_u : (c 0 ^ 2 + c 1 ^ 2) • u₀ = 0 :=
      (by module : (c 0 ^ 2 + c 1 ^ 2) • u₀ =
        c 0 • (c 0 • u₀ + c 1 • v₀) + c 1 • (c 1 • u₀ - c 0 • v₀)).trans
        (by rw [hc, h2, smul_zero, smul_zero, add_zero])
    have hsq_v : (c 0 ^ 2 + c 1 ^ 2) • v₀ = 0 :=
      (by module : (c 0 ^ 2 + c 1 ^ 2) • v₀ =
        c 1 • (c 0 • u₀ + c 1 • v₀) - c 0 • (c 1 • u₀ - c 0 • v₀)).trans
        (by rw [hc, h2, smul_zero, smul_zero, sub_self])
    have hsq0 : c 0 ^ 2 + c 1 ^ 2 = 0 := by
      by_contra hne
      exact hψ₀_ne (TauCeti.Complexification.ext ((smul_eq_zero.mp hsq_u).resolve_left hne)
        ((smul_eq_zero.mp hsq_v).resolve_left hne))
    exact Fin.forall_fin_two.mpr ⟨by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)],
      by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]⟩
  have hu₀_P : u₀ ∈ P₀ := by simp [P₀, M₀, hAu₀, hAv₀]; module
  have hv₀_P : v₀ ∈ P₀ := by simp [P₀, M₀, hAu₀, hAv₀]; module
  have hP_mem_kerC : ∀ x ∈ P₀,
      (⟨ω₀ • x, -(A₀ x)⟩ : TauCeti.Complexification E) ∈ Submodule.span ℂ {ψ₀} := fun x hx ↦ by
    have hA2x : A₀ (A₀ x) = -(ω₀ ^ 2 • x) := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hx)
    rw [← hkerC, LinearMap.mem_ker]
    change (((Complex.I * ω₀) • ContinuousLinearMap.id ℂ (TauCeti.Complexification E) -
      A₀.complexify) ⟨ω₀ • x, -(A₀ x)⟩) = 0
    ext <;> simp [hA2x]; module
  have hP_eq : P₀ = Submodule.span ℝ {u₀, v₀} := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hP_mem_kerC x hx)
      have hre : c.re • u₀ - c.im • v₀ = ω₀ • x := congrArg TauCeti.Complexification.re hc
      have hx_eq : x = (ω₀⁻¹ * c.re) • u₀ + (-(ω₀⁻¹ * c.im)) • v₀ := by
        simpa [smul_sub, smul_smul, inv_mul_cancel₀ hω₀.ne', sub_eq_add_neg] using
          congrArg (ω₀⁻¹ • ·) hre.symm
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rintro x (rfl | rfl) <;> assumption
  have hdisj : Disjoint P₀ W := by
    rw [disjoint_iff, Submodule.eq_bot_iff]; rintro x ⟨hxP, ⟨y, rfl⟩⟩; change M₀ y = 0
    set z : TauCeti.Complexification E := ⟨ω₀ • M₀ y, -(A₀ (M₀ y))⟩
    have hz_ran : z ∈ LinearMap.range
        ((Complex.I * ω₀) • ContinuousLinearMap.id ℂ _ - A₀.complexify).toLinearMap :=
      ⟨⟨-(2 * ω₀) • A₀ y, A₀ (A₀ y) - ω₀ ^ 2 • y⟩, by ext <;> simp [z, M₀] <;> module⟩
    have hz0 : z = 0 :=
      (Submodule.mem_bot ℂ).mp (hcomplC.disjoint.le_bot ⟨hz_ran, hP_mem_kerC (M₀ y) hxP⟩)
    exact (smul_eq_zero.mp (congrArg TauCeti.Complexification.re hz0)).resolve_left hω₀.ne'
  have hcompl : IsCompl P₀ W := ⟨hdisj, codisjoint_iff.mpr <| Submodule.eq_top_of_finrank_eq <| by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq P₀ W
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
    rw [hadd, add_comm, LinearMap.finrank_range_add_finrank_ker M₀.toLinearMap]⟩
  have hT₀_pos : 0 < T₀ := div_pos (by positivity) hω₀
  have hexpC := complexify_exp_smul_apply_of_eq_smul A₀ heig hT₀_pos.le
  have hexp_scalar : Complex.exp (Complex.I * ω₀ * T₀) = 1 := by
    have hmul : Complex.I * (ω₀ : ℂ) * (T₀ : ℂ) = 2 * Real.pi * Complex.I := by
      simp only [T₀, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [Complex.ofReal_ne_zero.mpr hω₀.ne']
    rw [hmul, Complex.exp_two_pi_mul_I]
  rw [hexp_scalar, one_smul] at hexpC
  have hexp_u₀ : NormedSpace.exp (T₀ • A₀) u₀ = u₀ := by
    simpa [u₀] using congrArg TauCeti.Complexification.re hexpC
  have hexp_v₀ : NormedSpace.exp (T₀ • A₀) v₀ = v₀ := by
    simpa [v₀] using congrArg TauCeti.Complexification.im hexpC
  have hW_inv : ∀ x ∈ W, A₀ x ∈ W := by
    rintro _ ⟨y, rfl⟩; exact ⟨A₀ y, by change M₀ (A₀ y) = A₀ (M₀ y); simp [M₀]⟩
  have := FiniteDimensional.completeSpace ℝ W
  let A_W : W →L[ℝ] W := LinearMap.toContinuousLinearMap (A₀.toLinearMap.restrict hW_inv)
  have hexp_W (t : ℝ) (ht : 0 ≤ t) (w : W) :
      ((NormedSpace.exp (t • A_W) w : W) : E) = NormedSpace.exp (t • A₀) (w : E) := by
    let z : ℝ → E := fun s ↦ ((NormedSpace.exp (s • A_W) w : W) : E)
    have hz_hd (s : ℝ) : HasDerivAt z (A₀ (z s)) s := by
      have h1 : HasDerivAt (fun r ↦ NormedSpace.exp (r • A_W) w)
          (A_W (NormedSpace.exp (s • A_W) w)) s := by
        simpa [mul_apply_eq_comp] using
          (hasDerivAt_exp_smul_const' A_W s).clm_apply (hasDerivAt_const s w)
      exact (W.subtypeL.hasFDerivAt.comp_hasDerivAt s h1).congr_deriv (by simp [z, A_W])
    simpa [z] using ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
      (fun s _ ↦ (hz_hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hz_hd s).hasDerivWithinAt) ht
  have hexp_P₀ : ∀ p ∈ P₀, (NormedSpace.exp (T₀ • A₀) - 1) p = 0 := fun p hp ↦ by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp (hP_eq ▸ hp)
    simp [map_add, map_smul, hexp_u₀, hexp_v₀]
  have hexp_mem_W (x : E) : (NormedSpace.exp (T₀ • A₀) - 1) x ∈ W := by
    obtain ⟨p, hp, w, hw, rfl⟩ :=
      Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top : x ∈ P₀ ⊔ W)
    rw [map_add, hexp_P₀ p hp, zero_add, show (NormedSpace.exp (T₀ • A₀) - 1) w =
      (((NormedSpace.exp (T₀ • A_W) - 1) ⟨w, hw⟩ : W) : E) by simp [hexp_W T₀ hT₀_pos.le ⟨w, hw⟩]]
    exact ((NormedSpace.exp (T₀ • A_W) - 1) ⟨w, hw⟩).property
  let D_W : W →L[ℝ] W := NormedSpace.exp (T₀ • A_W) - 1
  have hDW_inj : Function.Injective D_W := by
    change Function.Injective D_W.toLinearMap; rw [← LinearMap.ker_eq_bot]; by_contra hK_ne
    let K : Submodule ℝ W := LinearMap.ker D_W.toLinearMap
    have hAW_comm (w : W) : A_W (NormedSpace.exp (T₀ • A_W) w) =
        NormedSpace.exp (T₀ • A_W) (A_W w) := by
      have hd1 := (hasDerivAt_exp_smul_const A_W T₀).clm_apply (hasDerivAt_const T₀ w)
      have hd2 := (hasDerivAt_exp_smul_const' A_W T₀).clm_apply (hasDerivAt_const T₀ w)
      simpa [mul_apply_eq_comp] using (hd1.unique hd2).symm
    have hK_inv : ∀ w ∈ K, A_W w ∈ K := fun w hw ↦ LinearMap.mem_ker.mpr (by
      have hw0 : NormedSpace.exp (T₀ • A_W) w - w = 0 := LinearMap.mem_ker.mp hw
      change NormedSpace.exp (T₀ • A_W) (A_W w) - A_W w = 0
      rw [← hAW_comm, ← map_sub, hw0, map_zero])
    let _ : FiniteDimensional ℂ (TauCeti.Complexification K) :=
      (TauCeti.Complexification.finiteDimensional_iff K).mpr inferInstance
    let A_K : K →L[ℝ] K := LinearMap.toContinuousLinearMap (A_W.toLinearMap.restrict hK_inv)
    obtain ⟨w₀, hw₀_K, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne
    have hpos_deg : 0 < A_K.complexify.toLinearMap.charpoly.natDegree := by
      rw [LinearMap.charpoly_natDegree, TauCeti.Complexification.finrank_complex]
      have : Nontrivial K := ⟨⟨⟨w₀, hw₀_K⟩, 0, Subtype.coe_ne_coe.mp hw₀_ne⟩⟩
      exact Module.finrank_pos
    have hmonic := LinearMap.charpoly_monic A_K.complexify.toLinearMap
    obtain ⟨ν, hν_root⟩ := IsAlgClosed.exists_root A_K.complexify.toLinearMap.charpoly fun hd0 ↦
      hpos_deg.ne' (by
        rw [Polynomial.degree_eq_natDegree hmonic.ne_zero] at hd0; exact_mod_cast hd0)
    obtain ⟨zK, hzK_ne, hzK_eig⟩ :=
      exists_ne_zero_eq_smul_of_eval_charpoly_eq_zero (Polynomial.IsRoot.def.mp hν_root)
    let zE : TauCeti.Complexification E := ⟨((zK.re : W) : E), ((zK.im : W) : E)⟩
    have hzE_ne : zE ≠ 0 := fun h0 ↦ hzK_ne <| TauCeti.Complexification.ext
      (Subtype.ext (Subtype.ext (congrArg TauCeti.Complexification.re h0)))
      (Subtype.ext (Subtype.ext (congrArg TauCeti.Complexification.im h0)))
    have hzE_eig : A₀.complexify zE = ν • zE := TauCeti.Complexification.ext
      (by simpa [zE, A_K, A_W] using
        congrArg (fun u : TauCeti.Complexification K ↦ ((u.re : W) : E)) hzK_eig)
      (by simpa [zE, A_K, A_W] using
        congrArg (fun u : TauCeti.Complexification K ↦ ((u.im : W) : E)) hzK_eig)
    have hexp_zE := complexify_exp_smul_apply_of_eq_smul A₀ hzE_eig hT₀_pos.le
    have hre_fix : NormedSpace.exp (T₀ • A_W) (zK.re : W) = (zK.re : W) :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp zK.re.property)
    have him_fix : NormedSpace.exp (T₀ • A_W) (zK.im : W) = (zK.im : W) :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp zK.im.property)
    have hfix_zE : (NormedSpace.exp (T₀ • A₀)).complexify zE = zE := TauCeti.Complexification.ext
      (by rw [ContinuousLinearMap.complexify_apply_re,
            ← hexp_W T₀ hT₀_pos.le (zK.re : W), hre_fix])
      (by rw [ContinuousLinearMap.complexify_apply_im,
            ← hexp_W T₀ hT₀_pos.le (zK.im : W), him_fix])
    rw [hfix_zE] at hexp_zE
    have hexp_one : Complex.exp (ν * T₀) = 1 := sub_eq_zero.mp
      ((smul_eq_zero.mp (by rw [sub_smul, one_smul, ← hexp_zE, sub_self] :
        (Complex.exp (ν * T₀) - 1) • zE = 0)).resolve_right hzE_ne)
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_one
    have hν_eq : ν = Complex.I * (m : ℂ) * ω₀ := by
      have hωC : (ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₀.ne'
      have hm' : ν * ((2 * Real.pi : ℂ) / ω₀) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        simpa [T₀] using hm
      calc ν = ν * ((2 * Real.pi : ℂ) / ω₀) * ((ω₀ : ℂ) / (2 * Real.pi)) := by
            field_simp [hωC, Real.pi_ne_zero]
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) * ((ω₀ : ℂ) / (2 * Real.pi)) := by rw [hm']
        _ = Complex.I * (m : ℂ) * ω₀ := by field_simp [Real.pi_ne_zero]
    by_cases hm1 : m = 1 ∨ m = -1
    · have hν_sq : ν ^ 2 = -((ω₀ : ℂ) ^ 2) := by
        rcases hm1 with rfl | rfl <;> { rw [hν_eq]; simp [mul_pow, Complex.I_sq] }
      have hM_zE : M₀.complexify zE = 0 := by
        have hA2 : A₀.complexify (A₀.complexify zE) = (ν ^ 2) • zE := by
          rw [hzE_eig, map_smul, hzE_eig, smul_smul, sq]
        have hMc : M₀.complexify zE = A₀.complexify (A₀.complexify zE) + ((ω₀ : ℂ) ^ 2) • zE := by
          ext <;> simp [M₀, ← Complex.ofReal_pow]
        rw [hMc, hA2, hν_sq, neg_smul, neg_add_cancel]
      have hreP : ((zK.re : W) : E) ∈ P₀ :=
        LinearMap.mem_ker.mpr (by simpa [zE] using congrArg TauCeti.Complexification.re hM_zE)
      have himP : ((zK.im : W) : E) ∈ P₀ :=
        LinearMap.mem_ker.mpr (by simpa [zE] using congrArg TauCeti.Complexification.im hM_zE)
      exact hzE_ne (TauCeti.Complexification.ext
        ((Submodule.mem_bot ℝ).mp (hdisj.le_bot ⟨hreP, (zK.re : W).property⟩))
        ((Submodule.mem_bot ℝ).mp (hdisj.le_bot ⟨himP, (zK.im : W).property⟩)))
    · push Not at hm1
      have hroot_ν := aeval_charpoly_eq_zero_of_eq_smul hzE_ne hzE_eig
      rw [ContinuousLinearMap.charpoly_complexify, Polynomial.aeval_map_algebraMap, hν_eq]
        at hroot_ν
      exact hnonres m hm1.1 hm1.2 hroot_ν
  let eW : W ≃L[ℝ] W := ContinuousLinearEquiv.ofBijective D_W (LinearMap.ker_eq_bot.mpr hDW_inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hDW_inj))
  refine ⟨hAu₀, hli, hli.ne_zero 0, hP_eq ▸ hcompl, hexp_u₀, hexp_mem_W, eW, fun w ↦ ?_⟩
  change ((D_W w : W) : E) = (NormedSpace.exp (T₀ • A₀) - 1) (w : E)
  simp [D_W, hexp_W T₀ hT₀_pos.le w]

/-- **Poincaré–Andronov–Hopf Bifurcation Theorem.**
For a `C^(k+1)` (`1 ≤ k`) family `f : ℝ → E → E` on a finite-dimensional real normed space `E`
with a `C^(k+1)` equilibrium curve `xStar`, if `(A μ₀)` has a simple purely imaginary eigenvalue
`I * ω₀` (`0 < ω₀`) satisfying integer non-resonance and nonzero real-part crossing speed, then a
`C^k` branch of genuinely non-constant periodic orbits bifurcates from `(μ₀, xStar μ₀)`. -/
theorem exists_hopf_periodicOrbit_branch
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set ℝ} {Ω : Set E} {f : ℝ → E → E} {xStar : ℝ → E} {A : ℝ → E →L[ℝ] E} {μ₀ ω₀ : ℝ}
    {k : ℕ∞} (hU : IsOpen U) (hΩ : IsOpen Ω) (hμ₀ : μ₀ ∈ U) (hx₀ : xStar μ₀ ∈ Ω) (hk : 1 ≤ k)
    (hω₀ : 0 < ω₀) (hf : ContDiffOn ℝ (k + 1) (Function.uncurry f) (U ×ˢ Ω))
    (hxStar : ContDiffOn ℝ (k + 1) xStar U) (hf_eq : ∀ μ ∈ U, f μ (xStar μ) = 0)
    (hA : ∀ μ ∈ U, HasFDerivAt (f μ) (A μ) (xStar μ))
    (hroot : Polynomial.aeval (Complex.I * ω₀) (A μ₀).toLinearMap.charpoly = 0)
    (hsimple : Polynomial.aeval (Complex.I * ω₀)
      (Polynomial.derivative (A μ₀).toLinearMap.charpoly) ≠ 0)
    (hnonres : ∀ m : ℤ, m ≠ 1 → m ≠ -1 →
      Polynomial.aeval (Complex.I * (m : ℂ) * ω₀) (A μ₀).toLinearMap.charpoly ≠ 0)
    (htrans : ∀ (lam : ℝ → ℂ) (ψ : ℝ → TauCeti.Complexification E),
      DifferentiableAt ℝ lam μ₀ → ContinuousAt ψ μ₀ → lam μ₀ = Complex.I * ω₀ → ψ μ₀ ≠ 0 →
      (∀ᶠ μ in 𝓝 μ₀, (A μ).complexify (ψ μ) = lam μ • ψ μ) →
      deriv (fun μ ↦ (lam μ).re) μ₀ ≠ 0) :
    ∃ (ε₀ : ℝ) (u₀ : E) (μBranch TBranch : ℝ → ℝ) (wBranch : ℝ → E) (orb : ℝ → ℝ → E),
      0 < ε₀ ∧ u₀ ≠ 0 ∧ ContDiffOn ℝ k μBranch (Ioo (-ε₀) ε₀) ∧
      ContDiffOn ℝ k TBranch (Ioo (-ε₀) ε₀) ∧ ContDiffOn ℝ k wBranch (Ioo (-ε₀) ε₀) ∧
      μBranch 0 = μ₀ ∧ TBranch 0 = 2 * Real.pi / ω₀ ∧ wBranch 0 = 0 ∧
      ∀ ε ∈ Ioo (-ε₀) ε₀, μBranch ε ∈ U ∧ 0 < TBranch ε ∧
        Function.Periodic (orb ε) (TBranch ε) ∧
        orb ε 0 = xStar (μBranch ε) + ε • (u₀ + wBranch ε) ∧
        (∀ t : ℝ, orb ε t ∈ Ω ∧ HasDerivAt (orb ε) (f (μBranch ε) (orb ε t)) t) ∧
        (ε ≠ 0 → orb ε 0 ≠ xStar (μBranch ε) ∧ f (μBranch ε) (orb ε 0) ≠ 0 ∧
          ∃ t : ℝ, orb ε t ≠ orb ε 0) := by
  have hk_ne : (k : ℕ∞ω) ≠ 0 :=
    fun h ↦ absurd (by exact_mod_cast h : k = 0) (by rintro rfl; simp at hk)
  obtain ⟨hU'_open, hA_cd⟩ := contDiffOn_fderiv_equilibria hU hΩ hf hxStar hA
  obtain ⟨r, lam, ψ, hr, -, hlam_cd, hψ_cd, hlam0, hψ0_ne, hsimp, heig⟩ :=
    exists_simple_eigenpair_curve_of_isSimpleRoot hU'_open ⟨hμ₀, hx₀⟩ hk hA_cd hroot hsimple
  have hmem_Ioo : Ioo (μ₀ - r) (μ₀ + r) ∈ 𝓝 μ₀ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hlam_d : DifferentiableAt ℝ lam μ₀ :=
    ((by exact_mod_cast hlam_cd : ContDiffOn ℝ (k : ℕ∞ω) lam _).contDiffAt
      hmem_Ioo).differentiableAt hk_ne
  have hψ_d : DifferentiableAt ℝ ψ μ₀ :=
    ((by exact_mod_cast hψ_cd : ContDiffOn ℝ (k : ℕ∞ω) ψ _).contDiffAt
      hmem_Ioo).differentiableAt hk_ne
  have heig_ev := Filter.eventually_of_mem hmem_Ioo heig
  obtain ⟨hAu₀, hli, hu₀_ne, hcompl, hexp_u₀, hexp_mem_W, eW, heW⟩ :=
    hopf_spectral_splitting hω₀ hsimp hnonres
  obtain ⟨ε₀, μB, TB, wB, orb, hε₀, hμ_cd, hT_cd, hw_cd, hμ0, hT0, hw0, horb⟩ :=
    exists_periodicOrbit_branch_of_splitting hU hΩ hμ₀ hx₀ hk hω₀ hf hxStar hf_eq hA hAu₀ hli
      hcompl hexp_u₀ hexp_mem_W heW hlam_d hψ_d hlam0 rfl heig_ev
      (htrans lam ψ hlam_d hψ_d.continuousAt hlam0 hψ0_ne heig_ev)
  exact ⟨ε₀, (ψ μ₀).re, μB, TB, wB, orb, hε₀, hu₀_ne, hμ_cd, hT_cd, hw_cd, hμ0, hT0, hw0, horb⟩

/-- **Poincaré–Andronov–Hopf bifurcation via characteristic-polynomial crossing speed.**
Variant of `ODE.exists_hopf_periodicOrbit_branch` expressing transverse eigenvalue crossing
directly from `(A μ).toLinearMap.charpoly` at `I * ω₀`. -/
theorem exists_hopf_periodicOrbit_branch_of_charpoly
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set ℝ} {Ω : Set E} {f : ℝ → E → E} {xStar : ℝ → E} {A : ℝ → E →L[ℝ] E} {μ₀ ω₀ : ℝ}
    {k : ℕ∞} (hU : IsOpen U) (hΩ : IsOpen Ω) (hμ₀ : μ₀ ∈ U) (hx₀ : xStar μ₀ ∈ Ω) (hk : 1 ≤ k)
    (hω₀ : 0 < ω₀) (hf : ContDiffOn ℝ (k + 1) (Function.uncurry f) (U ×ˢ Ω))
    (hxStar : ContDiffOn ℝ (k + 1) xStar U) (hf_eq : ∀ μ ∈ U, f μ (xStar μ) = 0)
    (hA : ∀ μ ∈ U, HasFDerivAt (f μ) (A μ) (xStar μ))
    (hroot : Polynomial.aeval (Complex.I * ω₀) (A μ₀).toLinearMap.charpoly = 0)
    (hsimple : Polynomial.aeval (Complex.I * ω₀)
      (Polynomial.derivative (A μ₀).toLinearMap.charpoly) ≠ 0)
    (hnonres : ∀ m : ℤ, m ≠ 1 → m ≠ -1 →
      Polynomial.aeval (Complex.I * (m : ℂ) * ω₀) (A μ₀).toLinearMap.charpoly ≠ 0)
    (htrans :
      (-(deriv (fun μ ↦ Polynomial.aeval (Complex.I * ω₀) (A μ).toLinearMap.charpoly) μ₀) /
      Polynomial.aeval (Complex.I * ω₀) (Polynomial.derivative (A μ₀).toLinearMap.charpoly)).re ≠
        0) :
    ∃ (ε₀ : ℝ) (u₀ : E) (μBranch TBranch : ℝ → ℝ) (wBranch : ℝ → E) (orb : ℝ → ℝ → E),
      0 < ε₀ ∧ u₀ ≠ 0 ∧ ContDiffOn ℝ k μBranch (Ioo (-ε₀) ε₀) ∧
      ContDiffOn ℝ k TBranch (Ioo (-ε₀) ε₀) ∧ ContDiffOn ℝ k wBranch (Ioo (-ε₀) ε₀) ∧
      μBranch 0 = μ₀ ∧ TBranch 0 = 2 * Real.pi / ω₀ ∧ wBranch 0 = 0 ∧
      ∀ ε ∈ Ioo (-ε₀) ε₀, μBranch ε ∈ U ∧ 0 < TBranch ε ∧
        Function.Periodic (orb ε) (TBranch ε) ∧
        orb ε 0 = xStar (μBranch ε) + ε • (u₀ + wBranch ε) ∧
        (∀ t : ℝ, orb ε t ∈ Ω ∧ HasDerivAt (orb ε) (f (μBranch ε) (orb ε t)) t) ∧
        (ε ≠ 0 → orb ε 0 ≠ xStar (μBranch ε) ∧ f (μBranch ε) (orb ε 0) ≠ 0 ∧
          ∃ t : ℝ, orb ε t ≠ orb ε 0) := by
  have hk_ne : (k : ℕ∞ω) ≠ 0 :=
    fun h ↦ absurd (by exact_mod_cast h : k = 0) (by rintro rfl; simp at hk)
  obtain ⟨hU'_open, hA_cd⟩ := contDiffOn_fderiv_equilibria hU hΩ hf hxStar hA
  have hA_diff : DifferentiableAt ℝ A μ₀ :=
    ((by exact_mod_cast hA_cd : ContDiffOn ℝ (k : ℕ∞ω) A _).contDiffAt
      (hU'_open.mem_nhds ⟨hμ₀, hx₀⟩)).differentiableAt hk_ne
  refine exists_hopf_periodicOrbit_branch hU hΩ hμ₀ hx₀ hk hω₀ hf hxStar hf_eq hA hroot hsimple
    hnonres fun lam ψ hlam hψ hlam0 hψ0 heig ↦ ?_
  have hre : deriv (fun μ ↦ (lam μ).re) μ₀ = (deriv lam μ₀).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt μ₀ hlam.hasDerivAt).deriv
  rw [hre,
    deriv_eigenvalue_curve_eq_neg_deriv_aeval_charpoly_div hA_diff hsimple hlam hψ hlam0 hψ0 heig]
  exact htrans

/-- **Coordinate-matrix specialization of the Poincaré–Andronov–Hopf Bifurcation Theorem.**
On `ι → ℝ` (`[Fintype ι] [DecidableEq ι]`) with spatial Jacobian matrices `J : ℝ → Matrix ι ι ℝ`,
simple root, non-resonance, and crossing-speed hypotheses on `(J μ).charpoly` yield a `C^k` branch
of non-constant periodic orbits. -/
theorem exists_hopf_periodicOrbit_branch_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set ℝ} {Ω : Set (ι → ℝ)} {f : ℝ → (ι → ℝ) → (ι → ℝ)} {xStar : ℝ → ι → ℝ}
    {J : ℝ → Matrix ι ι ℝ} {μ₀ ω₀ : ℝ} {k : ℕ∞} (hU : IsOpen U) (hΩ : IsOpen Ω)
    (hμ₀ : μ₀ ∈ U) (hx₀ : xStar μ₀ ∈ Ω) (hk : 1 ≤ k) (hω₀ : 0 < ω₀)
    (hf : ContDiffOn ℝ (k + 1) (Function.uncurry f) (U ×ˢ Ω))
    (hxStar : ContDiffOn ℝ (k + 1) xStar U) (hf_eq : ∀ μ ∈ U, f μ (xStar μ) = 0)
    (hJ : ∀ μ ∈ U, HasFDerivAt (f μ) (LinearMap.toContinuousLinearMap (J μ).mulVecLin) (xStar μ))
    (hroot : Polynomial.aeval (Complex.I * ω₀) (J μ₀).charpoly = 0)
    (hsimple : Polynomial.aeval (Complex.I * ω₀) (Polynomial.derivative (J μ₀).charpoly) ≠ 0)
    (hnonres : ∀ m : ℤ, m ≠ 1 → m ≠ -1 →
      Polynomial.aeval (Complex.I * (m : ℂ) * ω₀) (J μ₀).charpoly ≠ 0)
    (htrans : (-(deriv (fun μ ↦ Polynomial.aeval (Complex.I * ω₀) (J μ).charpoly) μ₀) /
      Polynomial.aeval (Complex.I * ω₀) (Polynomial.derivative (J μ₀).charpoly)).re ≠ 0) :
    ∃ (ε₀ : ℝ) (u₀ : ι → ℝ) (μBranch TBranch : ℝ → ℝ) (wBranch : ℝ → ι → ℝ)
        (orb : ℝ → ℝ → ι → ℝ),
      0 < ε₀ ∧ u₀ ≠ 0 ∧ ContDiffOn ℝ k μBranch (Ioo (-ε₀) ε₀) ∧
      ContDiffOn ℝ k TBranch (Ioo (-ε₀) ε₀) ∧ ContDiffOn ℝ k wBranch (Ioo (-ε₀) ε₀) ∧
      μBranch 0 = μ₀ ∧ TBranch 0 = 2 * Real.pi / ω₀ ∧ wBranch 0 = 0 ∧
      ∀ ε ∈ Ioo (-ε₀) ε₀, μBranch ε ∈ U ∧ 0 < TBranch ε ∧
        Function.Periodic (orb ε) (TBranch ε) ∧
        orb ε 0 = xStar (μBranch ε) + ε • (u₀ + wBranch ε) ∧
        (∀ t : ℝ, orb ε t ∈ Ω ∧ HasDerivAt (orb ε) (f (μBranch ε) (orb ε t)) t) ∧
        (ε ≠ 0 → orb ε 0 ≠ xStar (μBranch ε) ∧ f (μBranch ε) (orb ε 0) ≠ 0 ∧
          ∃ t : ℝ, orb ε t ≠ orb ε 0) := by
  have hcp (μ : ℝ) : (LinearMap.toContinuousLinearMap (J μ).mulVecLin).toLinearMap.charpoly =
      (J μ).charpoly := by
    let b := Pi.basisFun ℝ ι
    have hmat : LinearMap.toMatrix b b (J μ).mulVecLin = J μ := by
      ext i j; simp [b, Matrix.mulVec]
    change (J μ).mulVecLin.charpoly = (J μ).charpoly
    rw [← LinearMap.charpoly_toMatrix (J μ).mulVecLin b, hmat]
  simp_rw [← hcp] at hroot hsimple hnonres htrans
  exact exists_hopf_periodicOrbit_branch_of_charpoly hU hΩ hμ₀ hx₀ hk hω₀ hf hxStar hf_eq hJ
    hroot hsimple hnonres htrans

end ODE

end HopfBifurcation

/-! ### 3. Planar Hopf Normal Form and Non-Transverse Sharpness Witnesses -/

section Witnesses

namespace ODE

/-- Supercritical planar cubic Hopf normal form
`(x₀, x₁) ↦ (μ x₀ - x₁ - x₀(x₀² + x₁²), x₀ + μ x₁ - x₁(x₀² + x₁²))`. -/
def hopfNormalForm (μ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![μ * x 0 - x 1 - x 0 * (x 0 ^ 2 + x 1 ^ 2), x 0 + μ * x 1 - x 1 * (x 0 ^ 2 + x 1 ^ 2)]

/-- Definitional unfolding of `ODE.hopfNormalForm`. -/
theorem hopfNormalForm_def (μ : ℝ) (x : Fin 2 → ℝ) :
    hopfNormalForm μ x = ![μ * x 0 - x 1 - x 0 * (x 0 ^ 2 + x 1 ^ 2),
      x 0 + μ * x 1 - x 1 * (x 0 ^ 2 + x 1 ^ 2)] := by
  rw [hopfNormalForm]

@[simp, grind =]
theorem hopfNormalForm_zero_coord (μ : ℝ) (x : Fin 2 → ℝ) :
    hopfNormalForm μ x 0 = μ * x 0 - x 1 - x 0 * (x 0 ^ 2 + x 1 ^ 2) := by
  simp [hopfNormalForm]

@[simp, grind =]
theorem hopfNormalForm_one_coord (μ : ℝ) (x : Fin 2 → ℝ) :
    hopfNormalForm μ x 1 = x 0 + μ * x 1 - x 1 * (x 0 ^ 2 + x 1 ^ 2) := by
  simp [hopfNormalForm]

private lemma hasFDerivAt_hopfNormalForm_zero (μ : ℝ) :
    HasFDerivAt (hopfNormalForm μ)
      (LinearMap.toContinuousLinearMap (Matrix.of ![![μ, (-1 : ℝ)], ![1, μ]]).mulVecLin) 0 := by
  let e₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let e₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hr2 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
    have h0 := (e₀.hasFDerivAt (x := 0)).fun_mul (e₀.hasFDerivAt (x := 0))
    have h1 := (e₁.hasFDerivAt (x := 0)).fun_mul (e₁.hasFDerivAt (x := 0))
    refine ((h0.add h1).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [e₀, e₁, sq])).congr_fderiv (by ext y; simp [e₀, e₁])
  have hc0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0 * (x 0 ^ 2 + x 1 ^ 2)) 0 0 :=
    ((e₀.hasFDerivAt (x := 0)).fun_mul hr2).congr_fderiv (by ext y; simp [e₀])
  have hc1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1 * (x 0 ^ 2 + x 1 ^ 2)) 0 0 :=
    ((e₁.hasFDerivAt (x := 0)).fun_mul hr2).congr_fderiv (by ext y; simp [e₁])
  let φ' : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := ![μ • e₀ - e₁, e₀ + μ • e₁]
  have hpi : HasFDerivAt (hopfNormalForm μ) (ContinuousLinearMap.pi φ') 0 :=
    hasFDerivAt_pi.mpr <| Fin.forall_fin_two.mpr
      ⟨((((e₀.hasFDerivAt (x := 0)).const_mul μ).sub (e₁.hasFDerivAt (x := 0))).sub hc0)
          |>.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [hopfNormalForm, e₀, e₁])
          |>.congr_fderiv (by ext y; simp [φ', e₀, e₁]),
        (((e₀.hasFDerivAt (x := 0)).add ((e₁.hasFDerivAt (x := 0)).const_mul μ)).sub hc1)
          |>.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [hopfNormalForm, e₀, e₁])
          |>.congr_fderiv (by ext y; simp [φ', e₀, e₁])⟩
  exact hpi.congr_fderiv (by
    ext y i; fin_cases i <;>
      simp [φ', e₀, e₁, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail, sub_eq_add_neg])

private lemma charpoly_rotMatrix (μ : ℝ) :
    (Matrix.of ![![μ, (-1 : ℝ)], ![1, μ]]).charpoly = (X - C μ) ^ 2 + 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply_eq _ 0,
    Matrix.charmatrix_apply_eq _ 1, Matrix.charmatrix_apply_ne _ 0 1 (by decide),
    Matrix.charmatrix_apply_ne _ 1 0 (by decide)]
  simp; ring

/-- Positive non-vacuity witness: `ODE.hopfNormalForm` satisfies all hypotheses of the
Poincaré–Andronov–Hopf theorem at `μ₀ = 0, ω₀ = 1` and admits a `C^∞` branch of non-constant
periodic orbits with limit period `2π`. -/
theorem exists_hopf_periodicOrbit_branch_normalForm :
    ∃ (ε₀ : ℝ) (u₀ : Fin 2 → ℝ) (μBranch TBranch : ℝ → ℝ) (wBranch : ℝ → Fin 2 → ℝ)
        (orb : ℝ → ℝ → Fin 2 → ℝ),
      0 < ε₀ ∧ u₀ ≠ 0 ∧ ContDiffOn ℝ ∞ μBranch (Ioo (-ε₀) ε₀) ∧
      ContDiffOn ℝ ∞ TBranch (Ioo (-ε₀) ε₀) ∧ ContDiffOn ℝ ∞ wBranch (Ioo (-ε₀) ε₀) ∧
      μBranch 0 = 0 ∧ TBranch 0 = 2 * Real.pi ∧ wBranch 0 = 0 ∧
      ∀ ε ∈ Ioo (-ε₀) ε₀, 0 < TBranch ε ∧ Function.Periodic (orb ε) (TBranch ε) ∧
        orb ε 0 = ε • (u₀ + wBranch ε) ∧
        (∀ t : ℝ, HasDerivAt (orb ε) (hopfNormalForm (μBranch ε) (orb ε t)) t) ∧
        (ε ≠ 0 → orb ε 0 ≠ 0 ∧ hopfNormalForm (μBranch ε) (orb ε 0) ≠ 0 ∧
          ∃ t : ℝ, orb ε t ≠ orb ε 0) := by
  let J : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun μ ↦ Matrix.of ![![μ, -1], ![1, μ]]
  have hf_cd : ContDiff ℝ (∞ + 1) (Function.uncurry hopfNormalForm) := contDiff_pi.mpr <|
    Fin.forall_fin_two.mpr ⟨by dsimp [Function.uncurry, hopfNormalForm]; fun_prop,
      by dsimp [Function.uncurry, hopfNormalForm]; fun_prop⟩
  have hcp0 : (J 0).charpoly = X ^ 2 + 1 := by simpa using charpoly_rotMatrix 0
  have hroot : Polynomial.aeval (Complex.I * (1 : ℝ)) (J 0).charpoly = 0 := by
    rw [hcp0]; simp [Complex.I_sq]
  have hsimple : Polynomial.aeval (Complex.I * (1 : ℝ)) (Polynomial.derivative (J 0).charpoly) ≠
      0 := by
    rw [hcp0, Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_one]
    simp [Complex.I_ne_zero]
  have hnonres (m : ℤ) (hm1 : m ≠ 1) (hm_1 : m ≠ -1)
      (h0 : Polynomial.aeval (Complex.I * (m : ℂ) * (1 : ℝ)) (J 0).charpoly = 0) : False := by
    rw [hcp0] at h0
    have hcast : ((1 - m ^ 2 : ℤ) : ℂ) = 0 := by
      simpa [mul_pow, Complex.I_sq, sub_eq_add_neg, add_comm] using h0
    have hint : 1 - m ^ 2 = 0 := Int.cast_eq_zero.mp hcast
    rcases sq_eq_one_iff.mp (by omega : m ^ 2 = 1) with rfl | rfl <;> contradiction
  have htrans : (-(deriv (fun μ ↦ Polynomial.aeval (Complex.I * (1 : ℝ)) (J μ).charpoly) 0) /
      Polynomial.aeval (Complex.I * (1 : ℝ)) (Polynomial.derivative (J 0).charpoly)).re ≠ 0 := by
    have haev : (fun μ : ℝ ↦ Polynomial.aeval (Complex.I * (1 : ℝ)) (J μ).charpoly) =
        fun μ : ℝ ↦ (μ : ℂ) ^ 2 - (2 * Complex.I) * (μ : ℂ) := by
      ext μ; rw [charpoly_rotMatrix]; simp [sub_sq, Complex.I_sq, map_ofNat]; ring
    have hid : HasDerivAt (fun μ : ℝ ↦ (μ : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have hd : HasDerivAt (fun μ : ℝ ↦ (μ : ℂ) ^ 2 - (2 * Complex.I) * (μ : ℂ))
        (-(2 * Complex.I)) 0 :=
      ((hid.pow 2).sub (hid.const_mul (2 * Complex.I))).congr_deriv (by simp)
    have hden : Polynomial.aeval (Complex.I * (1 : ℝ)) (Polynomial.derivative (J 0).charpoly) =
        2 * Complex.I := by
      rw [hcp0, Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_one]
      simp
    rw [haev, hd.deriv, neg_neg, hden, div_self (mul_ne_zero two_ne_zero Complex.I_ne_zero)]; simp
  obtain ⟨ε₀, u₀, μB, TB, wB, orb, hε₀, hu₀, hμ_cd, hT_cd, hw_cd, hμ0, hT0, hw0, horb⟩ :=
    exists_hopf_periodicOrbit_branch_matrix (U := Set.univ) (Ω := Set.univ) (xStar := fun _ ↦ 0)
      isOpen_univ isOpen_univ (mem_univ 0) (mem_univ 0) le_top zero_lt_one hf_cd.contDiffOn
      contDiff_const.contDiffOn (fun μ _ ↦ by ext i; fin_cases i <;> simp [hopfNormalForm])
      (fun μ _ ↦ hasFDerivAt_hopfNormalForm_zero μ) hroot hsimple hnonres htrans
  refine ⟨ε₀, u₀, μB, TB, wB, orb, hε₀, hu₀, hμ_cd, hT_cd, hw_cd, hμ0, by simpa using hT0, hw0,
    fun ε hε ↦ ?_⟩
  obtain ⟨-, hTp, hper, horb0, hode, hne⟩ := horb ε hε
  exact ⟨hTp, hper, by simpa using horb0, fun t ↦ (hode t).2, fun hε0 ↦ by simpa using hne hε0⟩

/-- Non-transverse planar cubic oscillator `(x₀, x₁) ↦ (-x₁ - x₀(x₀² + x₁²), x₀ - x₁(x₀² + x₁²))`
with parameter-independent purely imaginary linearization `±I`. -/
def hopfNonTransverseField (_μ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-x 1 - x 0 * (x 0 ^ 2 + x 1 ^ 2), x 0 - x 1 * (x 0 ^ 2 + x 1 ^ 2)]

/-- Definitional unfolding of `ODE.hopfNonTransverseField`. -/
theorem hopfNonTransverseField_def (μ : ℝ) (x : Fin 2 → ℝ) :
    hopfNonTransverseField μ x =
      ![-x 1 - x 0 * (x 0 ^ 2 + x 1 ^ 2), x 0 - x 1 * (x 0 ^ 2 + x 1 ^ 2)] := by
  rw [hopfNonTransverseField]

@[simp, grind =]
theorem hopfNonTransverseField_zero_coord (μ : ℝ) (x : Fin 2 → ℝ) :
    hopfNonTransverseField μ x 0 = -x 1 - x 0 * (x 0 ^ 2 + x 1 ^ 2) := by
  simp [hopfNonTransverseField]

@[simp, grind =]
theorem hopfNonTransverseField_one_coord (μ : ℝ) (x : Fin 2 → ℝ) :
    hopfNonTransverseField μ x 1 = x 0 - x 1 * (x 0 ^ 2 + x 1 ^ 2) := by
  simp [hopfNonTransverseField]

/-- Sharpness witness for transverse crossing: `ODE.hopfNonTransverseField` has an equilibrium at
`0` whose linearization `J₀ = ![![0, -1], ![1, 0]]` has simple root `I` and satisfies integer
non-resonance, failing only transversality (`deriv (aeval I (J μ).charpoly) 0 = 0`), yet admits no
nonzero periodic orbit for any parameter `μ : ℝ` and positive period `T > 0`. -/
theorem hopfNonTransverseField_sharpness :
    let J₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    (∀ μ : ℝ, HasFDerivAt (hopfNonTransverseField μ)
      (LinearMap.toContinuousLinearMap J₀.mulVecLin) 0) ∧
    Polynomial.aeval Complex.I J₀.charpoly = 0 ∧
    Polynomial.aeval Complex.I (Polynomial.derivative J₀.charpoly) ≠ 0 ∧
    (∀ m : ℤ, m ≠ 1 → m ≠ -1 → Polynomial.aeval (Complex.I * (m : ℂ)) J₀.charpoly ≠ 0) ∧
    deriv (fun _ : ℝ ↦ Polynomial.aeval Complex.I J₀.charpoly) 0 = 0 ∧
    ¬ ∃ (μ T : ℝ) (orb : ℝ → Fin 2 → ℝ), 0 < T ∧ Function.Periodic orb T ∧
      (∀ t : ℝ, HasDerivAt orb (hopfNonTransverseField μ (orb t)) t) ∧ orb 0 ≠ 0 := by
  dsimp only
  set J₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
  have hcp0 : J₀.charpoly = X ^ 2 + 1 := by simpa [J₀] using charpoly_rotMatrix 0
  have heq_nf (μ : ℝ) : hopfNonTransverseField μ = hopfNormalForm 0 := by
    ext x i; fin_cases i <;> simp [hopfNonTransverseField, hopfNormalForm]
  refine ⟨fun μ ↦ heq_nf μ ▸ hasFDerivAt_hopfNormalForm_zero 0,
    by rw [hcp0]; simp [Complex.I_sq],
    by rw [hcp0, Polynomial.derivative_add, Polynomial.derivative_X_pow,
         Polynomial.derivative_one]; simp [Complex.I_ne_zero],
    fun m hm1 hm_1 h0 ↦ ?_, by simp, ?_⟩
  · rw [hcp0] at h0
    have hcast : ((1 - m ^ 2 : ℤ) : ℂ) = 0 := by
      simpa [mul_pow, Complex.I_sq, sub_eq_add_neg, add_comm] using h0
    have hint : 1 - m ^ 2 = 0 := Int.cast_eq_zero.mp hcast
    rcases sq_eq_one_iff.mp (by omega : m ^ 2 = 1) with rfl | rfl <;> contradiction
  · rintro ⟨μ, T, orb, hT, hper, hode, hne⟩
    let r : ℝ → ℝ := fun t ↦ (orb t 0) ^ 2 + (orb t 1) ^ 2
    have hr_hd (t : ℝ) : HasDerivAt r (-2 * r t ^ 2) t :=
      ((((hasDerivAt_pi.mp (hode t)) 0).pow 2).add (((hasDerivAt_pi.mp (hode t)) 1).pow 2))
        |>.congr_deriv (by simp [r, hopfNonTransverseField]; ring)
    have hanti : Antitone r := antitone_of_deriv_nonpos (fun t ↦ (hr_hd t).differentiableAt)
      (fun t ↦ by rw [(hr_hd t).deriv]; nlinarith [sq_nonneg (r t)])
    have hrT : r T = r 0 := by have hp := hper 0; rw [zero_add] at hp; simp [r, hp]
    have hconst_Icc : ∀ t ∈ Icc 0 T, r t = r 0 := fun t ht ↦
      le_antisymm (hanti ht.1) (hrT ▸ hanti ht.2)
    have hd_mid : HasDerivAt r 0 (T / 2) :=
      (hasDerivAt_const (T / 2) (r 0)).congr_of_eventuallyEq <| by
        filter_upwards [Icc_mem_nhds (half_pos hT) (half_lt_self hT)] with t ht
        exact hconst_Icc t ht
    have hsq0 : r (T / 2) ^ 2 = 0 := by linarith [(hr_hd (T / 2)).unique hd_mid]
    have hr0 : r 0 = 0 := (hconst_Icc (T / 2) ⟨(half_pos hT).le, (half_lt_self hT).le⟩).symm.trans
      (sq_eq_zero_iff.mp hsq0)
    exact hne (funext (Fin.forall_fin_two.mpr
      ⟨show orb 0 0 = 0 by nlinarith [sq_nonneg (orb 0 0), sq_nonneg (orb 0 1), hr0],
        show orb 0 1 = 0 by nlinarith [sq_nonneg (orb 0 0), sq_nonneg (orb 0 1), hr0]⟩))

end ODE

end Witnesses
