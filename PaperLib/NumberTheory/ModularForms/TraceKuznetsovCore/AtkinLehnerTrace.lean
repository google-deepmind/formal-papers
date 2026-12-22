module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.NumberTheory.HurwitzClassNumber
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalized

import PaperLib.FieldTheory.FunctionField.InvolutionPlaces
import PaperLib.FieldTheory.FunctionField.InvolutionTrace
import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.AtkinLehnerElliptic
import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.AtkinLehnerLocus
import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.ModularFunctionField
import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.ShimuraDimensionCore
import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.ShimuraDimensionFormula
import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.ShimuraDivisorX0
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Comap
import TauCeti.FieldTheory.FunctionField.Different.Tame
import TauCeti.FieldTheory.FunctionField.Differential.Automorphism
import TauCeti.FieldTheory.FunctionField.Differential.Comparison
import TauCeti.FieldTheory.FunctionField.Differential.Cotrace
import TauCeti.FieldTheory.FunctionField.Differential.Equivariance
import TauCeti.FieldTheory.FunctionField.Differential.Independence
import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal
import TauCeti.FieldTheory.RatFunc.Automorphism
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.NumberTheory.ModularForms.AtkinLehner.Matrix
import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalizer
import TauCeti.NumberTheory.ModularForms.AtkinLehner.Operator
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.RingTheory.Algebraic.Basic

/-!
# Atkin--Lehner Trace Formula on $S_{2k}(\Gamma_0(N))$

For a squarefree level $N \ge 1$, an exact divisor $d \parallel N$ with $d \neq 1$, and $k \ge 1$,
proves the Yamauchi--Skoruppa--Zagier trace formula for the normalized Atkin--Lehner involution
$W_d$ acting on $S_{2k}(\Gamma_0(N))$ under standard Lean axioms.

## Main results

* `PaperLib.ModularForm.trace_normalizedAtkinLehnerOperatorCusp_of_squarefree_core`: closed-form
  trace of the normalized Atkin--Lehner operator on $S_{2k}(\Gamma_0(N))$ in terms of Hurwitz
  class numbers and quadratic character Euler factors.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer, 2005.
* M. Yamauchi, "On the traces of Hecke operators for a normalizer of $\Gamma_0(N)$", *J. Math.
  Kyoto Univ.*, 1973.
* N.-P. Skoruppa and D. Zagier, "Jacobi forms and a certain space of modular forms", *Invent.
  Math.*, 1988.
-/

public noncomputable section

open CongruenceSubgroup Filter PaperLib.FunctionField PaperLib.ModularCurve UpperHalfPlane
open TauCeti.RiemannSurface (MeromorphicFunction)
open scoped ContDiff IntermediateField Manifold MatrixGroups PaperLib.ModularCurve Pointwise
  Topology
open scoped TauCeti.ExactDivisor

namespace PaperLib.ModularForm

/-! ### 1. Involution on $\mathbb{C}(X_0(N))$ and Ramified Places -/

private def alComap {N d : ℕ} (hd : d ∥ N) :
    MeromorphicFunction (X0 N) ≃ₐ[ℂ] MeromorphicFunction (X0 N) :=
  MeromorphicFunction.comapAlgEquiv (atkinLehnerBiholomorph hd)

private lemma alComap_involutive {N d : ℕ} (hd : d ∥ N)
    (f : MeromorphicFunction (X0 N)) :
    alComap hd (alComap hd f) = f := by
  ext x
  simp only [alComap, MeromorphicFunction.comapAlgEquiv_apply,
    atkinLehnerBiholomorph_involutive hd x]

private lemma alComap_symm_eq {N d : ℕ} (hd : d ∥ N) :
    (alComap hd).symm = alComap hd :=
  AlgEquiv.ext fun f ↦ ((alComap hd).symm_apply_eq).mpr (alComap_involutive hd f).symm

private lemma place_mapEquiv_alComap {N d : ℕ} [NeZero N] (hd : d ∥ N) (x : X0 N) :
    TauCeti.Place.mapEquiv (alComap hd) (placeEquivX0 N x) =
      placeEquivX0 N (atkinLehnerBiholomorph hd x) := by
  rw [TauCeti.Place.mapEquiv_apply, placeEquivX0_apply, placeEquivX0_apply]
  apply TauCeti.Place.integers_injective
  ext f
  rw [TauCeti.Place.mem_integers_map_iff, integers_placeOfPointX0, integers_placeOfPointX0,
    alComap_symm_eq hd, alComap, MeromorphicFunction.comapAlgEquiv_apply]

private lemma alComap_ne_refl {N d : ℕ} [NeZero N] (hsq : Squarefree N)
    (hd : d ∥ N) (hd1 : d ≠ 1) :
    alComap hd ≠ AlgEquiv.refl := by
  intro h
  let C := (Gamma0 N).cuspOrbitOfSL2Z 1
  have hP : TauCeti.Place.mapEquiv (alComap hd) (placeEquivX0 N (.ofCusp C)) =
      placeEquivX0 N (.ofCusp C) := by
    rw [h, TauCeti.Place.mapEquiv_apply, TauCeti.Place.map_refl]
  rw [place_mapEquiv_alComap] at hP
  exact atkinLehnerBiholomorph_ofCusp_ne hsq hd hd1 C ((placeEquivX0 N).injective hP)

private lemma mem_ramifiedPlaces_alComap_iff {N d : ℕ} [NeZero N] (hsq : Squarefree N)
    (hd : d ∥ N) (hd1 : d ≠ 1) (x : X0 N) :
    placeEquivX0 N x ∈ ramifiedPlaces (alComap hd) (alComap_involutive hd)
        (isFunctionField_X0 N) ↔
      atkinLehnerBiholomorph hd x = x := by
  rw [mem_ramifiedPlaces_iff,
    ← mapEquiv_involution_eq_self_iff_ramificationIdx_eq_two
      (isFunctionField_X0 N) (alComap hd) (alComap_involutive hd) (alComap_ne_refl hsq hd hd1),
    place_mapEquiv_alComap, (placeEquivX0 N).injective.eq_iff]

private def fixedPointEquivRamifiedPlaces {N d : ℕ} [NeZero N] (hsq : Squarefree N)
    (hd : d ∥ N) (hd1 : d ≠ 1) :
    { x : X0 N // atkinLehnerBiholomorph hd x = x } ≃
      ↥(ramifiedPlaces (alComap hd) (alComap_involutive hd)
        (isFunctionField_X0 N)) where
  toFun x := ⟨placeEquivX0 N x.val,
      (mem_ramifiedPlaces_alComap_iff hsq hd hd1 x.val).mpr x.property⟩
  invFun P := ⟨(placeEquivX0 N).symm P.val,
    (mem_ramifiedPlaces_alComap_iff hsq hd hd1 _).mp (by simp)⟩
  left_inv x := Subtype.ext ((placeEquivX0 N).symm_apply_apply x.val)
  right_inv P := Subtype.ext ((placeEquivX0 N).apply_symm_apply P.val)

/-! ### 2. Algebraic vs. Analytic Derivative and Operator Conjugation -/

private lemma transcendental_jFuncX0 (N : ℕ) [NeZero N] :
    Transcendental ℂ (jFuncX0 N) := by
  rw [jFuncX0_eq_algebraMap_X]
  exact (transcendental_algebraMap_iff
    (by rw [algebraMap_ratFuncX0]; exact ratFuncHomX0_injective N)).mpr
    (RatFunc.transcendental_X (K := ℂ))

private lemma isSeparable_adjoin_jFuncX0 (N : ℕ) [NeZero N] :
    Algebra.IsSeparable ℂ⟮jFuncX0 N⟯ (MeromorphicFunction (X0 N)) := by
  rw [jFuncX0_eq_algebraMap_X]
  exact (TauCeti.isSeparable_adjoin_algebraMap_X_iff).mpr
    (instIsSeparableRatFuncMeromorphicFunctionX0 N)

private lemma transcendental_alComap_jFuncX0 {N d : ℕ} [NeZero N] (hd : d ∥ N) :
    Transcendental ℂ (alComap hd (jFuncX0 N)) :=
  (TauCeti.transcendental_algHom_iff (alComap hd) (alComap hd).injective).mpr
    (transcendental_jFuncX0 N)

private lemma isSeparable_adjoin_alComap_jFuncX0 {N d : ℕ} [NeZero N] (hd : d ∥ N) :
    Algebra.IsSeparable ℂ⟮alComap hd (jFuncX0 N)⟯ (MeromorphicFunction (X0 N)) := by
  let F := MeromorphicFunction (X0 N)
  let j := jFuncX0 N
  let wj := alComap hd j
  have hj := transcendental_jFuncX0 N
  have hwj := transcendental_alComap_jFuncX0 hd
  let e₁ : ℂ⟮j⟯ ≃ₐ[ℂ] ℂ⟮wj⟯ :=
    (RatFunc.algEquivOfTranscendental j hj).symm.trans
      (RatFunc.algEquivOfTranscendental wj hwj)
  have hcomp : RingHom.comp (algebraMap ℂ⟮wj⟯ F) e₁.toRingHom =
      RingHom.comp (alComap hd).toRingHom (algebraMap ℂ⟮j⟯ F) := by
    have hRat : ((ℂ⟮wj⟯.val.comp e₁.toAlgHom).comp
          (RatFunc.algEquivOfTranscendental j hj).toAlgHom) =
        ((alComap hd).toAlgHom.comp ℂ⟮j⟯.val).comp
          (RatFunc.algEquivOfTranscendental j hj).toAlgHom := by
      apply TauCeti.RatFunc.algHom_ext
      simp [e₁, wj, j]
    refine RingHom.ext fun z ↦ ?_
    obtain ⟨r, rfl⟩ := (RatFunc.algEquivOfTranscendental j hj).surjective z
    exact congrArg (fun φ : RatFunc ℂ →ₐ[ℂ] F ↦ φ r) hRat
  have := isSeparable_adjoin_jFuncX0 N
  exact Algebra.IsSeparable.of_equiv_equiv e₁.toRingEquiv (alComap hd).toRingEquiv hcomp

private lemma algebraMap_ratFunc_polynomial (N : ℕ) [NeZero N] (r : Polynomial ℂ) :
    algebraMap (RatFunc ℂ) (MeromorphicFunction (X0 N))
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) r) =
      Polynomial.aeval (jFuncX0 N) r := by
  have hhom : (IsScalarTower.toAlgHom ℂ (RatFunc ℂ) (MeromorphicFunction (X0 N))).comp
      (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (RatFunc ℂ)) = Polynomial.aeval (jFuncX0 N) := by
    apply Polynomial.algHom_ext
    simp [jFuncX0_eq_algebraMap_X]
  exact congrArg (fun f ↦ f r) hhom

private lemma derivation_aeval_polynomial (N : ℕ) [NeZero N]
    (der : Derivation ℂ (MeromorphicFunction (X0 N)) (MeromorphicFunction (X0 N)))
    (hderj : der (jFuncX0 N) = 1) (r : Polynomial ℂ) :
    der (Polynomial.aeval (jFuncX0 N) r) = Polynomial.aeval (jFuncX0 N) r.derivative := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    cases n with
    | zero => simp
    | succ m =>
      simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Nat.cast_succ]
      rw [der.leibniz, smul_eq_mul, smul_eq_mul, der.map_algebraMap, mul_zero, add_zero,
        der.leibniz_pow, hderj, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, mul_one,
        map_mul, map_add, map_natCast, map_one]
      push_cast
      ring

private lemma jDerivX0_ne_zero_eventually_of_X0 (N : ℕ) [NeZero N] (x : X0 N) :
    ∀ᶠ y in 𝓝[≠] x, ∀ τ : ℍ, y = .ofQuotient (Quotient.mk'' τ) → jDerivX0 τ ≠ 0 := by
  let fI : MeromorphicFunction (X0 N) :=
    jFuncX0 N - algebraMap ℂ (MeromorphicFunction (X0 N)) (TauCeti.ModularForm.j UpperHalfPlane.I)
  let fρ : MeromorphicFunction (X0 N) :=
    jFuncX0 N - algebraMap ℂ (MeromorphicFunction (X0 N)) (TauCeti.ModularForm.j UpperHalfPlane.ρ)
  have hfI : fI ≠ 0 := fun h0 ↦ (transcendental_jFuncX0 N)
    ⟨Polynomial.X - Polynomial.C (TauCeti.ModularForm.j UpperHalfPlane.I),
      Polynomial.X_sub_C_ne_zero _, by simpa [fI, sub_eq_zero] using h0⟩
  have hfρ : fρ ≠ 0 := fun h0 ↦ (transcendental_jFuncX0 N)
    ⟨Polynomial.X - Polynomial.C (TauCeti.ModularForm.j UpperHalfPlane.ρ),
      Polynomial.X_sub_C_ne_zero _, by simpa [fρ, sub_eq_zero] using h0⟩
  have hfinI := mem_codiscrete_iff_forall_mem_nhdsNE.mp
    (MeromorphicFunction.finite_setOf_eq_zero hfI).compl_mem_codiscrete x
  have hfinρ := mem_codiscrete_iff_forall_mem_nhdsNE.mp
    (MeromorphicFunction.finite_setOf_eq_zero hfρ).compl_mem_codiscrete x
  have hjinf := (jFuncX0 N).eventually_ne_infty x
  filter_upwards [hfinI, hfinρ, hjinf] with y hyI hyρ hyinf τ hτ
  subst hτ
  have hjy : jFuncX0 N (.ofQuotient (Quotient.mk'' τ)) =
      (TauCeti.ModularForm.j τ : OnePoint ℂ) := by
    rw [jFuncX0_apply, jGamma0_ofQuotient_mk]
  have hcI : (algebraMap ℂ (MeromorphicFunction (X0 N))
        (TauCeti.ModularForm.j UpperHalfPlane.I)) (.ofQuotient (Quotient.mk'' τ)) =
      (TauCeti.ModularForm.j UpperHalfPlane.I : OnePoint ℂ) :=
    congrFun (MeromorphicFunction.coe_algebraMap _) _
  have hcρ : (algebraMap ℂ (MeromorphicFunction (X0 N))
        (TauCeti.ModularForm.j UpperHalfPlane.ρ)) (.ofQuotient (Quotient.mk'' τ)) =
      (TauCeti.ModularForm.j UpperHalfPlane.ρ : OnePoint ℂ) :=
    congrFun (MeromorphicFunction.coe_algebraMap _) _
  have hfIy : fI (.ofQuotient (Quotient.mk'' τ)) =
      ((TauCeti.ModularForm.j τ - TauCeti.ModularForm.j UpperHalfPlane.I : ℂ) : OnePoint ℂ) := by
    dsimp [fI]
    rw [MeromorphicFunction.sub_apply_of_eq_coe hjy hcI]
  have hfρy : fρ (.ofQuotient (Quotient.mk'' τ)) =
      ((TauCeti.ModularForm.j τ - TauCeti.ModularForm.j UpperHalfPlane.ρ : ℂ) : OnePoint ℂ) := by
    dsimp [fρ]
    rw [MeromorphicFunction.sub_apply_of_eq_coe hjy hcρ]
  have hneI : TauCeti.ModularForm.j τ ≠ TauCeti.ModularForm.j UpperHalfPlane.I := by
    intro h
    apply hyI
    simp [hfIy, h]
  have hneρ : TauCeti.ModularForm.j τ ≠ TauCeti.ModularForm.j UpperHalfPlane.ρ := by
    intro h
    apply hyρ
    simp [hfρy, h]
  refine jDerivX0_ne_zero_of_orbit_ne ?_ ?_
  · intro hq
    obtain ⟨γ, hγ⟩ := Quotient.exact' hq
    exact hneI (by rw [← hγ, TauCeti.ModularForm.j_smul_SL2Z])
  · intro hq
    obtain ⟨γ, hγ⟩ := Quotient.exact' hq
    exact hneρ (by rw [← hγ, TauCeti.ModularForm.j_smul_SL2Z])

private lemma hasDerivAt_gl_smul_ofComplex {W : GL (Fin 2) ℝ}
    (hW : 0 < (W : Matrix (Fin 2) (Fin 2) ℝ).det) (τ : ℍ) :
    HasDerivAt (fun w : ℂ ↦ ((W • UpperHalfPlane.ofComplex w : ℍ) : ℂ))
      (((W : Matrix (Fin 2) (Fin 2) ℝ).det : ℂ) / UpperHalfPlane.denom W (τ : ℂ) ^ 2)
      (τ : ℂ) := by
  have hdet : 0 < W.det.val := by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hW
  have hnum : HasDerivAt (fun w : ℂ ↦ (W 0 0 : ℂ) * w + (W 0 1 : ℂ)) (W 0 0 : ℂ) (τ : ℂ) := by
    simpa using ((hasDerivAt_id (τ : ℂ)).const_mul (W 0 0 : ℂ)).add_const (W 0 1 : ℂ)
  have hden : HasDerivAt (fun w : ℂ ↦ (W 1 0 : ℂ) * w + (W 1 1 : ℂ)) (W 1 0 : ℂ) (τ : ℂ) := by
    simpa using ((hasDerivAt_id (τ : ℂ)).const_mul (W 1 0 : ℂ)).add_const (W 1 1 : ℂ)
  have hden_ne : (W 1 0 : ℂ) * (τ : ℂ) + (W 1 1 : ℂ) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero W τ
  have hdiv := hnum.div hden hden_ne
  have heq : (fun w : ℂ ↦ ((W 0 0 : ℂ) * w + (W 0 1 : ℂ)) / ((W 1 0 : ℂ) * w + (W 1 1 : ℂ))) =ᶠ[𝓝
      (τ : ℂ)] fun w : ℂ ↦ ((W • UpperHalfPlane.ofComplex w : ℍ) : ℂ) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
      UpperHalfPlane.coe_mk]
    rfl
  have hdiv' := hdiv.congr_of_eventuallyEq heq.symm
  convert hdiv' using 1
  change ((W : Matrix (Fin 2) (Fin 2) ℝ).det : ℂ) / ((W 1 0 : ℂ) * (τ : ℂ) + (W 1 1 : ℂ)) ^ 2 = _
  rw [Matrix.det_fin_two]
  push_cast
  ring

private lemma hasDerivAt_poly_j_mul_j_smul {W : GL (Fin 2) ℝ}
    (hW : 0 < (W : Matrix (Fin 2) (Fin 2) ℝ).det) {d : ℂ}
    (hd : ((W : Matrix (Fin 2) (Fin 2) ℝ).det : ℂ) = d) (q : Polynomial ℂ) (i : ℕ) (τ : ℍ) :
    HasDerivAt (fun w : ℂ ↦
      q.eval ((TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) w) *
        (TauCeti.ModularForm.j (W • UpperHalfPlane.ofComplex w)) ^ i)
      (q.derivative.eval (TauCeti.ModularForm.j τ) * (TauCeti.ModularForm.j (W • τ)) ^ i *
        jDerivX0 τ +
      (i : ℂ) * (q.eval (TauCeti.ModularForm.j τ) *
        (TauCeti.ModularForm.j (W • τ)) ^ (i - 1)) *
        ((d / UpperHalfPlane.denom W (τ : ℂ) ^ 2) * jDerivX0 (W • τ)))
      (τ : ℂ) := by
  have hj_deriv : HasDerivAt (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex)
      (jDerivX0 τ) (τ : ℂ) := by
    rw [jDerivX0_def]
    exact (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      TauCeti.ModularForm.j_mdifferentiable τ.im_pos).differentiableAt.hasDerivAt
  have hW_deriv : HasDerivAt (fun w : ℂ ↦ ((W • UpperHalfPlane.ofComplex w : ℍ) : ℂ))
      (d / UpperHalfPlane.denom W (τ : ℂ) ^ 2) (τ : ℂ) :=
    hd ▸ hasDerivAt_gl_smul_ofComplex hW τ
  have hjW_an : HasDerivAt (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex)
      (jDerivX0 (W • τ)) ((W • UpperHalfPlane.ofComplex (τ : ℂ) : ℍ) : ℂ) := by
    rw [UpperHalfPlane.ofComplex_apply, jDerivX0_def]
    exact (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      TauCeti.ModularForm.j_mdifferentiable (W • τ).im_pos).differentiableAt.hasDerivAt
  have hjW_comp : HasDerivAt (fun w : ℂ ↦ TauCeti.ModularForm.j (W • UpperHalfPlane.ofComplex w))
      (jDerivX0 (W • τ) * (d / UpperHalfPlane.denom W (τ : ℂ) ^ 2)) (τ : ℂ) := by
    refine (hjW_an.comp (τ : ℂ) hW_deriv).congr_of_eventuallyEq ?_
    filter_upwards with w
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply]
  have h1 : HasDerivAt (fun w : ℂ ↦
      q.eval ((TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) w))
      (q.derivative.eval (TauCeti.ModularForm.j τ) * jDerivX0 τ) (τ : ℂ) := by
    have hq0 : HasDerivAt (fun x : ℂ ↦ q.eval x)
        (q.derivative.eval (TauCeti.ModularForm.j τ))
        ((TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) (τ : ℂ)) := by
      rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply]
      exact q.hasDerivAt (TauCeti.ModularForm.j τ)
    exact hq0.comp (τ : ℂ) hj_deriv
  have h2 : HasDerivAt (fun w : ℂ ↦ (TauCeti.ModularForm.j (W • UpperHalfPlane.ofComplex w)) ^ i)
      ((i : ℂ) * (TauCeti.ModularForm.j (W • τ)) ^ (i - 1) *
        ((d / UpperHalfPlane.denom W (τ : ℂ) ^ 2) * jDerivX0 (W • τ))) (τ : ℂ) := by
    have hp := hjW_comp.pow i
    convert hp using 1
    rw [UpperHalfPlane.ofComplex_apply]
    ring
  have hmul := h1.mul h2
  convert hmul using 1
  rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply]
  ring

private lemma alComap_jFuncX0_ofQuotient_mk {N d : ℕ} [NeZero N] (hd : d ∥ N) (τ : ℍ) :
    let W := TauCeti.atkinLehnerGL hd.pos (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix hd)
    alComap hd (jFuncX0 N) (.ofQuotient (Quotient.mk'' τ)) =
      (TauCeti.ModularForm.j (W • τ) : OnePoint ℂ) := by
  rw [alComap, MeromorphicFunction.comapAlgEquiv_apply, atkinLehnerBiholomorph_ofQuotient_mk,
    atkinLehnerPSL_smul, jFuncX0_apply, jGamma0_ofQuotient_mk]

private lemma derivativeOfSeparating_alComap_jFuncX0_finitePart {N d : ℕ} [NeZero N]
    (hd : d ∥ N) (x : X0 N) :
    let _ := isSeparable_adjoin_jFuncX0 N
    let h := TauCeti.derivativeOfSeparating (transcendental_jFuncX0 N) (alComap hd (jFuncX0 N))
    let W := TauCeti.atkinLehnerGL hd.pos (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix hd)
    ∀ᶠ y in 𝓝[≠] x, ∀ τ : ℍ, y = .ofQuotient (Quotient.mk'' τ) →
      h.finitePart y =
        ((d : ℂ) / UpperHalfPlane.denom W (τ : ℂ) ^ 2) * jDerivX0 (W • τ) / jDerivX0 τ := by
  classical
  have := isSeparable_adjoin_jFuncX0 N
  set F := MeromorphicFunction (X0 N)
  set j := jFuncX0 N
  set wj := alComap hd j
  set h := TauCeti.derivativeOfSeparating (transcendental_jFuncX0 N) wj
  set W := TauCeti.atkinLehnerGL hd.pos (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix hd)
  have hwj_int : IsIntegral (RatFunc ℂ) wj := Algebra.IsIntegral.isIntegral wj
  set p : Polynomial (RatFunc ℂ) := minpoly (RatFunc ℂ) wj
  have hp_irr : Irreducible p := minpoly.irreducible hwj_int
  have hp_sep : p.Separable := hp_irr.separable
  have hp_deriv_ne : Polynomial.aeval wj p.derivative ≠ 0 :=
    hp_sep.aeval_derivative_ne_zero (minpoly.aeval (RatFunc ℂ) wj)
  set D : Polynomial ℂ := ∏ i ∈ p.support, (p.coeff i).denom
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ RatFunc.denom_ne_zero _
  let q : ℕ → Polynomial ℂ := fun i ↦
    if i ∈ p.support then (∏ k ∈ p.support.erase i, (p.coeff k).denom) * (p.coeff i).num else 0
  have hq_eq : ∀ i : ℕ, algebraMap (Polynomial ℂ) (RatFunc ℂ) (q i) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) D * p.coeff i := by
    intro i
    by_cases hi : i ∈ p.support
    · simp only [q, hi, ↓reduceIte, map_mul]
      have hprod : D = (∏ k ∈ p.support.erase i, (p.coeff k).denom) * (p.coeff i).denom :=
        (Finset.prod_erase_mul p.support _ hi).symm
      rw [hprod, map_mul, mul_assoc]
      congr 1
      have hden_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) (p.coeff i).denom ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero (RatFunc.denom_ne_zero _))
      calc algebraMap (Polynomial ℂ) (RatFunc ℂ) (p.coeff i).num
          = algebraMap (Polynomial ℂ) (RatFunc ℂ) (p.coeff i).denom *
              (algebraMap (Polynomial ℂ) (RatFunc ℂ) (p.coeff i).num /
                algebraMap (Polynomial ℂ) (RatFunc ℂ) (p.coeff i).denom) := by
            field_simp [hden_ne]
        _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) (p.coeff i).denom * p.coeff i := by
            rw [RatFunc.num_div_denom]
    · simp only [q, hi, ↓reduceIte, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
  have hsum_zero_F : ∑ i ∈ p.support, Polynomial.aeval j (q i) * wj ^ i = 0 := by
    have haev : Polynomial.aeval wj p = 0 := minpoly.aeval (RatFunc ℂ) wj
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at haev
    calc ∑ i ∈ p.support, Polynomial.aeval j (q i) * wj ^ i
        = ∑ i ∈ p.support,
            algebraMap (RatFunc ℂ) F (algebraMap (Polynomial ℂ) (RatFunc ℂ) (q i)) * wj ^ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [algebraMap_ratFunc_polynomial]
      _ = ∑ i ∈ p.support,
            algebraMap (RatFunc ℂ) F (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) *
              (algebraMap (RatFunc ℂ) F (p.coeff i) * wj ^ i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hq_eq i, map_mul, mul_assoc]
      _ = algebraMap (RatFunc ℂ) F (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) *
            ∑ i ∈ p.support, algebraMap (RatFunc ℂ) F (p.coeff i) * wj ^ i := by
          rw [← Finset.mul_sum]
      _ = 0 := by rw [haev, mul_zero]
  let Q_X : F := ∑ i ∈ p.support, Polynomial.aeval j (q i).derivative * wj ^ i
  let Q_Y : F := ∑ i ∈ p.support, (i : ℂ) • (Polynomial.aeval j (q i) * wj ^ (i - 1))
  have hQ_alg : Q_X + Q_Y * h = 0 := by
    let der := TauCeti.derivativeOfSeparating (transcendental_jFuncX0 N)
    have hder := congrArg der hsum_zero_F
    rw [map_zero, map_sum] at hder
    have hterm : ∀ i ∈ p.support,
        der (Polynomial.aeval j (q i) * wj ^ i) =
          Polynomial.aeval j (q i).derivative * wj ^ i +
            (i : ℂ) • (Polynomial.aeval j (q i) * wj ^ (i - 1)) * h := by
      intro i _
      simp only [der.leibniz, der.leibniz_pow, smul_eq_mul, Algebra.smul_def, map_natCast]
      rw [show der (Polynomial.aeval j (q i)) = Polynomial.aeval j (q i).derivative from
        derivation_aeval_polynomial N der (TauCeti.derivativeOfSeparating_self _) (q i),
        show algebraMap ℕ F i = (i : F) from rfl]
      dsimp only [h, der]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul] at hder
    exact hder
  have hQ_Y_ne : Q_Y ≠ 0 := by
    have hinj : Function.Injective (algebraMap (RatFunc ℂ) F) := by
      rw [algebraMap_ratFuncX0]; exact ratFuncHomX0_injective N
    have hD_inj : algebraMap (RatFunc ℂ) F (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ≠ 0 := by
      intro h0
      have h2 : algebraMap (Polynomial ℂ) (RatFunc ℂ) D = 0 := hinj (by simpa using h0)
      exact hD_ne ((IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)) (by simpa using h2))
    have hQ_Y_eq : Q_Y = algebraMap (RatFunc ℂ) F (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) *
        Polynomial.aeval wj p.derivative := by
      have hpderiv : p.derivative =
          ∑ i ∈ p.support, Polynomial.monomial (i - 1) ((i : RatFunc ℂ) * p.coeff i) := by
        conv_lhs => rw [p.as_sum_support, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.derivative_monomial, mul_comm]
      rw [hpderiv, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.aeval_monomial, map_mul, map_natCast]
      calc (i : ℂ) • (Polynomial.aeval j (q i) * wj ^ (i - 1))
          = (i : F) * (algebraMap (RatFunc ℂ) F
              (algebraMap (Polynomial ℂ) (RatFunc ℂ) (q i)) * wj ^ (i - 1)) := by
            rw [Algebra.smul_def, map_natCast, algebraMap_ratFunc_polynomial]
        _ = (i : F) * (algebraMap (RatFunc ℂ) F
              (algebraMap (Polynomial ℂ) (RatFunc ℂ) D * p.coeff i) * wj ^ (i - 1)) := by
            rw [hq_eq i]
        _ = algebraMap (RatFunc ℂ) F (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) *
              ((i : F) * algebraMap (RatFunc ℂ) F (p.coeff i) * wj ^ (i - 1)) := by
            rw [map_mul]; ring
    rw [hQ_Y_eq]
    exact mul_ne_zero hD_inj hp_deriv_ne
  have hsum_pt : ∀ τ' : ℍ,
      ∑ i ∈ p.support, (q i).eval (TauCeti.ModularForm.j τ') *
        (TauCeti.ModularForm.j (W • τ')) ^ i = 0 := by
    intro τ'
    have hjτ : j (.ofQuotient (Quotient.mk'' τ')) = (TauCeti.ModularForm.j τ' : OnePoint ℂ) := by
      rw [jFuncX0_apply, jGamma0_ofQuotient_mk]
    have hwjτ : wj (.ofQuotient (Quotient.mk'' τ')) =
        (TauCeti.ModularForm.j (W • τ') : OnePoint ℂ) :=
      alComap_jFuncX0_ofQuotient_mk hd τ'
    have hpt : (∑ i ∈ p.support, Polynomial.aeval j (q i) * wj ^ i)
        (.ofQuotient (Quotient.mk'' τ')) =
        ((∑ i ∈ p.support, (q i).eval (TauCeti.ModularForm.j τ') *
          (TauCeti.ModularForm.j (W • τ')) ^ i : ℂ) : OnePoint ℂ) := by
      refine MeromorphicFunction.sum_apply_of_eq_coe fun i _ ↦ ?_
      exact MeromorphicFunction.mul_apply_of_eq_coe
        (MeromorphicFunction.aeval_apply_of_eq_coe hjτ _)
        (MeromorphicFunction.pow_apply_of_eq_coe hwjτ _)
    rw [hsum_zero_F, MeromorphicFunction.coe_zero] at hpt
    exact (OnePoint.coe_eq_coe.mp hpt).symm
  have hQX_pt : ∀ τ' : ℍ,
      Q_X (.ofQuotient (Quotient.mk'' τ')) =
        ((∑ i ∈ p.support, (q i).derivative.eval (TauCeti.ModularForm.j τ') *
          (TauCeti.ModularForm.j (W • τ')) ^ i : ℂ) : OnePoint ℂ) := by
    intro τ'
    have hjτ : j (.ofQuotient (Quotient.mk'' τ')) = (TauCeti.ModularForm.j τ' : OnePoint ℂ) := by
      rw [jFuncX0_apply, jGamma0_ofQuotient_mk]
    have hwjτ : wj (.ofQuotient (Quotient.mk'' τ')) =
        (TauCeti.ModularForm.j (W • τ') : OnePoint ℂ) :=
      alComap_jFuncX0_ofQuotient_mk hd τ'
    refine MeromorphicFunction.sum_apply_of_eq_coe fun i _ ↦ ?_
    exact MeromorphicFunction.mul_apply_of_eq_coe
      (MeromorphicFunction.aeval_apply_of_eq_coe hjτ _)
      (MeromorphicFunction.pow_apply_of_eq_coe hwjτ _)
  have hQY_pt : ∀ τ' : ℍ,
      Q_Y (.ofQuotient (Quotient.mk'' τ')) =
        ((∑ i ∈ p.support, (i : ℂ) * ((q i).eval (TauCeti.ModularForm.j τ') *
          (TauCeti.ModularForm.j (W • τ')) ^ (i - 1)) : ℂ) : OnePoint ℂ) := by
    intro τ'
    have hjτ : j (.ofQuotient (Quotient.mk'' τ')) = (TauCeti.ModularForm.j τ' : OnePoint ℂ) := by
      rw [jFuncX0_apply, jGamma0_ofQuotient_mk]
    have hwjτ : wj (.ofQuotient (Quotient.mk'' τ')) =
        (TauCeti.ModularForm.j (W • τ') : OnePoint ℂ) :=
      alComap_jFuncX0_ofQuotient_mk hd τ'
    refine MeromorphicFunction.sum_apply_of_eq_coe fun i _ ↦ ?_
    rw [Algebra.smul_def]
    exact MeromorphicFunction.mul_apply_of_eq_coe
      (congrFun (MeromorphicFunction.coe_algebraMap (X := X0 N) (i : ℂ)) _)
      (MeromorphicFunction.mul_apply_of_eq_coe
        (MeromorphicFunction.aeval_apply_of_eq_coe hjτ _)
        (MeromorphicFunction.pow_apply_of_eq_coe hwjτ _))
  have h_chain_an : ∀ τ : ℍ,
      Q_X.finitePart (.ofQuotient (Quotient.mk'' τ)) * jDerivX0 τ +
        Q_Y.finitePart (.ofQuotient (Quotient.mk'' τ)) *
          (((d : ℂ) / UpperHalfPlane.denom W (τ : ℂ) ^ 2) * jDerivX0 (W • τ)) = 0 := by
    intro τ
    have hWdet_pos : 0 < (W : Matrix (Fin 2) (Fin 2) ℝ).det :=
      TauCeti.val_det_atkinLehnerGL_pos hd.pos _
    have hWdet_eq : ((W : Matrix (Fin 2) (Fin 2) ℝ).det : ℂ) = (d : ℂ) := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]
      exact_mod_cast TauCeti.val_det_atkinLehnerGL hd.pos _
    have hsum_deriv : HasDerivAt (fun w : ℂ ↦ ∑ i ∈ p.support,
        (q i).eval ((TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) w) *
          (TauCeti.ModularForm.j (W • UpperHalfPlane.ofComplex w)) ^ i)
        (∑ i ∈ p.support,
          ((q i).derivative.eval (TauCeti.ModularForm.j τ) * (TauCeti.ModularForm.j (W • τ)) ^ i *
              jDerivX0 τ +
            (i : ℂ) * ((q i).eval (TauCeti.ModularForm.j τ) *
              (TauCeti.ModularForm.j (W • τ)) ^ (i - 1)) *
              (((d : ℂ) / UpperHalfPlane.denom W (τ : ℂ) ^ 2) * jDerivX0 (W • τ))))
        (τ : ℂ) :=
      (HasDerivAt.sum fun i (_ : i ∈ p.support) ↦
        hasDerivAt_poly_j_mul_j_smul hWdet_pos hWdet_eq (q i) i τ).congr_of_eventuallyEq
        (.of_forall fun w ↦ by simp only [Finset.sum_apply])
    have hev0 : (fun w : ℂ ↦ ∑ i ∈ p.support,
        (q i).eval ((TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) w) *
          (TauCeti.ModularForm.j (W • UpperHalfPlane.ofComplex w)) ^ i) =ᶠ[𝓝 (τ : ℂ)]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw] using
        hsum_pt ⟨w, hw⟩
    have h0 := (hasDerivAt_const (τ : ℂ) (0 : ℂ)).congr_of_eventuallyEq hev0
    have hEq := hsum_deriv.unique h0
    have hQX_fp : Q_X.finitePart (.ofQuotient (Quotient.mk'' τ)) =
        ∑ i ∈ p.support, (q i).derivative.eval (TauCeti.ModularForm.j τ) *
          (TauCeti.ModularForm.j (W • τ)) ^ i :=
      MeromorphicFunction.finitePart_of_eq_coe (hQX_pt τ)
    have hQY_fp : Q_Y.finitePart (.ofQuotient (Quotient.mk'' τ)) =
        ∑ i ∈ p.support, (i : ℂ) * ((q i).eval (TauCeti.ModularForm.j τ) *
          (TauCeti.ModularForm.j (W • τ)) ^ (i - 1)) :=
      MeromorphicFunction.finitePart_of_eq_coe (hQY_pt τ)
    rw [hQX_fp, hQY_fp]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hEq
    exact hEq
  have hQ_eq0 : (Q_X + Q_Y * h).finitePart =ᶠ[𝓝[≠] x]
      fun y ↦ Q_X.finitePart y + Q_Y.finitePart y * h.finitePart y := by
    filter_upwards [MeromorphicFunction.finitePart_add_eventuallyEq Q_X (Q_Y * h) x,
      MeromorphicFunction.finitePart_mul_eventuallyEq Q_Y h x] with y hadd hmul
    rw [hadd, Pi.add_apply, hmul, Pi.mul_apply]
  filter_upwards [hQ_eq0, MeromorphicFunction.eventually_finitePart_ne_zero hQ_Y_ne x,
    jDerivX0_ne_zero_eventually_of_X0 N x] with y hy_eq hy_QY hy_jD τ hτ
  have halg_y : Q_X.finitePart y + Q_Y.finitePart y * h.finitePart y = 0 := by
    rw [← hy_eq, hQ_alg, MeromorphicFunction.finitePart_zero, Pi.zero_apply]
  have han_y := hτ ▸ h_chain_an τ
  have hjD_ne := hy_jD τ hτ
  have hnum_eq : Q_Y.finitePart y * (h.finitePart y * jDerivX0 τ -
      ((d : ℂ) / UpperHalfPlane.denom W (τ : ℂ) ^ 2) * jDerivX0 (W • τ)) = 0 := by
    linear_combination halg_y * jDerivX0 τ - han_y
  have hdiff0 := (mul_eq_zero.mp hnum_eq).resolve_left hy_QY
  exact eq_div_of_mul_eq hjD_ne (sub_eq_zero.mp hdiff0)

/-! ### 3. Operator Conjugation, Divisor Invariance, and Trace Formula -/

private abbrev gamma0PSL (N : ℕ) : Subgroup PSL(2, ℝ) :=
  (CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R

private lemma weilDifferentialRepresentation_weilDifferentialCotrace_fixedField
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (σ : F ≃ₐ[k] F) (hσ2 : ∀ x, σ (σ x) = x)
    (ω₀ : ↥(TauCeti.weilDifferentialSpace k (IntermediateField.fixedField (Subgroup.zpowers σ)))) :
    let _ := finite_zpowers_of_involution σ hσ2
    let hE := fixedField_of_involution hF σ hσ2
    let _ := isSeparable_fixedField_of_involution σ hσ2
    TauCeti.weilDifferentialRepresentation k k F σ
        (TauCeti.weilDifferentialCotrace k F hE hF ω₀) =
      TauCeti.weilDifferentialCotrace k F hE hF ω₀ := by
  have : Finite (Subgroup.zpowers σ) :=
    finite_zpowers_of_involution σ hσ2
  have hE := fixedField_of_involution hF σ hσ2
  have : Algebra.IsSeparable (IntermediateField.fixedField (Subgroup.zpowers σ)) F :=
    isSeparable_fixedField_of_involution σ hσ2
  refine Subtype.ext
    (TauCeti.eq_weilDifferentialCotrace hE hF ω₀ (Submodule.coe_mem _) fun β ↦ ?_)
  rw [Algebra.trace_self_apply, TauCeti.coe_weilDifferentialRepresentation_apply,
    Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
  refine TauCeti.weilDifferentialCotrace_apply_eq_repartitionTrace hE hF σ
    (fun r ↦ (IntermediateField.mem_fixedField_zpowers_iff σ _).mp r.property) ω₀ β _ fun P ↦ ?_
  have hσ : σ.restrictScalars k = σ := AlgEquiv.ext fun _ ↦ rfl
  simp [TauCeti.Place.smul_eq_map, AlgEquiv.aut_inv, hσ]

private lemma weilDifferentialOfSeparating_jFuncX0_eq_cotrace (N : ℕ) [NeZero N] :
    let _ := isSeparable_adjoin_jFuncX0 N
    TauCeti.weilDifferentialOfSeparating (isFunctionField_X0 N) (transcendental_jFuncX0 N) =
      TauCeti.weilDifferentialCotrace ℂ (MeromorphicFunction (X0 N))
        (TauCeti.IsFunctionField.ratFunc ℂ) (isFunctionField_X0 N)
        ⟨TauCeti.ratFuncWeilDifferential ℂ, TauCeti.ratFuncWeilDifferential_mem ℂ⟩ := by
  have := isSeparable_adjoin_jFuncX0 N
  set F := MeromorphicFunction (X0 N)
  dsimp only
  refine Subtype.ext (TauCeti.eq_weilDifferentialCotrace (TauCeti.IsFunctionField.ratFunc ℂ)
    (isFunctionField_X0 N)
    ⟨TauCeti.ratFuncWeilDifferential ℂ, TauCeti.ratFuncWeilDifferential_mem ℂ⟩
    (Submodule.coe_mem _) fun β ↦ ?_)
  rw [TauCeti.weilDifferentialOfSeparating_def (isFunctionField_X0 N) (transcendental_jFuncX0 N),
    Algebra.trace_self_apply]
  let i₂ := instAlgebraRatFuncMeromorphicFunctionX0 N
  let t₂ := instIsScalarTowerComplexRatFuncMeromorphicFunctionX0 N
  let f₂ : FiniteDimensional (RatFunc ℂ) F := inferInstance
  let A₁ := TauCeti.ratFuncAlgebraOfTranscendental (transcendental_jFuncX0 N)
  have t₁ := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental (transcendental_jFuncX0 N)
  have f₁ : let _ := A₁; FiniteDimensional (RatFunc ℂ) F :=
    let _ := A₁; TauCeti.isFunctionField_iff_functionField.mp (isFunctionField_X0 N)
  have s₁ := TauCeti.isSeparable_ratFuncAlgebraOfTranscendental (transcendental_jFuncX0 N)
  have halg : ∀ r : RatFunc ℂ,
      (AlgEquiv.refl : F ≃ₐ[ℂ] F) (@algebraMap (RatFunc ℂ) F _ _ A₁ r) =
        @algebraMap (RatFunc ℂ) F _ _ i₂ r := by
    have hhom : (@IsScalarTower.toAlgHom ℂ (RatFunc ℂ) F _ _ _ _ A₁ _ t₁) =
        (@IsScalarTower.toAlgHom ℂ (RatFunc ℂ) F _ _ _ _ i₂ _ t₂) := by
      apply TauCeti.RatFunc.algHom_ext
      simp only [IsScalarTower.coe_toAlgHom']
      rw [TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X (transcendental_jFuncX0 N)]
      exact jFuncX0_eq_algebraMap_X N
    intro r
    exact congrArg (fun φ : RatFunc ℂ →ₐ[ℂ] F ↦ φ r) hhom
  let _ := i₂
  have _ := t₂
  have _ := f₂
  refine TauCeti.weilDifferentialCotrace_apply_eq_repartitionTrace (i₁ := A₁)
    (TauCeti.IsFunctionField.ratFunc ℂ) (isFunctionField_X0 N) AlgEquiv.refl halg _ β _
    fun P ↦ ?_
  simp

private lemma eventually_notMem_of_finite_nhdsNE {X : Type*} [TopologicalSpace X] [T1Space X]
    {S : Set X} (hS : S.Finite) (x : X) : ∀ᶠ y in 𝓝[≠] x, y ∉ S := by
  rw [eventually_nhdsWithin_iff]
  have hfin : (S \ {x}).Finite := hS.sdiff
  filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl] with y hy hne hyS
  exact hy ⟨hyS, hne⟩

private lemma eventually_mem_range_ofQuotient_nhdsNE (N : ℕ) [NeZero N] (x : X0 N) :
    ∀ᶠ y in 𝓝[≠] x,
      y ∈ Set.range (Subgroup.CompactifiedQuotient.ofQuotient :
        MulAction.orbitRel.Quotient (gamma0PSL N) ℍ → X0 N) := by
  cases x with
  | ofQuotient q =>
    exact nhdsWithin_le_nhds
      (Subgroup.CompactifiedQuotient.isOpen_range_ofQuotient.mem_nhds ⟨q, rfl⟩)
  | ofCusp C =>
    filter_upwards [eventually_notMem_of_finite_nhdsNE (finite_cuspSetX0 N) (.ofCusp C)]
      with y hy
    by_contra h
    rw [← Set.mem_compl_iff, Subgroup.CompactifiedQuotient.compl_range_ofQuotient] at h
    rw [cuspSetX0_def] at hy
    exact hy h

private lemma finitePart_pow_eventuallyEq {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X] (g : MeromorphicFunction X) (n : ℕ) (x : X) :
    (g ^ n).finitePart =ᶠ[𝓝[≠] x] g.finitePart ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact .of_forall fun y ↦ by simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    filter_upwards [MeromorphicFunction.finitePart_mul_eventuallyEq (g ^ m) g x, ih]
      with y hmul hpow
    simp only [hmul, hpow, Pi.mul_apply, Pi.pow_apply]

private lemma cuspForm_alOperator_meromorphic_eq {N d : ℕ} [NeZero N] (hd : d ∥ N) (k : ℕ)
    (f : CuspForm ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) (2 * (k : ℤ))) :
    let _ := isSeparable_adjoin_jFuncX0 N
    let h := TauCeti.derivativeOfSeparating (transcendental_jFuncX0 N) (alComap hd (jFuncX0 N))
    (cuspFormEquivRiemannRochSpace N k
        (hd.normalizedAtkinLehnerOperatorCusp (2 * (k : ℤ)) f) : MeromorphicFunction (X0 N)) =
      alComap hd (cuspFormEquivRiemannRochSpace N k f : MeromorphicFunction (X0 N)) * h ^ k := by
  have := isSeparable_adjoin_jFuncX0 N
  set h := TauCeti.derivativeOfSeparating (transcendental_jFuncX0 N) (alComap hd (jFuncX0 N))
  set W := TauCeti.atkinLehnerGL hd.pos (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix hd)
  refine MeromorphicFunction.eq_of_eventuallyEq_finitePart fun x ↦ ?_
  have htend : Tendsto (atkinLehnerBiholomorph hd) (𝓝[≠] x)
      (𝓝[≠] (atkinLehnerBiholomorph hd x)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(atkinLehnerBiholomorph hd).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_iff.mpr (.of_forall fun _ hy heq ↦
          hy ((atkinLehnerBiholomorph hd).injective heq))⟩
  filter_upwards
    [cuspFormEquivRiemannRochSpace_finitePart_eventuallyEq N k
        (hd.normalizedAtkinLehnerOperatorCusp (2 * (k : ℤ)) f) x,
      MeromorphicFunction.finitePart_mul_eventuallyEq
        (alComap hd (cuspFormEquivRiemannRochSpace N k f : MeromorphicFunction (X0 N)))
        (h ^ k) x,
      finitePart_pow_eventuallyEq h k x,
      derivativeOfSeparating_alComap_jFuncX0_finitePart hd x,
      jDerivX0_ne_zero_eventually_of_X0 N x,
      htend.eventually
        (cuspFormEquivRiemannRochSpace_finitePart_eventuallyEq N k f (atkinLehnerBiholomorph hd x)),
      htend.eventually (jDerivX0_ne_zero_eventually_of_X0 N (atkinLehnerBiholomorph hd x)),
      eventually_mem_range_ofQuotient_nhdsNE N x]
    with y hy_lhs hy_mul hy_pow hy_h hy_jD hy_rhs hy_jDW hq
  obtain ⟨q, hqy⟩ := hq
  induction q using Quotient.inductionOn with
  | h τ =>
    have hy_eq : y = .ofQuotient (Quotient.mk'' τ) := hqy.symm
    have hwy_eq : atkinLehnerBiholomorph hd y = .ofQuotient (Quotient.mk'' (W • τ)) := by
      rw [hy_eq, atkinLehnerBiholomorph_ofQuotient_mk, atkinLehnerPSL_smul]
    have hlhs := hy_lhs τ hy_eq
    have hrhs := hy_rhs (W • τ) hwy_eq
    have hh := hy_h τ hy_eq
    have hjD_ne : jDerivX0 τ ≠ 0 := hy_jD τ hy_eq
    have hjDW_ne : jDerivX0 (W • τ) ≠ 0 := hy_jDW (W • τ) hwy_eq
    have hden_ne : UpperHalfPlane.denom W (τ : ℂ) ≠ 0 := UpperHalfPlane.denom_ne_zero W τ
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne_zero
    have hnorm : TauCeti.atkinLehnerNormalizer d (2 * (k : ℤ)) *
        ((|W.det.val| : ℝ) : ℂ) ^ (2 * (k : ℤ) - 1) = (d : ℂ) ^ k := by
      have hdet : W.det.val = (d : ℝ) := TauCeti.val_det_atkinLehnerGL hd.pos _
      rw [hdet, abs_of_pos (Nat.cast_pos.mpr hd.pos), TauCeti.atkinLehnerNormalizer_def,
        show (2 - 2 * (k : ℤ)) = 2 * (1 - (k : ℤ)) by ring, zpow_mul,
        ← TauCeti.natCast_eq_ofReal_sqrt_zpow_two, Complex.ofReal_natCast, ← zpow_add₀ hd_ne,
        show 1 - (k : ℤ) + (2 * (k : ℤ) - 1) = (k : ℤ) by ring, zpow_natCast]
    have hden_pow : UpperHalfPlane.denom W (τ : ℂ) ^ (-(2 * (k : ℤ))) =
        ((UpperHalfPlane.denom W (τ : ℂ) ^ 2) ^ k)⁻¹ := by
      rw [show -(2 * (k : ℤ)) = -(((2 * k : ℕ) : ℤ)) by push_cast; ring,
        zpow_neg, zpow_natCast, pow_mul]
    have hWval : (hd.normalizedAtkinLehnerOperatorCusp (2 * (k : ℤ)) f) τ =
        (d : ℂ) ^ k * f (W • τ) * ((UpperHalfPlane.denom W (τ : ℂ) ^ 2) ^ k)⁻¹ := by
      have hc := congrFun (hd.coe_normalizedAtkinLehnerOperatorCusp (2 * (k : ℤ)) f) τ
      rw [Pi.smul_apply, smul_eq_mul,
        ModularForm.slash_apply_of_det_pos (2 * (k : ℤ))
          (TauCeti.val_det_atkinLehnerGL_pos hd.pos _)] at hc
      rw [hc]
      change TauCeti.atkinLehnerNormalizer d (2 * (k : ℤ)) *
          (f (W • τ) * ((|W.det.val| : ℝ) : ℂ) ^ (2 * (k : ℤ) - 1) *
            UpperHalfPlane.denom W (τ : ℂ) ^ (-(2 * (k : ℤ)))) = _
      rw [hden_pow]
      calc TauCeti.atkinLehnerNormalizer d (2 * (k : ℤ)) *
            (f (W • τ) * ((|W.det.val| : ℝ) : ℂ) ^ (2 * (k : ℤ) - 1) *
              ((UpperHalfPlane.denom W (τ : ℂ) ^ 2) ^ k)⁻¹)
          = (TauCeti.atkinLehnerNormalizer d (2 * (k : ℤ)) *
              ((|W.det.val| : ℝ) : ℂ) ^ (2 * (k : ℤ) - 1)) * f (W • τ) *
              ((UpperHalfPlane.denom W (τ : ℂ) ^ 2) ^ k)⁻¹ := by ring
        _ = (d : ℂ) ^ k * f (W • τ) * ((UpperHalfPlane.denom W (τ : ℂ) ^ 2) ^ k)⁻¹ := by
            rw [hnorm]
    have hcomap_fp : (alComap hd (cuspFormEquivRiemannRochSpace N k f :
          MeromorphicFunction (X0 N))).finitePart y =
        (cuspFormEquivRiemannRochSpace N k f :
          MeromorphicFunction (X0 N)).finitePart (atkinLehnerBiholomorph hd y) := by
      rw [alComap, MeromorphicFunction.finitePart_comapAlgEquiv]
      rfl
    rw [hy_mul, Pi.mul_apply, hy_pow, Pi.pow_apply, hcomap_fp, hlhs, hrhs, hh, hWval,
      ← jDerivX0_def, ← jDerivX0_def]
    dsimp only [W] at hden_ne hjDW_ne ⊢
    rw [div_pow, mul_pow, div_pow]
    field_simp [hjD_ne, hjDW_ne, hden_ne]

private lemma interiorStabOrder_atkinLehnerBiholomorph_ofQuotient {N d : ℕ}
    (hd : d ∥ N) (z : ℍ) :
    interiorStabOrder N (atkinLehnerBiholomorph hd (.ofQuotient (Quotient.mk'' z))) =
      interiorStabOrder N (.ofQuotient (Quotient.mk'' z)) := by
  rw [atkinLehnerBiholomorph_ofQuotient_mk, interiorStabOrder_ofQuotient_mk,
    interiorStabOrder_ofQuotient_mk]
  let w := atkinLehnerPSL hd
  let G := gamma0PSL N
  have hconj : ConjAct.toConjAct w • G = G := conjAct_atkinLehnerPSL_smul_gamma0PSL hd
  have hconj_inv : (ConjAct.toConjAct w)⁻¹ • G = G := inv_smul_eq_iff.mpr hconj.symm
  have hmem_l : ∀ g ∈ G, w⁻¹ * g * w ∈ G := fun g hg ↦ by
    have h1 : (ConjAct.toConjAct w)⁻¹ • g ∈ G := by
      rw [← hconj_inv]
      exact Subgroup.smul_mem_pointwise_smul g _ G hg
    simpa [ConjAct.smul_def, mul_assoc] using h1
  have hmem_r : ∀ g ∈ G, w * g * w⁻¹ ∈ G := fun g hg ↦ by
    have h1 : ConjAct.toConjAct w • g ∈ G := by
      rw [← hconj]
      exact Subgroup.smul_mem_pointwise_smul g _ G hg
    simpa [ConjAct.smul_def, mul_assoc] using h1
  refine Nat.card_congr
    { toFun := fun g ↦ ⟨⟨w⁻¹ * (g.val : PSL(2, ℝ)) * w, hmem_l _ g.val.property⟩, by
        have hg := g.property
        rw [MulAction.mem_stabilizer_iff] at hg ⊢
        change (w⁻¹ * (g.val : PSL(2, ℝ)) * w) • z = z
        rw [mul_smul, mul_smul]
        have hg' : (g.val : PSL(2, ℝ)) • (w • z) = w • z := hg
        rw [hg', inv_smul_smul]⟩
      invFun := fun g ↦ ⟨⟨w * (g.val : PSL(2, ℝ)) * w⁻¹, hmem_r _ g.val.property⟩, by
        have hg := g.property
        rw [MulAction.mem_stabilizer_iff] at hg ⊢
        change (w * (g.val : PSL(2, ℝ)) * w⁻¹) • (w • z) = w • z
        rw [mul_smul, mul_smul, inv_smul_smul]
        have hg' : (g.val : PSL(2, ℝ)) • z = z := hg
        rw [hg']⟩
      left_inv := fun g ↦ Subtype.ext (Subtype.ext (by group))
      right_inv := fun g ↦ Subtype.ext (Subtype.ext (by group)) }

private def tailDivisor (N k : ℕ) [NeZero N] :
    TauCeti.Divisor ℂ (MeromorphicFunction (X0 N)) :=
  cuspDivisorX0 N k - (k : ℤ) • cuspDivisorX0 N 1

private lemma tailDivisor_coeff_ofCusp (N k : ℕ) [NeZero N]
    (C : (gamma0PSL N).CuspOrbit) :
    (tailDivisor N k).coeff (placeEquivX0 N (.ofCusp C)) = (k : ℤ) - 1 := by
  rw [tailDivisor, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_sub,
    TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul,
    coeff_cuspDivisorX0_ofCusp_eq, coeff_cuspDivisorX0_ofCusp_eq]
  push_cast
  ring

private lemma tailDivisor_coeff_ofQuotient (N k : ℕ) [NeZero N] (z : ℍ) :
    (tailDivisor N k).coeff (placeEquivX0 N (.ofQuotient (Quotient.mk'' z))) =
      (if interiorStabOrder N (.ofQuotient (Quotient.mk'' z)) = 2 then ((k / 2 : ℕ) : ℤ) else 0) +
      (if interiorStabOrder N (.ofQuotient (Quotient.mk'' z)) = 3 then
        ((2 * k / 3 : ℕ) : ℤ) else 0) := by
  rw [tailDivisor, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_sub,
    TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul,
    coeff_cuspDivisorX0_ofQuotient, coeff_cuspDivisorX0_ofQuotient,
    interiorStabOrder_ofQuotient_mk]
  norm_num [show (1 / 2 : ℕ) = 0 from rfl, show (2 * 1 / 3 : ℕ) = 0 from rfl]
  ring

private lemma domCongr_tailDivisor {N d : ℕ} [NeZero N] (hd : d ∥ N) (k : ℕ) :
    Finsupp.domCongr (TauCeti.Place.mapEquiv (alComap hd)) (tailDivisor N k) =
      tailDivisor N k := by
  rw [domCongr_mapEquiv_eq_self_iff]
  intro P
  obtain ⟨x, rfl⟩ := (placeEquivX0 N).surjective P
  rw [place_mapEquiv_alComap]
  cases x with
  | ofCusp C =>
    obtain ⟨C', hC'⟩ := exists_ofCusp_eq_atkinLehnerBiholomorph_ofCusp hd C
    rw [hC', tailDivisor_coeff_ofCusp, tailDivisor_coeff_ofCusp]
  | ofQuotient q =>
    induction q using Quotient.inductionOn with
    | h z =>
      have hstab := interiorStabOrder_atkinLehnerBiholomorph_ofQuotient hd z
      rw [atkinLehnerBiholomorph_ofQuotient_mk] at hstab ⊢
      rw [tailDivisor_coeff_ofQuotient, tailDivisor_coeff_ofQuotient, hstab]

private lemma isTame_fixedField_of_involution {k F : Type*} [Field k] [Field F] [Algebra k F]
    [IsAlgClosed k] [NeZero (2 : k)] (hF : TauCeti.IsFunctionField k F)
    (σ : F ≃ₐ[k] F) (hσ2 : ∀ x, σ (σ x) = x) (hσne : σ ≠ AlgEquiv.refl)
    [Finite (Subgroup.zpowers σ)] (P : TauCeti.Place k F) :
    TauCeti.Place.IsTame k (IntermediateField.fixedField (Subgroup.zpowers σ)) P := by
  set E := IntermediateField.fixedField (Subgroup.zpowers σ)
  set Q := P.restrict k E
  have hPdeg : P.degree = 1 :=
    TauCeti.Place.degree_eq_one_of_isAlgClosed_of_isFunctionField P hF
  have hrel : TauCeti.Place.relativeDegree k E P = 1 := by
    have hmul := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree k E P
    rw [hPdeg] at hmul
    exact (mul_eq_one.mp hmul.symm).2
  have hfin : Module.finrank Q.ResidueField P.ResidueField = 1 := by
    rw [← TauCeti.Place.relativeDegree_def k E P, hrel]
  have hsep : Algebra.IsSeparable Q.ResidueField P.ResidueField := by
    have : FiniteDimensional Q.ResidueField P.ResidueField :=
      Module.finite_of_finrank_eq_succ hfin
    have hsurj : Function.Surjective (algebraMap Q.ResidueField P.ResidueField) := by
      have htop : LinearMap.range (Algebra.linearMap Q.ResidueField P.ResidueField) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [LinearMap.finrank_range_of_inj
            (algebraMap Q.ResidueField P.ResidueField).injective, Module.finrank_self, hfin])
      intro y
      have hy : y ∈ LinearMap.range (Algebra.linearMap Q.ResidueField P.ResidueField) := by
        rw [htop]; trivial
      exact hy
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := hsurj y
    change (minpoly Q.ResidueField (algebraMap Q.ResidueField P.ResidueField a)).Separable
    rw [minpoly.eq_X_sub_C]
    exact Polynomial.separable_X_sub_C
  have he_ne : ((TauCeti.Place.ramificationIdx E P : ℕ) : Q.ResidueField) ≠ 0 := by
    rcases ramificationIdx_involution_eq_one_or_two σ hσ2 hσne P with h1 | h2
    · rw [h1, Nat.cast_one]
      exact one_ne_zero
    · rw [h2, Nat.cast_two]
      have h2k : (2 : k) ≠ 0 := NeZero.ne (2 : k)
      rw [← map_ofNat (algebraMap k Q.ResidueField) 2]
      exact (map_ne_zero_iff (algebraMap k Q.ResidueField)
        (algebraMap k Q.ResidueField).injective).mpr h2k
  exact (TauCeti.Place.isTame_iff_isSeparable_residueField k E P).mpr ⟨hsep, he_ne⟩

private lemma two_mul_genus_sub_one_le_degree_cuspDivisorX0 (N k : ℕ) [NeZero N] (hk : 2 ≤ k) :
    2 * (TauCeti.genus ℂ (MeromorphicFunction (X0 N)) : ℤ) - 1 ≤
      TauCeti.Divisor.degree (cuspDivisorX0 N k) := by
  have hdeg := degree_cuspDivisorX0 N k
  have h12 : 12 * ((TauCeti.genus ℂ (MeromorphicFunction (X0 N)) : ℤ) - 1) =
      ((Gamma0 N).index : ℤ) -
        3 * (Nat.card {q : MulAction.orbitRel.Quotient (gamma0PSL N) ℍ //
          TauCeti.cardStabilizerOnOrbit q = 2} : ℤ) -
        4 * (Nat.card {q : MulAction.orbitRel.Quotient (gamma0PSL N) ℍ //
          TauCeti.cardStabilizerOnOrbit q = 3} : ℤ) -
        6 * (Nat.card (gamma0PSL N).CuspOrbit : ℤ) := by
    rw [TauCeti.card_orderTwoElliptic_Gamma0, TauCeti.card_orderThreeElliptic_Gamma0,
      TauCeti.card_cuspOrbit_Gamma0, Nat.cast_sum]
    exact twelve_mul_genus_meromorphicFunction_X0_sub_one N
  have hidx_pos : (1 : ℤ) ≤ ((Gamma0 N).index : ℤ) := by
    exact_mod_cast Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hk_pos : (1 : ℤ) ≤ (k : ℤ) - 1 := by omega
  have hterm1 : (1 : ℤ) ≤ ((k : ℤ) - 1) * ((Gamma0 N).index : ℤ) :=
    one_le_mul_of_one_le_of_one_le hk_pos hidx_pos
  have hk2 : 3 * ((k : ℤ) - 1) ≤ 6 * ((k / 2 : ℕ) : ℤ) := by omega
  have hk3 : 4 * ((k : ℤ) - 1) ≤ 6 * ((2 * k / 3 : ℕ) : ℤ) := by omega
  have hterm2 : (0 : ℤ) ≤
      (6 * ((k / 2 : ℕ) : ℤ) - 3 * ((k : ℤ) - 1)) *
        (Nat.card {q : MulAction.orbitRel.Quotient (gamma0PSL N) ℍ //
          TauCeti.cardStabilizerOnOrbit q = 2} : ℤ) :=
    mul_nonneg (sub_nonneg.mpr hk2) (Int.natCast_nonneg _)
  have hterm3 : (0 : ℤ) ≤
      (6 * ((2 * k / 3 : ℕ) : ℤ) - 4 * ((k : ℤ) - 1)) *
        (Nat.card {q : MulAction.orbitRel.Quotient (gamma0PSL N) ℍ //
          TauCeti.cardStabilizerOnOrbit q = 3} : ℤ) :=
    mul_nonneg (sub_nonneg.mpr hk3) (Int.natCast_nonneg _)
  have h6 : 6 * (TauCeti.Divisor.degree (cuspDivisorX0 N k) -
      (2 * (TauCeti.genus ℂ (MeromorphicFunction (X0 N)) : ℤ) - 2)) =
      ((k : ℤ) - 1) * ((Gamma0 N).index : ℤ) +
        (6 * ((k / 2 : ℕ) : ℤ) - 3 * ((k : ℤ) - 1)) *
          (Nat.card {q : MulAction.orbitRel.Quotient (gamma0PSL N) ℍ //
            TauCeti.cardStabilizerOnOrbit q = 2} : ℤ) +
        (6 * ((2 * k / 3 : ℕ) : ℤ) - 4 * ((k : ℤ) - 1)) *
          (Nat.card {q : MulAction.orbitRel.Quotient (gamma0PSL N) ℍ //
            TauCeti.cardStabilizerOnOrbit q = 3} : ℤ) := by
    linear_combination 6 * hdeg + ((k : ℤ) - 1) * h12
  omega

private lemma trace_riemannRochInvolution_congr {k F : Type*} [Field k] [Field F] [Algebra k F]
    (σ : F ≃ₐ[k] F) {D₁ D₂ : TauCeti.Divisor k F} (hEq : D₁ = D₂)
    (hD₁ : Finsupp.domCongr (TauCeti.Place.mapEquiv σ) D₁ = D₁)
    (hD₂ : Finsupp.domCongr (TauCeti.Place.mapEquiv σ) D₂ = D₂) :
    LinearMap.trace k (TauCeti.riemannRochSpace D₁)
        (riemannRochInvolution σ D₁ hD₁) =
      LinearMap.trace k (TauCeti.riemannRochSpace D₂)
        (riemannRochInvolution σ D₂ hD₂) := by
  subst hEq
  rfl

private def alJDeriv {N d : ℕ} [NeZero N] (hd : d ∥ N) : MeromorphicFunction (X0 N) :=
  let _ := isSeparable_adjoin_jFuncX0 N
  TauCeti.derivativeOfSeparating (transcendental_jFuncX0 N) (alComap hd (jFuncX0 N))

private def alCotraceDiff {N d : ℕ} [NeZero N] (hd : d ∥ N)
    [Finite (Subgroup.zpowers (alComap hd))]
    (ω₀ : ↥(TauCeti.weilDifferentialSpace ℂ
      (IntermediateField.fixedField (Subgroup.zpowers (alComap hd))))) :
    ↥(TauCeti.weilDifferentialSpace ℂ (MeromorphicFunction (X0 N))) :=
  let hE := fixedField_of_involution (isFunctionField_X0 N)
    (alComap hd) (alComap_involutive hd)
  let _ := isSeparable_fixedField_of_involution (alComap hd)
    (alComap_involutive hd)
  TauCeti.weilDifferentialCotrace ℂ (MeromorphicFunction (X0 N)) hE (isFunctionField_X0 N) ω₀

private lemma alCotraceDiff_ne_zero {N d : ℕ} [NeZero N] (hd : d ∥ N)
    [Finite (Subgroup.zpowers (alComap hd))]
    {ω₀ : ↥(TauCeti.weilDifferentialSpace ℂ
      (IntermediateField.fixedField (Subgroup.zpowers (alComap hd))))}
    (hω₀ : ω₀ ≠ 0) :
    (alCotraceDiff hd ω₀ : Module.Dual ℂ ↥(TauCeti.repartitionSpace ℂ
      (MeromorphicFunction (X0 N)))) ≠ 0 := by
  have hE := fixedField_of_involution (isFunctionField_X0 N)
    (alComap hd) (alComap_involutive hd)
  have := isSeparable_fixedField_of_involution (alComap hd)
    (alComap_involutive hd)
  exact Subtype.coe_ne_coe.mpr
    ((TauCeti.weilDifferentialCotrace_eq_zero_iff hE (isFunctionField_X0 N)).not.mpr hω₀)

private def alCotraceDiv {N d : ℕ} [NeZero N] (hd : d ∥ N)
    [Finite (Subgroup.zpowers (alComap hd))]
    (ω₀ : ↥(TauCeti.weilDifferentialSpace ℂ
      (IntermediateField.fixedField (Subgroup.zpowers (alComap hd)))))
    (hω₀ : ω₀ ≠ 0) :
    TauCeti.Divisor ℂ (MeromorphicFunction (X0 N)) :=
  TauCeti.weilDifferentialDivisor (isFunctionField_X0 N) TauCeti.isIntegrallyClosedIn_of_isAlgClosed
    (alCotraceDiff hd ω₀).property (alCotraceDiff_ne_zero hd hω₀)

private lemma domCongr_alCotraceDiv {N d : ℕ} [NeZero N] (hsq : Squarefree N) (hd : d ∥ N)
    (hd1 : d ≠ 1) [Finite (Subgroup.zpowers (alComap hd))]
    (ω₀ : ↥(TauCeti.weilDifferentialSpace ℂ
      (IntermediateField.fixedField (Subgroup.zpowers (alComap hd)))))
    (hω₀ : ω₀ ≠ 0) :
    Finsupp.domCongr (TauCeti.Place.mapEquiv (alComap hd)) (alCotraceDiv hd ω₀ hω₀) =
      alCotraceDiv hd ω₀ hω₀ :=
  domCongr_weilDifferentialDivisor_weilDifferentialCotrace (isFunctionField_X0 N)
    (alComap hd) (alComap_involutive hd) (alComap_ne_refl hsq hd hd1) ω₀ hω₀

private lemma trace_riemannRochInvolution_alCotraceDiv {N d : ℕ} [NeZero N]
    (hsq : Squarefree N) (hd : d ∥ N) (hd1 : d ≠ 1)
    [Finite (Subgroup.zpowers (alComap hd))]
    (ω₀ : ↥(TauCeti.weilDifferentialSpace ℂ
      (IntermediateField.fixedField (Subgroup.zpowers (alComap hd)))))
    (hω₀ : ω₀ ≠ 0) :
    LinearMap.trace ℂ (TauCeti.riemannRochSpace (alCotraceDiv hd ω₀ hω₀))
        (riemannRochInvolution (alComap hd) (alCotraceDiv hd ω₀ hω₀)
          (domCongr_alCotraceDiv hsq hd hd1 ω₀ hω₀)) =
      1 - (2 : ℂ)⁻¹ *
        ((ramifiedPlaces (alComap hd) (alComap_involutive hd)
          (isFunctionField_X0 N)).card : ℂ) :=
  trace_riemannRochInvolution_weilDifferentialCotrace (isFunctionField_X0 N)
    (alComap hd) (alComap_involutive hd) (alComap_ne_refl hsq hd hd1) ω₀ hω₀

private lemma exists_coeff_weilDifferentialDivisor_cotrace_eq_two_mul_add_one
    {k F : Type*} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [NeZero (2 : k)]
    (hF : TauCeti.IsFunctionField k F) (σ : F ≃ₐ[k] F) (hσ2 : ∀ x, σ (σ x) = x)
    (hσne : σ ≠ AlgEquiv.refl) [Finite (Subgroup.zpowers σ)]
    (ω₀ : ↥(TauCeti.weilDifferentialSpace k (IntermediateField.fixedField (Subgroup.zpowers σ))))
    (hω₀ : ω₀ ≠ 0) {P : TauCeti.Place k F}
    (hP : P ∈ ramifiedPlaces σ hσ2 hF) :
    let hE := fixedField_of_involution hF σ hσ2
    let _ := isSeparable_fixedField_of_involution σ hσ2
    let ωF := TauCeti.weilDifferentialCotrace k F hE hF ω₀
    let hωF_ne : (ωF : Module.Dual k ↥(TauCeti.repartitionSpace k F)) ≠ 0 :=
      Subtype.coe_ne_coe.mpr ((TauCeti.weilDifferentialCotrace_eq_zero_iff hE hF).not.mpr hω₀)
    ∃ m : ℤ,
      (TauCeti.weilDifferentialDivisor hF TauCeti.isIntegrallyClosedIn_of_isAlgClosed
        ωF.property hωF_ne).coeff P = 2 * m + 1 := by
  intro hE _ ωF hωF_ne
  have hexE : IsIntegrallyClosedIn k (IntermediateField.fixedField (Subgroup.zpowers σ)) :=
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  have hexF : IsIntegrallyClosedIn k F := TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  have hK_raw := TauCeti.weilDifferentialDivisor_weilDifferentialCotrace hE hF hexE hexF ω₀ hω₀
  have hdiff_eq : TauCeti.Divisor.different k F hE = TauCeti.Divisor.tameDifferent k F hE :=
    ((TauCeti.Divisor.tameDifferent_eq_different_iff k F hE).mpr
      (isTame_fixedField_of_involution hF σ hσ2 hσne)).symm
  have hK :
      TauCeti.weilDifferentialDivisor hF TauCeti.isIntegrallyClosedIn_of_isAlgClosed ωF.property
          hωF_ne =
        TauCeti.Divisor.conorm k F
          (TauCeti.weilDifferentialDivisor hE hexE ω₀.property (Subtype.coe_ne_coe.mpr hω₀)) +
        TauCeti.Divisor.tameDifferent k F hE := by
    rw [TauCeti.weilDifferentialDivisor_congr hF hexF rfl ωF.property hωF_ne
      (TauCeti.weilDifferentialCotrace k F hE hF ω₀).property
      (Subtype.coe_ne_coe.mpr ((TauCeti.weilDifferentialCotrace_eq_zero_iff hE hF).not.mpr hω₀)),
      hK_raw, hdiff_eq]
  rw [mem_ramifiedPlaces_iff] at hP
  refine ⟨(TauCeti.weilDifferentialDivisor hE hexE ω₀.property
    (Subtype.coe_ne_coe.mpr hω₀)).coeff (P.restrict k _), ?_⟩
  rw [hK, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_add, TauCeti.Divisor.coeff_conorm,
    TauCeti.Divisor.coeff_tameDifferent, hP]
  omega

private lemma coeff_alCotraceDiv_of_ramified {N d : ℕ} [NeZero N] (hsq : Squarefree N)
    (hd : d ∥ N) (hd1 : d ≠ 1) [Finite (Subgroup.zpowers (alComap hd))]
    (ω₀ : ↥(TauCeti.weilDifferentialSpace ℂ
      (IntermediateField.fixedField (Subgroup.zpowers (alComap hd)))))
    (hω₀ : ω₀ ≠ 0) {P : TauCeti.Place ℂ (MeromorphicFunction (X0 N))}
    (hP : P ∈ ramifiedPlaces (alComap hd) (alComap_involutive hd)
      (isFunctionField_X0 N)) :
    ∃ m : ℤ, (alCotraceDiv hd ω₀ hω₀).coeff P = 2 * m + 1 :=
  exists_coeff_weilDifferentialDivisor_cotrace_eq_two_mul_add_one (isFunctionField_X0 N)
    (alComap hd) (alComap_involutive hd) (alComap_ne_refl hsq hd hd1) ω₀ hω₀ hP

private lemma exists_canonical_unit_abstract {F : Type*} [Field F] [Algebra ℂ F]
    (hF : TauCeti.IsFunctionField ℂ F) (σ : F ≃ₐ[ℂ] F) (hσ2 : ∀ x, σ (σ x) = x)
    [Finite (Subgroup.zpowers σ)]
    (ω₀ : ↥(TauCeti.weilDifferentialSpace ℂ (IntermediateField.fixedField (Subgroup.zpowers σ))))
    (hω₀ : ω₀ ≠ 0) {j : F} (hj : Transcendental ℂ j)
    [Algebra.IsSeparable ℂ⟮j⟯ F] [Algebra.IsSeparable ℂ⟮σ j⟯ F]
    (D_dt : TauCeti.Divisor ℂ F)
    (hdiv_dt :
      TauCeti.weilDifferentialDivisor hF TauCeti.isIntegrallyClosedIn_of_isAlgClosed
          (TauCeti.weilDifferentialOfSeparating hF hj).property
          (Subtype.coe_ne_coe.mpr (TauCeti.weilDifferentialOfSeparating_ne_zero hF hj)) =
        D_dt) :
    let hE := fixedField_of_involution hF σ hσ2
    let _ := isSeparable_fixedField_of_involution σ hσ2
    let ωF := TauCeti.weilDifferentialCotrace ℂ F hE hF ω₀
    let hωF_ne : (ωF : Module.Dual ℂ ↥(TauCeti.repartitionSpace ℂ F)) ≠ 0 :=
      Subtype.coe_ne_coe.mpr ((TauCeti.weilDifferentialCotrace_eq_zero_iff hE hF).not.mpr hω₀)
    ∃ u₀ : Fˣ,
      TauCeti.weilDifferentialDivisor hF TauCeti.isIntegrallyClosedIn_of_isAlgClosed
          ωF.property hωF_ne =
        TauCeti.Divisor.principal hF u₀ + D_dt ∧
        σ (u₀ : F) * TauCeti.derivativeOfSeparating hj (σ j) = (u₀ : F) := by
  intro hE _ ωF hωF_ne
  have hex : IsIntegrallyClosedIn ℂ F := TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  let ω_dt := TauCeti.weilDifferentialOfSeparating hF hj
  have hω_dt_ne : (ω_dt : Module.Dual ℂ ↥(TauCeti.repartitionSpace ℂ F)) ≠ 0 :=
    Subtype.coe_ne_coe.mpr (TauCeti.weilDifferentialOfSeparating_ne_zero hF hj)
  obtain ⟨u₀_val, hu₀_eq⟩ :=
      TauCeti.exists_repartitionDualMul_eq hF hex ω_dt.property hω_dt_ne ωF.property
  have hu₀_ne : u₀_val ≠ 0 := by
    rintro rfl
    rw [map_zero, LinearMap.zero_apply] at hu₀_eq
    exact hωF_ne hu₀_eq.symm
  let u₀ : Fˣ := Units.mk0 u₀_val hu₀_ne
  have hu₀_eq' : TauCeti.repartitionDualMul hF (u₀ : F) ω_dt.val = ωF.val := hu₀_eq
  refine ⟨u₀, ?_, ?_⟩
  · have hdiv_mul :=
      TauCeti.weilDifferentialDivisor_repartitionDualMul hF hex ω_dt.property hω_dt_ne u₀
    have hcongr := TauCeti.weilDifferentialDivisor_congr hF hex hu₀_eq'.symm
      ωF.property hωF_ne (TauCeti.repartitionDualMul_mem_weilDifferentialSpace hF
          (u₀ : F) ω_dt.property)
      (TauCeti.repartitionDualMul_ne_zero hF u₀.ne_zero hω_dt_ne)
    exact hcongr.trans (hdiv_mul.trans (congrArg (TauCeti.Divisor.principal hF u₀ + ·) hdiv_dt))
  · let _ := TauCeti.weilDifferentialSpaceModule hF
    have hσj : Transcendental ℂ (σ j) := (TauCeti.transcendental_algHom_iff σ σ.injective).mpr hj
    have hωF_eq_mul : ωF = TauCeti.weilDifferentialSpaceMul hF (u₀ : F) ω_dt :=
      Subtype.ext (by rw [TauCeti.coe_weilDifferentialSpaceMul_apply, hu₀_eq'])
    have hωF_fix :
        TauCeti.weilDifferentialRepresentation ℂ ℂ F σ ωF = ωF :=
      weilDifferentialRepresentation_weilDifferentialCotrace_fixedField hF σ hσ2 ω₀
    have hω_dt_fix :
        TauCeti.weilDifferentialRepresentation ℂ ℂ F σ ω_dt =
          TauCeti.weilDifferentialSpaceMul hF (TauCeti.derivativeOfSeparating hj (σ j)) ω_dt := by
      rw [show ω_dt = TauCeti.weilDifferentialOfSeparating hF hj from rfl,
        TauCeti.weilDifferentialRepresentation_weilDifferentialOfSeparating hF σ hj,
        TauCeti.weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul hF hex hj hσj]
      exact Subtype.ext (by
        rw [TauCeti.coe_weilDifferentialSpaceModule_smul,
          TauCeti.coe_weilDifferentialSpaceMul_apply])
    have hmul_eq : TauCeti.weilDifferentialSpaceMul hF (u₀ : F) ω_dt =
        TauCeti.weilDifferentialSpaceMul hF
          (σ (u₀ : F) * TauCeti.derivativeOfSeparating hj (σ j)) ω_dt := by
      calc TauCeti.weilDifferentialSpaceMul hF (u₀ : F) ω_dt
          = ωF := hωF_eq_mul.symm
        _ = TauCeti.weilDifferentialRepresentation ℂ ℂ F σ ωF := hωF_fix.symm
        _ = TauCeti.weilDifferentialRepresentation ℂ ℂ F σ
              (TauCeti.weilDifferentialSpaceMul hF (u₀ : F) ω_dt) := by rw [hωF_eq_mul]
        _ = TauCeti.weilDifferentialSpaceMul hF (σ (u₀ : F))
              (TauCeti.weilDifferentialRepresentation ℂ ℂ F σ ω_dt) :=
            TauCeti.weilDifferentialRepresentation_weilDifferentialSpaceMul σ hF (u₀ : F) ω_dt
        _ = TauCeti.weilDifferentialSpaceMul hF (σ (u₀ : F))
              (TauCeti.weilDifferentialSpaceMul hF
                (TauCeti.derivativeOfSeparating hj (σ j)) ω_dt) := by rw [hω_dt_fix]
        _ = TauCeti.weilDifferentialSpaceMul hF
              (σ (u₀ : F) * TauCeti.derivativeOfSeparating hj (σ j)) ω_dt := by
            rw [map_mul, mul_apply_eq_comp]
    have hdual_eq := congrArg Subtype.val hmul_eq
    simp only [TauCeti.coe_weilDifferentialSpaceMul_apply,
      ← TauCeti.repartitionDualMulRight_apply] at hdual_eq
    exact (TauCeti.repartitionDualMulRight_injective hF hω_dt_ne hdual_eq).symm

private lemma exists_canonical_unit_of_weilDifferential {N d : ℕ} [NeZero N] (hd : d ∥ N)
    [Finite (Subgroup.zpowers (alComap hd))]
    (ω₀ : ↥(TauCeti.weilDifferentialSpace ℂ
      (IntermediateField.fixedField (Subgroup.zpowers (alComap hd)))))
    (hω₀ : ω₀ ≠ 0) :
    ∃ u₀ : (MeromorphicFunction (X0 N))ˣ,
      alCotraceDiv hd ω₀ hω₀ =
          TauCeti.Divisor.principal (isFunctionField_X0 N) u₀ + cuspDivisorX0 N 1 ∧
        alComap hd (u₀ : MeromorphicFunction (X0 N)) * alJDeriv hd =
          (u₀ : MeromorphicFunction (X0 N)) := by
  have := isSeparable_adjoin_jFuncX0 N
  have := isSeparable_adjoin_alComap_jFuncX0 hd
  have hdiv_dt :
      TauCeti.weilDifferentialDivisor (isFunctionField_X0 N)
          TauCeti.isIntegrallyClosedIn_of_isAlgClosed
          (TauCeti.weilDifferentialOfSeparating (isFunctionField_X0 N)
            (transcendental_jFuncX0 N)).property
          (Subtype.coe_ne_coe.mpr (TauCeti.weilDifferentialOfSeparating_ne_zero
            (isFunctionField_X0 N) (transcendental_jFuncX0 N))) =
        cuspDivisorX0 N 1 := by
    rw [cuspDivisorX0_one N]
    exact TauCeti.weilDifferentialDivisor_congr (isFunctionField_X0 N) _
      (congrArg Subtype.val (weilDifferentialOfSeparating_jFuncX0_eq_cotrace N)) _ _ _ _
  exact exists_canonical_unit_abstract (isFunctionField_X0 N) (alComap hd) (alComap_involutive hd)
    ω₀ hω₀ (transcendental_jFuncX0 N) (cuspDivisorX0 N 1) hdiv_dt

private lemma trace_alOperator_eq_riemannRochInvolution {N d : ℕ} [NeZero N] (hd : d ∥ N)
    (k : ℕ) (u₀ : (MeromorphicFunction (X0 N))ˣ)
    (hu₀_σ :
      alComap hd (u₀ : MeromorphicFunction (X0 N)) * alJDeriv hd =
        (u₀ : MeromorphicFunction (X0 N)))
    (hD'_inv :
      Finsupp.domCongr (TauCeti.Place.mapEquiv (alComap hd))
          (cuspDivisorX0 N k -
            TauCeti.Divisor.principal (isFunctionField_X0 N) (u₀ ^ (-(k : ℤ)))) =
        cuspDivisorX0 N k -
          TauCeti.Divisor.principal (isFunctionField_X0 N) (u₀ ^ (-(k : ℤ)))) :
    LinearMap.trace ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
          (2 * (k : ℤ)))
        (hd.normalizedAtkinLehnerOperatorCusp (2 * (k : ℤ))) =
      LinearMap.trace ℂ
        (TauCeti.riemannRochSpace
          (cuspDivisorX0 N k -
            TauCeti.Divisor.principal (isFunctionField_X0 N) (u₀ ^ (-(k : ℤ)))))
        (riemannRochInvolution (alComap hd)
          (cuspDivisorX0 N k -
            TauCeti.Divisor.principal (isFunctionField_X0 N) (u₀ ^ (-(k : ℤ))))
          hD'_inv) := by
  have hF := isFunctionField_X0 N
  let v := u₀ ^ (-(k : ℤ))
  let D'_k := cuspDivisorX0 N k - TauCeti.Divisor.principal hF v
  let e := (cuspFormEquivRiemannRochSpace N k).trans
    (TauCeti.riemannRochSpaceEquivSubPrincipal hF v (cuspDivisorX0 N k))
  have hconj : e.conj (hd.normalizedAtkinLehnerOperatorCusp (2 * (k : ℤ))) =
      riemannRochInvolution (alComap hd) D'_k hD'_inv := by
    refine LinearMap.ext fun g' ↦ Subtype.ext ?_
    obtain ⟨f, rfl⟩ := e.surjective g'
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    rw [riemannRochInvolution_apply]
    simp only [e, LinearEquiv.trans_apply, TauCeti.riemannRochSpaceEquivSubPrincipal_apply]
    rw [mul_comm (v : MeromorphicFunction (X0 N)),
      mul_comm (v : MeromorphicFunction (X0 N))]
    have hcusp : (cuspFormEquivRiemannRochSpace N k
        (hd.normalizedAtkinLehnerOperatorCusp (2 * (k : ℤ)) f) : MeromorphicFunction (X0 N)) =
        alComap hd (cuspFormEquivRiemannRochSpace N k f : MeromorphicFunction (X0 N)) *
          alJDeriv hd ^ k :=
      cuspForm_alOperator_meromorphic_eq hd k f
    rw [hcusp, map_mul, mul_assoc]
    congr 1
    have hv_eq : (v : MeromorphicFunction (X0 N)) =
        ((u₀ : MeromorphicFunction (X0 N))⁻¹) ^ k := by simp [v, zpow_neg, zpow_natCast]
    have hhu : alJDeriv hd * (u₀ : MeromorphicFunction (X0 N))⁻¹ =
        (alComap hd (u₀ : MeromorphicFunction (X0 N)))⁻¹ := by
      have hh_ne : alJDeriv hd ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hu₀_σ; exact u₀.ne_zero hu₀_σ.symm
      nth_rw 1 [← hu₀_σ]
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hh_ne, one_mul]
    rw [hv_eq, ← mul_pow, hhu, map_pow, map_inv₀]
  rw [← LinearMap.trace_conj' _ e, hconj]

private abbrev alTraceFormula (N d k : ℕ) : ℚ :=
  ((-1 : ℚ) ^ k / 2) *
      (if 2 ∣ N / d then
        TauCeti.hurwitzClassNumber (4 * d) + 2 * TauCeti.hurwitzClassNumber d
      else TauCeti.hurwitzClassNumber (4 * d)) *
      (∏ p ∈ (N / d).primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ))) -
    (if d = 2 then
      TauCeti.hurwitzClassNumber 4 * ((-1 : ℚ) ^ ((k - 1) / 2)) *
        (∏ p ∈ (N / d).primeFactors, (1 + (ZMod.χ₄ (p : ZMod 4) : ℚ)))
    else 0) -
    (if d = 3 then
      TauCeti.hurwitzClassNumber 3 *
        ((-1 : ℚ) ^ ((k - 1) / 3) * (if k % 3 = 2 then 2 else 1)) *
        (∏ p ∈ (N / d).primeFactors, (1 + (legendreSym 3 (p : ℤ) : ℚ)))
    else 0) +
    (if k = 1 then 1 else 0)

private lemma trace_alOperator_of_k_one {N d : ℕ} [NeZero N] (hsq : Squarefree N) (hd : d ∥ N)
    (hd1 : d ≠ 1) [Finite (Subgroup.zpowers (alComap hd))]
    (ω₀ : ↥(TauCeti.weilDifferentialSpace ℂ
      (IntermediateField.fixedField (Subgroup.zpowers (alComap hd)))))
    (hω₀ : ω₀ ≠ 0) (u₀ : (MeromorphicFunction (X0 N))ˣ)
    (hKF_eq :
      alCotraceDiv hd ω₀ hω₀ =
        TauCeti.Divisor.principal (isFunctionField_X0 N) u₀ + cuspDivisorX0 N 1)
    (hu₀_σ :
      alComap hd (u₀ : MeromorphicFunction (X0 N)) * alJDeriv hd =
        (u₀ : MeromorphicFunction (X0 N))) :
    LinearMap.trace ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
          (2 * ((1 : ℕ) : ℤ)))
        (hd.normalizedAtkinLehnerOperatorCusp (2 * ((1 : ℕ) : ℤ))) =
      (alTraceFormula N d 1 : ℂ) := by
  have hF := isFunctionField_X0 N
  have hσ2 := alComap_involutive hd
  let K_F := alCotraceDiv hd ω₀ hω₀
  have hKF_inv : Finsupp.domCongr (TauCeti.Place.mapEquiv (alComap hd)) K_F = K_F :=
    domCongr_alCotraceDiv hsq hd hd1 ω₀ hω₀
  let D'_1 := cuspDivisorX0 N 1 - TauCeti.Divisor.principal hF (u₀ ^ (-((1 : ℕ) : ℤ)))
  have hD1_eq : D'_1 = K_F := by
    dsimp only [D'_1, K_F]
    rw [Nat.cast_one, TauCeti.Divisor.principal_zpow, neg_zsmul, one_zsmul, sub_neg_eq_add,
      hKF_eq, add_comm]
  have hD1_inv : Finsupp.domCongr (TauCeti.Place.mapEquiv (alComap hd)) D'_1 = D'_1 := by
    rw [hD1_eq]; exact hKF_inv
  have htr1 := trace_alOperator_eq_riemannRochInvolution hd 1 u₀ hu₀_σ hD1_inv
  have hcongr := trace_riemannRochInvolution_congr (alComap hd) hD1_eq hD1_inv hKF_inv
  have hcotr := trace_riemannRochInvolution_alCotraceDiv hsq hd hd1 ω₀ hω₀
  have hfin_fix : Finite { x : X0 N // atkinLehnerBiholomorph hd x = x } :=
    finite_fixedPoints_atkinLehnerBiholomorph hsq hd hd1
  let _ : Fintype { x : X0 N // atkinLehnerBiholomorph hd x = x } := Fintype.ofFinite _
  let fixEquiv := fixedPointEquivRamifiedPlaces hsq hd hd1
  have hcard_eq : (ramifiedPlaces (alComap hd) hσ2 hF).card =
      Fintype.card { x : X0 N // atkinLehnerBiholomorph hd x = x } := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr fixEquiv.symm
  have hsum_q :
      (1 : ℚ) - (2 : ℚ)⁻¹ * ((ramifiedPlaces (alComap hd) hσ2 hF).card : ℚ) =
        (1 / 2 : ℚ) *
            ∑ᶠ x : { x : X0 N // atkinLehnerBiholomorph hd x = x },
              (-1 : ℚ) ^ (1 +
                (if interiorStabOrder N x.val = 2 then 1 / 2 else 0) +
                (if interiorStabOrder N x.val = 3 then 2 * 1 / 3 else 0)) + 1 := by
    rw [finsum_eq_sum_of_fintype, hcard_eq]
    norm_num [show (1 / 2 : ℕ) = 0 from rfl, show (2 * 1 / 3 : ℕ) = 0 from rfl]
    ring
  rw [sum_fixedPoints_atkinLehnerBiholomorph hsq hd hd1 (le_refl 1)] at hsum_q
  have hcast_eq :
      (1 : ℂ) - (2 : ℂ)⁻¹ * ((ramifiedPlaces (alComap hd) hσ2 hF).card : ℂ) =
        (((1 : ℚ) - (2 : ℚ)⁻¹ * ((ramifiedPlaces (alComap hd) hσ2 hF).card : ℚ) :
          ℚ) : ℂ) := by push_cast; rfl
  change _ = _ at htr1
  rw [htr1, hcongr, hcotr, hcast_eq, hsum_q]
  dsimp only [alTraceFormula]
  simp only [↓reduceIte]

private lemma trace_alOperator_of_high_weight {N d k : ℕ} [NeZero N] (hsq : Squarefree N)
    (hd : d ∥ N) (hd1 : d ≠ 1) (hk : 2 ≤ k) [Finite (Subgroup.zpowers (alComap hd))]
    (ω₀ : ↥(TauCeti.weilDifferentialSpace ℂ
      (IntermediateField.fixedField (Subgroup.zpowers (alComap hd)))))
    (hω₀ : ω₀ ≠ 0) (u₀ : (MeromorphicFunction (X0 N))ˣ)
    (hKF_eq :
      alCotraceDiv hd ω₀ hω₀ =
        TauCeti.Divisor.principal (isFunctionField_X0 N) u₀ + cuspDivisorX0 N 1)
    (hu₀_σ :
      alComap hd (u₀ : MeromorphicFunction (X0 N)) * alJDeriv hd =
        (u₀ : MeromorphicFunction (X0 N))) :
    LinearMap.trace ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
          (2 * (k : ℤ)))
        (hd.normalizedAtkinLehnerOperatorCusp (2 * (k : ℤ))) =
      (alTraceFormula N d k : ℂ) := by
  classical
  have hF := isFunctionField_X0 N
  have hσ2 := alComap_involutive hd
  have hσne := alComap_ne_refl hsq hd hd1
  let K_F := alCotraceDiv hd ω₀ hω₀
  have hKF_inv : Finsupp.domCongr (TauCeti.Place.mapEquiv (alComap hd)) K_F = K_F :=
    domCongr_alCotraceDiv hsq hd hd1 ω₀ hω₀
  let v := u₀ ^ (-(k : ℤ))
  let D'_k := cuspDivisorX0 N k - TauCeti.Divisor.principal hF v
  have hD'_eq : D'_k = (k : ℤ) • K_F + tailDivisor N k := by
    dsimp only [D'_k, K_F, v]
    rw [TauCeti.Divisor.principal_zpow, neg_zsmul, sub_neg_eq_add, hKF_eq, smul_add, tailDivisor]
    abel
  have hD'_inv : Finsupp.domCongr (TauCeti.Place.mapEquiv (alComap hd)) D'_k = D'_k := by
    rw [hD'_eq, map_add, map_zsmul, hKF_inv, domCongr_tailDivisor hd k]
  have htr_eq := trace_alOperator_eq_riemannRochInvolution hd k u₀ hu₀_σ hD'_inv
  have hdeg : 2 * (TauCeti.genus ℂ (MeromorphicFunction (X0 N)) : ℤ) - 1 ≤
      TauCeti.Divisor.degree D'_k := by
    dsimp only [D'_k]
    rw [TauCeti.Divisor.degree_sub, TauCeti.Divisor.degree_principal hF v, sub_zero]
    exact two_mul_genus_sub_one_le_degree_cuspDivisorX0 N k hk
  have htr_high := trace_riemannRochInvolution_of_highDegree
    hF (alComap hd) hσ2 hσne D'_k hD'_inv hdeg
  have hfin_fix : Finite { x : X0 N // atkinLehnerBiholomorph hd x = x } :=
    finite_fixedPoints_atkinLehnerBiholomorph hsq hd hd1
  let _ : Fintype { x : X0 N // atkinLehnerBiholomorph hd x = x } := Fintype.ofFinite _
  let fixEquiv := fixedPointEquivRamifiedPlaces hsq hd hd1
  have hterm_eq : ∀ x : { x : X0 N // atkinLehnerBiholomorph hd x = x },
      (-1 : ℂ) ^ (D'_k.coeff (fixEquiv x).val) =
        (((-1 : ℚ) ^ (k +
          (if interiorStabOrder N x.val = 2 then k / 2 else 0) +
          (if interiorStabOrder N x.val = 3 then 2 * k / 3 else 0)) : ℚ) : ℂ) := by
    intro x
    have hP_ram : (fixEquiv x).val ∈ ramifiedPlaces (alComap hd) hσ2 hF :=
      (fixEquiv x).property
    obtain ⟨m, hKP⟩ := coeff_alCotraceDiv_of_ramified hsq hd hd1 ω₀ hω₀ hP_ram
    have htail : (tailDivisor N k).coeff (fixEquiv x).val =
        (if interiorStabOrder N x.val = 2 then ((k / 2 : ℕ) : ℤ) else 0) +
        (if interiorStabOrder N x.val = 3 then ((2 * k / 3 : ℕ) : ℤ) else 0) := by
      change (tailDivisor N k).coeff (placeEquivX0 N x.val) = _
      rcases x with ⟨x0, hx0⟩
      cases x0 with
      | ofCusp C => exact absurd hx0 (atkinLehnerBiholomorph_ofCusp_ne hsq hd hd1 C)
      | ofQuotient q =>
        induction q using Quotient.inductionOn with
        | h z => rw [tailDivisor_coeff_ofQuotient]
    have hD'_coeff : D'_k.coeff (fixEquiv x).val =
        2 * ((k : ℤ) * m) +
        ((k + (if interiorStabOrder N x.val = 2 then k / 2 else 0) +
          (if interiorStabOrder N x.val = 3 then 2 * k / 3 else 0) : ℕ) : ℤ) := by
      rw [hD'_eq, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_add,
        TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul, hKP, htail]
      push_cast; ring
    rw [hD'_coeff, zpow_add₀ (by norm_num), zpow_mul,
      show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow, one_mul, zpow_natCast]
    push_cast; rfl
  have hsum_ram : (2 : ℂ)⁻¹ *
      ∑ P ∈ ramifiedPlaces (alComap hd) hσ2 hF, (-1 : ℂ) ^ D'_k.coeff P =
      (((1 / 2 : ℚ) * ∑ᶠ x : { x : X0 N // atkinLehnerBiholomorph hd x = x },
        (-1 : ℚ) ^ (k +
          (if interiorStabOrder N x.val = 2 then k / 2 else 0) +
          (if interiorStabOrder N x.val = 3 then 2 * k / 3 else 0)) : ℚ) : ℂ) := by
    have hsum_e :
        ∑ P ∈ ramifiedPlaces (alComap hd) hσ2 hF, (-1 : ℂ) ^ D'_k.coeff P =
          ∑ x : { x : X0 N // atkinLehnerBiholomorph hd x = x },
            (((-1 : ℚ) ^ (k +
              (if interiorStabOrder N x.val = 2 then k / 2 else 0) +
              (if interiorStabOrder N x.val = 3 then 2 * k / 3 else 0)) : ℚ) : ℂ) := by
      rw [← Finset.sum_coe_sort (ramifiedPlaces (alComap hd) hσ2 hF)]
      exact (Fintype.sum_equiv fixEquiv _ _ fun x ↦ (hterm_eq x).symm).symm
    rw [hsum_e, finsum_eq_sum_of_fintype]
    push_cast; rw [one_div]
  have hk1 : k ≠ 1 := by omega
  have hsum_locus := congrArg (Rat.cast (K := ℂ))
    (sum_fixedPoints_atkinLehnerBiholomorph hsq hd hd1 (by omega : 1 ≤ k))
  change _ = _ at htr_eq
  rw [htr_eq, htr_high, hsum_ram, hsum_locus]
  dsimp only [alTraceFormula]
  simp only [hk1, ↓reduceIte, add_zero]

/-- **Yamauchi–Skoruppa–Zagier Atkin–Lehner Trace Formula** proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): for every squarefree level $N \ge 1$, exact divisor
$d \parallel N$ with $d \neq 1$, and $k \ge 1$, the trace of the normalized Atkin–Lehner involution
$\mathcal{W}_d$ on $S_{2k}(\Gamma_0(N))$ equals the Hurwitz class number and quadratic character
sum. -/
theorem trace_normalizedAtkinLehnerOperatorCusp_of_squarefree_core
    {N d : ℕ} [NeZero N] (hsq : Squarefree N) (hd : d ∥ N) (hd1 : d ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    LinearMap.trace ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
          (2 * (k : ℤ)))
        (hd.normalizedAtkinLehnerOperatorCusp (2 * (k : ℤ))) =
      (((((-1 : ℚ) ^ k / 2) *
          (if 2 ∣ N / d then
            TauCeti.hurwitzClassNumber (4 * d) + 2 * TauCeti.hurwitzClassNumber d
          else TauCeti.hurwitzClassNumber (4 * d)) *
          (∏ p ∈ (N / d).primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ))) -
        (if d = 2 then
          TauCeti.hurwitzClassNumber 4 * ((-1 : ℚ) ^ ((k - 1) / 2)) *
            (∏ p ∈ (N / d).primeFactors, (1 + (ZMod.χ₄ (p : ZMod 4) : ℚ)))
        else 0) -
        (if d = 3 then
          TauCeti.hurwitzClassNumber 3 *
            ((-1 : ℚ) ^ ((k - 1) / 3) * (if k % 3 = 2 then 2 else 1)) *
            (∏ p ∈ (N / d).primeFactors, (1 + (legendreSym 3 (p : ℤ) : ℚ)))
        else 0) +
        (if k = 1 then 1 else 0)) : ℚ) : ℂ) := by
  have hF := isFunctionField_X0 N
  have : Finite (Subgroup.zpowers (alComap hd)) :=
    finite_zpowers_of_involution (alComap hd) (alComap_involutive hd)
  have hE := fixedField_of_involution hF (alComap hd)
    (alComap_involutive hd)
  obtain ⟨ω₀_val, hω₀_mem, hω₀_ne⟩ :=
    (Submodule.ne_bot_iff _).mp (TauCeti.weilDifferentialSpace_ne_bot hE)
  let ω₀ : ↥(TauCeti.weilDifferentialSpace ℂ
      (IntermediateField.fixedField (Subgroup.zpowers (alComap hd)))) := ⟨ω₀_val, hω₀_mem⟩
  have hω₀ : ω₀ ≠ 0 := mt (congrArg Subtype.val) hω₀_ne
  obtain ⟨u₀, hKF_eq, hu₀_σ⟩ := exists_canonical_unit_of_weilDifferential hd ω₀ hω₀
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact trace_alOperator_of_k_one hsq hd hd1 ω₀ hω₀ u₀ hKF_eq hu₀_σ
  · exact trace_alOperator_of_high_weight hsq hd hd1 hk2 ω₀ hω₀ u₀ hKF_eq hu₀_σ

/-! ### 4. Concrete Non-Degenerate Trace Witnesses -/

/- Non-degenerate weight-`2`, level-`11` witness:
`Tr(W₁₁ | S₂(Γ₀(11))) = -1`. -/
example :
    LinearMap.trace ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 11).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
        ((TauCeti.Nat.isExactDivisor_self (by decide) : 11 ∥ 11).normalizedAtkinLehnerOperatorCusp
          2) =
      (-1 : ℂ) := by
  have hd : 11 ∥ 11 := TauCeti.Nat.isExactDivisor_self (by decide)
  have hsq : Squarefree 11 := (Nat.prime_iff.mp (by decide)).squarefree
  have h44 : TauCeti.hurwitzClassNumber 44 = 4 := by decide +kernel
  have h := trace_normalizedAtkinLehnerOperatorCusp_of_squarefree_core hsq hd (by decide) (k := 1)
    (le_refl 1)
  simp only [h44, Nat.div_self (by decide : 0 < 11), Nat.primeFactors_one, Finset.erase_empty,
    Finset.prod_empty, mul_one, ↓reduceIte] at h
  norm_num at h
  exact h

/- Non-degenerate weight-`8`, level-`2` witness (`k = 4 ≥ 2`, `d = 2`):
`Tr(W₂ | S₈(Γ₀(2))) = 1`. -/
example :
    LinearMap.trace ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 2).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 8)
        ((TauCeti.Nat.isExactDivisor_self (by decide) : 2 ∥ 2).normalizedAtkinLehnerOperatorCusp
          8) =
      (1 : ℂ) := by
  have hd : 2 ∥ 2 := TauCeti.Nat.isExactDivisor_self (by decide)
  have hsq : Squarefree 2 := (Nat.prime_iff.mp (by decide)).squarefree
  have h := trace_normalizedAtkinLehnerOperatorCusp_of_squarefree_core hsq hd (by decide) (k := 4)
    (by decide)
  have h8 : TauCeti.hurwitzClassNumber (4 * 2) = 1 := TauCeti.hurwitzClassNumber_eight
  simp only [h8, TauCeti.hurwitzClassNumber_four,
    Nat.div_self (by decide : 0 < 2), Nat.primeFactors_one, Finset.erase_empty, Finset.prod_empty,
    mul_one, ↓reduceIte, Nat.cast_ofNat] at h
  norm_num at h
  exact h

end PaperLib.ModularForm
