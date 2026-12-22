/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.PolydiscModel
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
import PaperLib.Analysis.SeveralComplexVariables.Polarization
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Integral.Torus.Basic

/-!
# Knese's Sum-of-Squares Theorem and Finite-Dimensional Realization for Rational Inner Functions

Establishes Knese's Theorem 2.9 (*Publicacions Matemàtiques* 55(2) (2011), 343--357) for rational
inner functions on `polydisc d` admitting an Agler decomposition, together with finite-dimensional
unitary realization without state-space enlargement, under standard Lean axioms.

## Main declarations

* `OperatorDilation.PolydiscAglerDecomp.nonempty_polydiscUnitaryRealization_of_finiteDimensional`
* `OperatorDilation.exists_finiteDimensional_polydiscAglerDecomp_of_sum_of_squares`
* `OperatorDilation.PolydiscAglerDecomp.exists_sum_of_squares_of_rationalInner`
* `PolydiscAglerDecomp.exists_finiteDimensional_unitaryRealization_of_rationalInner`
* `OperatorDilation.coord_exists_sum_of_squares_and_unitaryRealization`
* `OperatorDilation.const_one_exists_sum_of_squares_and_zeroDimensional_unitaryRealization`

## References

* Jim Agler, Connor Evans, Zinaida Lykova, N. J. Young, *Boundary behavior of functions in the
  Schur-Agler class of the polydisc*, arXiv:2508.13742 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology ContinuousLinearMap
open scoped ComplexConjugate InnerProduct InnerProductSpace

namespace OperatorDilation

universe u

/-! ### Section 1: Finite-Dimensional Unitary Realization Without Enlargement -/

private lemma exists_colligationCLM_eq' {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] (V : WithLp 2 (ℂ × L) →L[ℂ] WithLp 2 (ℂ × L)) :
    ∃ (a : ℂ) (β γ : L) (D : L →L[ℂ] L), colligationCLM a β γ D = V := by
  let inl₂ : L →L[ℂ] WithLp 2 (ℂ × L) := LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (0, x)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (add_zero 0).symm rfl)
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (smul_zero _).symm rfl) }
    1 fun x ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 ((0 : ℂ), x))
      change ‖WithLp.toLp 2 ((0 : ℂ), x)‖ ^ 2 = ‖(0 : ℂ)‖ ^ 2 + ‖x‖ ^ 2 at h
      dsimp; rw [h, norm_zero, zero_pow two_ne_zero, zero_add, one_mul]
  let fstL : WithLp 2 (ℂ × L) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun p ↦ p.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun p ↦ by
      change ‖p.fst‖ ≤ 1 * ‖p‖; rw [one_mul]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        have h := WithLp.prod_norm_sq_eq_of_L2 p; linarith [sq_nonneg ‖p.snd‖]
  let sndL : WithLp 2 (ℂ × L) →L[ℂ] L := LinearMap.mkContinuous
    { toFun := fun p ↦ p.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun p ↦ by
      change ‖p.snd‖ ≤ 1 * ‖p‖; rw [one_mul]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        have h := WithLp.prod_norm_sq_eq_of_L2 p; linarith [sq_nonneg ‖p.fst‖]
  let e₀ : WithLp 2 (ℂ × L) := WithLp.toLp 2 (1, 0)
  let β : L := (InnerProductSpace.toDual ℂ L).symm (fstL.comp (V.comp inl₂))
  refine ⟨(V e₀).fst, β, (V e₀).snd, sndL.comp (V.comp inl₂), ?_⟩
  ext p
  have hp : p = p.fst • e₀ + inl₂ p.snd := WithLp.ofLp_injective 2 <|
    Prod.ext (by change p.fst = p.fst * 1 + 0; ring)
      (by change p.snd = p.fst • (0 : L) + p.snd; simp)
  have hβ (x : L) : ⟪β, x⟫_ℂ = (V (inl₂ x)).fst := by
    change InnerProductSpace.toDual ℂ L β x = _; rw [LinearIsometryEquiv.apply_symm_apply]; rfl
  conv_rhs => rw [hp, map_add, map_smul]
  exact WithLp.ofLp_injective 2 <| Prod.ext
    (by change (V e₀).fst * p.fst + ⟪β, p.snd⟫_ℂ = p.fst * (V e₀).fst + (V (inl₂ p.snd)).fst
        rw [hβ, mul_comm]) rfl

private lemma lurking_inner_eq' {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type u}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (m : PolydiscAglerDecomp φ L) (p q : polydisc d) :
    ⟪WithLp.toLp 2 ((1 : ℂ), aglerTupleOp m.decomp.P p.val (m.v p.val)),
      WithLp.toLp 2 ((1 : ℂ), aglerTupleOp m.decomp.P q.val (m.v q.val))⟫_ℂ =
    ⟪WithLp.toLp 2 (φ p.val, m.v p.val), WithLp.toLp 2 (φ q.val, m.v q.val)⟫_ℂ := by
  simp only [WithLp.prod_inner_apply, RCLike.inner_apply, map_one, mul_one]
  change 1 + ⟪aglerTupleOp m.decomp.P p.val (m.v p.val),
      aglerTupleOp m.decomp.P q.val (m.v q.val)⟫_ℂ =
    φ q.val * (starRingEnd ℂ) (φ p.val) + ⟪m.v p.val, m.v q.val⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, mul_comm (φ q.val)]
  have hid := m.model_eq p.val p.property q.val q.property
  change 1 - (starRingEnd ℂ) (φ p.val) * φ q.val =
    ⟪m.v p.val, m.v q.val -
      ((aglerTupleOp m.decomp.P p.val)†) (aglerTupleOp m.decomp.P q.val (m.v q.val))⟫_ℂ
      at hid
  rw [inner_sub_right] at hid; linear_combination hid

private def lurkingEquivRange {ι K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ξ η : ι → K) (hinner : ∀ i j, ⟪ξ i, ξ j⟫_ℂ = ⟪η i, η j⟫_ℂ) :
    let F₁ : (ι →₀ ℂ) →ₗ[ℂ] K := Finsupp.linearCombination ℂ ξ
    let F₂ : (ι →₀ ℂ) →ₗ[ℂ] K := Finsupp.linearCombination ℂ η
    { U₀ : LinearMap.range F₁ ≃ₗᵢ[ℂ] LinearMap.range F₂ //
      ∀ i : ι, (U₀ ⟨ξ i, ⟨Finsupp.single i 1, by simp [F₁]⟩⟩ : K) = η i } := by
  classical
  intro F₁ F₂
  have hF_norm (c : ι →₀ ℂ) : ‖F₁ c‖ = ‖F₂ c‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      congr 1
      simp only [F₁, F₂, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, hinner]
  let pick : LinearMap.range F₁ → (ι →₀ ℂ) := fun y ↦ (LinearMap.mem_range.mp y.property).choose
  have hpick (y : LinearMap.range F₁) : F₁ (pick y) = y :=
    (LinearMap.mem_range.mp y.property).choose_spec
  have hF₂_eq {c₁ c₂} (eq : F₁ c₁ = F₁ c₂) : F₂ c₁ = F₂ c₂ := sub_eq_zero.mp <| norm_eq_zero.mp <|
    by rw [← map_sub, ← hF_norm, map_sub, eq, sub_self, norm_zero]
  let U₀_isom : LinearMap.range F₁ →ₗᵢ[ℂ] LinearMap.range F₂ :=
    { toFun := fun y ↦ ⟨F₂ (pick y), ⟨pick y, rfl⟩⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| by
        change F₂ (pick (y₁ + y₂)) = F₂ (pick y₁) + F₂ (pick y₂); rw [← map_add]
        exact hF₂_eq (by rw [map_add, hpick, hpick, hpick, Submodule.coe_add])
      map_smul' := fun c y ↦ Subtype.ext <| by
        change F₂ (pick (c • y)) = c • F₂ (pick y); rw [← map_smul]
        exact hF₂_eq (by rw [map_smul, hpick, hpick, Submodule.coe_smul])
      norm_map' := fun y ↦ by change ‖F₂ (pick y)‖ = ‖(y : K)‖; rw [← hF_norm, hpick y] }
  refine ⟨LinearIsometryEquiv.ofSurjective U₀_isom (fun ⟨_, c, hc⟩ ↦
    ⟨⟨F₁ c, ⟨c, rfl⟩⟩, Subtype.ext <| (hF₂_eq (hpick _)).trans hc⟩), fun i ↦
      (hF₂_eq ((hpick _).trans (by simp [F₁] : F₁ (Finsupp.single i 1) = ξ i).symm)).trans
        (by simp [F₂])⟩

/-- **Finite-dimensional unitary realization without state-space enlargement.** Every Agler
decomposition `m : PolydiscAglerDecomp φ L` on a finite-dimensional complex Hilbert space `L`
admits a unitary colligation realization on the **same** space `L`. -/
theorem PolydiscAglerDecomp.nonempty_polydiscUnitaryRealization_of_finiteDimensional
    {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type u}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    [FiniteDimensional ℂ L] (m : PolydiscAglerDecomp φ L) :
    Nonempty (PolydiscUnitaryRealization m) := by
  let K := WithLp 2 (ℂ × L)
  have : FiniteDimensional ℂ K := (WithLp.linearEquiv 2 ℂ (ℂ × L)).symm.finiteDimensional
  let ξ : polydisc d → K := fun p ↦ WithLp.toLp 2 (1, aglerTupleOp m.decomp.P p.val (m.v p.val))
  let η : polydisc d → K := fun p ↦ WithLp.toLp 2 (φ p.val, m.v p.val)
  obtain ⟨U₀, hU₀⟩ := lurkingEquivRange ξ η (lurking_inner_eq' m)
  let S₁ : Submodule ℂ K := LinearMap.range (Finsupp.linearCombination ℂ ξ)
  let S₂ : Submodule ℂ K := LinearMap.range (Finsupp.linearCombination ℂ η)
  have : CompleteSpace S₁ := FiniteDimensional.completeSpace ℂ S₁
  have : CompleteSpace S₂ := FiniteDimensional.completeSpace ℂ S₂
  have horth_dim : Module.finrank ℂ S₁ᗮ = Module.finrank ℂ S₂ᗮ := by
    have hdim_eq : Module.finrank ℂ S₁ = Module.finrank ℂ S₂ := U₀.toLinearEquiv.finrank_eq
    have := S₁.finrank_add_finrank_orthogonal; have := S₂.finrank_add_finrank_orthogonal; omega
  let U₁ : S₁ᗮ ≃ₗᵢ[ℂ] S₂ᗮ := (stdOrthonormalBasis ℂ S₁ᗮ).repr.trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr horth_dim)).trans
      (stdOrthonormalBasis ℂ S₂ᗮ).repr.symm)
  let U : K ≃ₗᵢ[ℂ] K := S₁.orthogonalDecomposition.trans
    ((U₀.withLpProdCongr 2 U₁).trans S₂.orthogonalDecomposition.symm)
  obtain ⟨a, β, γ, D, hcoll⟩ :=
    exists_colligationCLM_eq' U.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨⟨a, β, γ, D, hcoll ▸ U.isometry, hcoll ▸ U.surjective, fun z hz ↦ ?_⟩⟩
  rw [hcoll]; change U (ξ ⟨z, hz⟩) = η ⟨z, hz⟩
  have hmem₁ : ξ ⟨z, hz⟩ ∈ S₁ := ⟨Finsupp.single ⟨z, hz⟩ 1, by simp⟩
  have hdec₁ : S₁.orthogonalDecomposition (ξ ⟨z, hz⟩) =
      WithLp.toLp 2 (⟨ξ ⟨z, hz⟩, hmem₁⟩, (0 : S₁ᗮ)) :=
    S₁.orthogonalDecomposition.symm.injective <|
      (LinearIsometryEquiv.symm_apply_apply _ _).trans (add_zero (ξ ⟨z, hz⟩)).symm
  dsimp only [U, LinearIsometryEquiv.trans_apply]; rw [hdec₁]
  have hpair : (U₀.withLpProdCongr 2 U₁) (WithLp.toLp 2 (⟨ξ ⟨z, hz⟩, hmem₁⟩, (0 : S₁ᗮ))) =
      WithLp.toLp 2 (U₀ ⟨ξ ⟨z, hz⟩, hmem₁⟩, (0 : S₂ᗮ)) :=
    WithLp.ofLp_injective 2 <| Prod.ext rfl (map_zero U₁)
  rw [hpair]; change (U₀ ⟨ξ ⟨z, hz⟩, hmem₁⟩ : K) + (0 : K) = η ⟨z, hz⟩
  rw [add_zero]; exact hU₀ ⟨z, hz⟩

/-! ### Section 2: Polynomial Conjugation, Polarization, and SOS-to-Agler Construction -/

private def conjPoly {d : ℕ} (P : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin d) ℂ :=
  MvPolynomial.map (starRingEnd ℂ) P

private lemma eval_conjPoly {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (z : Fin d → ℂ) :
    MvPolynomial.eval (star z) (conjPoly P) = star (MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [conjPoly]
  | add _ _ ih₁ ih₂ => rw [conjPoly, map_add, map_add, map_add, star_add]; exact congrArg₂ _ ih₁ ih₂
  | mul_X _ _ ih =>
    rw [conjPoly, map_mul, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.eval_X,
      MvPolynomial.eval_X, star_mul', Pi.star_apply]; exact congrArg₂ _ ih rfl

private lemma differentiable_eval_mvPolynomial {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    Differentiable ℂ (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp [differentiable_const]
  | add _ _ ih₁ ih₂ => simpa only [map_add] using ih₁.fun_add ih₂
  | mul_X _ i ih =>
    simpa only [map_mul, MvPolynomial.eval_X] using ih.fun_mul (differentiable_apply i)

private lemma star_mul_self_eq_ofReal_norm_sq (c : ℂ) : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
  rw [star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma differentiable_eq_of_conj_diag_polydisc {d : ℕ}
    {F G : (Fin d → ℂ) × (Fin d → ℂ) → ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hdiag : ∀ z ∈ polydisc d, F (z, star z) = G (z, star z)) :
    ∀ z w : Fin d → ℂ, F (z, w) = G (z, w) := by
  have hconv : Convex ℝ (polydisc d) := by
    rw [show polydisc d = Set.univ.pi fun _ : Fin d ↦ ball (0 : ℂ) 1 by ext; simp [mem_polydisc]]
    exact convex_pi fun _ _ ↦ convex_ball 0 1
  have hpol : EqOn F G (polydisc d ×ˢ Complex.conjDomain (polydisc d)) :=
    Complex.eqOn_of_conj_diag (isOpen_polydisc d) hconv.isPreconnected
      hF.differentiableOn hG.differentiableOn hdiag
  have h_ev : F =ᶠ[𝓝 ((0 : Fin d → ℂ), (0 : Fin d → ℂ))] G :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, ((isOpen_polydisc d).prod
      (Complex.isOpen_conjDomain (isOpen_polydisc d))).mem_nhds
        ⟨zero_mem_polydisc d, by simp [Complex.mem_conjDomain]⟩, hpol⟩
  have hAn : AnalyticOnNhd ℂ (fun r ↦ F r - G r) Set.univ :=
    Complex.analyticOnNhd_of_differentiableOn_prod isOpen_univ (hF.fun_sub hG).differentiableOn
  intro z w
  exact sub_eq_zero.mp (hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    trivial (h_ev.mono fun _ hr ↦ sub_eq_zero.mpr hr) trivial)

/-- Polarizes a polynomial SOS identity from `polydisc d` to all `(z, w) ∈ ℂ^d × ℂ^d`. -/
private lemma sos_polarize_and_extend {d : ℕ} {p q : MvPolynomial (Fin d) ℂ}
    {N : Fin d → ℕ} {A : (j : Fin d) → Fin (N j) → MvPolynomial (Fin d) ℂ}
    (hsos : ∀ z ∈ polydisc d,
      ‖MvPolynomial.eval z q‖ ^ 2 - ‖MvPolynomial.eval z p‖ ^ 2 =
        ∑ j : Fin d, (1 - ‖z j‖ ^ 2) * ∑ k : Fin (N j), ‖MvPolynomial.eval z (A j k)‖ ^ 2) :
    ∀ (z w : Fin d → ℂ),
      MvPolynomial.eval w (conjPoly q) * MvPolynomial.eval z q -
        MvPolynomial.eval w (conjPoly p) * MvPolynomial.eval z p =
      ∑ j : Fin d, (1 - w j * z j) *
        ∑ k : Fin (N j), MvPolynomial.eval w (conjPoly (A j k)) * MvPolynomial.eval z (A j k) := by
  have h1 (P : MvPolynomial (Fin d) ℂ) :
      Differentiable ℂ (fun r : (Fin d → ℂ) × (Fin d → ℂ) ↦ MvPolynomial.eval r.1 P) :=
    (differentiable_eval_mvPolynomial P).comp differentiable_fst
  have h2 (P : MvPolynomial (Fin d) ℂ) :
      Differentiable ℂ (fun r : (Fin d → ℂ) × (Fin d → ℂ) ↦ MvPolynomial.eval r.2 P) :=
    (differentiable_eval_mvPolynomial P).comp differentiable_snd
  have hcoord1 (j : Fin d) : Differentiable ℂ (fun r : (Fin d → ℂ) × (Fin d → ℂ) ↦ r.1 j) :=
    ((ContinuousLinearMap.proj (R := ℂ) j).comp
      (ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin d → ℂ))).differentiable
  have hcoord2 (j : Fin d) : Differentiable ℂ (fun r : (Fin d → ℂ) × (Fin d → ℂ) ↦ r.2 j) :=
    ((ContinuousLinearMap.proj (R := ℂ) j).comp
      (ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin d → ℂ))).differentiable
  refine differentiable_eq_of_conj_diag_polydisc
    (((h2 (conjPoly q)).fun_mul (h1 q)).fun_sub ((h2 (conjPoly p)).fun_mul (h1 p)))
    (Differentiable.fun_sum (u := Finset.univ) fun j _ ↦
      ((differentiable_const (1 : ℂ)).fun_sub ((hcoord2 j).fun_mul (hcoord1 j))).fun_mul
        (Differentiable.fun_sum (u := Finset.univ) fun k _ ↦
          (h2 (conjPoly (A j k))).fun_mul (h1 (A j k))))
    fun z hz ↦ ?_
  simp only [eval_conjPoly, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_pow]
  have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (hsos z hz); push_cast at h; exact h

/-- **Sum-of-squares polynomial decomposition yields a finite-dimensional Agler decomposition and
unitary realization.** -/
theorem exists_finiteDimensional_polydiscAglerDecomp_of_sum_of_squares
    {d : ℕ} {f : (Fin d → ℂ) → ℂ} {p q : MvPolynomial (Fin d) ℂ}
    (hq : ∀ z ∈ polydisc d, MvPolynomial.eval z q ≠ 0)
    (hf : ∀ z ∈ polydisc d, f z = MvPolynomial.eval z p / MvPolynomial.eval z q)
    {N : Fin d → ℕ} {A : (j : Fin d) → Fin (N j) → MvPolynomial (Fin d) ℂ}
    (hsos : ∀ z ∈ polydisc d,
      ‖MvPolynomial.eval z q‖ ^ 2 - ‖MvPolynomial.eval z p‖ ^ 2 =
        ∑ j : Fin d, (1 - ‖z j‖ ^ 2) * ∑ k : Fin (N j), ‖MvPolynomial.eval z (A j k)‖ ^ 2) :
    ∃ m : PolydiscAglerDecomp f (PiLp 2 fun j : Fin d ↦ EuclideanSpace ℂ (Fin (N j))),
      Nonempty (PolydiscUnitaryRealization m) := by
  let H : Fin d → Type := fun j ↦ EuclideanSpace ℂ (Fin (N j))
  let L := PiLp 2 H
  let decomp : OrthogonalDecomp d L := OrthogonalDecomp.piLp H
  let v : (Fin d → ℂ) → L := fun z ↦
    WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun k ↦ MvPolynomial.eval z (A j k) / MvPolynomial.eval z q
  have hv_diff : DifferentiableOn ℂ v (polydisc d) := by
    refine ((PiLp.continuousLinearEquiv 2 ℂ H).symm.differentiable.comp_differentiableOn
      (differentiableOn_pi.mpr fun j ↦ ?_))
    refine ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (N j) ↦ ℂ)).symm.differentiable
      |>.comp_differentiableOn (differentiableOn_pi.mpr fun k z hz ↦ ?_))
    have hinv : DifferentiableAt ℂ (fun w : Fin d → ℂ ↦ (MvPolynomial.eval w q)⁻¹) z :=
      (differentiableAt_inv (hq z hz)).comp z (differentiable_eval_mvPolynomial q z)
    simpa only [div_eq_mul_inv] using
      ((differentiable_eval_mvPolynomial (A j k) z).fun_mul hinv).differentiableWithinAt
  have hpol := sos_polarize_and_extend hsos
  let m : PolydiscAglerDecomp f L :=
    { decomp := decomp, v := v, differentiableOn_v := hv_diff
      model_eq := fun μ hμ z hz ↦ by
        rw [decomp.inner_one_sub_aglerTupleOp μ z (v μ) (v z)]
        have hqμ := hq μ hμ; have hqz := hq z hz
        have hsqμ : star (MvPolynomial.eval μ q) ≠ 0 := star_ne_zero.mpr hqμ
        have hid := hpol z (star μ); simp only [eval_conjPoly, Pi.star_apply] at hid
        have hinner (j : Fin d) :
            ⟪decomp.P j (v μ), decomp.P j (v z)⟫_ℂ =
              (∑ k : Fin (N j), star (MvPolynomial.eval μ (A j k)) * MvPolynomial.eval z (A j k)) /
                (star (MvPolynomial.eval μ q) * MvPolynomial.eval z q) := by
          rw [PiLp.inner_apply, Finset.sum_eq_single j]
          · change ⟪Pi.single j (v μ j) j, Pi.single j (v z j) j⟫_ℂ = _
            rw [Pi.single_eq_same, Pi.single_eq_same, PiLp.inner_apply, Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            change (MvPolynomial.eval z (A j k) / MvPolynomial.eval z q) *
                (starRingEnd ℂ) (MvPolynomial.eval μ (A j k) / MvPolynomial.eval μ q) = _
            rw [map_div₀]
            change _ * (star (MvPolynomial.eval μ (A j k)) / star (MvPolynomial.eval μ q)) = _; ring
          · intro i _ hij; change ⟪Pi.single j (v μ j) i, Pi.single j (v z j) i⟫_ℂ = 0
            simp [Pi.single_eq_of_ne hij]
          · intro h; exact absurd (Finset.mem_univ j) h
        simp_rw [hinner, ← mul_div_assoc, ← Finset.sum_div, ← hid, hf μ hμ, hf z hz]
        rw [star_div₀]; field_simp [hsqμ, hqz] }
  have : FiniteDimensional ℂ L :=
    (PiLp.continuousLinearEquiv 2 ℂ H).toLinearEquiv.symm.finiteDimensional
  exact ⟨m, m.nonempty_polydiscUnitaryRealization_of_finiteDimensional⟩

/-! ### Section 3: Torus Parseval Identities and Power-Series Coefficient Vanishing -/

private lemma norm_torusMap_unit {d : ℕ} (θ : Fin d → ℝ) (j : Fin d) :
    ‖torusMap (0 : Fin d → ℂ) (1 : Fin d → ℝ) θ j‖ = 1 := by
  simpa using TauCeti.norm_torusMap_apply_sub_center (c := 0) (R := 1) θ j zero_le_one

private lemma prod_smul_torusMap_pow {d : ℕ} (r : ℝ) (θ : Fin d → ℝ) (γ : Fin d → ℕ) :
    ∏ j : Fin d, (((r : ℂ) • torusMap 0 1 θ) j) ^ γ j =
      (r : ℂ) ^ (∑ j, γ j) * ∏ j : Fin d, torusMap 0 1 θ j ^ γ j := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

private lemma integral_Icc_conj_mul_torusMap_pow {d : ℕ} (α β : Fin d → ℕ) :
    ∫ θ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi),
      star (∏ j : Fin d, torusMap 0 1 θ j ^ α j) * (∏ j : Fin d, torusMap 0 1 θ j ^ β j) =
      if α = β then ((2 * Real.pi) ^ d : ℂ) else 0 := by
  classical
  have h := TauCeti.torusIntegral_prod_pow_div_pow α β (R := (1 : Fin d → ℝ)) (fun _ ↦ zero_lt_one)
  have hfun (θ : Fin d → ℝ) :
      ((∏ j : Fin d, (((1 : ℝ) : ℂ) * Complex.exp (θ j * Complex.I) * Complex.I)) •
        ∏ j : Fin d, torusMap 0 1 θ j ^ β j / torusMap 0 1 θ j ^ (α j + 1)) =
      Complex.I ^ d *
        (star (∏ j : Fin d, torusMap 0 1 θ j ^ α j) * (∏ j : Fin d, torusMap 0 1 θ j ^ β j)) := by
    rw [smul_eq_mul, star_prod, show (Complex.I : ℂ) ^ d = ∏ _ : Fin d, Complex.I by simp,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have htm : torusMap (0 : Fin d → ℂ) (1 : Fin d → ℝ) θ j = Complex.exp (θ j * Complex.I) := by
      simp [torusMap]
    have hstar : star (Complex.exp (θ j * Complex.I)) = (Complex.exp (θ j * Complex.I))⁻¹ := by
      rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, Complex.exp_neg]
    rw [htm, star_pow, hstar, pow_succ, inv_pow, Complex.ofReal_one, one_mul]
    field_simp [Complex.exp_ne_zero _]
  have hInt :
      Complex.I ^ d * (∫ θ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi),
        star (∏ j : Fin d, torusMap 0 1 θ j ^ α j) * (∏ j : Fin d, torusMap 0 1 θ j ^ β j)) =
      if β = α then (2 * Real.pi * Complex.I) ^ d else 0 := by
    rw [← integral_const_mul]; simpa only [torusIntegral, Pi.one_apply, hfun] using h
  apply mul_left_cancel₀ (pow_ne_zero d Complex.I_ne_zero); rw [hInt]
  by_cases hab : α = β
  · subst hab; simp [mul_pow, mul_comm]
  · simp [hab, Ne.symm hab]

private lemma integral_Icc_norm_eval_mvPolynomial_sq {d : ℕ}
    (P : MvPolynomial (Fin d) ℂ) (r : ℝ) :
    ∫ θ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi),
      ‖MvPolynomial.eval ((r : ℂ) • torusMap 0 1 θ) P‖ ^ 2 =
      (2 * Real.pi) ^ d * ∑ α ∈ P.support, ‖P.coeff α‖ ^ 2 * r ^ (2 * ∑ j, α j) := by
  classical
  apply Complex.ofReal_injective
  trans (∫ θ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi),
      ((‖MvPolynomial.eval ((r : ℂ) • torusMap 0 1 θ) P‖ ^ 2 : ℝ) : ℂ))
  · exact (integral_ofReal (𝕜 := ℂ)).symm
  have hexpand (θ : Fin d → ℝ) :
      ((‖MvPolynomial.eval ((r : ℂ) • torusMap 0 1 θ) P‖ ^ 2 : ℝ) : ℂ) =
      ∑ α ∈ P.support, ∑ β ∈ P.support,
        (star (P.coeff α) * P.coeff β * (r : ℂ) ^ (∑ j, α j + ∑ j, β j)) *
          (star (∏ j : Fin d, torusMap 0 1 θ j ^ α j) * (∏ j : Fin d, torusMap 0 1 θ j ^ β j)) := by
    rw [← star_mul_self_eq_ofReal_norm_sq, MvPolynomial.eval_eq', star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [prod_smul_torusMap_pow r θ α, prod_smul_torusMap_pow r θ β, star_mul', star_mul',
      star_pow, RCLike.star_def, Complex.conj_ofReal, pow_add]; ring
  simp_rw [hexpand]
  have hmon (γ : Fin d → ℕ) : Continuous (fun θ : Fin d → ℝ ↦ ∏ j, torusMap 0 1 θ j ^ γ j) :=
    continuous_finsetProd _ fun j _ ↦
      ((continuous_apply j).comp (TauCeti.continuous_torusMap 0 1)).pow _
  have hcont_term (α β : Fin d →₀ ℕ) : Continuous (fun θ : Fin d → ℝ ↦
      (star (P.coeff α) * P.coeff β * (r : ℂ) ^ (∑ j, α j + ∑ j, β j)) *
        (star (∏ j : Fin d, torusMap 0 1 θ j ^ α j) * (∏ j : Fin d, torusMap 0 1 θ j ^ β j))) :=
    continuous_const.mul ((hmon (fun j ↦ α j)).star.mul (hmon (fun j ↦ β j)))
  rw [integral_finsetSum _ fun α _ ↦
    (continuous_finsetSum _ fun β _ ↦ hcont_term α β).integrableOn_Icc]
  have hstep : ∀ α ∈ P.support,
      ∫ θ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi), ∑ β ∈ P.support,
        (star (P.coeff α) * P.coeff β * (r : ℂ) ^ (∑ j, α j + ∑ j, β j)) *
          (star (∏ j : Fin d, torusMap 0 1 θ j ^ α j) * (∏ j : Fin d, torusMap 0 1 θ j ^ β j)) =
      ((2 * Real.pi) ^ d : ℂ) * (((‖P.coeff α‖ ^ 2 * r ^ (2 * ∑ j, α j) : ℝ) : ℂ)) :=
    fun α hα ↦ by
      rw [integral_finsetSum _ fun β _ ↦ (hcont_term α β).integrableOn_Icc]
      simp_rw [integral_const_mul, integral_Icc_conj_mul_torusMap_pow]
      rw [Finset.sum_eq_single α]
      · simp only [↓reduceIte, star_mul_self_eq_ofReal_norm_sq, ← two_mul]; push_cast; ring
      · intro β _ hβα; simp [show (fun j ↦ α j) ≠ (fun j ↦ β j) from
          fun h ↦ hβα (DFunLike.ext _ _ (congrFun h)).symm]
      · intro h; exact absurd hα h
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]; push_cast; rfl

private lemma isCompleteReinhardt_polydisc' (d : ℕ) : Complex.IsCompleteReinhardt (polydisc d) := by
  rw [Complex.isCompleteReinhardt_iff]
  exact fun _ _ hz hw j ↦ (hw j).trans_lt (mem_polydisc.mp hz j)

private lemma integral_Icc_norm_sq_holomorphic {d : ℕ} {L : Type u}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {w : (Fin d → ℂ) → L} (hw : DifferentiableOn ℂ w (polydisc d))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun α : Fin d → ℕ ↦
      ‖Complex.holomorphicTaylorCoeff w 0 α‖ ^ 2 * r ^ (2 * ∑ i, α i)) ∧
    ∫ θ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi),
      ‖w ((r : ℂ) • torusMap 0 1 θ)‖ ^ 2 =
      (2 * Real.pi) ^ d *
        ∑' α : Fin d → ℕ, ‖Complex.holomorphicTaylorCoeff w 0 α‖ ^ 2 * r ^ (2 * ∑ i, α i) := by
  classical
  let c : (Fin d → ℕ) → L := Complex.holomorphicTaylorCoeff w 0
  let R : ℝ := (r + 1) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hsub : (Set.univ.pi fun _ : Fin d ↦ closedBall (0 : ℂ) R) ⊆ polydisc d :=
    fun z hz ↦ mem_polydisc.mpr fun j ↦
      (by simpa [mem_closedBall, dist_zero_right] using hz j trivial : ‖z j‖ ≤ R).trans_lt
        (by dsimp [R]; linarith)
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ : Fin d ↦ isCompact_sphere (0 : ℂ) R)
    |>.exists_bound_of_continuousOn
      (hw.continuousOn.mono ((pi_mono fun _ _ ↦ sphere_subset_closedBall).trans hsub))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM (fun _ ↦ (R : ℂ)) fun _ _ ↦ by simp [abs_of_pos hR_pos])
  let u : (Fin d → ℕ) → ℝ := fun α ↦ M * ∏ i : Fin d, (r / R) ^ α i
  have hu_nn (α : Fin d → ℕ) : 0 ≤ u α :=
    mul_nonneg hM0 (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (div_nonneg hr0 hR_pos.le) _)
  have hu_sum : Summable u :=
    (TauCeti.hasSum_prod_geometric_of_norm_lt_one (r := fun _ : Fin d ↦ r / R) fun _ ↦ by
      rw [Real.norm_of_nonneg (div_nonneg hr0 hR_pos.le), div_lt_one hR_pos]
      dsimp [R]; linarith).summable.mul_left M
  have hc_bound (α : Fin d → ℕ) : r ^ (∑ i, α i) * ‖c α‖ ≤ u α := by
    have hc := Complex.norm_holomorphicTaylorCoeff_le (c := 0) (R := fun _ ↦ R)
      (isOpen_polydisc d) hw (fun _ ↦ hR_pos) hsub hM α
    calc r ^ (∑ i, α i) * ‖c α‖ ≤ r ^ (∑ i, α i) * (M * ∏ i : Fin d, R⁻¹ ^ α i) :=
          mul_le_mul_of_nonneg_left hc (pow_nonneg hr0 _)
      _ = M * ((∏ i : Fin d, r ^ α i) * ∏ i : Fin d, R⁻¹ ^ α i) := by
          rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]; ring
      _ = u α := by
          dsimp [u]; rw [← Finset.prod_mul_distrib]
          exact congrArg (M * ·) (Finset.prod_congr rfl fun _ _ ↦ by rw [← mul_pow, div_eq_mul_inv])
  have hu_prod : Summable (fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦ u p.1 * u p.2) :=
    hu_sum.mul_of_nonneg hu_sum hu_nn hu_nn
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun α ↦ by
    rw [show ‖c α‖ ^ 2 * r ^ (2 * ∑ i, α i) = (r ^ (∑ i, α i) * ‖c α‖) ^ 2 by
      rw [mul_pow, ← pow_mul, mul_comm (∑ i, α i) 2, mul_comm], sq]
    exact mul_le_mul (hc_bound α) (hc_bound α) (by positivity) (hu_nn α))
    (hu_prod.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1), ?_⟩
  let z : (Fin d → ℝ) → (Fin d → ℂ) := fun θ ↦ (r : ℂ) • torusMap 0 1 θ
  have hz_norm (θ : Fin d → ℝ) (j : Fin d) : ‖z θ j‖ = r := by
    simp [z, Real.norm_of_nonneg hr0, norm_torusMap_unit θ j]
  let T : (Fin d → ℕ) → (Fin d → ℝ) → L := fun α θ ↦ (∏ i : Fin d, z θ i ^ α i) • c α
  have hT_norm (α : Fin d → ℕ) (θ : Fin d → ℝ) : ‖T α θ‖ ≤ u α := by
    rw [norm_smul, norm_prod]; simp_rw [norm_pow, hz_norm, Finset.prod_pow_eq_pow_sum]
    exact hc_bound α
  have hT_sum (θ : Fin d → ℝ) : HasSum (fun α ↦ T α θ) (w (z θ)) :=
    Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt (isOpen_polydisc d)
      (isCompleteReinhardt_polydisc' d) hw (mem_polydisc.mpr fun j ↦ by rw [hz_norm]; exact hr1)
  have hinner_hasSum (θ : Fin d → ℝ) :
      HasSum (fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦ ⟪T p.1 θ, T p.2 θ⟫_ℂ)
        ⟪w (z θ), w (z θ)⟫_ℂ := by
    have hsm : Summable (fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦ ⟪T p.1 θ, T p.2 θ⟫_ℂ) :=
      Summable.of_norm_bounded hu_prod fun p ↦ (norm_inner_le_norm _ _).trans
        (mul_le_mul (hT_norm p.1 θ) (hT_norm p.2 θ) (norm_nonneg _) (hu_nn p.1))
    suffices ∑' p : (Fin d → ℕ) × (Fin d → ℕ), ⟪T p.1 θ, T p.2 θ⟫_ℂ = ⟪w (z θ), w (z θ)⟫_ℂ from
      this ▸ hsm.hasSum
    rw [hsm.tsum_prod]
    simp_rw [show ∀ α, ∑' β, ⟪T α θ, T β θ⟫_ℂ = ⟪T α θ, w (z θ)⟫_ℂ from
      fun α ↦ ((innerSL ℂ (T α θ)).hasSum (hT_sum θ)).tsum_eq]
    have hconj := ((innerSL ℂ (w (z θ))).hasSum (hT_sum θ)).star
    dsimp only [innerSL_apply_apply] at hconj
    rw [show star ⟪w (z θ), w (z θ)⟫_ℂ = ⟪w (z θ), w (z θ)⟫_ℂ from inner_conj_symm _ _] at hconj
    exact (hconj.congr_fun fun α ↦ (inner_conj_symm _ _).symm).tsum_eq
  have hz_cont : Continuous z :=
    (continuous_const (y := (r : ℂ))).smul (TauCeti.continuous_torusMap 0 1)
  have hT_cont (α : Fin d → ℕ) : Continuous (T α) :=
    (continuous_finsetProd _ fun j _ ↦
      ((continuous_apply j).comp hz_cont).pow _).smul continuous_const
  have hInt_hasSum :
      HasSum (fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
          ∫ θ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi), ⟪T p.1 θ, T p.2 θ⟫_ℂ)
        (∫ θ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi), ⟪w (z θ), w (z θ)⟫_ℂ) :=
    hasSum_integral_of_dominated_convergence (fun p _ ↦ u p.1 * u p.2)
      (fun p ↦ ((hT_cont p.1).inner (hT_cont p.2)).aestronglyMeasurable)
      (fun p ↦ ae_of_all _ fun θ ↦ (norm_inner_le_norm _ _).trans
        (mul_le_mul (hT_norm p.1 θ) (hT_norm p.2 θ) (norm_nonneg _) (hu_nn p.1)))
      (ae_of_all _ fun _ ↦ hu_prod)
      ((continuous_const (y := ∑' p : (Fin d → ℕ) × (Fin d → ℕ), u p.1 * u p.2))
        |>.integrableOn_Icc.integrable) (ae_of_all _ hinner_hasSum)
  have hterm (p : (Fin d → ℕ) × (Fin d → ℕ)) :
      (if p.1 = p.2 then ((2 * Real.pi) ^ d : ℂ) * (((‖c p.1‖ ^ 2 * r ^ (2 * ∑ i, p.1 i) : ℝ) : ℂ))
      else 0) =
      ∫ θ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi), ⟪T p.1 θ, T p.2 θ⟫_ℂ := by
    rcases p with ⟨α, β⟩; symm
    have hfun (θ : Fin d → ℝ) :
        ⟪T α θ, T β θ⟫_ℂ = ((r : ℂ) ^ (∑ i, α i + ∑ i, β i) * ⟪c α, c β⟫_ℂ) *
          (star (∏ j : Fin d, torusMap 0 1 θ j ^ α j) * (∏ j : Fin d, torusMap 0 1 θ j ^ β j)) := by
      simp only [T, inner_smul_left, inner_smul_right]
      rw [prod_smul_torusMap_pow r θ α, prod_smul_torusMap_pow r θ β, map_mul, map_pow,
        Complex.conj_ofReal, pow_add, ← RCLike.star_def]; ring
    simp_rw [hfun, integral_const_mul, integral_Icc_conj_mul_torusMap_pow]
    split_ifs with h
    · subst h; rw [show ⟪c α, c α⟫_ℂ = ((‖c α‖ ^ 2 : ℝ) : ℂ) by simp, ← two_mul]; push_cast; ring
    · simp
  have hdiag_sum :
      ∑' p : (Fin d → ℕ) × (Fin d → ℕ), (if p.1 = p.2 then
        ((2 * Real.pi) ^ d : ℂ) * (((‖c p.1‖ ^ 2 * r ^ (2 * ∑ i, p.1 i) : ℝ) : ℂ)) else 0) =
      ((2 * Real.pi) ^ d : ℂ) * ∑' α : Fin d → ℕ, (((‖c α‖ ^ 2 * r ^ (2 * ∑ i, α i) : ℝ) : ℂ)) := by
    rw [(hInt_hasSum.congr_fun hterm).summable.tsum_prod]
    exact (tsum_congr fun α ↦ tsum_ite_eq' α _).trans tsum_mul_left
  have hLHS :
      ∫ θ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi), ⟪w (z θ), w (z θ)⟫_ℂ =
        ((∫ θ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi), ‖w (z θ)‖ ^ 2 : ℝ) : ℂ) :=
    (setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by simp).trans (integral_ofReal (𝕜 := ℂ))
  apply Complex.ofReal_injective
  rw [← hLHS, ← (hInt_hasSum.congr_fun hterm).tsum_eq, hdiag_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_tsum]; push_cast; rfl

private def degSet (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter fun α ↦ ∑ i, α i = k

private lemma mem_degSet {d k : ℕ} {α : Fin d → ℕ} : α ∈ degSet d k ↔ ∑ i, α i = k := by
  simp only [degSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega

/-- If a nonnegative real power series `∑' k, a k * t ^ k` agrees on `(0, 1)` with a real
polynomial `Q` of degree `< D`, then `a k = 0` for all `k ≥ D`. -/
private lemma eq_zero_of_tsum_pow_eq_polynomial {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    {Q : Polynomial ℝ} {D : ℕ} (hD : Q.natDegree < D)
    (hsum : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Summable (fun k ↦ a k * t ^ k))
    (heq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∑' k : ℕ, a k * t ^ k = Q.eval t) :
    ∀ k, D ≤ k → a k = 0 := by
  have hQ (t : ℝ) : Q.eval t = ∑ k ∈ Finset.range D, Q.coeff k * t ^ k :=
    Polynomial.eval_eq_sum_range' hD t
  have hshift (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      Summable (fun m : ℕ ↦ a (m + n) * t ^ m) :=
    (((summable_nat_add_iff n).mpr (hsum t ht)).mul_right (t ^ n)⁻¹).congr fun m ↦ by
      rw [pow_add]; field_simp [ht.1.ne']
  have hcoeff : ∀ n ≤ D, ∀ k < n, a k = Q.coeff k := by
    intro n; induction n with
    | zero => intro _ k hk; omega
    | succ n ih =>
      intro hnD; have hprev := ih (Nat.le_of_succ_le hnD)
      have han : a n = Q.coeff n := by
        have htail_eq (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
            a n + t * ∑' m : ℕ, a (m + (n + 1)) * t ^ m =
              Q.coeff n + ∑ m ∈ Finset.Ico (n + 1) D, Q.coeff m * t ^ (m - n) := by
          have h1 := (hsum t ht).sum_add_tsum_nat_add n
          rw [heq t ht, hQ t, ← Finset.sum_range_add_sum_Ico _ (Nat.le_of_succ_le hnD),
            Finset.sum_congr rfl fun k hk ↦ by rw [hprev k (Finset.mem_range.mp hk)]] at h1
          have h2 : ∑' m : ℕ, a (m + n) * t ^ (m + n) =
              ∑ k ∈ Finset.Ico n D, Q.coeff k * t ^ k := add_left_cancel h1
          rw [show ∑' m : ℕ, a (m + n) * t ^ (m + n) = t ^ n * ∑' m : ℕ, a (m + n) * t ^ m by
                rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by rw [pow_add]; ring,
              show ∑ k ∈ Finset.Ico n D, Q.coeff k * t ^ k =
                t ^ n * ∑ k ∈ Finset.Ico n D, Q.coeff k * t ^ (k - n) by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
                rw [← mul_left_comm, ← pow_add, Nat.add_sub_of_le (Finset.mem_Ico.mp hk).1]] at h2
          have h3 := mul_left_cancel₀ (pow_ne_zero n ht.1.ne') h2
          rw [(hshift n ht).tsum_eq_zero_add, zero_add, pow_zero, mul_one,
            Finset.sum_eq_sum_Ico_succ_bot hnD, Nat.sub_self, pow_zero, mul_one] at h3
          rw [show t * ∑' m : ℕ, a (m + (n + 1)) * t ^ m =
              ∑' m : ℕ, a (m + 1 + n) * t ^ (m + 1) by
            rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by
              rw [show m + 1 + n = m + (n + 1) by omega, pow_succ]; ring]; exact h3
        let C : ℝ := ∑' m : ℕ, a (m + (n + 1)) * ((1 / 2 : ℝ) ^ m)
        have hC_sum := hshift (n + 1) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
        have hlim_lhs : Tendsto (fun t : ℝ ↦ a n + t * ∑' m : ℕ, a (m + (n + 1)) * t ^ m)
            (𝓝[>] (0 : ℝ)) (𝓝 (a n)) := by
          have hid0 : Tendsto (fun t : ℝ ↦ t * C) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have hc : Continuous (fun t : ℝ ↦ t * C) := continuous_id.mul continuous_const
            simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          have h0 : Tendsto (fun t : ℝ ↦ t * ∑' m : ℕ, a (m + (n + 1)) * t ^ m)
              (𝓝[>] (0 : ℝ)) (𝓝 0) :=
            tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hid0
              (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
                  exact mul_nonneg ht.1.le <|
                    tsum_nonneg fun m ↦ mul_nonneg (ha _) (pow_nonneg ht.1.le _))
              (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
                  exact mul_le_mul_of_nonneg_left ((hshift (n + 1)
                    ⟨ht.1, ht.2.trans (by norm_num)⟩).tsum_le_tsum (fun m ↦
                      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le m) (ha _)) hC_sum)
                    ht.1.le)
          simpa using tendsto_const_nhds.add h0
        have hlim_rhs : Tendsto
            (fun t : ℝ ↦ Q.coeff n + ∑ m ∈ Finset.Ico (n + 1) D, Q.coeff m * t ^ (m - n))
            (𝓝[>] (0 : ℝ)) (𝓝 (Q.coeff n)) := by
          have hcont : Continuous
              (fun t : ℝ ↦ Q.coeff n + ∑ m ∈ Finset.Ico (n + 1) D, Q.coeff m * t ^ (m - n)) :=
            continuous_const.add (continuous_finsetSum _ fun _ _ ↦
              continuous_const.mul (continuous_pow _))
          have hval : ∑ m ∈ Finset.Ico (n + 1) D, Q.coeff m * (0 : ℝ) ^ (m - n) = 0 :=
            Finset.sum_eq_zero fun m hm ↦ by
              rw [zero_pow (by have := (Finset.mem_Ico.mp hm).1; omega), mul_zero]
          simpa [hval] using
            (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_nhds_unique (hlim_lhs.congr' (by
          filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht; exact htail_eq t ht)) hlim_rhs
      intro k hk; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hprev k hlt
      · exact han
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsplit := (hsum (1 / 2) h12).sum_add_tsum_nat_add D
  rw [heq (1 / 2) h12, hQ (1 / 2),
    Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff D le_rfl k (Finset.mem_range.mp hk)]] at hsplit
  have htail_zero : ∑' m : ℕ, a (m + D) * (1 / 2 : ℝ) ^ (m + D) = 0 := by linarith
  have htail_sum := (summable_nat_add_iff D).mpr (hsum (1 / 2) h12)
  intro k hkD; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkD
  have hle : a (m + D) * (1 / 2 : ℝ) ^ (m + D) ≤ 0 :=
    htail_zero ▸ htail_sum.le_tsum m fun _ _ ↦ mul_nonneg (ha _) (by positivity)
  exact (mul_eq_zero.mp (le_antisymm hle (mul_nonneg (ha _) (by positivity)))).resolve_right
    (by positivity)

/-! ### Section 4: Knese's Theorem 2.9 for Rational Inner Functions -/

private lemma diag_mul_norm_eval_sq {d : ℕ} {f : (Fin d → ℂ) → ℂ} {L : Type u}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (m : PolydiscAglerDecomp f L) {p q : MvPolynomial (Fin d) ℂ}
    (hq : ∀ z ∈ polydisc d, MvPolynomial.eval z q ≠ 0)
    (hf : ∀ z ∈ polydisc d, f z = MvPolynomial.eval z p / MvPolynomial.eval z q)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    ‖MvPolynomial.eval z q‖ ^ 2 - ‖MvPolynomial.eval z p‖ ^ 2 =
      ∑ j : Fin d, (1 - ‖z j‖ ^ 2) * ‖MvPolynomial.eval z q • m.decomp.P j (m.v z)‖ ^ 2 := by
  have hd := congrArg (‖MvPolynomial.eval z q‖ ^ 2 * ·) (m.diag_eq hz)
  have hqp : ‖MvPolynomial.eval z q‖ ^ 2 * (1 - ‖f z‖ ^ 2) =
      ‖MvPolynomial.eval z q‖ ^ 2 - ‖MvPolynomial.eval z p‖ ^ 2 := by
    rw [hf z hz, norm_div, div_pow]; field_simp [norm_ne_zero_iff.mpr (hq z hz)]
  rw [hqp, Finset.mul_sum] at hd
  exact hd.trans (Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, mul_pow]; ring)

private lemma exists_parseval_quotient_of_rationalInner {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    {p q : MvPolynomial (Fin d) ℂ}
    (hq : ∀ z ∈ polydisc d, MvPolynomial.eval z q ≠ 0)
    (hf : ∀ z ∈ polydisc d, f z = MvPolynomial.eval z p / MvPolynomial.eval z q)
    (hinner : IsPolydiscInner f) :
    ∃ Q : Polynomial ℝ, ∀ r : ℝ,
      (∑ α ∈ q.support, ‖q.coeff α‖ ^ 2 * r ^ (2 * ∑ j, α j)) -
      (∑ α ∈ p.support, ‖p.coeff α‖ ^ 2 * r ^ (2 * ∑ j, α j)) =
      (1 - r ^ 2) * Q.eval (r ^ 2) := by
  have hae_torus : ∀ᵐ ζ ∂torusMeasure d,
      ‖MvPolynomial.eval ζ q‖ ^ 2 - ‖MvPolynomial.eval ζ p‖ ^ 2 = 0 := by
    filter_upwards [ae_mem_distinguishedTorus d, hinner.2] with ζ hζ ⟨ω, hω, hf_lim⟩
    have hmul_ev : (fun r : ℝ ↦ MvPolynomial.eval ((r : ℂ) • ζ) p) =ᶠ[𝓝[<] (1 : ℝ)]
        (fun r : ℝ ↦ f ((r : ℂ) • ζ) * MvPolynomial.eval ((r : ℂ) • ζ) q) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hz : ((r : ℂ) • ζ) ∈ polydisc d := mem_polydisc.mpr fun j ↦ by
        simp [Real.norm_of_nonneg hr.1.le, mem_distinguishedTorus.mp hζ j, hr.2]
      rw [hf _ hz, div_mul_cancel₀ _ (hq _ hz)]
    have hcont_poly (P : MvPolynomial (Fin d) ℂ) :
        Tendsto (fun r : ℝ ↦ MvPolynomial.eval ((r : ℂ) • ζ) P) (𝓝[<] (1 : ℝ))
          (𝓝 (MvPolynomial.eval ζ P)) := by
      have hc : Continuous (fun r : ℝ ↦ MvPolynomial.eval ((r : ℂ) • ζ) P) :=
        (differentiable_eval_mvPolynomial P).continuous.comp
          (Complex.continuous_ofReal.smul continuous_const)
      simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hp_eq : MvPolynomial.eval ζ p = ω * MvPolynomial.eval ζ q :=
      tendsto_nhds_unique ((hcont_poly p).congr' hmul_ev) (hf_lim.mul (hcont_poly q))
    rw [hp_eq, norm_mul, hω, one_mul, sub_self]
  have hint_zero : ∫ θ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi),
      (‖MvPolynomial.eval (torusMap 0 1 θ) q‖ ^ 2 -
        ‖MvPolynomial.eval (torusMap 0 1 θ) p‖ ^ 2) = 0 :=
    integral_eq_zero_of_ae ((ae_map_iff (TauCeti.continuous_torusMap 0 1).aemeasurable
      (isClosed_eq (((differentiable_eval_mvPolynomial q).continuous.norm.pow 2).sub
        ((differentiable_eval_mvPolynomial p).continuous.norm.pow 2))
          continuous_const).measurableSet).mp hae_torus)
  have hparseval_one :
      ∑ α ∈ q.support, ‖q.coeff α‖ ^ 2 = ∑ α ∈ p.support, ‖p.coeff α‖ ^ 2 := by
    have hcontP (P : MvPolynomial (Fin d) ℂ) :
        Continuous (fun θ : Fin d → ℝ ↦ ‖MvPolynomial.eval (torusMap 0 1 θ) P‖ ^ 2) :=
      ((differentiable_eval_mvPolynomial P).continuous.comp
        (TauCeti.continuous_torusMap 0 1)).norm.pow 2
    rw [integral_sub (hcontP q).integrableOn_Icc (hcontP p).integrableOn_Icc, sub_eq_zero]
      at hint_zero
    have hq1 := integral_Icc_norm_eval_mvPolynomial_sq q 1
    have hp1 := integral_Icc_norm_eval_mvPolynomial_sq p 1
    simp only [Complex.ofReal_one, one_smul, one_pow, mul_one] at hq1 hp1
    rw [hq1, hp1] at hint_zero
    exact mul_left_cancel₀ (pow_ne_zero d (by positivity)) hint_zero
  let F : Polynomial ℝ :=
    (∑ α ∈ q.support, Polynomial.C (‖q.coeff α‖ ^ 2) * Polynomial.X ^ (∑ j, α j)) -
    (∑ α ∈ p.support, Polynomial.C (‖p.coeff α‖ ^ 2) * Polynomial.X ^ (∑ j, α j))
  have hF_eval (r : ℝ) : F.eval (r ^ 2) =
      (∑ α ∈ q.support, ‖q.coeff α‖ ^ 2 * r ^ (2 * ∑ j, α j)) -
      (∑ α ∈ p.support, ‖p.coeff α‖ ^ 2 * r ^ (2 * ∑ j, α j)) := by
    change Polynomial.evalRingHom (r ^ 2) F = _
    simp only [F, map_sub, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, ← pow_mul]
  obtain ⟨Q₀, hQ₀⟩ := Polynomial.dvd_iff_isRoot.mpr (show Polynomial.IsRoot F 1 by
    change F.eval 1 = 0; have h1 := hF_eval 1; simp only [one_pow, mul_one] at h1
    linarith [hparseval_one])
  refine ⟨-Q₀, fun r ↦ ?_⟩
  rw [← hF_eval r]; have h := congrArg (Polynomial.eval (r ^ 2)) hQ₀
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_neg] at h ⊢; linarith

private lemma exists_degree_bound_taylorCoeff_of_rationalInner {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (m : PolydiscAglerDecomp f L) {p q : MvPolynomial (Fin d) ℂ}
    (hq : ∀ z ∈ polydisc d, MvPolynomial.eval z q ≠ 0)
    (hf : ∀ z ∈ polydisc d, f z = MvPolynomial.eval z p / MvPolynomial.eval z q)
    (hinner : IsPolydiscInner f) :
    ∃ D : ℕ, ∀ (j : Fin d) (α : Fin d → ℕ), D ≤ ∑ i, α i →
      Complex.holomorphicTaylorCoeff (fun z ↦ MvPolynomial.eval z q • m.decomp.P j (m.v z)) 0 α =
        0 := by
  obtain ⟨Q, hQ⟩ := exists_parseval_quotient_of_rationalInner hq hf hinner
  let D : ℕ := Q.natDegree + 1
  let w : Fin d → (Fin d → ℂ) → L := fun j z ↦ MvPolynomial.eval z q • m.decomp.P j (m.v z)
  have hw_diff (j : Fin d) : DifferentiableOn ℂ (w j) (polydisc d) :=
    (differentiable_eval_mvPolynomial q).differentiableOn.smul
      ((m.decomp.P j).differentiable.comp_differentiableOn m.differentiableOn_v)
  let c : Fin d → (Fin d → ℕ) → L := fun j α ↦ Complex.holomorphicTaylorCoeff (w j) 0 α
  let a : ℕ → ℝ := fun k ↦ ∑ α ∈ degSet d k, ∑ j : Fin d, ‖c j α‖ ^ 2
  have ha_nn (k : ℕ) : 0 ≤ a k :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpower (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      Summable (fun k : ℕ ↦ a k * t ^ k) ∧ ∑' k : ℕ, a k * t ^ k = Q.eval t := by
    let r : ℝ := Real.sqrt t
    have hr0 : 0 ≤ r := Real.sqrt_nonneg t
    have hr_sq : r ^ 2 = t := Real.sq_sqrt ht.1.le
    have hr1 : r < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht.1.le ht.2
    have hparse_w := fun j ↦ integral_Icc_norm_sq_holomorphic (hw_diff j) hr0 hr1
    have hsum_α : Summable (fun α : Fin d → ℕ ↦ (∑ j : Fin d, ‖c j α‖ ^ 2) * t ^ (∑ i, α i)) :=
      (summable_sum (s := Finset.univ) fun j _ ↦ (hparse_w j).1).congr fun α ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_mul, hr_sq]
    have hfiber_val (k : ℕ) : a k * t ^ k = ∑' x : (fun α : Fin d → ℕ ↦ ∑ i, α i) ⁻¹' {k},
        (∑ j : Fin d, ‖c j x.val‖ ^ 2) * t ^ (∑ i, x.val i) := by
      let e : degSet d k ≃ (fun α : Fin d → ℕ ↦ ∑ i, α i) ⁻¹' {k} :=
        { toFun := fun α ↦ ⟨α.val, mem_degSet.mp α.property⟩
          invFun := fun x ↦ ⟨x.val, mem_degSet.mpr x.property⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← Equiv.tsum_eq e, tsum_fintype]
      dsimp only [a]; rw [Finset.sum_mul, ← Finset.sum_coe_sort (degSet d k)]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      change (∑ j, ‖c j α.val‖ ^ 2) * t ^ k = (∑ j, ‖c j α.val‖ ^ 2) * t ^ (∑ i, α.val i)
      rw [mem_degSet.mp α.property]
    have hhas_k : HasSum (fun k : ℕ ↦ a k * t ^ k)
        (∑' α : Fin d → ℕ, (∑ j : Fin d, ‖c j α‖ ^ 2) * t ^ (∑ i, α i)) :=
      (hsum_α.hasSum.tsum_fiberwise (fun α : Fin d → ℕ ↦ ∑ i, α i)).congr_fun hfiber_val
    have htsum_k : ∑' k : ℕ, a k * t ^ k =
        ∑ j : Fin d, ∑' α : Fin d → ℕ, ‖c j α‖ ^ 2 * r ^ (2 * ∑ i, α i) := by
      rw [hhas_k.tsum_eq, ← (hasSum_sum (s := Finset.univ) fun j _ ↦ (hparse_w j).1.hasSum).tsum_eq]
      exact tsum_congr fun α ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_mul, hr_sq]
    refine ⟨hhas_k.summable, ?_⟩
    have hz_mem (θ : Fin d → ℝ) : ((r : ℂ) • torusMap 0 1 θ) ∈ polydisc d :=
      mem_polydisc.mpr fun j ↦ by simp [Real.norm_of_nonneg hr0, norm_torusMap_unit θ j, hr1]
    have hint_eq :
        ∫ θ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi),
          (‖MvPolynomial.eval ((r : ℂ) • torusMap 0 1 θ) q‖ ^ 2 -
            ‖MvPolynomial.eval ((r : ℂ) • torusMap 0 1 θ) p‖ ^ 2) =
        ∫ θ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi),
          (1 - t) * ∑ j : Fin d, ‖w j ((r : ℂ) • torusMap 0 1 θ)‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ by
        rw [diag_mul_norm_eval_sq m hq hf (hz_mem θ), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show ‖((r : ℂ) • torusMap 0 1 θ) j‖ ^ 2 = t by
          simp [Real.norm_of_nonneg hr0, norm_torusMap_unit θ j, hr_sq]]
    have hrt_cont : Continuous (fun θ : Fin d → ℝ ↦ (r : ℂ) • torusMap 0 1 θ) :=
      (continuous_const (y := (r : ℂ))).smul (TauCeti.continuous_torusMap 0 1)
    have hcontP (P : MvPolynomial (Fin d) ℂ) :
        Continuous (fun θ : Fin d → ℝ ↦ ‖MvPolynomial.eval ((r : ℂ) • torusMap 0 1 θ) P‖ ^ 2) :=
      ((differentiable_eval_mvPolynomial P).continuous.comp hrt_cont).norm.pow 2
    have hcontW (j : Fin d) :
        Continuous (fun θ : Fin d → ℝ ↦ ‖w j ((r : ℂ) • torusMap 0 1 θ)‖ ^ 2) :=
      ((hw_diff j).continuousOn.comp_continuous hrt_cont hz_mem).norm.pow 2
    rw [integral_sub (hcontP q).integrableOn_Icc (hcontP p).integrableOn_Icc,
      integral_Icc_norm_eval_mvPolynomial_sq q r, integral_Icc_norm_eval_mvPolynomial_sq p r,
      ← mul_sub, hQ r, hr_sq, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ (hcontW j).integrableOn_Icc] at hint_eq
    simp_rw [(hparse_w _).2] at hint_eq
    rw [← Finset.mul_sum, ← htsum_k] at hint_eq
    have hne : ((2 * Real.pi) ^ d * (1 - t) : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero d (by positivity)) (sub_ne_zero.mpr ht.2.ne')
    exact mul_left_cancel₀ hne (by linarith [hint_eq])
  have ha_zero := eq_zero_of_tsum_pow_eq_polynomial ha_nn (Nat.lt_succ_self _)
    (fun t ht ↦ (hpower t ht).1) (fun t ht ↦ (hpower t ht).2)
  refine ⟨D, fun j α hα ↦ ?_⟩
  have h1 : ‖c j α‖ ^ 2 ≤ ∑ j' : Fin d, ‖c j' α‖ ^ 2 :=
    Finset.single_le_sum (f := fun j' ↦ ‖c j' α‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j' : Fin d, ‖c j' α‖ ^ 2 ≤ a (∑ i, α i) :=
    Finset.single_le_sum (f := fun α' ↦ ∑ j' : Fin d, ‖c j' α'‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_degSet.mpr rfl)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (ha_zero _ hα ▸ h1.trans h2) (sq_nonneg _)))

/-- **Knese's Theorem 2.9 (1): Agler decomposition of a rational inner function implies a global
sum-of-squares polynomial identity.** -/
theorem PolydiscAglerDecomp.exists_sum_of_squares_of_rationalInner
    {d : ℕ} {f : (Fin d → ℂ) → ℂ} {L : Type u}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (m : PolydiscAglerDecomp f L)
    {p q : MvPolynomial (Fin d) ℂ}
    (hq : ∀ z ∈ polydisc d, MvPolynomial.eval z q ≠ 0)
    (hf : ∀ z ∈ polydisc d, f z = MvPolynomial.eval z p / MvPolynomial.eval z q)
    (hinner : IsPolydiscInner f) :
    ∃ (N : Fin d → ℕ) (A : (j : Fin d) → Fin (N j) → MvPolynomial (Fin d) ℂ),
      ∀ z : Fin d → ℂ,
        ‖MvPolynomial.eval z q‖ ^ 2 - ‖MvPolynomial.eval z p‖ ^ 2 =
          ∑ j : Fin d, (1 - ‖z j‖ ^ 2) * ∑ k : Fin (N j), ‖MvPolynomial.eval z (A j k)‖ ^ 2 := by
  classical
  obtain ⟨D, hc_zero⟩ := exists_degree_bound_taylorCoeff_of_rationalInner m hq hf hinner
  let w : Fin d → (Fin d → ℂ) → L := fun j z ↦ MvPolynomial.eval z q • m.decomp.P j (m.v z)
  have hw_diff (j : Fin d) : DifferentiableOn ℂ (w j) (polydisc d) :=
    (differentiable_eval_mvPolynomial q).differentiableOn.smul
      ((m.decomp.P j).differentiable.comp_differentiableOn m.differentiableOn_v)
  let c : Fin d → (Fin d → ℕ) → L := fun j α ↦ Complex.holomorphicTaylorCoeff (w j) 0 α
  let S_deg : Finset (Fin d → ℕ) := (Finset.range D).biUnion (degSet d)
  have hmem_S_deg (α : Fin d → ℕ) : α ∈ S_deg ↔ ∑ i, α i < D := by
    simp only [S_deg, Finset.mem_biUnion, Finset.mem_range, mem_degSet]
    exact ⟨fun ⟨k, hk, heq⟩ ↦ heq ▸ hk, fun h ↦ ⟨∑ i, α i, h, rfl⟩⟩
  have hw_poly (j : Fin d) (z : Fin d → ℂ) (hz : z ∈ polydisc d) :
      w j z = ∑ α ∈ S_deg, (∏ i : Fin d, z i ^ α i) • c j α := by
    have hsum := (Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      (isOpen_polydisc d) (isCompleteReinhardt_polydisc' d) (hw_diff j) hz).tsum_eq
    rw [← hsum, tsum_eq_sum]
    intro α hα; dsimp only [c, w]
    rw [hc_zero j α (by have := (hmem_S_deg α).not.mp hα; omega), smul_zero]
  let V : Fin d → Submodule ℂ L := fun j ↦ Submodule.span ℂ ((c j) '' (S_deg : Set (Fin d → ℕ)))
  have : ∀ j : Fin d, FiniteDimensional ℂ (V j) := fun j ↦
    FiniteDimensional.span_of_finite ℂ (S_deg.finite_toSet.image (c j))
  let N : Fin d → ℕ := fun j ↦ Module.finrank ℂ (V j)
  let b : (j : Fin d) → OrthonormalBasis (Fin (N j)) ℂ (V j) := fun j ↦ stdOrthonormalBasis ℂ (V j)
  let A : (j : Fin d) → Fin (N j) → MvPolynomial (Fin d) ℂ := fun j k ↦
    ∑ α ∈ S_deg, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α)
      ⟪((b j k : V j) : L), c j α⟫_ℂ
  have hsos_disc : ∀ z ∈ polydisc d,
      ‖MvPolynomial.eval z q‖ ^ 2 - ‖MvPolynomial.eval z p‖ ^ 2 =
        ∑ j : Fin d, (1 - ‖z j‖ ^ 2) * ∑ k : Fin (N j), ‖MvPolynomial.eval z (A j k)‖ ^ 2 := by
    intro z hz; rw [diag_mul_norm_eval_sq m hq hf hz]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
    have hw_mem : w j z ∈ V j := hw_poly j z hz ▸ Submodule.sum_mem _ fun α hα ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hα, rfl⟩)
    let u : V j := ⟨w j z, hw_mem⟩
    have heval_A (k : Fin (N j)) : MvPolynomial.eval z (A j k) = (b j).repr u k := by
      rw [OrthonormalBasis.repr_apply_apply]
      change MvPolynomial.eval z (A j k) = ⟪((b j k : V j) : L), w j z⟫_ℂ
      rw [hw_poly j z hz, inner_sum]; simp only [A, map_sum, MvPolynomial.eval_monomial]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [inner_smul_right, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; ring
    calc ‖w j z‖ ^ 2 = ‖(b j).repr u‖ ^ 2 := ((b j).repr.norm_map u).symm ▸ rfl
      _ = ∑ k : Fin (N j), ‖(b j).repr u k‖ ^ 2 := EuclideanSpace.norm_sq_eq ((b j).repr u)
      _ = ∑ k : Fin (N j), ‖MvPolynomial.eval z (A j k)‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [heval_A k]
  have hpol_all := sos_polarize_and_extend hsos_disc
  refine ⟨N, A, fun z ↦ ?_⟩
  have h := congrArg Complex.re (hpol_all z (star z))
  simp only [eval_conjPoly, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq, Complex.sub_re,
    Complex.ofReal_re, Complex.re_sum] at h
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  have h1 : (1 : ℂ) - ((‖z j‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : ∑ k : Fin (N j), ((‖MvPolynomial.eval z (A j k)‖ ^ 2 : ℝ) : ℂ) =
      ((∑ k : Fin (N j), ‖MvPolynomial.eval z (A j k)‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Knese's Theorem 2.9 (2): Finite-dimensional unitary realization of a rational inner function
admitting an Agler decomposition.** -/
theorem PolydiscAglerDecomp.exists_finiteDimensional_unitaryRealization_of_rationalInner
    {d : ℕ} {f : (Fin d → ℂ) → ℂ} {L : Type u}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (m : PolydiscAglerDecomp f L)
    {p q : MvPolynomial (Fin d) ℂ}
    (hq : ∀ z ∈ polydisc d, MvPolynomial.eval z q ≠ 0)
    (hf : ∀ z ∈ polydisc d, f z = MvPolynomial.eval z p / MvPolynomial.eval z q)
    (hinner : IsPolydiscInner f) :
    ∃ (N : Fin d → ℕ)
      (m' : PolydiscAglerDecomp f (PiLp 2 fun j : Fin d ↦ EuclideanSpace ℂ (Fin (N j)))),
      Nonempty (PolydiscUnitaryRealization m') := by
  obtain ⟨N, _, hsos⟩ := m.exists_sum_of_squares_of_rationalInner hq hf hinner
  obtain ⟨m', hm'⟩ := exists_finiteDimensional_polydiscAglerDecomp_of_sum_of_squares hq hf
    (fun z _ ↦ hsos z)
  exact ⟨N, m', hm'⟩

/-! ### Section 5: Concrete Rational Inner Witnesses -/

/-- **Coordinate rational inner witness.** On `polydisc (d + 1)`, the coordinate projection
`z ↦ z 0` (`p = X 0`, `q = 1`) is polydisc inner and admits an explicit sum-of-squares
decomposition and a finite-dimensional unitary realization. -/
theorem coord_exists_sum_of_squares_and_unitaryRealization (d : ℕ) :
    IsPolydiscInner (fun z : Fin (d + 1) → ℂ ↦ z 0) ∧
    (∃ (N : Fin (d + 1) → ℕ) (A : (j : Fin (d + 1)) → Fin (N j) → MvPolynomial (Fin (d + 1)) ℂ),
      ∀ z : Fin (d + 1) → ℂ,
        ‖MvPolynomial.eval z (1 : MvPolynomial (Fin (d + 1)) ℂ)‖ ^ 2 -
          ‖MvPolynomial.eval z (MvPolynomial.X 0 : MvPolynomial (Fin (d + 1)) ℂ)‖ ^ 2 =
          ∑ j : Fin (d + 1), (1 - ‖z j‖ ^ 2) *
            ∑ k : Fin (N j), ‖MvPolynomial.eval z (A j k)‖ ^ 2) ∧
    ∃ (N : Fin (d + 1) → ℕ)
      (m : PolydiscAglerDecomp (fun z : Fin (d + 1) → ℂ ↦ z 0)
        (PiLp 2 fun j : Fin (d + 1) ↦ EuclideanSpace ℂ (Fin (N j)))),
      Nonempty (PolydiscUnitaryRealization m) := by
  have hinner : IsPolydiscInner (fun z : Fin (d + 1) → ℂ ↦ z 0) := by
    refine ⟨⟨(differentiable_apply (0 : Fin (d + 1))).differentiableOn,
      fun z hz ↦ (mem_polydisc.mp hz 0).le⟩, ?_⟩
    filter_upwards [ae_mem_distinguishedTorus (d + 1)] with ζ hζ
    refine ⟨ζ 0, mem_distinguishedTorus.mp hζ 0, ?_⟩
    have hc : Continuous (fun r : ℝ ↦ (r : ℂ) * ζ 0) :=
      Complex.continuous_ofReal.mul continuous_const
    simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  let N : Fin (d + 1) → ℕ := fun j ↦ if j = 0 then 1 else 0
  let A : (j : Fin (d + 1)) → Fin (N j) → MvPolynomial (Fin (d + 1)) ℂ := fun _ _ ↦ 1
  have hsos : ∀ z : Fin (d + 1) → ℂ,
      ‖MvPolynomial.eval z (1 : MvPolynomial (Fin (d + 1)) ℂ)‖ ^ 2 -
        ‖MvPolynomial.eval z (MvPolynomial.X 0 : MvPolynomial (Fin (d + 1)) ℂ)‖ ^ 2 =
        ∑ j : Fin (d + 1), (1 - ‖z j‖ ^ 2) *
          ∑ k : Fin (N j), ‖MvPolynomial.eval z (A j k)‖ ^ 2 := fun z ↦ by
    rw [Finset.sum_eq_single (0 : Fin (d + 1))]
    · simp only [A, map_one, norm_one, one_pow, MvPolynomial.eval_X, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; simp [N]
    · intro j _ hj; simp [N, hj]
    · intro h; exact absurd (Finset.mem_univ 0) h
  obtain ⟨m, hm⟩ := exists_finiteDimensional_polydiscAglerDecomp_of_sum_of_squares
    (f := fun z : Fin (d + 1) → ℂ ↦ z 0) (p := MvPolynomial.X 0) (q := 1)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun z _ ↦ hsos z)
  exact ⟨hinner, ⟨N, A, hsos⟩, ⟨N, m, hm⟩⟩

/-- **Constant unimodular witness (`N = 0`).** On `polydisc d`, the constant function `z ↦ 1`
(`p = 1`, `q = 1`) is polydisc inner and admits the `N = 0` sum-of-squares decomposition and a
`0`-dimensional unitary realization on `PiLp 2 fun _ : Fin d ↦ EuclideanSpace ℂ (Fin 0)`. -/
theorem const_one_exists_sum_of_squares_and_zeroDimensional_unitaryRealization (d : ℕ) :
    IsPolydiscInner (fun _ : Fin d → ℂ ↦ (1 : ℂ)) ∧
    (∀ z : Fin d → ℂ,
      ‖MvPolynomial.eval z (1 : MvPolynomial (Fin d) ℂ)‖ ^ 2 -
        ‖MvPolynomial.eval z (1 : MvPolynomial (Fin d) ℂ)‖ ^ 2 =
        ∑ j : Fin d, (1 - ‖z j‖ ^ 2) *
          ∑ k : Fin ((0 : Fin d → ℕ) j),
            ‖MvPolynomial.eval z ((fun _ k ↦ Fin.elim0 k) j k)‖ ^ 2) ∧
    ∃ m : PolydiscAglerDecomp (fun _ : Fin d → ℂ ↦ (1 : ℂ))
        (PiLp 2 fun j : Fin d ↦ EuclideanSpace ℂ (Fin ((0 : Fin d → ℕ) j))),
      Nonempty (PolydiscUnitaryRealization m) := by
  have hsos : ∀ z : Fin d → ℂ,
      ‖MvPolynomial.eval z (1 : MvPolynomial (Fin d) ℂ)‖ ^ 2 -
        ‖MvPolynomial.eval z (1 : MvPolynomial (Fin d) ℂ)‖ ^ 2 =
        ∑ j : Fin d, (1 - ‖z j‖ ^ 2) *
          ∑ k : Fin ((0 : Fin d → ℕ) j),
            ‖MvPolynomial.eval z ((fun _ k ↦ Fin.elim0 k) j k)‖ ^ 2 := fun _ ↦ by simp
  obtain ⟨m, hm⟩ := exists_finiteDimensional_polydiscAglerDecomp_of_sum_of_squares
    (f := fun _ : Fin d → ℂ ↦ (1 : ℂ)) (p := 1) (q := 1)
    (N := (0 : Fin d → ℕ)) (A := fun _ k ↦ Fin.elim0 k)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun z _ ↦ hsos z)
  exact ⟨⟨⟨differentiableOn_const 1, fun _ _ ↦ by simp⟩,
    ae_of_all _ fun _ ↦ ⟨1, by simp, tendsto_const_nhds⟩⟩, hsos, m, hm⟩

end OperatorDilation
