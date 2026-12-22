module

public import PaperLib.Dynamics.Hyperbolic.Splitting
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.Analysis.Normed.Group.CompatibleNorm
public import TauCeti.Analysis.Normed.Operator.Exponential

import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Analysis.Normed.Module.Complexification
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# Shifted Exponential Dichotomies and Center-Stable Adapted Norms

This module establishes the shifted continuous exponential dichotomy and Mather adapted norm
splitting for any bounded linear operator `A : E →L[ℝ] E` on a finite-dimensional real normed
space whose characteristic polynomial has at least one complex root with positive real part:

1. **Idempotent topological splitting**: `Dynamics.idempotentProdEquiv` constructs the topological
   linear isomorphism `(range P) × (ker P) ≃L[ℝ] E` induced by any continuous idempotent
   projection `P : E →L[ℝ] E`.
2. **Shifted continuous exponential dichotomy**:
   `Dynamics.exists_shifted_dichotomy_of_charpoly_pos_re` shifts `A - c • 1` by a positive `c > 0`
   strictly below the smallest positive real part of all complex roots of `A.charpoly`, yielding a
   continuous exponential dichotomy with nontrivial unstable subspace `ker P`.
3. **Mather adapted splitting for center-stable/unstable dynamics**:
   `Dynamics.exists_centerStable_adapted_splitting` and
   `Dynamics.exists_centerStable_adapted_spaces` construct an equivalent complete `AddGroupNorm E`
   and block operators `(A_cs, A_u)` on `(range P) × (ker P)` conjugating `exp (1 • A)` with
   `‖A_cs‖ ≤ α`, `‖A_u⁻¹‖ ≤ β⁻¹`, `0 ≤ α < β`, and `1 < β` (allowing `α ≥ 1` so center-stable
   directions are accommodated).

## Main declarations

- `Dynamics.idempotentProdEquiv`, `Dynamics.idempotentProdEquiv_def`,
  `Dynamics.idempotentProdEquiv_apply`, `Dynamics.idempotentProdEquiv_symm_apply_fst_coe`,
  `Dynamics.idempotentProdEquiv_symm_apply_snd_coe`.
- `Dynamics.exists_shifted_dichotomy_of_charpoly_pos_re`.
- `Dynamics.exists_centerStable_adapted_splitting`.
- `Dynamics.exists_centerStable_adapted_spaces`.

Every declaration in this module uses only standard Lean axioms.

## References

* Nikita Karagodin, Yury Polyanskiy, Philippe Rigollet, *Clustering in Causal Attention
  Masking*, arXiv:2411.04990 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Set Function Filter Topology Metric Polynomial
open scoped NNReal Uniformity

section ShiftedDichotomy

private lemma idempotent_apply_self' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (v : E) :
    P (P v) = P v := by
  have h := DFunLike.congr_fun hP.eq v
  simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using h

private lemma exp_smul_commute_of_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X P : E →L[ℝ] E} (hXP : Commute X P) (t : ℝ) (v : E) :
    NormedSpace.exp (t • X) (P v) = P (NormedSpace.exp (t • X) v) := by
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun r : ℝ ↦ P (NormedSpace.exp (r • X) v))
        (X (P (NormedSpace.exp (s • X) v))) (Set.Ici s) s := fun s _ ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • X) v)
        (X (NormedSpace.exp (s • X) v)) s := by
      simpa [mul_apply_eq_comp] using
        (hasDerivAt_exp_smul_const' X s).clm_apply (hasDerivAt_const s v)
    have hcomm := DFunLike.congr_fun hXP.eq (NormedSpace.exp (s • X) v)
    simp only [mul_apply_eq_comp] at hcomm
    exact (P.hasFDerivAt.comp_hasDerivAt s hd).hasDerivWithinAt.congr_deriv hcomm.symm
  have hcont : ContinuousOn (fun r : ℝ ↦ P (NormedSpace.exp (r • X) v)) (Set.Ici 0) :=
    (P.continuous.comp ((differentiable_exp_smul_const ℝ X).continuous.clm_apply
      continuous_const)).continuousOn
  rcases le_total 0 t with ht | ht
  · have heq := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hcont hderiv ht
    simpa using heq.symm
  · have hderiv' : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun r : ℝ ↦ P (NormedSpace.exp (r • (-X)) v))
          ((-X) (P (NormedSpace.exp (s • (-X)) v))) (Set.Ici s) s := fun s _ ↦ by
      have hd : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • (-X)) v)
          ((-X) (NormedSpace.exp (s • (-X)) v)) s := by
        simpa [mul_apply_eq_comp] using
          (hasDerivAt_exp_smul_const' (-X) s).clm_apply (hasDerivAt_const s v)
      have hcomm := DFunLike.congr_fun hXP.neg_left.eq (NormedSpace.exp (s • (-X)) v)
      simp only [mul_apply_eq_comp] at hcomm
      exact (P.hasFDerivAt.comp_hasDerivAt s hd).hasDerivWithinAt.congr_deriv hcomm.symm
    have hcont' : ContinuousOn (fun r : ℝ ↦ P (NormedSpace.exp (r • (-X)) v)) (Set.Ici 0) :=
      (P.continuous.comp ((differentiable_exp_smul_const ℝ (-X)).continuous.clm_apply
        continuous_const)).continuousOn
    have heq := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
      hcont' hderiv' (neg_nonneg.mpr ht)
    have hneg : (-t) • (-X) = t • X := by rw [neg_smul, smul_neg, neg_neg]
    rw [hneg] at heq
    simpa using heq.symm

section IdempotentSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Topological linear splitting `(range P) × (ker P) ≃L[ℝ] E` induced by any continuous
idempotent projection `P : E →L[ℝ] E`. -/
noncomputable def idempotentProdEquiv {P : E →L[ℝ] E} (hP : IsIdempotentElem P) :
    (LinearMap.range (P : E →ₗ[ℝ] E) × LinearMap.ker (P : E →ₗ[ℝ] E)) ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (((LinearMap.range (P : E →ₗ[ℝ] E)).subtypeL.comp
        (ContinuousLinearMap.fst ℝ _ (LinearMap.ker (P : E →ₗ[ℝ] E)))) +
      ((LinearMap.ker (P : E →ₗ[ℝ] E)).subtypeL.comp
        (ContinuousLinearMap.snd ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) _)))
    ((P.codRestrict (LinearMap.range (P : E →ₗ[ℝ] E)) (fun v ↦ ⟨v, rfl⟩)).prod
      ((ContinuousLinearMap.id ℝ E - P).codRestrict (LinearMap.ker (P : E →ₗ[ℝ] E))
        (fun v ↦ by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
            ContinuousLinearMap.id_apply, map_sub, idempotent_apply_self' hP, sub_self])))
    (ContinuousLinearMap.ext fun v ↦ add_sub_cancel (P v) v)
    (ContinuousLinearMap.ext fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ by
      obtain ⟨w, rfl⟩ := hx
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy
      have hPw : P (P w + y) = P w := by
        rw [map_add, idempotent_apply_self' hP, hy, add_zero]
      apply Prod.ext
      · exact Subtype.ext hPw
      · apply Subtype.ext
        change (P w + y) - P (P w + y) = y
        rw [hPw, add_sub_cancel_left])

/-- Definitional expansion of `Dynamics.idempotentProdEquiv`. -/
lemma idempotentProdEquiv_def {P : E →L[ℝ] E} (hP : IsIdempotentElem P) :
    (idempotentProdEquiv hP :
      (LinearMap.range (P : E →ₗ[ℝ] E) × LinearMap.ker (P : E →ₗ[ℝ] E)) → E) =
      fun z ↦ (z.1 : E) + (z.2 : E) := rfl

@[simp, grind =]
lemma idempotentProdEquiv_apply {P : E →L[ℝ] E} (hP : IsIdempotentElem P)
    (z : LinearMap.range (P : E →ₗ[ℝ] E) × LinearMap.ker (P : E →ₗ[ℝ] E)) :
    idempotentProdEquiv hP z = (z.1 : E) + (z.2 : E) := rfl

@[simp, grind =]
lemma idempotentProdEquiv_symm_apply_fst_coe {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (v : E) :
    (((idempotentProdEquiv hP).symm v).1 : E) = P v := rfl

@[simp, grind =]
lemma idempotentProdEquiv_symm_apply_snd_coe {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (v : E) :
    (((idempotentProdEquiv hP).symm v).2 : E) = v - P v := rfl

end IdempotentSplitting

section ShiftedExponentialDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma coe_pow_clm (A : E →L[ℝ] E) (n : ℕ) (v : E) :
    (A ^ n) v = ((A : E →ₗ[ℝ] E) ^ n) v := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change A ((A ^ k) v) = (A : E →ₗ[ℝ] E) (((A : E →ₗ[ℝ] E) ^ k) v)
    rw [ih]; rfl

omit [FiniteDimensional ℝ E] in
private lemma coe_aeval_clm (A : E →L[ℝ] E) (p : ℝ[X]) :
    ((Polynomial.aeval A p : E →L[ℝ] E) : E →ₗ[ℝ] E) = Polynomial.aeval (A : E →ₗ[ℝ] E) p := by
  refine Polynomial.induction_on' p (fun p₁ p₂ ih₁ ih₂ ↦ ?_) (fun n r ↦ ?_)
  · simp [ih₁, ih₂]
  · ext v
    simp [Algebra.algebraMap_eq_smul_one]

/-- **Shifted continuous exponential dichotomy**: if `A : E →L[ℝ] E` on a finite-dimensional real
normed space has a complex characteristic polynomial root with `0 < z.re`, then shifting `A - c • 1`
by a positive `c > 0` below all positive real parts yields a continuous exponential dichotomy with
idempotent `P` commuting with `A` and nontrivial unstable subspace `ker P`. -/
theorem exists_shifted_dichotomy_of_charpoly_pos_re (A : E →L[ℝ] E)
    (hpos : ∃ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    ∃ (c : ℝ) (P : E →L[ℝ] E) (K α₀ : ℝ≥0),
      0 < c ∧ 0 < K ∧ 0 < α₀ ∧
      IsIdempotentElem P ∧ Commute A P ∧
      Nontrivial (LinearMap.ker (P : E →ₗ[ℝ] E)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : E,
        ‖NormedSpace.exp (t • (A - c • (1 : E →L[ℝ] E))) (P v)‖ ≤
          K * Real.exp (-α₀ * t) * ‖v‖) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ v : E,
        ‖NormedSpace.exp (t • (A - c • (1 : E →L[ℝ] E))) (v - P v)‖ ≤
          K * Real.exp (α₀ * t) * ‖v‖) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨z₀, hz₀, hz₀_re⟩ := hpos
  let p : ℝ[X] := (A : E →ₗ[ℝ] E).charpoly
  have hp_monic : p.Monic := LinearMap.charpoly_monic (A : E →ₗ[ℝ] E)
  let q : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hq0 : q ≠ 0 := (hp_monic.map (algebraMap ℝ ℂ)).ne_zero
  let S : Finset ℂ := q.roots.toFinset.filter (fun z : ℂ ↦ 0 < z.re)
  have hz₀_q : q.eval z₀ = 0 := by
    rw [Polynomial.eval_map_algebraMap]
    exact hz₀
  have hz₀_S : z₀ ∈ S :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq0).mpr hz₀_q), hz₀_re⟩
  obtain ⟨z_min, hz_min, hmin⟩ := S.exists_min_image (fun z : ℂ ↦ z.re) ⟨z₀, hz₀_S⟩
  have hz_min_re : 0 < z_min.re := (Finset.mem_filter.mp hz_min).2
  let c : ℝ := z_min.re / 2
  have hc_pos : 0 < c := half_pos hz_min_re
  let B : E →L[ℝ] E := A - c • (1 : E →L[ℝ] E)
  let pB : ℝ[X] := p.comp (X + C c)
  have hpB : Polynomial.aeval B pB = 0 := by
    rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one]
    have hBA : B + c • (1 : E →L[ℝ] E) = A := sub_add_cancel A (c • (1 : E →L[ℝ] E))
    rw [hBA]
    ext v
    have hch := DFunLike.congr_fun (LinearMap.aeval_self_charpoly (A : E →ₗ[ℝ] E)) v
    have hcoe := DFunLike.congr_fun (coe_aeval_clm A p) v
    change (Polynomial.aeval A p) v = 0
    rw [← ContinuousLinearMap.coe_coe, hcoe]
    exact hch
  have hroots : ∀ z : ℂ, Polynomial.aeval z pB = 0 → z.re ≠ 0 := by
    intro z hz hre
    rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at hz
    have hw_eval : q.eval (z + c • (1 : ℂ)) = 0 := by
      rw [Polynomial.eval_map_algebraMap]
      exact hz
    have hw_re : 0 < (z + c • (1 : ℂ)).re := by
      simp [hre, hc_pos]
    have hw_S : z + c • (1 : ℂ) ∈ S :=
      Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq0).mpr hw_eval), hw_re⟩
    have hle := hmin (z + c • (1 : ℂ)) hw_S
    simp only [Complex.add_re, hre, Complex.real_smul, mul_one, zero_add] at hle
    dsimp [c] at hle
    linarith
  obtain ⟨P, hP, hBP, K, α₀, hK, hα₀, hs, hu⟩ :=
    B.exists_projection_exponential_bounds_of_aeval_eq_zero hpB hroots
  have hAP : Commute A P := by
    rw [show A = B + c • (1 : E →L[ℝ] E) from (sub_add_cancel A _).symm]
    exact hBP.add_left ((Commute.one_left P).smul_left c)
  have hker_nontriv : Nontrivial (LinearMap.ker (P : E →ₗ[ℝ] E)) := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have hP_id : ∀ v : E, P v = v := fun v ↦ by
      have hk : (⟨v - P v, by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
            idempotent_apply_self' hP, sub_self]⟩ : LinearMap.ker (P : E →ₗ[ℝ] E)) = 0 :=
        Subsingleton.elim _ _
      exact (sub_eq_zero.mp (congr_arg Subtype.val hk)).symm
    have hq_char : ((A : E →ₗ[ℝ] E).baseChange ℂ).charpoly = q :=
      LinearMap.charpoly_baseChange (A : E →ₗ[ℝ] E) ℂ
    have heig : Module.End.HasEigenvalue ((A : E →ₗ[ℝ] E).baseChange ℂ) z₀ := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, hq_char, Polynomial.IsRoot.def]
      exact hz₀_q
    obtain ⟨u, hu_vec⟩ := heig.exists_hasEigenvector
    let w : TauCeti.Complexification E := TauCeti.tensorEquivComplexification E u
    have hw_ne : w ≠ 0 := fun hw0 ↦
      hu_vec.2 ((TauCeti.tensorEquivComplexification E).map_eq_zero_iff.mp hw0)
    have hAw : A.complexify w = z₀ • w := by
      dsimp [w]
      rw [← ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_complexify,
        ← LinearMap.tensorEquivComplexification_baseChange]
      have hu_eq : (A : E →ₗ[ℝ] E).baseChange ℂ u = z₀ • u :=
        Module.End.mem_eigenspace_iff.mp hu_vec.1
      rw [hu_eq, map_smul]
    have hBw : B.complexify w = (z₀ - (c : ℂ)) • w := by
      have hB_eq : B.complexify =
          A.complexify - (c : ℂ) • (1 : TauCeti.Complexification E →L[ℂ] _) := by
        ext x <;> simp [B]
      rw [hB_eq, sub_apply, smul_apply, one_apply_eq_self, hAw, sub_smul]
    let δ : ℝ := (z₀.re - c) + (α₀ : ℝ)
    have hzc_pos : 0 < z₀.re - c := by
      have hle := hmin z₀ hz₀_S
      dsimp [c]
      linarith
    have hδ_pos : 0 < δ := add_pos hzc_pos hα₀
    let t : ℝ := max 1 (K : ℝ) / δ
    have ht_nonneg : 0 ≤ t := div_nonneg (le_trans zero_le_one (le_max_left 1 _)) hδ_pos.le
    have hexp_op : ‖NormedSpace.exp (t • B)‖ ≤ (K : ℝ) * Real.exp (-(α₀ : ℝ) * t) :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
        simpa only [hP_id v] using hs t ht_nonneg v
    let μ : ℂ := z₀ - (c : ℂ)
    let γ : ℝ → TauCeti.Complexification E := fun s ↦ (NormedSpace.exp (s • B)).complexify w
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (μ • γ s) s := fun s ↦ by
      let ev : (E →L[ℝ] E) →L[ℝ] TauCeti.Complexification E :=
        LinearMap.mkContinuous
          { toFun := fun T ↦ T.complexify w
            map_add' := fun T₁ T₂ ↦ by
              have hadd := (ContinuousLinearMap.complexifyₗᵢ E E).map_add T₁ T₂
              simp only [ContinuousLinearMap.complexifyₗᵢ_apply] at hadd
              rw [hadd, add_apply]
            map_smul' := fun r T ↦ by
              have hsmul := (ContinuousLinearMap.complexifyₗᵢ E E).map_smul r T
              simp only [ContinuousLinearMap.complexifyₗᵢ_apply] at hsmul
              rw [RingHom.id_apply, hsmul, smul_apply] }
          ‖w‖ fun T ↦ by
            simpa only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.norm_complexify,
              mul_comm] using T.complexify.le_opNorm w
      have hd := ev.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const B s)
      refine hd.congr_deriv ?_
      change ((NormedSpace.exp (s • B) * B).complexify) w =
        μ • ((NormedSpace.exp (s • B)).complexify w)
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.complexify_comp,
        ContinuousLinearMap.comp_apply, hBw, map_smul]
    have hprod_deriv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ Complex.exp (-(r : ℂ) * μ) • γ r) 0 s :=
      fun s ↦ by
        have hd1 : HasDerivAt (fun r : ℝ ↦ Complex.exp (-(r : ℂ) * μ))
            (Complex.exp (-(s : ℂ) * μ) * (-μ)) s := by
          have hlin : HasDerivAt (fun r : ℝ ↦ -(r : ℂ) * μ) (-μ) s := by
            simpa using (((Complex.ofRealCLM.hasDerivAt (x := s)).neg).mul_const μ)
          exact (Complex.hasDerivAt_exp _).comp s hlin
        have hd := hd1.smul (hγ_deriv s)
        refine hd.congr_deriv ?_
        rw [smul_smul, ← add_smul, mul_neg, add_neg_cancel, zero_smul]
    have hconst : Complex.exp (-(t : ℂ) * μ) • γ t = Complex.exp (-((0 : ℝ) : ℂ) * μ) • γ 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hprod_deriv s).differentiableAt)
        (fun s ↦ (hprod_deriv s).deriv) t 0
    have hγ0 : γ 0 = w := by
      simp only [γ, zero_smul, NormedSpace.exp_zero]
      rw [ContinuousLinearMap.one_def, ContinuousLinearMap.complexify_id,
        ContinuousLinearMap.id_apply]
    rw [hγ0, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_smul] at hconst
    have h_eig_exp : γ t = Complex.exp ((t : ℂ) * μ) • w := by
      have hmul := congr_arg (fun z : TauCeti.Complexification E ↦ Complex.exp ((t : ℂ) * μ) • z)
        hconst
      simpa only [smul_smul, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero,
        one_smul] using hmul
    have hnorm_lhs : ‖γ t‖ = Real.exp (t * (z₀.re - c)) * ‖w‖ := by
      rw [h_eig_exp, norm_smul, Complex.norm_exp]
      simp [μ, Complex.mul_re]
    have hnorm_rhs : ‖γ t‖ ≤ (K : ℝ) * Real.exp (-(α₀ : ℝ) * t) * ‖w‖ := by
      dsimp only [γ]
      calc
        ‖(NormedSpace.exp (t • B)).complexify w‖
            ≤ ‖(NormedSpace.exp (t • B)).complexify‖ * ‖w‖ :=
              ContinuousLinearMap.le_opNorm _ w
        _ = ‖NormedSpace.exp (t • B)‖ * ‖w‖ := by rw [ContinuousLinearMap.norm_complexify]
        _ ≤ (K : ℝ) * Real.exp (-(α₀ : ℝ) * t) * ‖w‖ :=
              mul_le_mul_of_nonneg_right hexp_op (norm_nonneg w)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have h_exp_le : Real.exp (t * (z₀.re - c)) ≤ (K : ℝ) * Real.exp (-(α₀ : ℝ) * t) :=
      le_of_mul_le_mul_right (hnorm_lhs ▸ hnorm_rhs) hw_pos
    have h_prod : Real.exp (t * δ) ≤ (K : ℝ) := by
      calc
        Real.exp (t * δ) = Real.exp (t * (z₀.re - c) + (α₀ : ℝ) * t) := by
          dsimp [δ]; ring_nf
        _ = Real.exp (t * (z₀.re - c)) * Real.exp ((α₀ : ℝ) * t) := Real.exp_add _ _
        _ ≤ ((K : ℝ) * Real.exp (-(α₀ : ℝ) * t)) * Real.exp ((α₀ : ℝ) * t) :=
              mul_le_mul_of_nonneg_right h_exp_le (Real.exp_pos _).le
        _ = (K : ℝ) * (Real.exp (-(α₀ : ℝ) * t) * Real.exp ((α₀ : ℝ) * t)) := by ring
        _ = (K : ℝ) := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    have htδ : t * δ = max 1 (K : ℝ) := div_mul_cancel₀ _ hδ_pos.ne'
    rw [htδ] at h_prod
    have h_contra := (Real.add_one_le_exp (max 1 (K : ℝ))).trans h_prod
    linarith [le_max_right 1 (K : ℝ)]
  exact ⟨c, P, K, α₀, hc_pos, hK, hα₀, hP, hAP, hker_nontriv, hs, hu⟩

private lemma hasDiscreteDichotomyWith_expEquiv_one {B P : E →L[ℝ] E} {K α₀ : ℝ≥0}
    (hP : IsIdempotentElem P) (hBP : Commute B P) (hα₀ : 0 < α₀)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖NormedSpace.exp (t • B) (P v)‖ ≤ K * Real.exp (-α₀ * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • B) (v - P v)‖ ≤ K * Real.exp (α₀ * t) * ‖v‖) :
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    HasDiscreteDichotomyWith (ContinuousLinearMap.expEquiv ((1 : ℝ) • B)) P
      (max 1 (K : ℝ)) (Real.exp (-(α₀ : ℝ))) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let T := ContinuousLinearMap.expEquiv ((1 : ℝ) • B)
  have hT_comm : Commute (T : E →L[ℝ] E) P := by
    ext v
    simp only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe, T,
      ContinuousLinearMap.expEquiv_apply]
    exact exp_smul_commute_of_commute hBP 1 v
  have hT_pow : ∀ (n : ℕ) (v : E), (T ^ n) v = NormedSpace.exp ((n : ℝ) • B) v := by
    intro n v
    induction n with
    | zero =>
      rw [pow_zero]
      change (1 : E ≃L[ℝ] E) v = NormedSpace.exp (((0 : ℕ) : ℝ) • B) v
      simp only [Nat.cast_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
      rfl
    | succ k ih =>
      rw [pow_succ']
      change T ((T ^ k) v) = NormedSpace.exp (((k + 1 : ℕ) : ℝ) • B) v
      rw [ih]
      dsimp only [T]
      rw [ContinuousLinearMap.expEquiv_apply, ← ContinuousLinearMap.exp_add_smul_apply,
        show (1 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring]
  have hTsymm_pow : ∀ (n : ℕ) (v : E), (T.symm ^ n) v = NormedSpace.exp ((-(n : ℝ)) • B) v := by
    intro n v
    induction n with
    | zero =>
      rw [pow_zero]
      change (1 : E ≃L[ℝ] E) v = NormedSpace.exp ((-((0 : ℕ) : ℝ)) • B) v
      simp only [Nat.cast_zero, neg_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
      rfl
    | succ k ih =>
      rw [pow_succ']
      change T.symm ((T.symm ^ k) v) = NormedSpace.exp ((-((k + 1 : ℕ) : ℝ)) • B) v
      rw [ih]
      dsimp only [T]
      rw [ContinuousLinearMap.expEquiv_symm_apply, ← neg_smul,
        ← ContinuousLinearMap.exp_add_smul_apply,
        show -(1 : ℝ) + -(k : ℝ) = -((k + 1 : ℕ) : ℝ) by push_cast; ring]
  refine ⟨hP, hT_comm, le_max_left 1 _, Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα₀), fun n v ↦ ?_, fun n v ↦ ?_⟩
  · rw [hT_pow]
    calc
      ‖NormedSpace.exp ((n : ℝ) • B) (P v)‖
          ≤ (K : ℝ) * Real.exp (-(α₀ : ℝ) * (n : ℝ)) * ‖v‖ := hs n (Nat.cast_nonneg n) v
      _ = (K : ℝ) * (Real.exp (-(α₀ : ℝ))) ^ n * ‖v‖ := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ max 1 (K : ℝ) * (Real.exp (-(α₀ : ℝ))) ^ n * ‖v‖ := by
          gcongr; exact le_max_right 1 _
  · rw [hTsymm_pow]
    calc
      ‖NormedSpace.exp ((-(n : ℝ)) • B) (v - P v)‖
          ≤ (K : ℝ) * Real.exp ((α₀ : ℝ) * (-(n : ℝ))) * ‖v‖ :=
            hu (-(n : ℝ)) (neg_nonpos.mpr (Nat.cast_nonneg n)) v
      _ = (K : ℝ) * (Real.exp (-(α₀ : ℝ))) ^ n * ‖v‖ := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ max 1 (K : ℝ) * (Real.exp (-(α₀ : ℝ))) ^ n * ‖v‖ := by
          gcongr; exact le_max_right 1 _

/-- **Mather adapted splitting for center-stable/unstable linear dynamics**: given `A : E →L[ℝ] E`
on a finite-dimensional real normed space with a complex charpoly root `z` (`0 < z.re`), there
exist an idempotent `P` commuting with `A`, an equivalent complete `AddGroupNorm E`, real constants
`0 ≤ α < β` with `1 < β` (allowing `α ≥ 1`), and block operators `(A_cs, A_u)` on
`(range P) × (ker P)` conjugating `exp (1 • A)` via `idempotentProdEquiv hP` with `‖A_cs‖ ≤ α`
and `‖A_u⁻¹‖ ≤ β⁻¹` in the adapted norm. -/
theorem exists_centerStable_adapted_splitting (A : E →L[ℝ] E)
    (hpos : ∃ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    ∃ (P : E →L[ℝ] E) (hP : IsIdempotentElem P) (N : AddGroupNorm E)
      (hunif : 𝓤 E = @uniformity E N.toNormedAddCommGroup.toUniformSpace)
      (α β : ℝ),
      Commute A P ∧
      Nontrivial (LinearMap.ker (P : E →ₗ[ℝ] E)) ∧
      (∀ (r : ℝ) (v : E), N (r • v) = |r| * N v) ∧
      (let _ : NormedAddCommGroup E := N.toNormedAddCommGroupOfUniformity hunif
       CompleteSpace E) ∧
      0 ≤ α ∧ α < β ∧ 1 < β ∧
      ∃ (A_cs : LinearMap.range (P : E →ₗ[ℝ] E) →L[ℝ] LinearMap.range (P : E →ₗ[ℝ] E))
        (A_u : LinearMap.ker (P : E →ₗ[ℝ] E) ≃L[ℝ] LinearMap.ker (P : E →ₗ[ℝ] E)),
        (∀ z : LinearMap.range (P : E →ₗ[ℝ] E) × LinearMap.ker (P : E →ₗ[ℝ] E),
          NormedSpace.exp ((1 : ℝ) • A) (idempotentProdEquiv hP z) =
            idempotentProdEquiv hP (A_cs z.1, A_u z.2)) ∧
        (∀ x : LinearMap.range (P : E →ₗ[ℝ] E), N (A_cs x : E) ≤ α * N (x : E)) ∧
        (∀ y : LinearMap.ker (P : E →ₗ[ℝ] E), N (A_u.symm y : E) ≤ β⁻¹ * N (y : E)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  obtain ⟨c, P, K, α₀, hc_pos, _, hα₀, hP, hAP, hker_nontriv, hs, hu⟩ :=
    exists_shifted_dichotomy_of_charpoly_pos_re A hpos
  let B : E →L[ℝ] E := A - c • (1 : E →L[ℝ] E)
  have hBP : Commute B P := by
    rw [show B = A - c • (1 : E →L[ℝ] E) from rfl]
    exact hAP.sub_left ((Commute.one_left P).smul_left c)
  let T_shift : E ≃L[ℝ] E := ContinuousLinearMap.expEquiv ((1 : ℝ) • B)
  let lam : ℝ := Real.exp (-(α₀ : ℝ))
  have hdich : HasDiscreteDichotomyWith T_shift P (max 1 (K : ℝ)) lam :=
    hasDiscreteDichotomyWith_expEquiv_one hP hBP hα₀ hs hu
  let N : AddGroupNorm E := matherAddGroupNorm hdich le_rfl
  have hunif : 𝓤 E = @uniformity E N.toNormedAddCommGroup.toUniformSpace :=
    uniformity_eq_matherAddGroupNorm hdich le_rfl
  let T : E ≃L[ℝ] E := ContinuousLinearMap.expEquiv ((1 : ℝ) • A)
  have hT_comm : ∀ v : E, T (P v) = P (T v) := fun v ↦ by
    dsimp only [T]
    rw [ContinuousLinearMap.expEquiv_apply, ContinuousLinearMap.expEquiv_apply]
    exact exp_smul_commute_of_commute hAP 1 v
  have hTsymm_comm : ∀ v : E, T.symm (P v) = P (T.symm v) := fun v ↦ by
    dsimp only [T]
    rw [ContinuousLinearMap.expEquiv_symm_apply, ContinuousLinearMap.expEquiv_symm_apply,
      ← neg_smul]
    exact exp_smul_commute_of_commute hAP (-1) v
  have hT_scale : ∀ v : E, T v = Real.exp c • T_shift v := by
    intro v
    have hA_split : (1 : ℝ) • A = (1 : ℝ) • B + c • (1 : E →L[ℝ] E) := by
      dsimp [B]; rw [one_smul, one_smul, sub_add_cancel]
    have hcomm_bc : Commute ((1 : ℝ) • B) (c • (1 : E →L[ℝ] E)) :=
      (Commute.one_right _).smul_right c
    have hexp_c : NormedSpace.exp (c • (1 : E →L[ℝ] E)) =
        (Real.exp c) • (1 : E →L[ℝ] E) := by
      rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
        ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one]
    dsimp only [T, T_shift]
    rw [ContinuousLinearMap.expEquiv_apply, ContinuousLinearMap.expEquiv_apply,
      hA_split, NormedSpace.exp_add_of_commute hcomm_bc, hexp_c]
    change NormedSpace.exp ((1 : ℝ) • B) ((Real.exp c • (1 : E →L[ℝ] E)) v) = _
    rw [smul_apply, one_apply_eq_self, map_smul]
  have hTsymm_scale : ∀ v : E, T.symm v = Real.exp (-c) • T_shift.symm v := by
    intro v
    have hA_split : -((1 : ℝ) • A) = -((1 : ℝ) • B) + (-c) • (1 : E →L[ℝ] E) := by
      dsimp [B]
      rw [one_smul, one_smul, neg_sub, sub_eq_add_neg, neg_smul]
      abel
    have hcomm_bc : Commute (-((1 : ℝ) • B)) ((-c) • (1 : E →L[ℝ] E)) :=
      (Commute.one_right _).smul_right (-c)
    have hexp_c : NormedSpace.exp ((-c) • (1 : E →L[ℝ] E)) =
        (Real.exp (-c)) • (1 : E →L[ℝ] E) := by
      rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
        ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one]
    dsimp only [T, T_shift]
    rw [ContinuousLinearMap.expEquiv_symm_apply, ContinuousLinearMap.expEquiv_symm_apply,
      hA_split, NormedSpace.exp_add_of_commute hcomm_bc, hexp_c]
    change NormedSpace.exp (-((1 : ℝ) • B)) ((Real.exp (-c) • (1 : E →L[ℝ] E)) v) = _
    rw [smul_apply, one_apply_eq_self, map_smul]
  have hT_range : ∀ x ∈ LinearMap.range (P : E →ₗ[ℝ] E),
      (T : E →L[ℝ] E) x ∈ LinearMap.range (P : E →ₗ[ℝ] E) := by
    rintro _ ⟨w, rfl⟩
    exact ⟨T w, (hT_comm w).symm⟩
  have hT_ker : ∀ y ∈ LinearMap.ker (P : E →ₗ[ℝ] E),
      (T : E →L[ℝ] E) y ∈ LinearMap.ker (P : E →ₗ[ℝ] E) := by
    intro y hy
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy ⊢
    change P (T y) = 0
    rw [← hT_comm y, hy, map_zero]
  have hTsymm_ker : ∀ y ∈ LinearMap.ker (P : E →ₗ[ℝ] E),
      (T.symm : E →L[ℝ] E) y ∈ LinearMap.ker (P : E →ₗ[ℝ] E) := by
    intro y hy
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy ⊢
    change P (T.symm y) = 0
    rw [← hTsymm_comm y, hy, map_zero]
  let A_cs : LinearMap.range (P : E →ₗ[ℝ] E) →L[ℝ] LinearMap.range (P : E →ₗ[ℝ] E) :=
    (T : E →L[ℝ] E).restrict hT_range
  let A_u_fwd : LinearMap.ker (P : E →ₗ[ℝ] E) →L[ℝ] LinearMap.ker (P : E →ₗ[ℝ] E) :=
    (T : E →L[ℝ] E).restrict hT_ker
  let A_u_inv : LinearMap.ker (P : E →ₗ[ℝ] E) →L[ℝ] LinearMap.ker (P : E →ₗ[ℝ] E) :=
    (T.symm : E →L[ℝ] E).restrict hTsymm_ker
  let A_u : LinearMap.ker (P : E →ₗ[ℝ] E) ≃L[ℝ] LinearMap.ker (P : E →ₗ[ℝ] E) :=
    ContinuousLinearEquiv.ofContinuousLinearMap A_u_fwd A_u_inv
      (ContinuousLinearMap.ext fun y ↦ Subtype.ext (T.apply_symm_apply (y : E)))
      (ContinuousLinearMap.ext fun y ↦ Subtype.ext (T.symm_apply_apply (y : E)))
  let α : ℝ := Real.exp (c - (α₀ : ℝ))
  let β : ℝ := Real.exp (c + (α₀ : ℝ))
  have hα_nonneg : 0 ≤ α := (Real.exp_pos _).le
  have hαβ : α < β := Real.exp_lt_exp.mpr (by linarith [NNReal.coe_pos.mpr hα₀])
  have hβ1 : 1 < β := Real.one_lt_exp_iff.mpr (add_pos hc_pos hα₀)
  refine ⟨P, hP, N, hunif, α, β, hAP, hker_nontriv,
    fun r v ↦ by simpa only [N, matherAddGroupNorm_apply] using matherAdaptedNorm_smul _ _ _ r v,
    inferInstance, hα_nonneg, hαβ, hβ1, A_cs, A_u, ?_, ?_, ?_⟩
  · intro ⟨x, y⟩
    simp only [idempotentProdEquiv_apply]
    rw [← ContinuousLinearMap.expEquiv_apply ((1 : ℝ) • A)]
    change T ((x : E) + (y : E)) = T (x : E) + T (y : E)
    exact map_add T (x : E) (y : E)
  · intro ⟨_, ⟨w, rfl⟩⟩
    change matherAdaptedNorm T_shift P lam (T (P w)) ≤ α * matherAdaptedNorm T_shift P lam (P w)
    rw [hT_scale (P w), matherAdaptedNorm_smul, abs_of_pos (Real.exp_pos c)]
    calc
      Real.exp c * matherAdaptedNorm T_shift P lam (T_shift (P w))
          ≤ Real.exp c * (lam * matherAdaptedNorm T_shift P lam (P w)) :=
            mul_le_mul_of_nonneg_left (matherAdaptedNorm_apply_proj_le hdich le_rfl w)
              (Real.exp_pos c).le
      _ = (Real.exp c * Real.exp (-(α₀ : ℝ))) * matherAdaptedNorm T_shift P lam (P w) := by ring
      _ = α * matherAdaptedNorm T_shift P lam (P w) := by rw [← Real.exp_add]; rfl
  · intro y
    have hy_sub : (y : E) - P (y : E) = (y : E) := by
      have hy0 : P (y : E) = 0 := y.property
      rw [hy0, sub_zero]
    change matherAdaptedNorm T_shift P lam (T.symm (y : E)) ≤
      β⁻¹ * matherAdaptedNorm T_shift P lam (y : E)
    rw [hTsymm_scale (y : E), matherAdaptedNorm_smul, abs_of_pos (Real.exp_pos (-c)), ← hy_sub]
    calc
      Real.exp (-c) * matherAdaptedNorm T_shift P lam (T_shift.symm ((y : E) - P (y : E)))
          ≤ Real.exp (-c) * (lam * matherAdaptedNorm T_shift P lam ((y : E) - P (y : E))) :=
            mul_le_mul_of_nonneg_left
              (matherAdaptedNorm_symm_apply_sub_proj_le hdich le_rfl (y : E))
              (Real.exp_pos (-c)).le
      _ = (Real.exp (-c) * Real.exp (-(α₀ : ℝ))) *
            matherAdaptedNorm T_shift P lam ((y : E) - P (y : E)) := by ring
      _ = β⁻¹ * matherAdaptedNorm T_shift P lam ((y : E) - P (y : E)) := by
          rw [← Real.exp_add, ← Real.exp_neg]; ring_nf

end ShiftedExponentialDichotomy

section AdaptedSpaces

universe u

private lemma opNorm_le_of_adapted {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V →L[ℝ] V) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x : V, ‖f x‖ ≤ c * ‖x‖) : ‖f‖ ≤ c :=
  ContinuousLinearMap.opNorm_le_bound f hc h

/-- **Adapted product-space realization for center-stable/unstable linear dynamics**: packages
`Dynamics.exists_centerStable_adapted_splitting` into complete finite-dimensional normed spaces
`Es, Eu` (`Nontrivial Eu`) and a topological linear isomorphism `Φ : (Es × Eu) ≃L[ℝ] E` conjugating
`exp (1 • A)` to `A_cs × A_u` with `‖A_cs‖ ≤ α`, `‖A_u⁻¹‖ ≤ β⁻¹`, `0 ≤ α < β`, and `1 < β`. -/
theorem exists_centerStable_adapted_spaces {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] E)
    (hpos : ∃ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    ∃ (Es Eu : Type u) (_ : NormedAddCommGroup Es) (_ : NormedSpace ℝ Es)
      (_ : CompleteSpace Es) (_ : FiniteDimensional ℝ Es)
      (_ : NormedAddCommGroup Eu) (_ : NormedSpace ℝ Eu)
      (_ : CompleteSpace Eu) (_ : FiniteDimensional ℝ Eu) (_ : Nontrivial Eu)
      (Φ : (Es × Eu) ≃L[ℝ] E) (A_cs : Es →L[ℝ] Es) (A_u : Eu ≃L[ℝ] Eu) (α β : ℝ),
      0 ≤ α ∧ α < β ∧ 1 < β ∧
      ‖A_cs‖ ≤ α ∧ ‖(A_u.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹ ∧
      ∀ z : Es × Eu, NormedSpace.exp ((1 : ℝ) • A) (Φ z) = Φ (A_cs z.1, A_u z.2) := by
  obtain ⟨P, hP, N, hunif, α, β, _, hker_nontriv, hN_smul, hComplE, hα_nonneg, hαβ, hβ1,
    A_cs, A_u, hconj, hAcs_N, hAu_N⟩ := exists_centerStable_adapted_splitting A hpos
  let Es : Type u := LinearMap.range (P : E →ₗ[ℝ] E)
  let Eu : Type u := LinearMap.ker (P : E →ₗ[ℝ] E)
  let Φ₀ : (Es × Eu) ≃L[ℝ] E := idempotentProdEquiv hP
  have hFDs : FiniteDimensional ℝ Es := inferInstance
  have hFDu : FiniteDimensional ℝ Eu := inferInstance
  have hclosed_s : IsClosed (LinearMap.range (P : E →ₗ[ℝ] E) : Set E) :=
    Submodule.isClosed_of_finiteDimensional _
  have hclosed_u : IsClosed (LinearMap.ker (P : E →ₗ[ℝ] E) : Set E) :=
    Submodule.isClosed_of_finiteDimensional _
  let instNS_orig : NormedSpace ℝ E := inferInstance
  let instNACG : NormedAddCommGroup E := N.toNormedAddCommGroupOfUniformity hunif
  let instNS : @NormedSpace ℝ E _ instNACG.toSeminormedAddCommGroup :=
    { toModule := instNS_orig.toModule
      norm_smul_le := fun r v ↦ by
        change N (@SMul.smul ℝ E instNS_orig.toModule.toSMul r v) ≤ ‖r‖ * N v
        exact le_of_eq ((hN_smul r v).trans (by rw [Real.norm_eq_abs])) }
  let instNACGs : NormedAddCommGroup Es :=
    @Submodule.normedAddCommGroup ℝ E _ instNACG _ (LinearMap.range (P : E →ₗ[ℝ] E))
  let instNSs : @NormedSpace ℝ Es _ instNACGs.toSeminormedAddCommGroup :=
    { norm_smul_le := fun r x ↦ by
        change N (@SMul.smul ℝ E instNS_orig.toModule.toSMul r (x : E)) ≤ ‖r‖ * N (x : E)
        exact le_of_eq ((hN_smul r (x : E)).trans (by rw [Real.norm_eq_abs])) }
  let instNACGu : NormedAddCommGroup Eu :=
    @Submodule.normedAddCommGroup ℝ E _ instNACG _ (LinearMap.ker (P : E →ₗ[ℝ] E))
  let instNSu : @NormedSpace ℝ Eu _ instNACGu.toSeminormedAddCommGroup :=
    { norm_smul_le := fun r y ↦ by
        change N (@SMul.smul ℝ E instNS_orig.toModule.toSMul r (y : E)) ≤ ‖r‖ * N (y : E)
        exact le_of_eq ((hN_smul r (y : E)).trans (by rw [Real.norm_eq_abs])) }
  have hCs : @CompleteSpace Es instNACGs.toUniformSpace :=
    @IsClosed.completeSpace_coe E _ hComplE _ hclosed_s
  have hCu : @CompleteSpace Eu instNACGu.toUniformSpace :=
    @IsClosed.completeSpace_coe E _ hComplE _ hclosed_u
  have hAcs_norm := @opNorm_le_of_adapted Es instNACGs instNSs A_cs α hα_nonneg hAcs_N
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ1
  have hAu_norm := @opNorm_le_of_adapted Eu instNACGu instNSu (A_u.symm : Eu →L[ℝ] Eu) β⁻¹
    (inv_nonneg.mpr hβ_pos.le) hAu_N
  exact ⟨Es, Eu, instNACGs, instNSs, hCs, hFDs, instNACGu, instNSu, hCu, hFDu, hker_nontriv,
    Φ₀, A_cs, A_u, α, β, hα_nonneg, hαβ, hβ1, hAcs_norm, hAu_norm, hconj⟩

end AdaptedSpaces

end ShiftedDichotomy

end Dynamics
