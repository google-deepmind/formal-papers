/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.LojasiewiczExponent
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import PaperLib.ModelTheory.Geometric.OMinimal.DenseLinearOrder
public import PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Rolle Leaves, Multivariate Formal Taylor Expansions, and Exponential Tameness

This module establishes the (under standard Lean axioms) differential-topological and formal-series
infrastructure
underlying analytic and Pfaffian o-minimality on `ℝ`:

1. **Rolle leaves of nonsingular $C^1$ 1-forms** (`Real.IsRolleLeaf`), following Moussu–Roche
   (1991) and Speissegger (1999), with positive witnesses for antiderivative graphs, the
   exponential Pfaffian leaf $y \, dx - dy = 0$, and the hyperplane leaf of the non-integrable
   3-dimensional 1-form $dz + z(y \, dx - x \, dy)$, plus empty and disconnected negative
   witnesses.
2. **Canonical multivariate partial derivatives and formal Taylor series** (`Real.partialDeriv`,
   `Real.iteratedPartialDeriv`, `Real.formalTaylorAt`), their agreement with `MvPolynomial.pderiv`
   and `MvPolynomial.toMvPowerSeries`, polynomial monomial division at `0`, and Cauchy's flat
   smooth function (`Real.cauchyFlatExp`) with vanishing formal Taylor series at `0`.
3. **One-dimensional exponential tameness and $C^\infty$ oscillation sharpness**: pure-proofs in
   standard Lean axioms
   that exponential level sets, sublevel sets, and affine intersections `{x | exp x = a * x + b}`
   are finite unions of points and open intervals, contrasted with `Real.flatOscillatingFun`.

## Main declarations

* `Real.IsRolleLeaf`, `Real.isRolleLeaf_def`, `Real.isRolleLeaf_iff`: Rolle-leaf predicate for a
  $C^1$ 1-form $\sum_i a_i \, dx_i$ on `U ⊆ Fin n → ℝ`.
* `Real.isRolleLeaf_antiderivative`, `Real.isRolleLeaf_exp`,
  `Real.isRolleLeaf_nonIntegrable_plane`, `Real.not_isRolleLeaf_empty`,
  `Real.exists_nontrivial_not_isRolleLeaf`: positive and negative witnesses for `Real.IsRolleLeaf`.
* `Real.partialDeriv`, `Real.iteratedPartialDeriv`, `Real.formalTaylorAt`: canonical coordinate
  partial derivatives, multi-index iterated partial derivatives, and formal Taylor series.
* `Real.partialDeriv_mvPolynomial_eval`, `Real.formalTaylorAt_zero_mvPolynomial`,
  `Real.exists_mvPolynomial_eq_X_mul_of_coeff_eq_zero`: polynomial compatibility and monomial
  division at `0`.
* `Real.iteratedDeriv_cauchyFlatExp_zero`, `Real.cauchyFlatExp_one_ne_zero`,
  `Real.formalTaylorAt_zero_cauchyFlatExp`: vanishing of all derivatives and formal Taylor series
  of `Real.cauchyFlatExp` at `0` despite `Real.cauchyFlatExp 1 ≠ 0`.
* `Real.isFiniteUnionOfPointsAndIntervals_setOf_exp_eq`,
  `Real.isFiniteUnionOfPointsAndIntervals_setOf_exp_le`,
  `Real.isFiniteUnionOfPointsAndIntervals_setOf_exp_eq_affine`: exponential o-minimality base cases.
* `Real.flatOscillatingFun`,
  `Real.not_isFiniteUnionOfPointsAndIntervals_flatOscillatingFun_zero_Icc`: smooth flat
  oscillating sharpness witness on `Set.Icc (-1) 1`.
-/

@[expose] public section

open Filter Set Topology

namespace Real

/-! ### Rolle leaves of nonsingular $C^1$ 1-forms -/

section RolleLeaves

/-- A subset `L ⊆ U ⊆ Fin n → ℝ` is a *Rolle leaf* of the 1-form
$\omega = \sum_{i : \mathrm{Fin}\, n} a_i \, dx_i$ on `U` if `L ⊆ U`, `L` is connected and
relatively closed in `U`, `L` is locally cut out in `U` as the zero locus of a $C^1$ function `F`
whose Fréchet derivative at every point `x ∈ L ∩ V` along the leaf is a nonzero scalar multiple
of $\omega_x$ (so $T_x L = \ker \omega_x$ along `L` without forcing Frobenius integrability off
`L`), and every $C^1$ curve in `U` on `[0, 1]` with endpoints in `L` is tangent to $\ker \omega$
at some interior time `t ∈ (0, 1)`. -/
def IsRolleLeaf {n : ℕ} (U : Set (Fin n → ℝ)) (a : (Fin n → ℝ) → (Fin n → ℝ))
    (L : Set (Fin n → ℝ)) : Prop :=
  L ⊆ U ∧ IsConnected L ∧ IsClosed (((↑) : U → Fin n → ℝ) ⁻¹' L) ∧
  (∀ p ∈ L, ∃ V : Set (Fin n → ℝ), IsOpen V ∧ V ⊆ U ∧ p ∈ V ∧
    ∃ F : (Fin n → ℝ) → ℝ, ContDiffOn ℝ 1 F V ∧
      L ∩ V = {x ∈ V | F x = 0} ∧
      ∀ x ∈ L ∩ V, ∃ lam : ℝ, lam ≠ 0 ∧ HasFDerivAt F
        (lam • (∑ i : Fin n, a x i • ContinuousLinearMap.proj (R := ℝ) i)) x) ∧
  (∀ γ : ℝ → Fin n → ℝ, ContDiff ℝ 1 γ → (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U) →
    γ 0 ∈ L → γ 1 ∈ L →
    ∃ t ∈ Ioo (0 : ℝ) 1, ∑ i : Fin n, a (γ t) i * deriv (fun s ↦ γ s i) t = 0)

/-- Defining formula of `Real.IsRolleLeaf`. -/
theorem isRolleLeaf_def {n : ℕ} (U : Set (Fin n → ℝ)) (a : (Fin n → ℝ) → (Fin n → ℝ))
    (L : Set (Fin n → ℝ)) :
    IsRolleLeaf U a L =
      (L ⊆ U ∧ IsConnected L ∧ IsClosed (((↑) : U → Fin n → ℝ) ⁻¹' L) ∧
        (∀ p ∈ L, ∃ V : Set (Fin n → ℝ), IsOpen V ∧ V ⊆ U ∧ p ∈ V ∧
          ∃ F : (Fin n → ℝ) → ℝ, ContDiffOn ℝ 1 F V ∧
            L ∩ V = {x ∈ V | F x = 0} ∧
            ∀ x ∈ L ∩ V, ∃ lam : ℝ, lam ≠ 0 ∧ HasFDerivAt F
              (lam • (∑ i : Fin n, a x i • ContinuousLinearMap.proj (R := ℝ) i)) x) ∧
        (∀ γ : ℝ → Fin n → ℝ, ContDiff ℝ 1 γ → (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U) →
          γ 0 ∈ L → γ 1 ∈ L →
          ∃ t ∈ Ioo (0 : ℝ) 1, ∑ i : Fin n, a (γ t) i * deriv (fun s ↦ γ s i) t = 0)) := rfl

/-- Unfolding characterization of `Real.IsRolleLeaf`. -/
@[simp, grind =]
theorem isRolleLeaf_iff {n : ℕ} {U : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → (Fin n → ℝ)}
    {L : Set (Fin n → ℝ)} :
    IsRolleLeaf U a L ↔
      L ⊆ U ∧ IsConnected L ∧ IsClosed (((↑) : U → Fin n → ℝ) ⁻¹' L) ∧
      (∀ p ∈ L, ∃ V : Set (Fin n → ℝ), IsOpen V ∧ V ⊆ U ∧ p ∈ V ∧
        ∃ F : (Fin n → ℝ) → ℝ, ContDiffOn ℝ 1 F V ∧
          L ∩ V = {x ∈ V | F x = 0} ∧
          ∀ x ∈ L ∩ V, ∃ lam : ℝ, lam ≠ 0 ∧ HasFDerivAt F
            (lam • (∑ i : Fin n, a x i • ContinuousLinearMap.proj (R := ℝ) i)) x) ∧
      (∀ γ : ℝ → Fin n → ℝ, ContDiff ℝ 1 γ → (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U) →
        γ 0 ∈ L → γ 1 ∈ L →
        ∃ t ∈ Ioo (0 : ℝ) 1, ∑ i : Fin n, a (γ t) i * deriv (fun s ↦ γ s i) t = 0) := Iff.rfl

private lemma isConnected_graph_fin2 {g : ℝ → ℝ} (hg : Continuous g) :
    IsConnected {z : Fin 2 → ℝ | z 1 = g (z 0)} := by
  have hcont : Continuous (fun t : ℝ ↦ (![t, g t] : Fin 2 → ℝ)) :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact hg]
  have hrange : {z : Fin 2 → ℝ | z 1 = g (z 0)} = range (fun t : ℝ ↦ (![t, g t] : Fin 2 → ℝ)) := by
    ext z
    exact ⟨fun hz ↦ ⟨z 0, by ext i; fin_cases i <;> [rfl; exact hz.symm]⟩, fun ⟨_, h⟩ ↦ h ▸ rfl⟩
  rw [hrange]
  exact isConnected_range hcont

private lemma isClosed_preimage_graph_fin2 {g : ℝ → ℝ} (hg : Continuous g) :
    IsClosed (((↑) : ↥(univ : Set (Fin 2 → ℝ)) → Fin 2 → ℝ) ⁻¹'
      {z : Fin 2 → ℝ | z 1 = g (z 0)}) :=
  (isClosed_eq (continuous_apply (1 : Fin 2))
    (hg.comp (continuous_apply (0 : Fin 2)))).preimage continuous_subtypeVal

/-- **Rolle leaf of a $C^2$ antiderivative.** If `a : ℝ → ℝ` is $C^1$ and `g : ℝ → ℝ` satisfies
`g' = a` everywhere, then the graph `{(x, y) | y = g x}` is a Rolle leaf of the 1-form
`a(x) dx - dy` on `ℝ²`. -/
theorem isRolleLeaf_antiderivative {a g : ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (hg : ∀ t : ℝ, HasDerivAt g (a t) t) :
    IsRolleLeaf (univ : Set (Fin 2 → ℝ)) (fun x ↦ ![a (x 0), -1])
      {z : Fin 2 → ℝ | z 1 = g (z 0)} := by
  have hg_diff : Differentiable ℝ g := fun t ↦ (hg t).differentiableAt
  have hg_cont : Continuous g := hg_diff.continuous
  have hg_deriv : deriv g = a := funext fun t ↦ (hg t).deriv
  have hg_c1 : ContDiff ℝ 1 g := contDiff_one_iff_deriv.mpr ⟨hg_diff, hg_deriv.symm ▸ ha.continuous⟩
  refine ⟨subset_univ _, isConnected_graph_fin2 hg_cont, isClosed_preimage_graph_fin2 hg_cont,
    fun p _ ↦ ?_, fun γ hγ _ hγ0 hγ1 ↦ ?_⟩
  · refine ⟨univ, isOpen_univ, Subset.rfl, mem_univ p, fun x ↦ g (x 0) - x 1, ?_, ?_,
      fun x _ ↦ ⟨1, one_ne_zero, ?_⟩⟩
    · exact ((hg_c1.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff).sub
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff
        ).contDiffOn
    · ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_univ, and_true, true_and, sub_eq_zero]
      exact eq_comm
    · have h0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ g (y 0))
          (a (x 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x :=
        (hg (x 0)).comp_hasFDerivAt x (hasFDerivAt_apply (0 : Fin 2) x)
      have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
          (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) x :=
        hasFDerivAt_apply (1 : Fin 2) x
      convert h0.sub h1 using 1
      rw [one_smul, Fin.sum_univ_two]
      simp [sub_eq_add_neg]
  · have hγ_diff : ∀ i : Fin 2, Differentiable ℝ (fun s ↦ γ s i) := fun i ↦
      differentiable_pi.mp (hγ.differentiable one_ne_zero) i
    let φ : ℝ → ℝ := fun t ↦ g (γ t 0) - γ t 1
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
        (a (γ t 0) * deriv (fun s ↦ γ s 0) t - deriv (fun s ↦ γ s 1) t) t := fun t ↦
      ((hg (γ t 0)).comp t (hγ_diff 0 t).hasDerivAt).sub (hγ_diff 1 t).hasDerivAt
    have hφ_cont : ContinuousOn φ (Icc 0 1) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt).continuousOn
    have hφ01 : φ 0 = φ 1 :=
      (sub_eq_zero.mpr hγ0.symm).trans (sub_eq_zero.mpr hγ1.symm).symm
    obtain ⟨t, ht, hzero⟩ := exists_hasDerivAt_eq_zero (zero_lt_one : (0 : ℝ) < 1) hφ_cont hφ01
      fun s _ ↦ hφ_deriv s
    refine ⟨t, ht, ?_⟩
    rw [Fin.sum_univ_two]
    simpa [sub_eq_add_neg] using hzero

/-- **Exponential Rolle leaf.** The graph `{(x, y) | y = Real.exp x}` is a Rolle leaf of the
Pfaffian 1-form `y dx - dy` on `ℝ²`, witnessed globally by the integrating factor `e^{-x}` and
defining function `F(x, y) = 1 - e^{-x} y`. -/
theorem isRolleLeaf_exp :
    IsRolleLeaf (univ : Set (Fin 2 → ℝ)) (fun x ↦ ![x 1, -1])
      {z : Fin 2 → ℝ | z 1 = Real.exp (z 0)} := by
  refine ⟨subset_univ _, isConnected_graph_fin2 Real.continuous_exp,
    isClosed_preimage_graph_fin2 Real.continuous_exp, fun p _ ↦ ?_, fun γ hγ _ hγ0 hγ1 ↦ ?_⟩
  · refine ⟨univ, isOpen_univ, Subset.rfl, mem_univ p,
      fun x ↦ 1 - Real.exp (-x 0) * x 1, ?_, ?_,
      fun x _ ↦ ⟨Real.exp (-x 0), Real.exp_ne_zero _, ?_⟩⟩
    · have hexp : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ Real.exp (-x 0)) :=
        Real.contDiff_exp.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff.neg
      exact (contDiff_const.sub (hexp.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff
        )).contDiffOn
    · ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_univ, and_true, true_and, sub_eq_zero,
        Real.exp_neg]
      exact ⟨fun hx ↦ by rw [hx, inv_mul_cancel₀ (Real.exp_ne_zero _)], fun hx ↦ by
        have h := congrArg (Real.exp (x 0) * ·) hx.symm
        simpa [← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _)] using h⟩
    · have h0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0)
          (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x := hasFDerivAt_apply (0 : Fin 2) x
      have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
          (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) x := hasFDerivAt_apply (1 : Fin 2) x
      have hexp : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Real.exp (-y 0))
          ((-Real.exp (-x 0)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x := by
        have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x 0)) (x 0) :=
          ((hasDerivAt_id' (x 0)).fun_neg.exp).congr_deriv (by ring)
        exact hd.comp_hasFDerivAt x h0
      have hF : HasFDerivAt (fun y : Fin 2 → ℝ ↦ 1 - Real.exp (-y 0) * y 1)
          (-(Real.exp (-x 0) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) +
            x 1 • (-Real.exp (-x 0)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2))) x :=
        (((hexp.mul h1).neg).const_add (1 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by simp [sub_eq_add_neg])
      refine hF.congr_fderiv ?_
      ext v
      rw [Fin.sum_univ_two]
      simp only [ContinuousLinearMap.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, FunLike.coe_smul, FunLike.coe_add, FunLike.coe_neg,
        Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
      ring
  · have hγ_diff : ∀ i : Fin 2, Differentiable ℝ (fun s ↦ γ s i) := fun i ↦
      differentiable_pi.mp (hγ.differentiable one_ne_zero) i
    let φ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-γ t 0) * γ t 1
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
        (Real.exp (-γ t 0) *
          (γ t 1 * deriv (fun s ↦ γ s 0) t - deriv (fun s ↦ γ s 1) t)) t := fun t ↦ by
      have hd0 := (hγ_diff 0 t).hasDerivAt
      have hd1 := (hγ_diff 1 t).hasDerivAt
      have hexp : HasDerivAt (fun s ↦ Real.exp (-γ s 0))
          (Real.exp (-γ t 0) * -deriv (fun s ↦ γ s 0) t) t := hd0.fun_neg.exp
      refine ((hexp.fun_mul hd1).fun_neg.const_add (1 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [φ, sub_eq_add_neg]) |>.congr_deriv ?_
      ring
    have hφ_cont : ContinuousOn φ (Icc 0 1) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt).continuousOn
    have hφ_zero : ∀ s : ℝ, γ s ∈ {z : Fin 2 → ℝ | z 1 = Real.exp (z 0)} → φ s = 0 := fun s hs ↦ by
      dsimp only [φ]
      rw [hs, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _), sub_self]
    obtain ⟨t, ht, hzero⟩ := exists_hasDerivAt_eq_zero (zero_lt_one : (0 : ℝ) < 1) hφ_cont
      ((hφ_zero 0 hγ0).trans (hφ_zero 1 hγ1).symm) fun s _ ↦ hφ_deriv s
    have htan : γ t 1 * deriv (fun s ↦ γ s 0) t - deriv (fun s ↦ γ s 1) t = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (Real.exp_ne_zero _)
    refine ⟨t, ht, ?_⟩
    rw [Fin.sum_univ_two]
    simpa [sub_eq_add_neg] using htan

/-- **Non-integrable 3D Rolle leaf witness.** The plane `L = {x : Fin 3 → ℝ | x 2 = 0}` is a
Rolle leaf of the non-integrable 1-form $\omega = dz + z(y \, dx - x \, dy)$ on `ℝ³` (for which
$\omega \wedge d\omega = -2z \, dx \wedge dy \wedge dz \neq 0$ off `L`), demonstrating that
`Real.IsRolleLeaf` does not restrict to Frobenius-integrable 1-forms. -/
theorem isRolleLeaf_nonIntegrable_plane :
    IsRolleLeaf (univ : Set (Fin 3 → ℝ)) (fun x ↦ ![x 2 * x 1, -(x 2 * x 0), 1])
      {x : Fin 3 → ℝ | x 2 = 0} := by
  have hconn : IsConnected {x : Fin 3 → ℝ | x 2 = 0} := by
    have hcont : Continuous (fun p : Fin 2 → ℝ ↦ (![p 0, p 1, 0] : Fin 3 → ℝ)) :=
      continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_apply (0 : Fin 2)
        · exact continuous_apply (1 : Fin 2)
        · exact continuous_const
    have hrange : {x : Fin 3 → ℝ | x 2 = 0} =
        range (fun p : Fin 2 → ℝ ↦ (![p 0, p 1, 0] : Fin 3 → ℝ)) := by
      ext x
      refine ⟨fun hx ↦ ⟨![x 0, x 1], ?_⟩, fun ⟨_, h⟩ ↦ h ▸ rfl⟩
      ext i
      fin_cases i <;> [rfl; rfl; exact hx.symm]
    rw [hrange]
    exact isConnected_range hcont
  have hclosed : IsClosed (((↑) : ↥(univ : Set (Fin 3 → ℝ)) → Fin 3 → ℝ) ⁻¹'
      {x : Fin 3 → ℝ | x 2 = 0}) :=
    (isClosed_eq (continuous_apply (2 : Fin 3)) continuous_const).preimage continuous_subtypeVal
  refine ⟨subset_univ _, hconn, hclosed, fun p _ ↦ ?_, fun γ hγ _ hγ0 hγ1 ↦ ?_⟩
  · refine ⟨univ, isOpen_univ, Subset.rfl, mem_univ p, fun x ↦ x 2, ?_, ?_,
      fun x hx ↦ ⟨1, one_ne_zero, ?_⟩⟩
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
        (2 : Fin 3)).contDiff.contDiffOn
    · ext x
      simp
    · have hx2 : x 2 = 0 := hx.1
      refine (hasFDerivAt_apply (2 : Fin 3) x).congr_fderiv ?_
      ext v
      rw [one_smul, Fin.sum_univ_three]
      simp [hx2]
  · have hγ_c1 : ∀ i : Fin 3, ContDiff ℝ 1 (fun s ↦ γ s i) := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.comp hγ
    have hγ_diff : ∀ i : Fin 3, Differentiable ℝ (fun s ↦ γ s i) := fun i ↦
      (hγ_c1 i).differentiable one_ne_zero
    have hγ_dcont : ∀ i : Fin 3, Continuous (deriv (fun s ↦ γ s i)) := fun i ↦
      (contDiff_one_iff_deriv.mp (hγ_c1 i)).2
    let ψ : ℝ → ℝ := fun s ↦
      γ s 1 * deriv (fun u ↦ γ u 0) s - γ s 0 * deriv (fun u ↦ γ u 1) s
    have hψ_cont : Continuous ψ :=
      ((hγ_c1 1).continuous.mul (hγ_dcont 0)).sub ((hγ_c1 0).continuous.mul (hγ_dcont 1))
    let φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ψ s
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (ψ t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 t)
        hψ_cont.stronglyMeasurable.stronglyMeasurableAtFilter hψ_cont.continuousAt
    let g : ℝ → ℝ := fun t ↦ Real.exp (φ t) * γ t 2
    have hg_deriv : ∀ t : ℝ, HasDerivAt g
        (Real.exp (φ t) * (γ t 2 * γ t 1 * deriv (fun s ↦ γ s 0) t +
          -(γ t 2 * γ t 0) * deriv (fun s ↦ γ s 1) t + deriv (fun s ↦ γ s 2) t)) t := fun t ↦ by
      refine (((hφ_deriv t).exp).mul (hγ_diff 2 t).hasDerivAt).congr_deriv ?_
      dsimp only [ψ]
      ring
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt).continuousOn
    have hg01 : g 0 = g 1 := by
      dsimp only [g]
      rw [show γ 0 2 = 0 from hγ0, show γ 1 2 = 0 from hγ1, mul_zero, mul_zero]
    obtain ⟨t, ht, hzero⟩ := exists_hasDerivAt_eq_zero (zero_lt_one : (0 : ℝ) < 1) hg_cont hg01
      fun s _ ↦ hg_deriv s
    have htan : γ t 2 * γ t 1 * deriv (fun s ↦ γ s 0) t +
        -(γ t 2 * γ t 0) * deriv (fun s ↦ γ s 1) t + deriv (fun s ↦ γ s 2) t = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (Real.exp_ne_zero _)
    refine ⟨t, ht, ?_⟩
    rw [Fin.sum_univ_three]
    simpa [one_mul] using htan

/-- **Empty negative witness.** The empty set is never a Rolle leaf because Rolle leaves are
connected (hence nonempty). -/
theorem not_isRolleLeaf_empty {n : ℕ} (U : Set (Fin n → ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ)) : ¬ IsRolleLeaf U a ∅ :=
  fun h ↦ h.2.1.nonempty.ne_empty rfl

/-- **Non-tautology disconnected negative witness.** The nonempty closed horizontal pair
`{z : Fin 2 → ℝ | z 1 = 0 ∨ z 1 = 1}` fails `Real.IsRolleLeaf` for `ω = -dy` on `ℝ²`. -/
theorem exists_nontrivial_not_isRolleLeaf :
    ∃ L : Set (Fin 2 → ℝ), L.Nonempty ∧ ¬ IsRolleLeaf univ (fun _ ↦ ![0, -1]) L := by
  let L : Set (Fin 2 → ℝ) := {z : Fin 2 → ℝ | z 1 = 0 ∨ z 1 = 1}
  refine ⟨L, ⟨![0, 0], Or.inl rfl⟩, fun hL ↦ ?_⟩
  have hpre := hL.2.1.2 {z : Fin 2 → ℝ | z 1 < 1 / 2} {z : Fin 2 → ℝ | 1 / 2 < z 1}
    (isOpen_lt (continuous_apply 1) continuous_const)
    (isOpen_lt continuous_const (continuous_apply 1))
    (fun z hz ↦ hz.elim (fun h0 ↦ Or.inl (by change z 1 < 1 / 2; linarith))
      (fun h1 ↦ Or.inr (by change 1 / 2 < z 1; linarith)))
    ⟨![0, 0], Or.inl rfl, by change (0 : ℝ) < 1 / 2; norm_num⟩
    ⟨![0, 1], Or.inr rfl, by change (1 / 2 : ℝ) < 1; norm_num⟩
  obtain ⟨z, -, hz1, hz2⟩ := hpre
  linarith [show z 1 < 1 / 2 from hz1, show 1 / 2 < z 1 from hz2]

end RolleLeaves

/-! ### Multivariate partial derivatives, formal Taylor series, and Cauchy flatness -/

section FormalTaylor

/-- The `i`-th coordinate partial derivative of a real function `f : (Fin n → ℝ) → ℝ` at `x`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t ↦ f (Function.update x i t)) (x i)

/-- Function-level defining formula of `Real.partialDeriv`. -/
theorem partialDeriv_def {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) :
    partialDeriv i f = fun x ↦ deriv (fun t ↦ f (Function.update x i t)) (x i) := rfl

/-- Pointwise evaluation formula of `Real.partialDeriv`. -/
@[simp, grind =]
theorem partialDeriv_apply {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i f x = deriv (fun t ↦ f (Function.update x i t)) (x i) := rfl

/-- The multi-index iterated partial derivative $\partial^m f$ of `f : (Fin n → ℝ) → ℝ`,
obtained by applying `(Real.partialDeriv i)^[m i]` in increasing coordinate order along
`List.finRange n`. -/
noncomputable def iteratedPartialDeriv {n : ℕ} (m : Fin n →₀ ℕ) (f : (Fin n → ℝ) → ℝ) :
    (Fin n → ℝ) → ℝ :=
  (List.finRange n).foldl (fun g i ↦ (partialDeriv i)^[m i] g) f

/-- Defining formula of `Real.iteratedPartialDeriv`. -/
theorem iteratedPartialDeriv_def {n : ℕ} (m : Fin n →₀ ℕ) (f : (Fin n → ℝ) → ℝ) :
    iteratedPartialDeriv m f =
      (List.finRange n).foldl (fun g i ↦ (partialDeriv i)^[m i] g) f := rfl

private lemma foldl_id_step {α β : Type*} (l : List α) (x : β) :
    l.foldl (fun y _ ↦ y) x = x := by
  induction l generalizing x with
  | nil => rfl
  | cons _ t ih => exact ih x

/-- The zeroth multi-index iterated partial derivative leaves `f` unchanged. -/
@[simp, grind =]
theorem iteratedPartialDeriv_zero {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    iteratedPartialDeriv 0 f = f := by
  rw [iteratedPartialDeriv_def]
  exact foldl_id_step (List.finRange n) f

/-- The formal multivariate Taylor series of `f : (Fin n → ℝ) → ℝ` centered at `a : Fin n → ℝ`,
with coefficient $(\prod_i (m_i)!)^{-1} (\partial^m f)(a)$ at multi-index `m : Fin n →₀ ℕ`. -/
noncomputable def formalTaylorAt {n : ℕ} (a : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    MvPowerSeries (Fin n) ℝ :=
  fun m ↦ (∏ i : Fin n, ((m i).factorial : ℝ))⁻¹ * iteratedPartialDeriv m f a

/-- Defining formula of `Real.formalTaylorAt`. -/
theorem formalTaylorAt_def {n : ℕ} (a : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    formalTaylorAt a f =
      (fun m ↦ (∏ i : Fin n, ((m i).factorial : ℝ))⁻¹ * iteratedPartialDeriv m f a :
        MvPowerSeries (Fin n) ℝ) := rfl

/-- Coefficient formula of `Real.formalTaylorAt`. -/
@[simp, grind =]
theorem coeff_formalTaylorAt {n : ℕ} (a : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (m : Fin n →₀ ℕ) :
    MvPowerSeries.coeff m (formalTaylorAt a f) =
      (∏ i : Fin n, ((m i).factorial : ℝ))⁻¹ * iteratedPartialDeriv m f a := rfl

private lemma hasDerivAt_mvPolynomial_eval_update {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    HasDerivAt (fun t ↦ MvPolynomial.eval (Function.update x i t) P)
      (MvPolynomial.eval x (MvPolynomial.pderiv i P)) (x i) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa [MvPolynomial.pderiv_C] using hasDerivAt_const (x i) c
  | add P Q hP hQ =>
    simpa only [map_add] using hP.fun_add hQ
  | mul_X P j hP =>
    have hXj : HasDerivAt (fun t ↦ MvPolynomial.eval (Function.update x i t) (MvPolynomial.X j))
        (MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.X j))) (x i) := by
      by_cases hji : j = i
      · subst hji
        simpa [MvPolynomial.pderiv_X_self] using hasDerivAt_id' (x j)
      · simpa [Function.update_of_ne hji, MvPolynomial.pderiv_X_of_ne hji] using
          hasDerivAt_const (x i) (x j)
    have hmul := hP.fun_mul hXj
    simpa only [map_mul, MvPolynomial.pderiv_mul, map_add, Function.update_eq_self] using hmul

/-- Analytic coordinate differentiation of a multivariate polynomial evaluation agrees with
algebraic partial differentiation `MvPolynomial.pderiv`. -/
theorem partialDeriv_mvPolynomial_eval {n : ℕ} (i : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    partialDeriv i (fun x ↦ MvPolynomial.eval x P) =
      fun x ↦ MvPolynomial.eval x (MvPolynomial.pderiv i P) := by
  ext x
  exact (hasDerivAt_mvPolynomial_eval_update i P x).deriv

private lemma iterate_partialDeriv_mvPolynomial_eval {n : ℕ} (i : Fin n) (k : ℕ)
    (P : MvPolynomial (Fin n) ℝ) :
    (partialDeriv i)^[k] (fun x ↦ MvPolynomial.eval x P) =
      fun x ↦ MvPolynomial.eval x ((MvPolynomial.pderiv i)^[k] P) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, partialDeriv_mvPolynomial_eval,
      ih]

private lemma foldl_partialDeriv_mvPolynomial_eval {n : ℕ} (m : Fin n →₀ ℕ) (l : List (Fin n))
    (P : MvPolynomial (Fin n) ℝ) :
    l.foldl (fun g i ↦ (partialDeriv i)^[m i] g) (fun x ↦ MvPolynomial.eval x P) =
      fun x ↦ MvPolynomial.eval x (l.foldl (fun Q i ↦ (MvPolynomial.pderiv i)^[m i] Q) P) := by
  induction l generalizing P with
  | nil => rfl
  | cons i t ih =>
    simp only [List.foldl_cons, iterate_partialDeriv_mvPolynomial_eval]
    exact ih _

private lemma coeff_iterate_pderiv_aux {n : ℕ} (i : Fin n) (k : ℕ)
    (P : MvPolynomial (Fin n) ℝ) (d : Fin n →₀ ℕ) :
    ((MvPolynomial.pderiv i)^[k] P).coeff d =
      P.coeff (d + Finsupp.single i k) * (∏ r ∈ Finset.range k, ((d i + r + 1 : ℕ) : ℝ)) := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', MvPolynomial.coeff_pderiv, ih, add_assoc,
      ← Finsupp.single_add, add_comm 1 k, Finset.prod_range_succ', mul_assoc]
    congr 1
    simp only [add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      ring
    · simp

private lemma coeff_iterate_pderiv_of_eq_zero {n : ℕ} (i : Fin n) (k : ℕ)
    (P : MvPolynomial (Fin n) ℝ) {d : Fin n →₀ ℕ} (hd : d i = 0) :
    ((MvPolynomial.pderiv i)^[k] P).coeff d =
      (k.factorial : ℝ) * P.coeff (d + Finsupp.single i k) := by
  rw [coeff_iterate_pderiv_aux, mul_comm]
  congr 1
  have hfac : ∀ r : ℕ, ∏ j ∈ Finset.range r, ((0 + j + 1 : ℕ) : ℝ) = (r.factorial : ℝ) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]
      simp [add_comm]
  simpa [hd] using hfac k

private lemma finset_sum_single_apply_of_notMem {n : ℕ} (m : Fin n →₀ ℕ) (s : Finset (Fin n))
    {i : Fin n} (hi : i ∉ s) : (∑ j ∈ s, Finsupp.single j (m j)) i = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j t hjt ih =>
    have hji : j ≠ i := fun h ↦ hi (h ▸ Finset.mem_cons_self j t)
    have hit : i ∉ t := fun h ↦ hi (Finset.mem_cons_of_mem h)
    rw [Finset.sum_cons, add_apply, Finsupp.single_eq_of_ne hji.symm, ih hit, zero_add]

private lemma coeff_foldl_pderiv {n : ℕ} (m : Fin n →₀ ℕ) (l : List (Fin n)) (hl : l.Nodup)
    (P : MvPolynomial (Fin n) ℝ) (d : Fin n →₀ ℕ) (hd : ∀ i ∈ l, d i = 0) :
    (l.foldl (fun Q i ↦ (MvPolynomial.pderiv i)^[m i] Q) P).coeff d =
      (∏ i ∈ l.toFinset, ((m i).factorial : ℝ)) *
        P.coeff (d + ∑ i ∈ l.toFinset, Finsupp.single i (m i)) := by
  induction l generalizing P d with
  | nil => simp
  | cons i t ih =>
    rw [List.nodup_cons] at hl
    have hdi : d i = 0 := hd i (List.mem_cons_self)
    have hdt : ∀ j ∈ t, d j = 0 := fun j hj ↦ hd j (List.mem_cons_of_mem i hj)
    have hit : i ∉ t.toFinset := by simpa [List.mem_toFinset] using hl.1
    rw [List.foldl_cons, ih hl.2 _ d hdt]
    have hsum_i : (d + ∑ j ∈ t.toFinset, Finsupp.single j (m j)) i = 0 := by
      rw [add_apply, hdi, zero_add, finset_sum_single_apply_of_notMem m t.toFinset hit]
    rw [coeff_iterate_pderiv_of_eq_zero i (m i) P hsum_i]
    rw [List.toFinset_cons, Finset.prod_insert hit, Finset.sum_insert hit, ← mul_assoc,
      mul_comm _ ((m i).factorial : ℝ), add_assoc, add_comm (Finsupp.single i (m i))]

/-- The formal Taylor series at `0` of any multivariate polynomial `P : MvPolynomial (Fin n) ℝ`
coincides with its canonical power-series coercion `P.toMvPowerSeries`. -/
theorem formalTaylorAt_zero_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    formalTaylorAt 0 (fun x ↦ MvPolynomial.eval x P) = P.toMvPowerSeries := by
  ext m
  rw [coeff_formalTaylorAt, MvPolynomial.coeff_coe, iteratedPartialDeriv_def,
    foldl_partialDeriv_mvPolynomial_eval]
  dsimp only
  have heval0 : MvPolynomial.eval (0 : Fin n → ℝ)
      ((List.finRange n).foldl (fun Q i ↦ (MvPolynomial.pderiv i)^[m i] Q) P) =
      ((List.finRange n).foldl (fun Q i ↦ (MvPolynomial.pderiv i)^[m i] Q) P).coeff 0 := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  rw [heval0, coeff_foldl_pderiv m (List.finRange n) (List.nodup_finRange n) P 0 (fun _ _ ↦ rfl)]
  have hfin : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [hfin, zero_add, Finsupp.univ_sum_single m]
  have hprod_ne : (∏ i : Fin n, ((m i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m i))
  rw [← mul_assoc, inv_mul_cancel₀ hprod_ne, one_mul]

/-- **Polynomial monomial division at the origin.** If every Taylor coefficient of
`P : MvPolynomial (Fin n) ℝ` at `0` with `m i = 0` vanishes, then `x i` divides `P` as a
polynomial function. -/
theorem exists_mvPolynomial_eq_X_mul_of_coeff_eq_zero {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) ℝ)
    (hvan : ∀ m : Fin n →₀ ℕ, m i = 0 →
      MvPowerSeries.coeff m (formalTaylorAt 0 (fun x ↦ MvPolynomial.eval x P)) = 0) :
    ∃ Q : MvPolynomial (Fin n) ℝ,
      ∀ x : Fin n → ℝ, MvPolynomial.eval x P = x i * MvPolynomial.eval x Q := by
  have hcoeff0 : ∀ m : Fin n →₀ ℕ, m i = 0 → P.coeff m = 0 := fun m hm ↦ by
    have h := hvan m hm
    rwa [formalTaylorAt_zero_mvPolynomial, MvPolynomial.coeff_coe] at h
  have hsingle_le : ∀ {m : Fin n →₀ ℕ}, m i ≠ 0 → Finsupp.single i 1 ≤ m := fun {m} hne j ↦ by
    by_cases hji : j = i
    · subst hji; simp; omega
    · rw [Finsupp.single_eq_of_ne hji]
      exact Nat.zero_le _
  let Q : MvPolynomial (Fin n) ℝ :=
    ∑ m ∈ P.support, MvPolynomial.monomial (m - Finsupp.single i 1) (P.coeff m)
  refine ⟨Q, fun x ↦ ?_⟩
  have hPQ : P = MvPolynomial.X i * Q := by
    ext m
    rw [MvPolynomial.coeff_X_mul']
    by_cases hmi : m i = 0
    · rw [hcoeff0 m hmi]
      simp [Finsupp.mem_support_iff, hmi]
    · have hge : Finsupp.single i 1 ≤ m := hsingle_le hmi
      have hisup : i ∈ m.support := Finsupp.mem_support_iff.mpr hmi
      simp only [hisup, ↓reduceIte, Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      symm
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' hm' hne
        have hm'i : m' i ≠ 0 := fun hz ↦ MvPolynomial.mem_support_iff.mp hm' (hcoeff0 m' hz)
        have hne' : m' - Finsupp.single i 1 ≠ m - Finsupp.single i 1 := fun heq ↦
          hne (by rw [← tsub_add_cancel_of_le (hsingle_le hm'i), heq, tsub_add_cancel_of_le hge])
        simp [hne'.symm]
      · intro hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
  conv_lhs => rw [hPQ]
  simp [map_mul]

private lemma abs_eval_inv_le_of_abs_le_one (P : Polynomial ℝ) {x : ℝ}
    (hx_ne : x ≠ 0) (hx_le : |x| ≤ 1) :
    |P.eval x⁻¹| ≤
      (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|) * |x|⁻¹ ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  have h1_le : (1 : ℝ) ≤ |x|⁻¹ := one_le_inv₀ (abs_pos.mpr hx_ne) |>.mpr hx_le
  calc |∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * x⁻¹ ^ j|
      ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j * x⁻¹ ^ j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * |x|⁻¹ ^ P.natDegree := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [abs_mul, abs_pow, abs_inv]
        have hj_le : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1_le hj_le) (abs_nonneg _)
    _ = (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|) * |x|⁻¹ ^ P.natDegree := by
        rw [Finset.sum_mul]

private lemma iteratedDeriv_cauchyFlatExp_poly :
    ∀ k : ℕ, ∃ P : Polynomial ℝ,
      iteratedDeriv k cauchyFlatExp 0 = 0 ∧
      ∀ x : ℝ, x ≠ 0 →
        iteratedDeriv k cauchyFlatExp x = P.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, ?_, fun x hx ↦ ?_⟩
    · simp [iteratedDeriv_zero]
    · simp [iteratedDeriv_zero, cauchyFlatExp_of_ne_zero hx]
  | succ k ih =>
    obtain ⟨P, hP0, hPne⟩ := ih
    let g : ℝ → ℝ := iteratedDeriv k cauchyFlatExp
    let Q : Polynomial ℝ :=
      -Polynomial.derivative P * Polynomial.X ^ 2 + Polynomial.C 2 * P * Polynomial.X ^ 3
    refine ⟨Q, ?_, fun x hx ↦ ?_⟩
    · rw [iteratedDeriv_succ]
      change deriv g 0 = 0
      suffices hhd : HasDerivAt g 0 0 from hhd.deriv
      rw [hasDerivAt_iff_tendsto_slope]
      set C : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|
      set N : ℕ := P.natDegree + 2
      have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hbd : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
          ‖slope g 0 x‖ ≤ (C * (N.factorial : ℝ)) * |x| ^ (P.natDegree + 3) := by
        have hball : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ≠ 0 ∧ |x| < 1 := by
          refine eventually_nhdsWithin_iff.mpr ?_
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx hne
          exact ⟨hne, by simpa [Metric.mem_ball, Real.dist_eq] using hx⟩
        filter_upwards [hball] with x ⟨hx_ne, hx_lt1⟩
        rw [slope_def_field, Real.norm_eq_abs]
        dsimp only [g]
        rw [hP0, sub_zero, sub_zero, hPne x hx_ne,
          abs_div, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hx_pos : 0 < |x| := abs_pos.mpr hx_ne
        have heval := abs_eval_inv_le_of_abs_le_one P hx_ne hx_lt1.le
        have hexp : Real.exp (-(x ^ 2)⁻¹) ≤ (N.factorial : ℝ) * |x| ^ (2 * N) := by
          have hle := cauchyFlatExp_le_factorial_mul_pow N x
          rw [cauchyFlatExp_of_ne_zero hx_ne] at hle
          have hpow : x ^ (2 * N) = |x| ^ (2 * N) := by
            rw [pow_mul, ← sq_abs, ← pow_mul]
          rwa [hpow] at hle
        have hcomb : |P.eval x⁻¹| * Real.exp (-(x ^ 2)⁻¹) / |x| ≤
            (C * |x|⁻¹ ^ P.natDegree) * ((N.factorial : ℝ) * |x| ^ (2 * N)) / |x| := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul heval hexp (Real.exp_pos _).le (by positivity)) hx_pos.le
        have hsimp : (C * |x|⁻¹ ^ P.natDegree) * ((N.factorial : ℝ) * |x| ^ (2 * N)) / |x| =
            (C * (N.factorial : ℝ)) * |x| ^ (P.natDegree + 3) := by
          have h2N : 2 * N = (P.natDegree + 1) + (P.natDegree + 3) := by dsimp [N]; omega
          rw [h2N, pow_add, pow_succ, inv_pow, div_eq_mul_inv]
          field_simp [hx_pos.ne']
        exact hsimp ▸ hcomb
      have hlim : Tendsto (fun x : ℝ ↦ (C * (N.factorial : ℝ)) * |x| ^ (P.natDegree + 3))
          (𝓝[≠] 0) (𝓝 0) := by
        have hc : Continuous (fun x : ℝ ↦ (C * (N.factorial : ℝ)) * |x| ^ (P.natDegree + 3)) := by
          fun_prop
        have h0 : Tendsto (fun x : ℝ ↦ (C * (N.factorial : ℝ)) * |x| ^ (P.natDegree + 3))
            (𝓝[≠] 0) (𝓝 ((C * (N.factorial : ℝ)) * |(0 : ℝ)| ^ (P.natDegree + 3))) :=
          (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa [zero_pow (Nat.succ_ne_zero _)] using h0
      exact squeeze_zero_norm' hbd hlim
    · rw [iteratedDeriv_succ]
      change deriv g x = Q.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹)
      have hd_poly : HasDerivAt (fun y : ℝ ↦ P.eval y⁻¹)
          (-(Polynomial.derivative P).eval x⁻¹ * x⁻¹ ^ 2) x :=
        ((P.hasDerivAt x⁻¹).comp x (hasDerivAt_inv hx)).congr_deriv (by rw [inv_pow]; ring)
      have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2)⁻¹))
          (2 * x⁻¹ ^ 3 * Real.exp (-(x ^ 2)⁻¹)) x :=
        ((hasDerivAt_cauchyFlatExp_of_ne_zero hx).congr_of_eventuallyEq
          (by filter_upwards [eventually_ne_nhds hx] with y hy using
            (cauchyFlatExp_of_ne_zero hy).symm)).congr_deriv (by rw [inv_pow, div_eq_mul_inv])
      have hd_g : HasDerivAt g (Q.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹)) x := by
        have hcongr : g =ᶠ[𝓝 x] fun y ↦ P.eval y⁻¹ * Real.exp (-(y ^ 2)⁻¹) := by
          filter_upwards [eventually_ne_nhds hx] with y hy using hPne y hy
        refine ((hd_poly.mul hd_exp).congr_of_eventuallyEq hcongr).congr_deriv ?_
        simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        ring
      exact hd_g.deriv

/-- Every iterated derivative of `Real.cauchyFlatExp` vanishes at `0`. -/
theorem iteratedDeriv_cauchyFlatExp_zero (k : ℕ) :
    iteratedDeriv k cauchyFlatExp 0 = 0 :=
  (iteratedDeriv_cauchyFlatExp_poly k).choose_spec.1

/-- Non-vanishing witness showing `Real.cauchyFlatExp` is not identically zero. -/
theorem cauchyFlatExp_one_ne_zero : cauchyFlatExp 1 ≠ 0 :=
  (cauchyFlatExp_pos_of_ne_zero one_ne_zero).ne'

private lemma iterate_partialDeriv_fin1 (k : ℕ) (f : ℝ → ℝ) :
    (partialDeriv (0 : Fin 1))^[k] (fun x : Fin 1 → ℝ ↦ f (x 0)) =
      fun x : Fin 1 → ℝ ↦ iteratedDeriv k f (x 0) := by
  induction k with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext x
    rw [partialDeriv_apply, iteratedDeriv_succ]
    simp

/-- **Cauchy flat Taylor counterexample.** The formal Taylor series at `0` of the one-variable
function `x ↦ Real.cauchyFlatExp (x 0)` vanishes identically, even though
`Real.cauchyFlatExp 1 ≠ 0`. -/
theorem formalTaylorAt_zero_cauchyFlatExp :
    formalTaylorAt 0 (fun x : Fin 1 → ℝ ↦ cauchyFlatExp (x 0)) = 0 := by
  ext m
  rw [coeff_formalTaylorAt, map_zero, iteratedPartialDeriv_def,
    show List.finRange 1 = [0] from rfl, List.foldl_cons, List.foldl_nil, iterate_partialDeriv_fin1]
  dsimp only
  rw [Pi.zero_apply, iteratedDeriv_cauchyFlatExp_zero, mul_zero]

end FormalTaylor

/-! ### Exponential o-minimality base cases and smooth oscillating sharpness -/

section ExponentialAndOscillation

/-- Every level set `{x : ℝ | Real.exp x = c}` is a finite union of points and open intervals. -/
theorem isFiniteUnionOfPointsAndIntervals_setOf_exp_eq (c : ℝ) :
    {x : ℝ | Real.exp x = c}.IsFiniteUnionOfPointsAndIntervals := by
  by_cases hc : 0 < c
  · suffices {x : ℝ | Real.exp x = c} = {Real.log c} by rw [this]; exact .singleton (Real.log c)
    ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, Real.log_exp], fun h ↦ by rw [h, Real.exp_log hc]⟩
  · suffices {x : ℝ | Real.exp x = c} = ∅ by rw [this]; exact .empty
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h ↦ hc (h ▸ Real.exp_pos x)

/-- Every closed sublevel set `{x : ℝ | Real.exp x ≤ c}` is a finite union of points and open
intervals. -/
theorem isFiniteUnionOfPointsAndIntervals_setOf_exp_le (c : ℝ) :
    {x : ℝ | Real.exp x ≤ c}.IsFiniteUnionOfPointsAndIntervals := by
  by_cases hc : 0 < c
  · suffices {x : ℝ | Real.exp x ≤ c} = Iic (Real.log c) by rw [this]; exact .Iic (Real.log c)
    ext x; simp only [mem_ofPred_eq, mem_Iic]
    exact ⟨fun h ↦ Real.exp_le_exp.mp (by rwa [Real.exp_log hc]),
      fun h ↦ (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log hc)⟩
  · suffices {x : ℝ | Real.exp x ≤ c} = ∅ by rw [this]; exact .empty
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact (not_lt.mp hc).trans_lt (Real.exp_pos x)

/-- **Exponential–affine intersection finiteness.** For all `a, b : ℝ`, the solution set
`{x : ℝ | Real.exp x = a * x + b}` has at most two points (by Rolle's theorem) and is therefore a
finite union of points and open intervals. -/
theorem isFiniteUnionOfPointsAndIntervals_setOf_exp_eq_affine (a b : ℝ) :
    {x : ℝ | Real.exp x = a * x + b}.IsFiniteUnionOfPointsAndIntervals := by
  refine .of_finite ?_
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf 3
  let e : Fin 3 ≃o s := s.orderIsoOfFin hcard
  have hx01 : (e 0).val < (e 1).val := e.strictMono (by decide : (0 : Fin 3) < 1)
  have hx12 : (e 1).val < (e 2).val := e.strictMono (by decide : (1 : Fin 3) < 2)
  let f : ℝ → ℝ := fun x ↦ Real.exp x - (a * x + b)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (Real.exp x - a) x := fun x ↦
    (Real.hasDerivAt_exp x).sub (by simpa using ((hasDerivAt_id x).const_mul a).add_const b)
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun x ↦ (hf_deriv x).continuousAt
  have hf_eq : ∀ i : Fin 3, f (e i).val = 0 := fun i ↦ sub_eq_zero.mpr (hs (e i).property)
  obtain ⟨c₁, hc₁, hdc₁⟩ := exists_hasDerivAt_eq_zero hx01 hf_cont.continuousOn
    ((hf_eq 0).trans (hf_eq 1).symm) fun x _ ↦ hf_deriv x
  obtain ⟨c₂, hc₂, hdc₂⟩ := exists_hasDerivAt_eq_zero hx12 hf_cont.continuousOn
    ((hf_eq 1).trans (hf_eq 2).symm) fun x _ ↦ hf_deriv x
  have heq_c : c₁ = c₂ :=
    Real.exp_injective ((sub_eq_zero.mp hdc₁).trans (sub_eq_zero.mp hdc₂).symm)
  linarith [hc₁.2, hc₂.1]

/-- Smooth flat oscillating function `x ↦ exp (-(x ^ 2)⁻¹) * sin (π / x)` for `x ≠ 0` and `0` at
`x = 0`, separating $C^\infty$ flat germs from o-minimal / quasianalytic tameness. -/
noncomputable def flatOscillatingFun (x : ℝ) : ℝ :=
  if x = 0 then 0 else Real.exp (-(x ^ 2)⁻¹) * Real.sin (Real.pi / x)

/-- Function-level defining formula of `Real.flatOscillatingFun`. -/
theorem flatOscillatingFun_def :
    flatOscillatingFun =
      fun x ↦ if x = 0 then 0 else Real.exp (-(x ^ 2)⁻¹) * Real.sin (Real.pi / x) := rfl

/-- Pointwise evaluation formula of `Real.flatOscillatingFun`. -/
@[simp, grind =]
theorem flatOscillatingFun_apply (x : ℝ) :
    flatOscillatingFun x =
      if x = 0 then 0 else Real.exp (-(x ^ 2)⁻¹) * Real.sin (Real.pi / x) := rfl

/-- Value of `Real.flatOscillatingFun` at `0`. -/
theorem flatOscillatingFun_zero : flatOscillatingFun 0 = 0 := by simp

private lemma inv_lt_inv_same_sign {a b : ℝ} (hab : a < b)
    (hs : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) : b⁻¹ < a⁻¹ :=
  hs.elim (fun ⟨ha, _⟩ ↦ inv_strictAnti₀ ha hab) (fun ⟨ha, hb⟩ ↦ (inv_lt_inv_of_neg hb ha).mpr hab)

/-- **Smooth sharpness witness.** The compact zero locus
`{x ∈ [-1, 1] | Real.flatOscillatingFun x = 0}` is not a finite union of points and open
intervals, showing that $C^\infty$ flatness alone does not imply o-minimality. -/
theorem not_isFiniteUnionOfPointsAndIntervals_flatOscillatingFun_zero_Icc :
    ¬ {x : ℝ | x ∈ Icc (-1 : ℝ) 1 ∧ flatOscillatingFun x = 0}.IsFiniteUnionOfPointsAndIntervals
    := by
  set S : Set ℝ := {x : ℝ | x ∈ Icc (-1 : ℝ) 1 ∧ flatOscillatingFun x = 0}
  have hS_inf : S.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹)
      (fun _ _ h ↦ Nat.succ_injective (Nat.cast_injective (inv_injective h))) fun n ↦ ?_
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hn_ge1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hinv_pos : 0 < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr hn_pos
    refine ⟨⟨by linarith, inv_le_one_of_one_le₀ hn_ge1⟩, ?_⟩
    rw [flatOscillatingFun_apply, ite_eq_right hinv_pos.ne', div_inv_eq_mul, mul_comm Real.pi,
      Real.sin_nat_mul_pi, mul_zero]
  intro hfin
  obtain ⟨u, v, huv, hsub⟩ := hfin.infinite_iff_exists_Ioo_subset.mp hS_inf
  have hsub_nonzero : ∃ p q : ℝ, p < q ∧ (0 ≤ p ∨ q ≤ 0) ∧ Ioo p q ⊆ S := by
    by_cases hv : 0 < v
    · exact ⟨max u 0, v, max_lt huv hv, Or.inl (le_max_right u 0),
        fun x hx ↦ hsub ⟨(le_max_left u 0).trans_lt hx.1, hx.2⟩⟩
    · exact ⟨u, v, huv, Or.inr (not_lt.mp hv), hsub⟩
  obtain ⟨p, q, hpq, hsign, hpqS⟩ := hsub_nonzero
  obtain ⟨x, hx⟩ := exists_between hpq
  obtain ⟨y, hxy, hyq⟩ := exists_between hx.2
  have hy : y ∈ Ioo p q := ⟨hx.1.trans hxy, hyq⟩
  have hmem_int : ∀ z ∈ Ioo p q, ∃ k : ℤ, z⁻¹ = (k : ℝ) := fun z hz ↦ by
    have hz_ne : z ≠ 0 := hsign.elim (fun hp ↦ (hp.trans_lt hz.1).ne')
      (fun hq ↦ (hz.2.trans_le hq).ne)
    have hfz := (hpqS hz).2
    rw [flatOscillatingFun_apply, ite_eq_right hz_ne] at hfz
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp
      ((mul_eq_zero.mp hfz).resolve_left (Real.exp_ne_zero _))
    exact ⟨k, mul_right_cancel₀ Real.pi_ne_zero (by rw [← div_eq_inv_mul, hk])⟩
  obtain ⟨k, hk⟩ := hmem_int x hx
  obtain ⟨m, hm⟩ := hmem_int y hy
  have hxy_sign : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) :=
    hsign.imp (fun hp ↦ ⟨hp.trans_lt hx.1, hp.trans_lt hy.1⟩)
      (fun hq ↦ ⟨hx.2.trans_le hq, hy.2.trans_le hq⟩)
  have hinv_lt : y⁻¹ < x⁻¹ := inv_lt_inv_same_sign hxy hxy_sign
  have hmk : (m : ℝ) < (k : ℝ) := by linarith
  have hmk1 : (m : ℝ) + 1 ≤ (k : ℝ) := by
    exact_mod_cast Int.add_one_le_iff.mpr (Int.cast_lt.mp hmk)
  let r : ℝ := (m : ℝ) + 1 / 2
  have hmr : y⁻¹ < r := by rw [hm]; dsimp [r]; linarith
  have hrk : r < x⁻¹ := by rw [hk]; dsimp [r]; linarith
  have hinv_sign : (0 < y⁻¹ ∧ 0 < r ∧ 0 < x⁻¹) ∨ (y⁻¹ < 0 ∧ r < 0 ∧ x⁻¹ < 0) :=
    hxy_sign.imp
      (fun ⟨hx0, hy0⟩ ↦ ⟨inv_pos.mpr hy0, (inv_pos.mpr hy0).trans hmr, inv_pos.mpr hx0⟩)
      (fun ⟨hx0, hy0⟩ ↦ ⟨inv_lt_zero.mpr hy0, hrk.trans (inv_lt_zero.mpr hx0), inv_lt_zero.mpr hx0⟩)
  have hxw : x < r⁻¹ := by
    simpa [inv_inv] using inv_lt_inv_same_sign hrk (hinv_sign.imp (fun h ↦ ⟨h.2.1, h.2.2⟩)
      (fun h ↦ ⟨h.2.1, h.2.2⟩))
  have hwy : r⁻¹ < y := by
    simpa [inv_inv] using inv_lt_inv_same_sign hmr (hinv_sign.imp (fun h ↦ ⟨h.1, h.2.1⟩)
      (fun h ↦ ⟨h.1, h.2.1⟩))
  obtain ⟨t, ht⟩ := hmem_int r⁻¹ ⟨hx.1.trans hxw, hwy.trans hy.2⟩
  rw [inv_inv] at ht
  have h2z : 2 * t = 2 * m + 1 := by
    exact_mod_cast (show (2 * t : ℝ) = 2 * (m : ℝ) + 1 by dsimp [r] at ht; linarith)
  omega

end ExponentialAndOscillation

end Real
