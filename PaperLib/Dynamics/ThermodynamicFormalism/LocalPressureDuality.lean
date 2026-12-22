module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Local Pressure Perturbation, Legendre Duality, and Sharp Local Rühr–Sarig Bounds

This module provides (under standard Lean axioms) analytic foundations for thermodynamic formalism:

1. **Simple-eigenvalue $C^n$ ($n \ge 2$, including $C^\omega$ real-analytic) perturbation theory**
   on a real Banach space `B`: given a `C^n` family `L : ℝ → (B →L[ℝ] B)` (`2 ≤ n` in `WithTop ℕ∞`,
   including `n = 2`, `∞`, and `ω`) whose operator `L 0` has a simple positive eigenvalue `lam₀ > 0`
   with right eigenvector `h₀`, left eigenfunctional `ν₀` (`ν₀ h₀ = 1`), and invertible `1 - U` for
   the reduced operator `U := lam₀⁻¹ • L 0 - ContinuousLinearMap.smulRight ν₀ h₀` (including the
   Neumann series criterion `Summable (fun n ↦ ‖U ^ n‖)`), we apply the `C^n` inverse function
   theorem to construct a `C^n` eigenbranch `(h, lam)` near `0` and prove the exact first- and
   second-derivative formulas for `p t := Real.log (lam t)`.
2. **Banach-algebra multiplication specialization & Green–Kubo variance formula**: for a commutative
   real Banach algebra `B`, `L₀ : B →L[ℝ] B`, and `ψ : B`, the exponentially twisted family
   `L t := L₀.comp (ContinuousLinearMap.mul ℝ B (NormedSpace.exp (t • ψ)))` is real-analytic
   (`C^ω`), giving real-analytic (`AnalyticAt ℝ`) branches `h`, `lam`, and `p t = Real.log (lam t)`
   at `0` with `deriv p 0 = ν₀ (ψ * h₀)` and second derivative given by the centered variance plus
   the resolvent / Green–Kubo correlation series.
3. **Local convex Legendre duality, restricted variational envelope, and sharp local Rühr–Sarig
   bounds**: for any $C^2$ (respectively real-analytic) function `p : ℝ → ℝ` with
   `0 < deriv (deriv p) 0`, we establish the sharp local Legendre lower bound with constant
   `Real.sqrt (2 * deriv (deriv p) 0)`, define the restricted variational envelope
   `Dynamics.restrictedPressure F I a := sSup {r | ∃ μ, I μ = a ∧ r = F μ}`, prove
   `ContDiffAt ℝ 2 (restrictedPressure F I) (deriv p 0)` (and
   `AnalyticAt ℝ (restrictedPressure F I) (deriv p 0)` when `AnalyticAt ℝ p 0`) with
   `deriv (deriv (restrictedPressure F I)) (deriv p 0) = -(deriv (deriv p) 0)⁻¹`, and deduce both
   local-observable and pressure-gap forms of the sharp local Rühr–Sarig inequality.
4. **Concrete witnesses**: explicit verification on the two-symbol Bernoulli pressure
   `p t = Real.log (1 + Real.exp t)` (`deriv p 0 = 1 / 2`, `deriv (deriv p) 0 = 1 / 4`,
   `Q''(1 / 2) = -4`, sharp constant `1 / Real.sqrt 2`), realized both through binary Shannon
   entropy and through the $2 \times 2$ all-ones transfer operator on `Fin 2 → ℝ`.

## Main declarations

- `Dynamics.one_sub_mul_tsum_pow_eq_one`, `Dynamics.tsum_pow_mul_one_sub_eq_one`,
  `Dynamics.exists_inv_one_sub_of_summable_norm_pow`: Neumann-series resolvent inverse.
- `Dynamics.exists_contDiffAt_simpleEigenvalue`: simple-eigenvalue `C^n` (`2 ≤ n`, including `C^ω`)
  implicit function theorem and exact first/second derivatives of the log-eigenvalue branch.
- `Dynamics.contDiff_comp_mul_exp`, `Dynamics.deriv_comp_mul_exp_zero`,
  `Dynamics.deriv_deriv_comp_mul_exp_zero`, `Dynamics.exists_contDiffAt_simpleEigenvalue_mul_exp`,
  `Dynamics.exists_contDiffAt_simpleEigenvalue_mul_exp_greenKubo`: real-analytic Banach-algebra
  exponential twisting and Green–Kubo variance formula.
- `Dynamics.local_legendre_lower_bound`: sharp local Legendre lower bound with constant
  `(1 + ε) * Real.sqrt (2 * deriv (deriv p) 0)`.
- `Dynamics.restrictedPressure`, `Dynamics.restrictedPressure_def`,
  `Dynamics.le_restrictedPressure`, `Dynamics.restrictedPressure_le`,
  `Dynamics.restrictedPressure_eq_of_isGreatest`: restricted variational envelope and order API.
- `Dynamics.eventually_eq_deriv_of_variational_eq`, `Dynamics.contDiffAt_restrictedPressure`,
  `Dynamics.analyticAt_restrictedPressure`, `Dynamics.restrictedPressure_at_deriv_zero`,
  `Dynamics.deriv_restrictedPressure_at_deriv_zero`,
  `Dynamics.deriv_deriv_restrictedPressure_at_deriv_zero`,
  `Dynamics.deriv_deriv_restrictedPressure_neg`: Fermat equilibrium identity and `C^2`/real-analytic
  duality for the restricted variational envelope.
- `Dynamics.local_ruhr_sarig_bound_of_abs_sub_lt`,
  `Dynamics.local_ruhr_sarig_bound_of_pressure_gap`: sharp local Rühr–Sarig inequalities.
- `Dynamics.bernoulli_log_pressure_witness`, `Dynamics.bernoulli_restrictedPressure_witness`,
  `Dynamics.bernoulli_transfer_greenKubo_witness`: concrete witnesses for
  `p t = Real.log (1 + Real.exp t)`.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

namespace Dynamics

/-! ### 1. Neumann resolvent and simple-eigenvalue $C^n$ / real-analytic perturbation -/

section SimpleEigenvaluePerturbation

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

private lemma contDiffAt_exists_isOpen_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {x₀ : ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f x₀) :
    ∃ u : Set ℝ, IsOpen u ∧ x₀ ∈ u ∧ ContDiffOn ℝ n f u := by
  obtain ⟨u, hu_sub, hu_open, hu_mem⟩ := mem_nhds_iff.mp (hf.eventually (by simp))
  exact ⟨u, hu_open, hu_mem, hu_open.contDiffOn_iff.mpr fun x hx ↦ hu_sub hx⟩

private lemma contDiffAt_two_deriv_and_eventually_diff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {x₀ : ℝ} (hf : ContDiffAt ℝ 2 f x₀) :
    ContDiffAt ℝ 1 (deriv f) x₀ ∧ DifferentiableAt ℝ (deriv f) x₀ ∧
      ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x := by
  obtain ⟨u, hu_open, hu_mem, hu_cd⟩ := contDiffAt_exists_isOpen_contDiffOn hf
  have hderiv_cd : ContDiffOn ℝ 1 (deriv f) u :=
    hu_cd.deriv_of_isOpen hu_open (by norm_num)
  have hderiv_at : ContDiffAt ℝ 1 (deriv f) x₀ := hderiv_cd.contDiffAt (hu_open.mem_nhds hu_mem)
  refine ⟨hderiv_at, hderiv_at.differentiableAt one_ne_zero, ?_⟩
  filter_upwards [hu_open.mem_nhds hu_mem] with x hx
  exact (hu_cd.contDiffAt (hu_open.mem_nhds hx)).differentiableAt (by norm_num)

private lemma reduced_op_properties {L₀ Q : B →L[ℝ] B} {lam₀ : ℝ} {h₀ : B} {ν₀ : B →L[ℝ] ℝ}
    (hlam₀ : lam₀ ≠ 0) (hL₀ : L₀ h₀ = lam₀ • h₀) (hνh : ν₀ h₀ = 1) (hνL : ν₀.comp L₀ = lam₀ • ν₀)
    (hQr : (1 - (lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀)) * Q = 1)
    (hQl : Q * (1 - (lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀)) = 1) :
    (∀ x : B, ν₀ (L₀ x) = lam₀ * ν₀ x) ∧
    (∀ x : B, ν₀ (Q x) = ν₀ x) ∧
    Q h₀ = h₀ ∧
    (∀ x : B, L₀ x - lam₀ • x = -lam₀ • ((1 - (lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀))
      (x - ν₀ x • h₀))) := by
  set U : B →L[ℝ] B := lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀
  have hνL' : ∀ x : B, ν₀ (L₀ x) = lam₀ * ν₀ x := fun x ↦ by
    simpa [ContinuousLinearMap.comp_apply, smul_eq_mul] using DFunLike.congr_fun hνL x
  have hUh₀ : U h₀ = 0 := by
    simp [U, hL₀, hνh, smul_smul, inv_mul_cancel₀ hlam₀]
  have hνU : ∀ x : B, ν₀ (U x) = 0 := fun x ↦ by
    simp [U, hνL', hνh, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hlam₀]
  have hQh₀ : Q h₀ = h₀ := by
    have h1 : (1 - U) h₀ = h₀ := by simp [hUh₀]
    calc
      Q h₀ = Q ((1 - U) h₀) := by rw [h1]
      _ = (Q * (1 - U)) h₀ := rfl
      _ = h₀ := by rw [hQl]; rfl
  have hνQ : ∀ x : B, ν₀ (Q x) = ν₀ x := fun x ↦ by
    have h1 : (1 - U) (Q x) = x := by
      have := DFunLike.congr_fun hQr x
      simpa using this
    have h2 : ν₀ ((1 - U) (Q x)) = ν₀ (Q x) := by
      simp [hνU]
    rw [← h2, h1]
  refine ⟨hνL', hνQ, hQh₀, fun x ↦ ?_⟩
  have hsub : (1 - U) (x - ν₀ x • h₀) = x - lam₀⁻¹ • L₀ x := by
    have h1 : (1 - U) h₀ = h₀ := by simp [hUh₀]
    rw [map_sub, map_smul, h1]
    simp only [U, sub_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.smulRight_apply]
    abel
  rw [hsub, smul_sub, neg_smul, neg_smul, neg_sub_neg, smul_smul, mul_inv_cancel₀ hlam₀, one_smul]

/-- Explicit continuous linear equivalence for the block-triangular Fréchet derivative of
`Φ(t, (h, lam)) = (t, (L t h - lam • h, ν₀ h - 1))` at `(0, (h₀, lam₀))`. -/
private noncomputable def eigenPerturbDerivCLE
    (L₀ L₀' Q : B →L[ℝ] B) {lam₀ : ℝ} (h₀ : B) (ν₀ : B →L[ℝ] ℝ)
    (hlam₀ : lam₀ ≠ 0) (hL₀ : L₀ h₀ = lam₀ • h₀) (hνh : ν₀ h₀ = 1) (hνL : ν₀.comp L₀ = lam₀ • ν₀)
    (hQr : (1 - (lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀)) * Q = 1)
    (hQl : Q * (1 - (lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀)) = 1) :
    (ℝ × (B × ℝ)) ≃L[ℝ] (ℝ × (B × ℝ)) := by
  set U : B →L[ℝ] B := lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀
  have ⟨hνL', hνQ, _, hL_sub⟩ := reduced_op_properties hlam₀ hL₀ hνh hνL hQr hQl
  let A : (B × ℝ) →L[ℝ] (B × ℝ) :=
    ((L₀ - lam₀ • (1 : B →L[ℝ] B)).comp (ContinuousLinearMap.fst ℝ B ℝ) -
      (ContinuousLinearMap.toSpanSingleton ℝ h₀).comp (ContinuousLinearMap.snd ℝ B ℝ)).prod
      (ν₀.comp (ContinuousLinearMap.fst ℝ B ℝ))
  let P0 : B →L[ℝ] B := (1 : B →L[ℝ] B) - ContinuousLinearMap.smulRight ν₀ h₀
  let Ainv : (B × ℝ) →L[ℝ] (B × ℝ) :=
    ((ContinuousLinearMap.toSpanSingleton ℝ h₀).comp (ContinuousLinearMap.snd ℝ B ℝ) -
      (lam₀⁻¹ • (Q.comp P0)).comp (ContinuousLinearMap.fst ℝ B ℝ)).prod
      ((-ν₀).comp (ContinuousLinearMap.fst ℝ B ℝ))
  have hAAinv : ∀ w : B × ℝ, A (Ainv w) = w := by
    rintro ⟨y, z⟩
    have hP0 : P0 y = y - ν₀ y • h₀ := rfl
    have hνP0 : ν₀ (P0 y) = 0 := by simp [hP0, hνh]
    have hνQP0 : ν₀ (Q (P0 y)) = 0 := by rw [hνQ, hνP0]
    have h1UQ : (1 - U) (Q (P0 y)) = P0 y := by
      have := DFunLike.congr_fun hQr (P0 y)
      simpa using this
    apply Prod.ext
    · change L₀ (z • h₀ - lam₀⁻¹ • Q (P0 y)) - lam₀ • (z • h₀ - lam₀⁻¹ • Q (P0 y)) -
        (-ν₀ y) • h₀ = y
      have hterm : L₀ (z • h₀ - lam₀⁻¹ • Q (P0 y)) - lam₀ • (z • h₀ - lam₀⁻¹ • Q (P0 y)) =
          -lam₀⁻¹ • (L₀ (Q (P0 y)) - lam₀ • Q (P0 y)) := by
        rw [map_sub, map_smul, map_smul, hL₀, smul_sub, smul_smul, smul_smul, mul_comm z lam₀,
          sub_sub_sub_cancel_left, neg_smul, smul_sub, smul_smul, smul_smul,
          mul_comm lam₀⁻¹ lam₀]
        abel
      rw [hterm, hL_sub (Q (P0 y)), hνQP0, zero_smul, sub_zero, h1UQ, smul_smul,
        neg_mul, mul_neg, neg_neg, inv_mul_cancel₀ hlam₀, one_smul, hP0, neg_smul, sub_neg_eq_add,
        sub_add_cancel]
    · change ν₀ (z • h₀ - lam₀⁻¹ • Q (P0 y)) = z
      rw [map_sub, map_smul, map_smul, hνh, hνQP0, smul_eq_mul, smul_eq_mul, mul_one, mul_zero,
        sub_zero]
  have hAinvA : ∀ v : B × ℝ, Ainv (A v) = v := by
    rintro ⟨dh, dlam⟩
    have hνy : ν₀ (L₀ dh - lam₀ • dh - dlam • h₀) = -dlam := by
      rw [map_sub, map_sub, hνL', map_smul, map_smul, hνh, smul_eq_mul, smul_eq_mul, mul_one]
      ring
    have hP0y : P0 (L₀ dh - lam₀ • dh - dlam • h₀) = L₀ dh - lam₀ • dh := by
      change (L₀ dh - lam₀ • dh - dlam • h₀) - ν₀ (L₀ dh - lam₀ • dh - dlam • h₀) • h₀ =
        L₀ dh - lam₀ • dh
      rw [hνy, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hQ1U : Q ((1 - U) (dh - ν₀ dh • h₀)) = dh - ν₀ dh • h₀ := by
      have := DFunLike.congr_fun hQl (dh - ν₀ dh • h₀)
      simpa using this
    apply Prod.ext
    · change ν₀ dh • h₀ - lam₀⁻¹ • Q (P0 (L₀ dh - lam₀ • dh - dlam • h₀)) = dh
      rw [hP0y, hL_sub dh, map_smul, hQ1U, smul_smul, mul_neg, inv_mul_cancel₀ hlam₀, neg_one_smul,
        sub_neg_eq_add, add_sub_cancel]
    · change -ν₀ (L₀ dh - lam₀ • dh - dlam • h₀) = dlam
      rw [hνy, neg_neg]
  let b : B × ℝ := (L₀' h₀, 0)
  let D : (ℝ × (B × ℝ)) →L[ℝ] (ℝ × (B × ℝ)) :=
    (ContinuousLinearMap.fst ℝ ℝ (B × ℝ)).prod
      ((ContinuousLinearMap.toSpanSingleton ℝ b).comp (ContinuousLinearMap.fst ℝ ℝ (B × ℝ)) +
        A.comp (ContinuousLinearMap.snd ℝ ℝ (B × ℝ)))
  let Dinv : (ℝ × (B × ℝ)) →L[ℝ] (ℝ × (B × ℝ)) :=
    (ContinuousLinearMap.fst ℝ ℝ (B × ℝ)).prod
      (Ainv.comp (ContinuousLinearMap.snd ℝ ℝ (B × ℝ) -
        (ContinuousLinearMap.toSpanSingleton ℝ b).comp (ContinuousLinearMap.fst ℝ ℝ (B × ℝ))))
  exact ContinuousLinearEquiv.ofContinuousLinearMap D Dinv
    (ContinuousLinearMap.ext fun ⟨dt, w⟩ ↦ by
      apply Prod.ext
      · rfl
      · change dt • b + A (Ainv (w - dt • b)) = w
        rw [hAAinv, add_sub_cancel])
    (ContinuousLinearMap.ext fun ⟨dt, v⟩ ↦ by
      apply Prod.ext
      · rfl
      · change Ainv (dt • b + A v - dt • b) = v
        rw [add_sub_cancel_left, hAinvA])

private lemma simpleEigenvalue_log_derivs
    {n : WithTop ℕ∞} (hn : (2 : WithTop ℕ∞) ≤ n)
    {L : ℝ → (B →L[ℝ] B)} {h : ℝ → B} {lam : ℝ → ℝ}
    {lam₀ : ℝ} {h₀ : B} {ν₀ : B →L[ℝ] ℝ} {Q : B →L[ℝ] B}
    (hL : ContDiffAt ℝ n L 0) (hh_cd : ContDiffAt ℝ n h 0) (hlam_cd : ContDiffAt ℝ n lam 0)
    (hlam₀ : 0 < lam₀) (hh0 : h 0 = h₀) (hlam0 : lam 0 = lam₀)
    (hL₀ : L 0 h₀ = lam₀ • h₀) (hνh : ν₀ h₀ = 1) (hνL : ν₀.comp (L 0) = lam₀ • ν₀)
    (hQr : (1 - (lam₀⁻¹ • L 0 - ContinuousLinearMap.smulRight ν₀ h₀)) * Q = 1)
    (hQl : Q * (1 - (lam₀⁻¹ • L 0 - ContinuousLinearMap.smulRight ν₀ h₀)) = 1)
    (h_ev : ∀ᶠ t in 𝓝 0, L t (h t) = lam t • h t ∧ ν₀ (h t) = 1 ∧ 0 < lam t) :
    ContDiffAt ℝ n (fun t ↦ Real.log (lam t)) 0 ∧
    deriv h 0 = lam₀⁻¹ • Q ((deriv L 0) h₀ - (deriv lam 0) • h₀) ∧
    deriv (fun t ↦ Real.log (lam t)) 0 = lam₀⁻¹ * ν₀ ((deriv L 0) h₀) ∧
    deriv (deriv (fun t ↦ Real.log (lam t))) 0 =
      lam₀⁻¹ * ν₀ ((deriv (deriv L) 0) h₀) +
      2 * lam₀⁻¹ * ν₀ ((deriv L 0) (deriv h 0)) -
      (deriv (fun t ↦ Real.log (lam t)) 0) ^ 2 := by
  have hlam₀_ne : lam₀ ≠ 0 := ne_of_gt hlam₀
  have hL2 : ContDiffAt ℝ 2 L 0 := hL.of_le hn
  have hh2 : ContDiffAt ℝ 2 h 0 := hh_cd.of_le hn
  have hlam2 : ContDiffAt ℝ 2 lam 0 := hlam_cd.of_le hn
  have ⟨hνL', _, _, hL_sub⟩ := reduced_op_properties hlam₀_ne hL₀ hνh hνL hQr hQl
  have ⟨_, hL'_diff, hL_ev_diff⟩ := contDiffAt_two_deriv_and_eventually_diff hL2
  have ⟨_, hh'_diff, hh_ev_diff⟩ := contDiffAt_two_deriv_and_eventually_diff hh2
  have ⟨_, hlam'_diff, hlam_ev_diff⟩ := contDiffAt_two_deriv_and_eventually_diff hlam2
  have hL_diff0 : DifferentiableAt ℝ L 0 := hL2.differentiableAt (by norm_num)
  have hh_diff0 : DifferentiableAt ℝ h 0 := hh2.differentiableAt (by norm_num)
  have hlam_diff0 : DifferentiableAt ℝ lam 0 := hlam2.differentiableAt (by norm_num)
  let p : ℝ → ℝ := fun t ↦ Real.log (lam t)
  have hp_cd : ContDiffAt ℝ n p 0 :=
    (Real.contDiffAt_log.mpr (by rwa [hlam0])).comp 0 hlam_cd
  -- Differentiate ν₀ (h t) = 1 once and twice.
  have hνh'_ev : (fun t ↦ ν₀ (deriv h t)) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
    have h_ev_ν : (fun t ↦ ν₀ (h t)) =ᶠ[𝓝 0] fun _ ↦ (1 : ℝ) :=
      h_ev.mono fun t ht ↦ ht.2.1
    filter_upwards [h_ev_ν.deriv, hh_ev_diff] with t ht hdt
    have hcomp : HasDerivAt (fun s ↦ ν₀ (h s)) (ν₀ (deriv h t)) t :=
      ν₀.hasFDerivAt.comp_hasDerivAt t hdt.hasDerivAt
    have hd0 : deriv (fun _ : ℝ ↦ (1 : ℝ)) t = 0 := deriv_const t 1
    rw [← hcomp.deriv, ht, hd0]
  have hνh'0 : ν₀ (deriv h 0) = 0 := hνh'_ev.self_of_nhds
  have hνh''0 : ν₀ (deriv (deriv h) 0) = 0 := by
    have hd : deriv (fun t ↦ ν₀ (deriv h t)) 0 = 0 := by
      rw [hνh'_ev.deriv_eq]; simp
    have hcomp : HasDerivAt (fun t ↦ ν₀ (deriv h t)) (ν₀ (deriv (deriv h) 0)) 0 :=
      ν₀.hasFDerivAt.comp_hasDerivAt 0 hh'_diff.hasDerivAt
    rw [← hcomp.deriv, hd]
  -- Differentiate L t (h t) = lam t • h t on a neighborhood of 0.
  have heig_d1_ev :
      (fun t ↦ (deriv L t) (h t) + L t (deriv h t)) =ᶠ[𝓝 0]
      fun t ↦ lam t • deriv h t + deriv lam t • h t := by
    have h_ev_eig : (fun t ↦ L t (h t)) =ᶠ[𝓝 0] fun t ↦ lam t • h t :=
      h_ev.mono fun t ht ↦ ht.1
    filter_upwards [h_ev_eig.deriv, hL_ev_diff, hh_ev_diff, hlam_ev_diff] with t ht hdL hdh hdlam
    have h1 : HasDerivAt (fun s ↦ L s (h s)) ((deriv L t) (h t) + L t (deriv h t)) t :=
      hdL.hasDerivAt.clm_apply hdh.hasDerivAt
    have h2 : HasDerivAt (fun s ↦ lam s • h s) (lam t • deriv h t + deriv lam t • h t) t :=
      hdlam.hasDerivAt.smul hdh.hasDerivAt
    exact h1.deriv.symm.trans (ht.trans h2.deriv)
  have heig_d1_0 : (deriv L 0) h₀ + L 0 (deriv h 0) = lam₀ • deriv h 0 + deriv lam 0 • h₀ := by
    simpa [hh0, hlam0] using heig_d1_ev.self_of_nhds
  have hlam'0 : deriv lam 0 = ν₀ ((deriv L 0) h₀) := by
    have h1 := congr_arg ν₀ heig_d1_0
    simp only [map_add, map_smul, hνL', hνh, hνh'0, smul_eq_mul, mul_zero, mul_one,
      add_zero, zero_add] at h1
    exact h1.symm
  -- Formula for deriv h 0 via Q.
  have hh'0 : deriv h 0 = lam₀⁻¹ • Q ((deriv L 0) h₀ - (deriv lam 0) • h₀) := by
    have hdiff : (deriv L 0) h₀ - deriv lam 0 • h₀ = -(L 0 (deriv h 0) - lam₀ • deriv h 0) := by
      have := congr_arg (fun x ↦ x - L 0 (deriv h 0) - deriv lam 0 • h₀) heig_d1_0
      abel_nf at this ⊢
      exact this
    rw [hdiff, hL_sub (deriv h 0), hνh'0, zero_smul, sub_zero, neg_smul, neg_neg, map_smul]
    have hQ1U : Q ((1 - (lam₀⁻¹ • L 0 - ContinuousLinearMap.smulRight ν₀ h₀)) (deriv h 0)) =
        deriv h 0 := by
      have := DFunLike.congr_fun hQl (deriv h 0)
      simpa using this
    rw [hQ1U, smul_smul, inv_mul_cancel₀ hlam₀_ne, one_smul]
  -- Differentiate the first-derivative identity at 0 to compute deriv (deriv lam) 0.
  have hlam''0 : deriv (deriv lam) 0 =
      ν₀ ((deriv (deriv L) 0) h₀) + 2 * ν₀ ((deriv L 0) (deriv h 0)) := by
    have hLHS1 : HasDerivAt (fun t ↦ (deriv L t) (h t))
        ((deriv (deriv L) 0) h₀ + (deriv L 0) (deriv h 0)) 0 := by
      simpa [hh0] using hL'_diff.hasDerivAt.clm_apply hh_diff0.hasDerivAt
    have hLHS2 : HasDerivAt (fun t ↦ L t (deriv h t))
        ((deriv L 0) (deriv h 0) + L 0 (deriv (deriv h) 0)) 0 :=
      hL_diff0.hasDerivAt.clm_apply hh'_diff.hasDerivAt
    have hRHS1 : HasDerivAt (fun t ↦ lam t • deriv h t)
        (lam₀ • deriv (deriv h) 0 + deriv lam 0 • deriv h 0) 0 := by
      simpa [hlam0] using hlam_diff0.hasDerivAt.fun_smul hh'_diff.hasDerivAt
    have hRHS2 : HasDerivAt (fun t ↦ deriv lam t • h t)
        (deriv lam 0 • deriv h 0 + deriv (deriv lam) 0 • h₀) 0 := by
      simpa [hh0] using hlam'_diff.hasDerivAt.fun_smul hh_diff0.hasDerivAt
    have hLHS := hLHS1.add hLHS2
    have hRHS := hRHS1.add hRHS2
    have heq := hLHS.deriv.symm.trans (heig_d1_ev.deriv_eq.trans hRHS.deriv)
    have hνeq := congr_arg ν₀ heq
    simp only [map_add, map_smul, hνL', hνh, hνh'0, hνh''0, smul_eq_mul, mul_zero, mul_one,
      add_zero, zero_add] at hνeq
    linarith
  -- Compute deriv p 0 and deriv (deriv p) 0 from deriv p t = (lam t)⁻¹ * deriv lam t.
  have hp'_ev : deriv p =ᶠ[𝓝 0] fun t ↦ (lam t)⁻¹ * deriv lam t := by
    filter_upwards [h_ev, hlam_ev_diff] with t ht hdl
    have hd : HasDerivAt (fun s ↦ Real.log (lam s)) ((lam t)⁻¹ * deriv lam t) t :=
      (Real.hasDerivAt_log (ne_of_gt ht.2.2)).comp t hdl.hasDerivAt
    exact hd.deriv
  have hp'0 : deriv p 0 = lam₀⁻¹ * ν₀ ((deriv L 0) h₀) := by
    have h0 := hp'_ev.self_of_nhds
    dsimp only at h0
    rw [h0, hlam0, hlam'0]
  have hp''0 : deriv (deriv p) 0 =
      lam₀⁻¹ * ν₀ ((deriv (deriv L) 0) h₀) +
      2 * lam₀⁻¹ * ν₀ ((deriv L 0) (deriv h 0)) - (deriv p 0) ^ 2 := by
    have hinv : HasDerivAt (fun t ↦ (lam t)⁻¹) (-(deriv lam 0) / lam₀ ^ 2) 0 := by
      simpa [hlam0] using hlam_diff0.hasDerivAt.fun_inv (by rwa [hlam0])
    have hprod : HasDerivAt (fun t ↦ (lam t)⁻¹ * deriv lam t)
        ((-(deriv lam 0) / lam₀ ^ 2) * deriv lam 0 + lam₀⁻¹ * deriv (deriv lam) 0) 0 := by
      simpa [hlam0] using hinv.fun_mul hlam'_diff.hasDerivAt
    rw [hp'_ev.deriv_eq, hprod.deriv, hlam''0, hp'0, hlam'0]
    field_simp [hlam₀_ne]
    ring
  exact ⟨hp_cd, hh'0, hp'0, hp''0⟩

variable [CompleteSpace B]

/-- Right Neumann-series identity `(1 - U) * (∑' n, U ^ n) = 1` on a real Banach space whenever
`∑' n, ‖U ^ n‖` converges. -/
theorem one_sub_mul_tsum_pow_eq_one {U : B →L[ℝ] B}
    (hU : Summable (fun n : ℕ ↦ ‖U ^ n‖)) :
    (1 - U) * (∑' n : ℕ, U ^ n) = 1 := by
  have hsum : Summable (fun n : ℕ ↦ U ^ n) := hU.of_norm
  have hmul : U * (∑' n : ℕ, U ^ n) = ∑' n : ℕ, U ^ (n + 1) := by
    have hL : HasSum (fun n : ℕ ↦ U * U ^ n) (U * ∑' n : ℕ, U ^ n) :=
      (ContinuousLinearMap.mul ℝ (B →L[ℝ] B) U).hasSum hsum.hasSum
    have hEq : (fun n : ℕ ↦ U * U ^ n) = fun n : ℕ ↦ U ^ (n + 1) := by
      ext n x
      simp [pow_succ']
    rw [hEq] at hL
    exact hL.tsum_eq.symm
  have hshift : ∑' n : ℕ, U ^ n = 1 + ∑' n : ℕ, U ^ (n + 1) := by
    simpa [pow_zero] using hsum.tsum_eq_zero_add
  rw [sub_mul, one_mul, hmul, hshift]
  abel

/-- Left Neumann-series identity `(∑' n, U ^ n) * (1 - U) = 1` on a real Banach space whenever
`∑' n, ‖U ^ n‖` converges. -/
theorem tsum_pow_mul_one_sub_eq_one {U : B →L[ℝ] B}
    (hU : Summable (fun n : ℕ ↦ ‖U ^ n‖)) :
    (∑' n : ℕ, U ^ n) * (1 - U) = 1 := by
  have hsum : Summable (fun n : ℕ ↦ U ^ n) := hU.of_norm
  have hmul : (∑' n : ℕ, U ^ n) * U = ∑' n : ℕ, U ^ (n + 1) := by
    have hR : HasSum (fun n : ℕ ↦ U ^ n * U) ((∑' n : ℕ, U ^ n) * U) :=
      ((ContinuousLinearMap.mul ℝ (B →L[ℝ] B)).flip U).hasSum hsum.hasSum
    have hEq : (fun n : ℕ ↦ U ^ n * U) = fun n : ℕ ↦ U ^ (n + 1) := by
      ext n x
      simp [pow_succ]
    rw [hEq] at hR
    exact hR.tsum_eq.symm
  have hshift : ∑' n : ℕ, U ^ n = 1 + ∑' n : ℕ, U ^ (n + 1) := by
    simpa [pow_zero] using hsum.tsum_eq_zero_add
  rw [mul_sub, mul_one, hmul, hshift]
  abel

/-- If `Summable (fun n ↦ ‖U ^ n‖)` for `U : B →L[ℝ] B` on a real Banach space `B`, then `1 - U`
admits a two-sided bounded linear inverse (namely the Neumann series `∑' n, U ^ n`). -/
theorem exists_inv_one_sub_of_summable_norm_pow {U : B →L[ℝ] B}
    (hU : Summable (fun n : ℕ ↦ ‖U ^ n‖)) :
    ∃ Q : B →L[ℝ] B, (1 - U) * Q = 1 ∧ Q * (1 - U) = 1 :=
  ⟨∑' n : ℕ, U ^ n, one_sub_mul_tsum_pow_eq_one hU, tsum_pow_mul_one_sub_eq_one hU⟩

private lemma exists_contDiffAt_simpleEigenvalue_branch
    {n : WithTop ℕ∞} (hn : (2 : WithTop ℕ∞) ≤ n)
    {L : ℝ → (B →L[ℝ] B)} {lam₀ : ℝ} {h₀ : B} {ν₀ : B →L[ℝ] ℝ} {Q : B →L[ℝ] B}
    (hL : ContDiffAt ℝ n L 0) (hlam₀ : 0 < lam₀)
    (hL₀ : L 0 h₀ = lam₀ • h₀) (hνh : ν₀ h₀ = 1) (hνL : ν₀.comp (L 0) = lam₀ • ν₀)
    (hQr : (1 - (lam₀⁻¹ • L 0 - ContinuousLinearMap.smulRight ν₀ h₀)) * Q = 1)
    (hQl : Q * (1 - (lam₀⁻¹ • L 0 - ContinuousLinearMap.smulRight ν₀ h₀)) = 1) :
    ∃ (h : ℝ → B) (lam : ℝ → ℝ),
      ContDiffAt ℝ n h 0 ∧
      ContDiffAt ℝ n lam 0 ∧
      h 0 = h₀ ∧
      lam 0 = lam₀ ∧
      (∀ᶠ t in 𝓝 0, L t (h t) = lam t • h t ∧ ν₀ (h t) = 1 ∧ 0 < lam t) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hlam₀_ne : lam₀ ≠ 0 := ne_of_gt hlam₀
  have hL_diff0 : DifferentiableAt ℝ L 0 := hL.differentiableAt hn0
  let Φ : ℝ × (B × ℝ) → ℝ × (B × ℝ) :=
    fun z ↦ (z.1, (L z.1 z.2.1 - z.2.2 • z.2.1, ν₀ z.2.1 - 1))
  let z₀ : ℝ × (B × ℝ) := (0, (h₀, lam₀))
  have hΦz₀ : Φ z₀ = (0, (0, 0)) := by
    simp [Φ, z₀, hL₀, hνh]
  have hΦ_cd : ContDiffAt ℝ n Φ z₀ := by
    have h1 : ContDiffAt ℝ n (fun z : ℝ × (B × ℝ) ↦ z.1) z₀ := contDiffAt_fst
    have h2 : ContDiffAt ℝ n (fun z : ℝ × (B × ℝ) ↦ L z.1) z₀ := hL.comp z₀ contDiffAt_fst
    have h3 : ContDiffAt ℝ n (fun z : ℝ × (B × ℝ) ↦ z.2.1) z₀ :=
      contDiffAt_fst.comp z₀ contDiffAt_snd
    have h4 : ContDiffAt ℝ n (fun z : ℝ × (B × ℝ) ↦ z.2.2) z₀ :=
      contDiffAt_snd.comp z₀ contDiffAt_snd
    have h5 : ContDiffAt ℝ n (fun z : ℝ × (B × ℝ) ↦ L z.1 z.2.1 - z.2.2 • z.2.1) z₀ :=
      (h2.clm_apply h3).sub (h4.smul h3)
    have h6 : ContDiffAt ℝ n (fun z : ℝ × (B × ℝ) ↦ ν₀ z.2.1 - 1) z₀ :=
      (ν₀.contDiff.contDiffAt.comp z₀ h3).sub contDiffAt_const
    exact h1.prodMk (h5.prodMk h6)
  let DΦ := eigenPerturbDerivCLE (L 0) (deriv L 0) Q h₀ ν₀ hlam₀_ne hL₀ hνh hνL hQr hQl
  have hΦ_fderiv : HasFDerivAt Φ (DΦ : (ℝ × (B × ℝ)) →L[ℝ] (ℝ × (B × ℝ))) z₀ := by
    have hf1 : HasFDerivAt (fun z : ℝ × (B × ℝ) ↦ z.1)
        (ContinuousLinearMap.fst ℝ ℝ (B × ℝ)) z₀ := hasFDerivAt_fst
    have hfL : HasFDerivAt (fun z : ℝ × (B × ℝ) ↦ L z.1) _ z₀ :=
      hL_diff0.hasDerivAt.hasFDerivAt.comp z₀ hasFDerivAt_fst
    have hfh : HasFDerivAt (fun z : ℝ × (B × ℝ) ↦ z.2.1)
        ((ContinuousLinearMap.fst ℝ B ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (B × ℝ))) z₀ :=
      hasFDerivAt_fst.comp z₀ hasFDerivAt_snd
    have hflam : HasFDerivAt (fun z : ℝ × (B × ℝ) ↦ z.2.2)
        ((ContinuousLinearMap.snd ℝ B ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (B × ℝ))) z₀ :=
      hasFDerivAt_snd.comp z₀ hasFDerivAt_snd
    have hfLh := hfL.clm_apply hfh
    have hflamh := hflam.smul hfh
    have hfν := (ν₀.hasFDerivAt.comp z₀ hfh).sub_const 1
    have hprod : HasFDerivAt Φ _ z₀ := hf1.prodMk ((hfLh.sub hflamh).prodMk hfν)
    convert hprod using 1
    apply ContinuousLinearMap.ext
    rintro ⟨dt, dh, dlam⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · simp [DΦ, eigenPerturbDerivCLE, z₀]
        abel
      · simp [DΦ, eigenPerturbDerivCLE]
  let Ψ : ℝ × (B × ℝ) → ℝ × (B × ℝ) := hΦ_cd.localInverse hΦ_fderiv hn0
  have hΨ_cd : ContDiffAt ℝ n Ψ (0, (0, 0)) := by
    rw [← hΦz₀]
    exact hΦ_cd.to_localInverse hΦ_fderiv hn0
  have hΨ_zero : Ψ (0, (0, 0)) = z₀ := by
    rw [← hΦz₀]
    exact hΦ_cd.localInverse_apply_image hΦ_fderiv hn0
  have hΨ_rinv : ∀ᶠ w in 𝓝 (0, (0, 0)), Φ (Ψ w) = w := by
    rw [← hΦz₀]
    exact (hΦ_cd.hasStrictFDerivAt hΦ_fderiv hn0).eventually_right_inverse
  let ι : ℝ → ℝ × (B × ℝ) := fun t ↦ (t, (0, 0))
  have hι_cd : ContDiff ℝ n ι := contDiff_id.prodMk contDiff_const
  let h : ℝ → B := fun t ↦ (Ψ (ι t)).2.1
  let lam : ℝ → ℝ := fun t ↦ (Ψ (ι t)).2.2
  have hΨι_cd : ContDiffAt ℝ n (fun t ↦ Ψ (ι t)) 0 :=
    ContDiffAt.comp (0 : ℝ) hΨ_cd (hι_cd.contDiffAt (x := (0 : ℝ)))
  have hh_cd : ContDiffAt ℝ n h 0 := (contDiffAt_fst.comp _ contDiffAt_snd).comp 0 hΨι_cd
  have hlam_cd : ContDiffAt ℝ n lam 0 := (contDiffAt_snd.comp _ contDiffAt_snd).comp 0 hΨι_cd
  have hh0 : h 0 = h₀ := by simp [h, ι, hΨ_zero, z₀]
  have hlam0 : lam 0 = lam₀ := by simp [lam, ι, hΨ_zero, z₀]
  have hι_tendsto : Tendsto ι (𝓝 0) (𝓝 (0, (0, 0))) :=
    hι_cd.continuous.continuousAt.tendsto
  have h_ev_eq : ∀ᶠ t in 𝓝 0, L t (h t) = lam t • h t ∧ ν₀ (h t) = 1 := by
    filter_upwards [hι_tendsto.eventually hΨ_rinv] with t ht
    have h1 : (Ψ (ι t)).1 = t := congr_arg Prod.fst ht
    have h2 : L (Ψ (ι t)).1 (h t) - lam t • h t = 0 := congr_arg (fun w ↦ w.2.1) ht
    have h3 : ν₀ (h t) - 1 = 0 := congr_arg (fun w ↦ w.2.2) ht
    rw [h1] at h2
    exact ⟨sub_eq_zero.mp h2, sub_eq_zero.mp h3⟩
  have h_ev_pos : ∀ᶠ t in 𝓝 0, 0 < lam t := by
    have hcont : ContinuousAt lam 0 := hlam_cd.continuousAt
    exact hcont.eventually (Ioi_mem_nhds (by rwa [hlam0]))
  have h_ev : ∀ᶠ t in 𝓝 0, L t (h t) = lam t • h t ∧ ν₀ (h t) = 1 ∧ 0 < lam t := by
    filter_upwards [h_ev_eq, h_ev_pos] with t ⟨h1, h2⟩ h3 using ⟨h1, h2, h3⟩
  exact ⟨h, lam, hh_cd, hlam_cd, hh0, hlam0, h_ev⟩

/-- **Simple-Eigenvalue $C^n$ Perturbation Theorem**: if `L : ℝ → (B →L[ℝ] B)` is `C^n` at `0` on
a real Banach space `B` with `2 ≤ n` in `WithTop ℕ∞` (including `C^2`, `C^∞`, and real-analytic
`C^ω`), `L 0` has a simple positive eigenvalue `lam₀ > 0` with right eigenvector `h₀`, left
eigenfunctional `ν₀` (`ν₀ h₀ = 1`, `ν₀ ∘ L 0 = lam₀ • ν₀`), and `1 - U` has two-sided bounded
inverse `Q` where `U = lam₀⁻¹ • L 0 - smulRight ν₀ h₀`, then there exist `C^n` branches `h : ℝ → B`
and `lam : ℝ → ℝ` near `0` satisfying `L t (h t) = lam t • h t`, `ν₀ (h t) = 1`, `0 < lam t`,
`ContDiffAt ℝ n (fun t ↦ Real.log (lam t)) 0`, and the exact first- and second-derivative formulas
for `p t := Real.log (lam t)`. -/
theorem exists_contDiffAt_simpleEigenvalue
    {n : WithTop ℕ∞} (hn : (2 : WithTop ℕ∞) ≤ n)
    {L : ℝ → (B →L[ℝ] B)} {lam₀ : ℝ} {h₀ : B} {ν₀ : B →L[ℝ] ℝ} {Q : B →L[ℝ] B}
    (hL : ContDiffAt ℝ n L 0) (hlam₀ : 0 < lam₀)
    (hL₀ : L 0 h₀ = lam₀ • h₀) (hνh : ν₀ h₀ = 1) (hνL : ν₀.comp (L 0) = lam₀ • ν₀)
    (hQr : (1 - (lam₀⁻¹ • L 0 - ContinuousLinearMap.smulRight ν₀ h₀)) * Q = 1)
    (hQl : Q * (1 - (lam₀⁻¹ • L 0 - ContinuousLinearMap.smulRight ν₀ h₀)) = 1) :
    ∃ (h : ℝ → B) (lam : ℝ → ℝ),
      ContDiffAt ℝ n h 0 ∧
      ContDiffAt ℝ n lam 0 ∧
      h 0 = h₀ ∧
      lam 0 = lam₀ ∧
      (∀ᶠ t in 𝓝 0, L t (h t) = lam t • h t ∧ ν₀ (h t) = 1 ∧ 0 < lam t) ∧
      ContDiffAt ℝ n (fun t ↦ Real.log (lam t)) 0 ∧
      deriv h 0 = lam₀⁻¹ • Q ((deriv L 0) h₀ - (deriv lam 0) • h₀) ∧
      deriv (fun t ↦ Real.log (lam t)) 0 = lam₀⁻¹ * ν₀ ((deriv L 0) h₀) ∧
      deriv (deriv (fun t ↦ Real.log (lam t))) 0 =
        lam₀⁻¹ * ν₀ ((deriv (deriv L) 0) h₀) +
        2 * lam₀⁻¹ * ν₀ ((deriv L 0) (deriv h 0)) -
        (deriv (fun t ↦ Real.log (lam t)) 0) ^ 2 := by
  obtain ⟨h, lam, hh_cd, hlam_cd, hh0, hlam0, h_ev⟩ :=
    exists_contDiffAt_simpleEigenvalue_branch hn hL hlam₀ hL₀ hνh hνL hQr hQl
  obtain ⟨hp_cd, hh'0, hp'0, hp''0⟩ :=
    simpleEigenvalue_log_derivs hn hL hh_cd hlam_cd hlam₀ hh0 hlam0 hL₀ hνh hνL hQr hQl h_ev
  exact ⟨h, lam, hh_cd, hlam_cd, hh0, hlam0, h_ev, hp_cd, hh'0, hp'0, hp''0⟩

end SimpleEigenvaluePerturbation

/-! ### 2. Banach-algebra exponential twisting and Green–Kubo variance formula -/

section BanachAlgebraPerturbation

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

private lemma hasDerivAt_exp_smul (ψ : B) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • ψ)) (ψ * NormedSpace.exp (t • ψ)) t := by
  have h0 : HasFDerivAt (NormedSpace.exp : B → B) (ContinuousLinearMap.id ℝ B) 0 := by
    have hf := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := B)).hasFDerivAt
    have hId : (continuousMultilinearCurryFin1 ℝ B B) (NormedSpace.expSeries ℝ B 1) =
        ContinuousLinearMap.id ℝ B := by
      ext x
      have hvec : (fun _ : Fin 1 ↦ x) = ![x] := by
        ext i
        fin_cases i
        rfl
      change NormedSpace.expSeries ℝ B 1 ![x] = x
      rw [← hvec, NormedSpace.expSeries_apply_eq]
      simp
    rwa [hId] at hf
  have hshift : (fun s : ℝ ↦ NormedSpace.exp (s • ψ)) =
      fun s : ℝ ↦ NormedSpace.exp (t • ψ) * NormedSpace.exp ((s - t) • ψ) := by
    ext s
    have hball₁ : edist (t • ψ) 0 < (NormedSpace.expSeries ℝ B).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]
      exact edist_lt_top _ _
    have hball₂ : edist ((s - t) • ψ) 0 < (NormedSpace.expSeries ℝ B).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]
      exact edist_lt_top _ _
    rw [← NormedSpace.exp_add_of_mem_ball hball₁ hball₂, ← add_smul, add_sub_cancel]
  rw [hshift]
  have hsm : HasDerivAt (fun s : ℝ ↦ (s - t) • ψ) ψ t := by
    simpa using ((hasDerivAt_id t).sub_const t).smul_const ψ
  have h0' : HasFDerivAt (NormedSpace.exp : B → B) (ContinuousLinearMap.id ℝ B) ((t - t) • ψ) := by
    simpa [sub_self] using h0
  have hsub : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s - t) • ψ))
      ((ContinuousLinearMap.id ℝ B) ψ) t := h0'.comp_hasDerivAt t hsm
  have hmul : HasDerivAt (fun s : ℝ ↦ (ContinuousLinearMap.mul ℝ B (NormedSpace.exp (t • ψ)))
      (NormedSpace.exp ((s - t) • ψ))) (NormedSpace.exp (t • ψ) * ψ) t :=
    (ContinuousLinearMap.mul ℝ B (NormedSpace.exp (t • ψ))).hasFDerivAt.comp_hasDerivAt t hsub
  simpa [mul_comm] using hmul

/-- For a bounded linear operator `L₀ : B →L[ℝ] B` on a commutative real Banach algebra `B` and
`ψ : B`, the exponentially twisted operator family
`t ↦ L₀.comp (ContinuousLinearMap.mul ℝ B (NormedSpace.exp (t • ψ)))` is real-analytic (`C^ω`). -/
theorem contDiff_comp_mul_exp (L₀ : B →L[ℝ] B) (ψ : B) :
    ContDiff ℝ ω
      (fun t : ℝ ↦ L₀.comp (ContinuousLinearMap.mul ℝ B (NormedSpace.exp (t • ψ)))) := by
  let T : B →L[ℝ] (B →L[ℝ] B) :=
    (ContinuousLinearMap.compL ℝ B B B L₀).comp (ContinuousLinearMap.mul ℝ B)
  have hexp : ContDiff ℝ ω (fun t : ℝ ↦ NormedSpace.exp (t • ψ)) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    exact (NormedSpace.exp_analytic (t • ψ)).contDiffAt.comp t
      (contDiff_id.smul contDiff_const).contDiffAt
  exact T.contDiff.comp hexp

/-- First derivative at `0` of the exponentially twisted operator family
`t ↦ L₀.comp (ContinuousLinearMap.mul ℝ B (NormedSpace.exp (t • ψ)))`. -/
theorem deriv_comp_mul_exp_zero (L₀ : B →L[ℝ] B) (ψ w : B) :
    deriv (fun t : ℝ ↦ L₀.comp (ContinuousLinearMap.mul ℝ B (NormedSpace.exp (t • ψ)))) 0 w =
      L₀ (ψ * w) := by
  let T : B →L[ℝ] (B →L[ℝ] B) :=
    (ContinuousLinearMap.compL ℝ B B B L₀).comp (ContinuousLinearMap.mul ℝ B)
  have hd : HasDerivAt (fun t : ℝ ↦ T (NormedSpace.exp (t • ψ)))
      (T (ψ * NormedSpace.exp ((0 : ℝ) • ψ))) 0 :=
    T.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul ψ 0)
  change deriv (fun t : ℝ ↦ T (NormedSpace.exp (t • ψ))) 0 w = L₀ (ψ * w)
  rw [hd.deriv]
  simp [T, NormedSpace.exp_zero]

/-- Second derivative at `0` of the exponentially twisted operator family
`t ↦ L₀.comp (ContinuousLinearMap.mul ℝ B (NormedSpace.exp (t • ψ)))`. -/
theorem deriv_deriv_comp_mul_exp_zero (L₀ : B →L[ℝ] B) (ψ w : B) :
    deriv (deriv (fun t : ℝ ↦ L₀.comp (ContinuousLinearMap.mul ℝ B (NormedSpace.exp (t • ψ)))))
      0 w = L₀ (ψ * ψ * w) := by
  let T : B →L[ℝ] (B →L[ℝ] B) :=
    (ContinuousLinearMap.compL ℝ B B B L₀).comp (ContinuousLinearMap.mul ℝ B)
  have hd1 : deriv (fun t : ℝ ↦ T (NormedSpace.exp (t • ψ))) =
      fun t : ℝ ↦ T (ψ * NormedSpace.exp (t • ψ)) := by
    ext t x
    have ht : HasDerivAt (fun s : ℝ ↦ T (NormedSpace.exp (s • ψ)))
        (T (ψ * NormedSpace.exp (t • ψ))) t :=
      T.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul ψ t)
    rw [ht.deriv]
  have hd2 : HasDerivAt (fun t : ℝ ↦ T (ψ * NormedSpace.exp (t • ψ)))
      (T (ψ * (ψ * NormedSpace.exp ((0 : ℝ) • ψ)))) 0 := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (ContinuousLinearMap.mul ℝ B ψ) (NormedSpace.exp (t • ψ)))
        (ψ * (ψ * NormedSpace.exp ((0 : ℝ) • ψ))) 0 :=
      (ContinuousLinearMap.mul ℝ B ψ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul ψ 0)
    exact T.hasFDerivAt.comp_hasDerivAt 0 hmul
  change deriv (deriv (fun t : ℝ ↦ T (NormedSpace.exp (t • ψ)))) 0 w = L₀ (ψ * ψ * w)
  rw [hd1, hd2.deriv]
  simp [T, NormedSpace.exp_zero]

/-- **Simple-Eigenvalue Perturbation for Exponentially Twisted Operators**: on a commutative real
Banach algebra `B`, twisting `L₀` by `NormedSpace.exp (t • ψ)` produces a real-analytic
(`AnalyticAt ℝ`) eigenbranch `(h, lam)` at `0` whose log-eigenvalue `p t := Real.log (lam t)` is
real-analytic at `0` and satisfies `deriv p 0 = ν₀ (ψ * h₀)` and
`deriv (deriv p) 0 = ν₀ (ψ₀ ^ 2 * h₀) + 2 * lam₀⁻¹ * ν₀ (ψ₀ * Q (L₀ (ψ₀ * h₀)))`
for the centered observable `ψ₀ := ψ - (ν₀ (ψ * h₀)) • 1`. -/
theorem exists_contDiffAt_simpleEigenvalue_mul_exp
    {L₀ Q : B →L[ℝ] B} {lam₀ : ℝ} {h₀ ψ : B} {ν₀ : B →L[ℝ] ℝ}
    (hlam₀ : 0 < lam₀)
    (hL₀ : L₀ h₀ = lam₀ • h₀) (hνh : ν₀ h₀ = 1) (hνL : ν₀.comp L₀ = lam₀ • ν₀)
    (hQr : (1 - (lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀)) * Q = 1)
    (hQl : Q * (1 - (lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀)) = 1) :
    ∃ (h : ℝ → B) (lam : ℝ → ℝ),
      AnalyticAt ℝ h 0 ∧
      AnalyticAt ℝ lam 0 ∧
      h 0 = h₀ ∧
      lam 0 = lam₀ ∧
      (∀ᶠ t in 𝓝 0, L₀ (NormedSpace.exp (t • ψ) * h t) = lam t • h t ∧
        ν₀ (h t) = 1 ∧ 0 < lam t) ∧
      AnalyticAt ℝ (fun t ↦ Real.log (lam t)) 0 ∧
      deriv (fun t ↦ Real.log (lam t)) 0 = ν₀ (ψ * h₀) ∧
      deriv (deriv (fun t ↦ Real.log (lam t))) 0 =
        ν₀ ((ψ - (ν₀ (ψ * h₀)) • (1 : B)) ^ 2 * h₀) +
        2 * lam₀⁻¹ * ν₀ ((ψ - (ν₀ (ψ * h₀)) • (1 : B)) *
          Q (L₀ ((ψ - (ν₀ (ψ * h₀)) • (1 : B)) * h₀))) := by
  let L : ℝ → (B →L[ℝ] B) :=
    fun t ↦ L₀.comp (ContinuousLinearMap.mul ℝ B (NormedSpace.exp (t • ψ)))
  have hL0 : L 0 = L₀ := by
    ext w
    simp [L, NormedSpace.exp_zero]
  have hL_cd : ContDiffAt ℝ ω L 0 := (contDiff_comp_mul_exp L₀ ψ).contDiffAt
  have hlam₀_ne : lam₀ ≠ 0 := ne_of_gt hlam₀
  have hνL' : ∀ x : B, ν₀ (L₀ x) = lam₀ * ν₀ x := fun x ↦ by
    simpa [ContinuousLinearMap.comp_apply, smul_eq_mul] using DFunLike.congr_fun hνL x
  obtain ⟨h, lam, hh_cd, hlam_cd, hh0, hlam0, h_ev, hp_cd, hh'0, hp'0, hp''0⟩ :=
    exists_contDiffAt_simpleEigenvalue le_top hL_cd hlam₀ (by rwa [hL0]) hνh (by rwa [hL0])
      (by rwa [hL0]) (by rwa [hL0])
  have hdL0 : ∀ w : B, (deriv L 0) w = L₀ (ψ * w) := deriv_comp_mul_exp_zero L₀ ψ
  have hd2L0 : ∀ w : B, (deriv (deriv L) 0) w = L₀ (ψ * ψ * w) :=
    deriv_deriv_comp_mul_exp_zero L₀ ψ
  set a₀ : ℝ := ν₀ (ψ * h₀)
  set ψ₀ : B := ψ - a₀ • (1 : B)
  have hp'0_eq : deriv (fun t ↦ Real.log (lam t)) 0 = a₀ := by
    rw [hp'0, hdL0 h₀, hνL', ← mul_assoc, inv_mul_cancel₀ hlam₀_ne, one_mul]
  have hlam'0 : deriv lam 0 = lam₀ * a₀ := by
    have hdp : HasDerivAt (fun t ↦ Real.log (lam t)) ((lam 0)⁻¹ * deriv lam 0) 0 :=
      (Real.hasDerivAt_log (by rwa [hlam0])).comp 0
        (hlam_cd.differentiableAt (by simp)).hasDerivAt
    have heq : lam₀⁻¹ * deriv lam 0 = a₀ := by
      rw [← hlam0, ← hdp.deriv, hp'0_eq]
    calc
      deriv lam 0 = lam₀ * (lam₀⁻¹ * deriv lam 0) := by
        rw [← mul_assoc, mul_inv_cancel₀ hlam₀_ne, one_mul]
      _ = lam₀ * a₀ := by rw [heq]
  have hh'0_eq : deriv h 0 = lam₀⁻¹ • Q (L₀ (ψ₀ * h₀)) := by
    rw [hh'0, hdL0 h₀, hlam'0]
    congr 2
    rw [show ψ₀ * h₀ = ψ * h₀ - a₀ • h₀ by simp [ψ₀, sub_mul], map_sub, map_smul, hL₀,
      smul_smul, mul_comm a₀ lam₀]
  have hνh'0 : ν₀ (deriv h 0) = 0 := by
    have ⟨_, hνQ, _, _⟩ := reduced_op_properties hlam₀_ne hL₀ hνh hνL hQr hQl
    rw [hh'0_eq, map_smul, hνQ, hνL']
    have hνψ₀ : ν₀ (ψ₀ * h₀) = 0 := by
      simp [ψ₀, sub_mul, map_sub, map_smul, hνh, a₀]
    rw [hνψ₀, mul_zero, smul_zero]
  have hterm1 : lam₀⁻¹ * ν₀ ((deriv (deriv L) 0) h₀) - a₀ ^ 2 = ν₀ (ψ₀ ^ 2 * h₀) := by
    rw [hd2L0 h₀, hνL', ← mul_assoc, inv_mul_cancel₀ hlam₀_ne, one_mul]
    have hsq : ψ₀ ^ 2 * h₀ = ψ * ψ * h₀ - (2 * a₀) • (ψ * h₀) + (a₀ ^ 2) • h₀ := by
      simp only [ψ₀, sq, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    rw [hsq, map_add, map_sub, map_smul, map_smul, hνh]
    simp only [smul_eq_mul, a₀]
    ring
  have hterm2 : 2 * lam₀⁻¹ * ν₀ ((deriv L 0) (deriv h 0)) =
      2 * lam₀⁻¹ * ν₀ (ψ₀ * Q (L₀ (ψ₀ * h₀))) := by
    rw [hdL0 (deriv h 0), hνL']
    have h1 : ν₀ (ψ * deriv h 0) = ν₀ (ψ₀ * deriv h 0) := by
      have : ψ₀ * deriv h 0 = ψ * deriv h 0 - a₀ • deriv h 0 := by simp [ψ₀, sub_mul]
      rw [this, map_sub, map_smul, hνh'0, smul_zero, sub_zero]
    rw [← mul_assoc, mul_assoc 2, inv_mul_cancel₀ hlam₀_ne, mul_one, h1, hh'0_eq, mul_smul_comm,
      map_smul, smul_eq_mul]
    ring
  have hp''0_eq : deriv (deriv (fun t ↦ Real.log (lam t))) 0 =
      ν₀ (ψ₀ ^ 2 * h₀) + 2 * lam₀⁻¹ * ν₀ (ψ₀ * Q (L₀ (ψ₀ * h₀))) := by
    rw [hp''0, hp'0_eq, add_sub_right_comm, hterm1, hterm2]
  exact ⟨h, lam, hh_cd.analyticAt, hlam_cd.analyticAt, hh0, hlam0, h_ev, hp_cd.analyticAt, hp'0_eq,
    hp''0_eq⟩

/-- **Green–Kubo Variance Formula**: under the Neumann-series summability assumption
`Summable (fun n ↦ ‖(lam₀⁻¹ • L₀ - smulRight ν₀ h₀) ^ n‖)`, the exponentially twisted operator
`t ↦ L₀ (exp (t • ψ) * ·)` admits a real-analytic (`AnalyticAt ℝ`) eigenbranch `(h, lam)` at `0`
whose real-analytic log-eigenvalue branch has second derivative equal to the Green–Kubo correlation
series `ν₀ (ψ₀ ^ 2 * h₀) + 2 * ∑' n : ℕ, ν₀ (ψ₀ * ((lam₀⁻¹ • L₀) ^ (n + 1)) (ψ₀ * h₀))`. -/
theorem exists_contDiffAt_simpleEigenvalue_mul_exp_greenKubo
    {L₀ : B →L[ℝ] B} {lam₀ : ℝ} {h₀ ψ : B} {ν₀ : B →L[ℝ] ℝ}
    (hlam₀ : 0 < lam₀)
    (hL₀ : L₀ h₀ = lam₀ • h₀) (hνh : ν₀ h₀ = 1) (hνL : ν₀.comp L₀ = lam₀ • ν₀)
    (hU : Summable (fun n : ℕ ↦ ‖(lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀) ^ n‖)) :
    ∃ (h : ℝ → B) (lam : ℝ → ℝ),
      AnalyticAt ℝ h 0 ∧
      AnalyticAt ℝ lam 0 ∧
      h 0 = h₀ ∧
      lam 0 = lam₀ ∧
      (∀ᶠ t in 𝓝 0, L₀ (NormedSpace.exp (t • ψ) * h t) = lam t • h t ∧
        ν₀ (h t) = 1 ∧ 0 < lam t) ∧
      AnalyticAt ℝ (fun t ↦ Real.log (lam t)) 0 ∧
      deriv (fun t ↦ Real.log (lam t)) 0 = ν₀ (ψ * h₀) ∧
      Summable (fun n : ℕ ↦
        ν₀ ((ψ - (ν₀ (ψ * h₀)) • (1 : B)) *
          ((lam₀⁻¹ • L₀) ^ (n + 1)) ((ψ - (ν₀ (ψ * h₀)) • (1 : B)) * h₀))) ∧
      deriv (deriv (fun t ↦ Real.log (lam t))) 0 =
        ν₀ ((ψ - (ν₀ (ψ * h₀)) • (1 : B)) ^ 2 * h₀) +
        2 * ∑' n : ℕ, ν₀ ((ψ - (ν₀ (ψ * h₀)) • (1 : B)) *
          ((lam₀⁻¹ • L₀) ^ (n + 1)) ((ψ - (ν₀ (ψ * h₀)) • (1 : B)) * h₀)) := by
  set U : B →L[ℝ] B := lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀
  set Q : B →L[ℝ] B := ∑' n : ℕ, U ^ n
  have hQr : (1 - U) * Q = 1 := one_sub_mul_tsum_pow_eq_one hU
  have hQl : Q * (1 - U) = 1 := tsum_pow_mul_one_sub_eq_one hU
  obtain ⟨h, lam, hh_an, hlam_an, hh0, hlam0, h_ev, hp_an, hp'0, hp''0⟩ :=
    exists_contDiffAt_simpleEigenvalue_mul_exp hlam₀ hL₀ hνh hνL hQr hQl
  set ψ₀ : B := ψ - (ν₀ (ψ * h₀)) • (1 : B)
  have hνL' : ∀ x : B, ν₀ (L₀ x) = lam₀ * ν₀ x := fun x ↦ by
    simpa [ContinuousLinearMap.comp_apply, smul_eq_mul] using DFunLike.congr_fun hνL x
  have hνψ₀ : ν₀ (ψ₀ * h₀) = 0 := by
    simp [ψ₀, sub_mul, map_sub, map_smul, hνh]
  have hUpow : ∀ n : ℕ, ∀ w : B, ν₀ w = 0 →
      (U ^ n) w = ((lam₀⁻¹ • L₀) ^ n) w ∧ ν₀ (((lam₀⁻¹ • L₀) ^ n) w) = 0 := by
    intro n
    induction n with
    | zero =>
      intro w hw
      exact ⟨rfl, hw⟩
    | succ n ih =>
      intro w hw
      have ⟨hEq, hν⟩ := ih w hw
      have hstep : U (((lam₀⁻¹ • L₀) ^ n) w) = (lam₀⁻¹ • L₀) (((lam₀⁻¹ • L₀) ^ n) w) := by
        simp [U, hν]
      have hνnext : ν₀ ((lam₀⁻¹ • L₀) (((lam₀⁻¹ • L₀) ^ n) w)) = 0 := by
        simp [hνL', hν]
      constructor
      · rw [pow_succ', pow_succ']
        change U ((U ^ n) w) = (lam₀⁻¹ • L₀) (((lam₀⁻¹ • L₀) ^ n) w)
        rw [hEq, hstep]
      · rw [pow_succ']
        exact hνnext
  let φ : (B →L[ℝ] B) →L[ℝ] ℝ :=
    (ν₀.comp (ContinuousLinearMap.mul ℝ B ψ₀)).comp
      (ContinuousLinearMap.apply ℝ B ((lam₀⁻¹ • L₀) (ψ₀ * h₀)))
  have hHasSum : HasSum (fun n : ℕ ↦ φ (U ^ n)) (φ Q) := φ.hasSum hU.of_norm.hasSum
  have hterm : ∀ n : ℕ, φ (U ^ n) =
      ν₀ (ψ₀ * ((lam₀⁻¹ • L₀) ^ (n + 1)) (ψ₀ * h₀)) := by
    intro n
    have hν1 : ν₀ ((lam₀⁻¹ • L₀) (ψ₀ * h₀)) = 0 := by
      simp [hνL', hνψ₀]
    have hEq := (hUpow n ((lam₀⁻¹ • L₀) (ψ₀ * h₀)) hν1).1
    change ν₀ (ψ₀ * (U ^ n) ((lam₀⁻¹ • L₀) (ψ₀ * h₀))) = _
    rw [hEq, pow_succ]
    rfl
  have hHasSum' : HasSum
      (fun n : ℕ ↦ ν₀ (ψ₀ * ((lam₀⁻¹ • L₀) ^ (n + 1)) (ψ₀ * h₀)))
      (lam₀⁻¹ * ν₀ (ψ₀ * Q (L₀ (ψ₀ * h₀)))) := by
    have hφQ : φ Q = lam₀⁻¹ * ν₀ (ψ₀ * Q (L₀ (ψ₀ * h₀))) := by
      change ν₀ (ψ₀ * Q (lam₀⁻¹ • L₀ (ψ₀ * h₀))) = _
      rw [map_smul, mul_smul_comm, map_smul, smul_eq_mul]
    rw [← hφQ]
    simpa only [hterm] using hHasSum
  refine ⟨h, lam, hh_an, hlam_an, hh0, hlam0, h_ev, hp_an, hp'0, hHasSum'.summable, ?_⟩
  rw [hp''0, hHasSum'.tsum_eq]
  ring

end BanachAlgebraPerturbation

/-! ### 3. Local Legendre duality, restricted variational envelope, and sharp Rühr–Sarig bounds -/

section LocalLegendreDuality

private lemma local_upper_quadratic_bound {p : ℝ → ℝ} (hp : ContDiffAt ℝ 2 p 0) {η : ℝ}
    (hη : 0 < η) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      p t ≤ p 0 + deriv p 0 * t + ((deriv (deriv p) 0 + η) / 2) * t ^ 2 := by
  have ⟨_, hp'_diff, hp_ev_diff⟩ := contDiffAt_two_deriv_and_eventually_diff hp
  have hslope0 : Tendsto (slope (deriv p) 0) (𝓝[≠] 0) (𝓝 (deriv (deriv p) 0)) :=
    hasDerivAt_iff_tendsto_slope.mp hp'_diff.hasDerivAt
  have hslope : Tendsto (fun t : ℝ ↦ (deriv p t - deriv p 0) / t) (𝓝[≠] 0)
      (𝓝 (deriv (deriv p) 0)) := by
    refine hslope0.congr fun t ↦ ?_
    simp [slope_def_field]
  have hball : ∀ᶠ t in 𝓝[≠] 0, |(deriv p t - deriv p 0) / t - deriv (deriv p) 0| < η :=
    hslope.eventually (Metric.ball_mem_nhds _ hη)
  rw [eventually_nhdsWithin_iff] at hball
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hp_ev_diff.and hball)
  refine ⟨r, hr_pos, fun t ht ↦ ?_⟩
  set g : ℝ → ℝ := fun s ↦ p s - p 0 - deriv p 0 * s - ((deriv (deriv p) 0 + η) / 2) * s ^ 2
  have hg_diff : ∀ s ∈ Set.Ioo (-r) r, HasDerivAt g
      (deriv p s - deriv p 0 - (deriv (deriv p) 0 + η) * s) s := by
    intro s hs
    have hsr : dist s 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact hs
    have hd_p := (hr hsr).1.hasDerivAt
    have hd_lin : HasDerivAt (fun x : ℝ ↦ deriv p 0 * x) (deriv p 0) s := by
      simpa using (hasDerivAt_id s).const_mul (deriv p 0)
    have hd_sq : HasDerivAt (fun x : ℝ ↦ ((deriv (deriv p) 0 + η) / 2) * x ^ 2)
        ((deriv (deriv p) 0 + η) * s) s := by
      have := ((hasDerivAt_pow 2 s).const_mul ((deriv (deriv p) 0 + η) / 2))
      convert this using 1
      ring
    exact ((hd_p.sub_const (p 0)).sub hd_lin).sub hd_sq
  have hg_deriv_bound : ∀ s ∈ Set.Ioo (-r) r,
      |deriv p s - deriv p 0 - deriv (deriv p) 0 * s| ≤ η * |s| := by
    intro s hs
    by_cases hs0 : s = 0
    · simp [hs0]
    · have hsr : dist s 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        exact hs
      have h1 : |(deriv p s - deriv p 0) / s - deriv (deriv p) 0| < η := (hr hsr).2 hs0
      have h2 : deriv p s - deriv p 0 - deriv (deriv p) 0 * s =
          ((deriv p s - deriv p 0) / s - deriv (deriv p) 0) * s := by
        field_simp [hs0]
      rw [h2, abs_mul]
      exact mul_le_mul_of_nonneg_right h1.le (abs_nonneg s)
  have hg0 : g 0 = 0 := by simp [g]
  suffices hg_le : g t ≤ 0 by
    dsimp only [g] at hg_le
    linarith
  rcases le_total 0 t with ht0 | ht0
  · have hanti : AntitoneOn g (Set.Ico 0 r) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ico 0 r)
      · intro s hs
        exact (hg_diff s ⟨by linarith [hs.1], hs.2⟩).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Ico] at hs
        exact (hg_diff s ⟨by linarith [hs.1], hs.2⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ico] at hs
        have hds := (hg_diff s ⟨by linarith [hs.1], hs.2⟩).deriv
        have hb := hg_deriv_bound s ⟨by linarith [hs.1], hs.2⟩
        rw [abs_of_pos hs.1, abs_le] at hb
        linarith [hb.2]
    have ht_mem : t ∈ Set.Ico 0 r := ⟨ht0, (abs_lt.mp ht).2⟩
    simpa [hg0] using hanti ⟨le_rfl, hr_pos⟩ ht_mem ht0
  · have hmono : MonotoneOn g (Set.Ioc (-r) 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioc (-r) 0)
      · intro s hs
        exact (hg_diff s ⟨hs.1, by linarith [hs.2]⟩).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Ioc] at hs
        exact (hg_diff s ⟨hs.1, by linarith [hs.2]⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ioc] at hs
        have hds := (hg_diff s ⟨hs.1, by linarith [hs.2]⟩).deriv
        have hb := hg_deriv_bound s ⟨hs.1, by linarith [hs.2]⟩
        rw [abs_of_neg hs.2, abs_le] at hb
        linarith [hb.1]
    have ht_mem : t ∈ Set.Ioc (-r) 0 := ⟨(abs_lt.mp ht).1, ht0⟩
    simpa [hg0] using hmono ht_mem ⟨by linarith, le_rfl⟩ ht0

/-- **Abstract Local Legendre Lower Bound**: for any `p : ℝ → ℝ` that is `C^2` at `0` with
`σ2 := deriv (deriv p) 0 > 0`, every neighborhood radius `r > 0`, and every `ε > 0`, there exists
`δ > 0` such that whenever `|a - deriv p 0| < δ`, the Legendre point
`t := (a - deriv p 0) / σ2` lies in `Set.Ioo (-r) r` and every `F : ℝ` satisfying
`F + t * a ≤ p t` obeys `0 ≤ p 0 - F` and
`|a - deriv p 0| ≤ (1 + ε) * Real.sqrt (2 * σ2) * Real.sqrt (p 0 - F)`. -/
theorem local_legendre_lower_bound {p : ℝ → ℝ} (hp : ContDiffAt ℝ 2 p 0)
    (hσ2 : 0 < deriv (deriv p) 0) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ > 0, ∀ a : ℝ, |a - deriv p 0| < δ →
      ∃ t ∈ Set.Ioo (-r) r, ∀ F : ℝ, F + t * a ≤ p t →
        0 ≤ p 0 - F ∧
          |a - deriv p 0| ≤ (1 + ε) * Real.sqrt (2 * deriv (deriv p) 0) * Real.sqrt (p 0 - F) := by
  set a₀ : ℝ := deriv p 0
  set σ2 : ℝ := deriv (deriv p) 0
  have h1ε : 1 < 1 + ε := by linarith
  have hsq_gt : 1 < (1 + ε) ^ 2 := one_lt_pow₀ h1ε (by norm_num)
  have hinv_lt : ((1 + ε) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq_gt
  set η : ℝ := σ2 * (1 - ((1 + ε) ^ 2)⁻¹)
  have hη : 0 < η := mul_pos hσ2 (sub_pos.mpr hinv_lt)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := local_upper_quadratic_bound hp hη
  set r₀ : ℝ := min r r₁
  have hr₀_pos : 0 < r₀ := lt_min hr hr₁_pos
  refine ⟨r₀ * σ2, mul_pos hr₀_pos hσ2, fun a ha ↦ ?_⟩
  set d : ℝ := a - a₀
  set t : ℝ := d / σ2
  have ht_abs : |t| < r₀ := by
    rw [abs_div, abs_of_pos hσ2, div_lt_iff₀ hσ2]
    exact ha
  have ht_Ioo : t ∈ Set.Ioo (-r) r :=
    abs_lt.mp (lt_of_lt_of_le ht_abs (min_le_left r r₁))
  refine ⟨t, ht_Ioo, fun F hF ↦ ?_⟩
  have hp_ub : p t ≤ p 0 + a₀ * t + ((σ2 + η) / 2) * t ^ 2 :=
    hr₁ t (lt_of_lt_of_le ht_abs (min_le_right r r₁))
  have hgap : d ^ 2 / (2 * σ2 * (1 + ε) ^ 2) ≤ p 0 - F := by
    have hdiff : t * d - ((σ2 + η) / 2) * t ^ 2 ≤ p 0 - F := by
      have ha_eq : a = a₀ + d := by simp [d]
      rw [ha_eq] at hF
      linarith
    have hident : t * d - ((σ2 + η) / 2) * t ^ 2 = d ^ 2 / (2 * σ2 * (1 + ε) ^ 2) := by
      have h1ε_ne : (1 + ε) ≠ 0 := by linarith
      have hσ2_ne : σ2 ≠ 0 := ne_of_gt hσ2
      simp only [t, η]
      field_simp [hσ2_ne, h1ε_ne]
      ring
    linarith
  have hnonneg : 0 ≤ p 0 - F := le_trans (by positivity) hgap
  refine ⟨hnonneg, ?_⟩
  have hsq_le : d ^ 2 ≤ (1 + ε) ^ 2 * (2 * σ2) * (p 0 - F) := by
    have hden : 0 < 2 * σ2 * (1 + ε) ^ 2 := by positivity
    have := (div_le_iff₀ hden).mp hgap
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq_eq_abs,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by linarith)] at hsqrt
  exact hsqrt

/-- The restricted variational envelope (conditional pressure) at constraint value `a`:
`Q(a) = sup { F μ | I μ = a }`. -/
noncomputable def restrictedPressure {M : Type*} (F I : M → ℝ) (a : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ μ : M, I μ = a ∧ r = F μ}

theorem restrictedPressure_def {M : Type*} (F I : M → ℝ) (a : ℝ) :
    restrictedPressure F I a = sSup {r : ℝ | ∃ μ : M, I μ = a ∧ r = F μ} :=
  rfl

/-- Lower bound on `restrictedPressure F I a` from any feasible element `μ` with `I μ = a`. -/
theorem le_restrictedPressure {M : Type*} {F I : M → ℝ} {a : ℝ} {μ : M}
    (hI : I μ = a) (hbdd : BddAbove {r : ℝ | ∃ ν : M, I ν = a ∧ r = F ν}) :
    F μ ≤ restrictedPressure F I a :=
  le_csSup hbdd ⟨μ, hI, rfl⟩

/-- Upper bound on `restrictedPressure F I a` when the fiber `{μ | I μ = a}` is nonempty and
bounded above by `c`. -/
theorem restrictedPressure_le {M : Type*} {F I : M → ℝ} {a c : ℝ}
    (hne : ∃ μ : M, I μ = a) (hbound : ∀ μ : M, I μ = a → F μ ≤ c) :
    restrictedPressure F I a ≤ c := by
  refine csSup_le ?_ ?_
  · rcases hne with ⟨μ, hμ⟩
    exact ⟨F μ, μ, hμ, rfl⟩
  · rintro r ⟨μ, hμ, rfl⟩
    exact hbound μ hμ

/-- Exact evaluation of `restrictedPressure F I a` when a feasible element attains the supremum. -/
theorem restrictedPressure_eq_of_isGreatest {M : Type*} {F I : M → ℝ} {a c : ℝ}
    (hmem : ∃ μ : M, I μ = a ∧ F μ = c) (hbound : ∀ μ : M, I μ = a → F μ ≤ c) :
    restrictedPressure F I a = c := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · rcases hmem with ⟨μ, hI, hF⟩
    exact ⟨μ, hI, hF.symm⟩
  · rintro r ⟨μ, hI, rfl⟩
    exact hbound μ hI

/-- **Fermat Equilibrium Identity**: if `p` is `C^2` at `0`, `F μ + t * I μ ≤ p t` holds for all
`μ` and all `t` near `0`, and `m t` attains equality near `0`, then `I (m t) = deriv p t` near
`0`. -/
theorem eventually_eq_deriv_of_variational_eq {M : Type*} {p : ℝ → ℝ} {F I : M → ℝ} {m : ℝ → M}
    (hp : ContDiffAt ℝ 2 p 0)
    (h_le : ∀ᶠ t in 𝓝 0, ∀ μ : M, F μ + t * I μ ≤ p t)
    (h_eq : ∀ᶠ t in 𝓝 0, F (m t) + t * I (m t) = p t) :
    ∀ᶠ t in 𝓝 0, I (m t) = deriv p t := by
  have ⟨_, _, hp_ev_diff⟩ := contDiffAt_two_deriv_and_eventually_diff hp
  obtain ⟨u, hu_sub, hu_open, hu0⟩ := mem_nhds_iff.mp (h_le.and (h_eq.and hp_ev_diff))
  refine Filter.eventually_of_mem (hu_open.mem_nhds hu0) fun t ht ↦ ?_
  have ⟨_, h_eq_t, h_diff_t⟩ := hu_sub ht
  set g : ℝ → ℝ := fun s ↦ p s - s * I (m t)
  have hmin : IsLocalMin g t := by
    refine Filter.eventually_of_mem (hu_open.mem_nhds ht) fun s hs ↦ ?_
    have hle_s := (hu_sub hs).1 (m t)
    dsimp only [g]
    linarith
  have hd : HasDerivAt g (deriv p t - I (m t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ s * I (m t)) (I (m t)) t := by
      simpa using (hasDerivAt_id t).mul_const (I (m t))
    exact h_diff_t.hasDerivAt.sub hlin
  linarith [hmin.hasDerivAt_eq_zero hd]

/-- Local-inverse Legendre representation of `restrictedPressure F I` near `deriv p 0`:
for any regularity `k ≠ 0` of `deriv p` at `0` (in particular `k = 1` or `k = ω`), `deriv p` admits
a `C^k` local inverse `τ` near `deriv p 0` such that `restrictedPressure F I a = p (τ a) - τ a * a`
on a neighborhood of `deriv p 0`. -/
private lemma restrictedPressure_local_inverse_representation {M : Type*} {p : ℝ → ℝ}
    {F I : M → ℝ} {m : ℝ → M} {k : WithTop ℕ∞} (hk : k ≠ 0)
    (hp : ContDiffAt ℝ 2 p 0) (hp' : ContDiffAt ℝ k (deriv p) 0) (hσ2 : 0 < deriv (deriv p) 0)
    (h_le : ∀ᶠ t in 𝓝 0, ∀ μ : M, F μ + t * I μ ≤ p t)
    (h_eq : ∀ᶠ t in 𝓝 0, F (m t) + t * I (m t) = p t) :
    ∃ τ : ℝ → ℝ,
      ContDiffAt ℝ k τ (deriv p 0) ∧
      τ (deriv p 0) = 0 ∧
      HasDerivAt τ (deriv (deriv p) 0)⁻¹ (deriv p 0) ∧
      Tendsto τ (𝓝 (deriv p 0)) (𝓝 0) ∧
      (∀ᶠ a in 𝓝 (deriv p 0), deriv p (τ a) = a) ∧
      (∀ᶠ a in 𝓝 (deriv p 0), restrictedPressure F I a = p (τ a) - τ a * a) := by
  set a₀ : ℝ := deriv p 0
  set σ2 : ℝ := deriv (deriv p) 0
  have hσ2_ne : σ2 ≠ 0 := ne_of_gt hσ2
  have hp'_diff : DifferentiableAt ℝ (deriv p) 0 := hp'.differentiableAt hk
  have hfermat : ∀ᶠ t in 𝓝 0, I (m t) = deriv p t :=
    eventually_eq_deriv_of_variational_eq hp h_le h_eq
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 σ2 hσ2_ne)
  have hp'_fderiv : HasFDerivAt (deriv p) (e : ℝ →L[ℝ] ℝ) 0 := by
    have h1 : HasFDerivAt (deriv p) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) σ2) 0 :=
      hp'_diff.hasDerivAt.hasFDerivAt
    have heq : (e : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) σ2 := by
      ext
      simp [e, ContinuousLinearEquiv.unitsEquivAut]
    rwa [heq]
  let τ : ℝ → ℝ := hp'.localInverse hp'_fderiv hk
  have hτ_cd : ContDiffAt ℝ k τ a₀ := hp'.to_localInverse hp'_fderiv hk
  have hτ0 : τ a₀ = 0 := hp'.localInverse_apply_image hp'_fderiv hk
  have hstrict : HasStrictFDerivAt (deriv p) (e : ℝ →L[ℝ] ℝ) 0 :=
    hp'.hasStrictFDerivAt hp'_fderiv hk
  have hτ_rinv : ∀ᶠ a in 𝓝 a₀, deriv p (τ a) = a := hstrict.eventually_right_inverse
  have hτ_tendsto : Tendsto τ (𝓝 a₀) (𝓝 0) := hstrict.localInverse_tendsto
  have hτ_hasDeriv0 : HasDerivAt τ σ2⁻¹ a₀ := by
    have hf : HasFDerivAt τ (e.symm : ℝ →L[ℝ] ℝ) a₀ := hstrict.to_localInverse.hasFDerivAt
    have hd : HasDerivAt τ ((e.symm : ℝ →L[ℝ] ℝ) 1) a₀ := hf.hasDerivAt
    have h1 : (e.symm : ℝ →L[ℝ] ℝ) 1 = σ2⁻¹ := by
      simp [e, ContinuousLinearEquiv.unitsEquivAut]
    rwa [h1] at hd
  have hQ_eq_ev : ∀ᶠ a in 𝓝 a₀, restrictedPressure F I a = p (τ a) - τ a * a := by
    have hgood : ∀ᶠ t in 𝓝 0,
        (∀ μ : M, F μ + t * I μ ≤ p t) ∧ F (m t) + t * I (m t) = p t ∧ I (m t) = deriv p t :=
      h_le.and (h_eq.and hfermat)
    filter_upwards [hτ_tendsto.eventually hgood, hτ_rinv] with a ⟨hle_a, heq_a, hI_a⟩ hrinv_a
    have hI_eq : I (m (τ a)) = a := hI_a.trans hrinv_a
    apply restrictedPressure_eq_of_isGreatest
    · refine ⟨m (τ a), hI_eq, ?_⟩
      rw [hI_eq] at heq_a
      linarith
    · intro μ hμ
      have := hle_a μ
      rw [hμ] at this
      linarith
  exact ⟨τ, hτ_cd, hτ0, hτ_hasDeriv0, hτ_tendsto, hτ_rinv, hQ_eq_ev⟩

/-- Core Legendre-duality construction: expresses `restrictedPressure F I` near `deriv p 0` via the
`C^1` local inverse of `deriv p`, establishing `C^2` regularity and the exact values of `Q`, `Q'`,
and `Q''` at `deriv p 0`. -/
private theorem restrictedPressure_local_duality_core {M : Type*} {p : ℝ → ℝ} {F I : M → ℝ}
    {m : ℝ → M} (hp : ContDiffAt ℝ 2 p 0) (hσ2 : 0 < deriv (deriv p) 0)
    (h_le : ∀ᶠ t in 𝓝 0, ∀ μ : M, F μ + t * I μ ≤ p t)
    (h_eq : ∀ᶠ t in 𝓝 0, F (m t) + t * I (m t) = p t) :
    ContDiffAt ℝ 2 (restrictedPressure F I) (deriv p 0) ∧
    restrictedPressure F I (deriv p 0) = p 0 ∧
    deriv (restrictedPressure F I) (deriv p 0) = 0 ∧
    deriv (deriv (restrictedPressure F I)) (deriv p 0) = -(deriv (deriv p) 0)⁻¹ := by
  set a₀ : ℝ := deriv p 0
  set σ2 : ℝ := deriv (deriv p) 0
  have ⟨hp'_cd, _, hp_ev_diff⟩ := contDiffAt_two_deriv_and_eventually_diff hp
  obtain ⟨τ, hτ_cd, hτ0, hτ_hasDeriv0, hτ_tendsto, hτ_rinv, hQ_eq_ev⟩ :=
    restrictedPressure_local_inverse_representation one_ne_zero hp hp'_cd hσ2 h_le h_eq
  -- Compute deriv Q a = -τ a on a neighborhood of a₀; since -τ is C¹, Q is C².
  obtain ⟨v, hv_open, hv_mem, hv_τ_cd⟩ := contDiffAt_exists_isOpen_contDiffOn hτ_cd
  have hτ_ev_diff : ∀ᶠ a in 𝓝 a₀, DifferentiableAt ℝ τ a := by
    filter_upwards [hv_open.mem_nhds hv_mem] with a ha
    exact (hv_τ_cd.contDiffAt (hv_open.mem_nhds ha)).differentiableAt one_ne_zero
  have hq_deriv_ev : ∀ᶠ a in 𝓝 a₀,
      HasDerivAt (fun x : ℝ ↦ p (τ x) - τ x * x) (-τ a) a := by
    filter_upwards [hτ_tendsto.eventually hp_ev_diff, hτ_ev_diff, hτ_rinv] with a hdp hdτ hrinv
    have h1 : HasDerivAt (fun x : ℝ ↦ p (τ x)) (deriv p (τ a) * deriv τ a) a :=
      hdp.hasDerivAt.comp a hdτ.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ ↦ τ x * x) (deriv τ a * a + τ a * 1) a :=
      hdτ.hasDerivAt.mul (hasDerivAt_id a)
    convert h1.sub h2 using 1
    rw [hrinv]
    ring
  have hQ_deriv_ev : ∀ᶠ a in 𝓝 a₀,
      DifferentiableAt ℝ (restrictedPressure F I) a ∧ deriv (restrictedPressure F I) a = -τ a := by
    obtain ⟨w, hw_sub, hw_open, hwa₀⟩ := mem_nhds_iff.mp (hQ_eq_ev.and hq_deriv_ev)
    refine Filter.eventually_of_mem (hw_open.mem_nhds hwa₀) fun a ha ↦ ?_
    have hQ_eq_a : restrictedPressure F I =ᶠ[𝓝 a] fun x ↦ p (τ x) - τ x * x :=
      Filter.eventually_of_mem (hw_open.mem_nhds ha) fun x hx ↦ (hw_sub hx).1
    have hd_a : HasDerivAt (restrictedPressure F I) (-τ a) a :=
      (hw_sub ha).2.congr_of_eventuallyEq hQ_eq_a
    exact ⟨hd_a.differentiableAt, hd_a.deriv⟩
  have hQ_cd2 : ContDiffAt ℝ 2 (restrictedPressure F I) a₀ := by
    have hnegτ_cd : ContDiffAt ℝ 1 (fun a : ℝ ↦ -τ a) a₀ := hτ_cd.neg
    obtain ⟨w₁, hw₁_open, hw₁_mem, hw₁_cd⟩ := contDiffAt_exists_isOpen_contDiffOn hnegτ_cd
    obtain ⟨w₂, hw₂_sub, hw₂_open, hw₂_a₀⟩ := mem_nhds_iff.mp hQ_deriv_ev
    set w : Set ℝ := w₁ ∩ w₂
    have hw_open : IsOpen w := hw₁_open.inter hw₂_open
    have hw_a₀ : a₀ ∈ w := ⟨hw₁_mem, hw₂_a₀⟩
    have hdiff_on : DifferentiableOn ℝ (restrictedPressure F I) w :=
      fun a ha ↦ (hw₂_sub ha.2).1.differentiableWithinAt
    have hd_cd_on : ContDiffOn ℝ 1 (deriv (restrictedPressure F I)) w := by
      refine (hw₁_cd.mono inter_subset_left).congr fun a ha ↦ ?_
      exact (hw₂_sub ha.2).2
    have hQ_cd_on : ContDiffOn ℝ 2 (restrictedPressure F I) w :=
      (contDiffOn_succ_iff_deriv_of_isOpen hw_open).mpr ⟨hdiff_on, fun h ↦ by simp at h, hd_cd_on⟩
    exact hQ_cd_on.contDiffAt (hw_open.mem_nhds hw_a₀)
  have hQ_a₀ : restrictedPressure F I a₀ = p 0 := by
    rw [hQ_eq_ev.self_of_nhds, hτ0, zero_mul, sub_zero]
  have hQ'_a₀ : deriv (restrictedPressure F I) a₀ = 0 := by
    rw [(hQ_deriv_ev.self_of_nhds).2, hτ0, neg_zero]
  have hQ''_a₀ : deriv (deriv (restrictedPressure F I)) a₀ = -σ2⁻¹ := by
    have hEq : deriv (restrictedPressure F I) =ᶠ[𝓝 a₀] fun a ↦ -τ a :=
      hQ_deriv_ev.mono fun a ha ↦ ha.2
    have hneg : HasDerivAt (fun a : ℝ ↦ -τ a) (-σ2⁻¹) a₀ := hτ_hasDeriv0.neg
    rw [hEq.deriv_eq, hneg.deriv]
  exact ⟨hQ_cd2, hQ_a₀, hQ'_a₀, hQ''_a₀⟩

/-- Under a local variational principle with $C^2$ pressure `p` (`0 < deriv (deriv p) 0`), the
restricted variational envelope `restrictedPressure F I` is `C^2` at `deriv p 0`. -/
theorem contDiffAt_restrictedPressure {M : Type*} {p : ℝ → ℝ} {F I : M → ℝ} {m : ℝ → M}
    (hp : ContDiffAt ℝ 2 p 0) (hσ2 : 0 < deriv (deriv p) 0)
    (h_le : ∀ᶠ t in 𝓝 0, ∀ μ : M, F μ + t * I μ ≤ p t)
    (h_eq : ∀ᶠ t in 𝓝 0, F (m t) + t * I (m t) = p t) :
    ContDiffAt ℝ 2 (restrictedPressure F I) (deriv p 0) :=
  (restrictedPressure_local_duality_core hp hσ2 h_le h_eq).1

/-- Under a local variational principle with real-analytic pressure `p` (`AnalyticAt ℝ p 0`) and
`0 < deriv (deriv p) 0`, the restricted variational envelope `restrictedPressure F I` is
real-analytic (`AnalyticAt ℝ`) at `deriv p 0`. -/
theorem analyticAt_restrictedPressure {M : Type*} {p : ℝ → ℝ} {F I : M → ℝ} {m : ℝ → M}
    (hp : AnalyticAt ℝ p 0) (hσ2 : 0 < deriv (deriv p) 0)
    (h_le : ∀ᶠ t in 𝓝 0, ∀ μ : M, F μ + t * I μ ≤ p t)
    (h_eq : ∀ᶠ t in 𝓝 0, F (m t) + t * I (m t) = p t) :
    AnalyticAt ℝ (restrictedPressure F I) (deriv p 0) := by
  obtain ⟨τ, hτ_cd, hτ0, _, _, _, hQ_eq⟩ :=
    restrictedPressure_local_inverse_representation (k := ω) (by simp) hp.contDiffAt
      hp.deriv.contDiffAt hσ2 h_le h_eq
  have hpτ : ContDiffAt ℝ ω (fun a : ℝ ↦ p (τ a)) (deriv p 0) :=
    (show ContDiffAt ℝ ω p (τ (deriv p 0)) by rw [hτ0]; exact hp.contDiffAt).comp (deriv p 0) hτ_cd
  exact ((hpτ.sub (hτ_cd.mul contDiffAt_id)).congr_of_eventuallyEq hQ_eq).analyticAt

/-- Value of the restricted variational envelope at the equilibrium expectation `deriv p 0`:
`restrictedPressure F I (deriv p 0) = p 0`. -/
theorem restrictedPressure_at_deriv_zero {M : Type*} {p : ℝ → ℝ} {F I : M → ℝ} {m : ℝ → M}
    (hp : ContDiffAt ℝ 2 p 0) (hσ2 : 0 < deriv (deriv p) 0)
    (h_le : ∀ᶠ t in 𝓝 0, ∀ μ : M, F μ + t * I μ ≤ p t)
    (h_eq : ∀ᶠ t in 𝓝 0, F (m t) + t * I (m t) = p t) :
    restrictedPressure F I (deriv p 0) = p 0 :=
  (restrictedPressure_local_duality_core hp hσ2 h_le h_eq).2.1

/-- First derivative of the restricted variational envelope at the equilibrium expectation:
`deriv (restrictedPressure F I) (deriv p 0) = 0`. -/
theorem deriv_restrictedPressure_at_deriv_zero {M : Type*} {p : ℝ → ℝ} {F I : M → ℝ} {m : ℝ → M}
    (hp : ContDiffAt ℝ 2 p 0) (hσ2 : 0 < deriv (deriv p) 0)
    (h_le : ∀ᶠ t in 𝓝 0, ∀ μ : M, F μ + t * I μ ≤ p t)
    (h_eq : ∀ᶠ t in 𝓝 0, F (m t) + t * I (m t) = p t) :
    deriv (restrictedPressure F I) (deriv p 0) = 0 :=
  (restrictedPressure_local_duality_core hp hσ2 h_le h_eq).2.2.1

/-- **Legendre Second-Derivative Reciprocity**: at the equilibrium expectation `a₀ = deriv p 0`,
`deriv (deriv (restrictedPressure F I)) (deriv p 0) = -(deriv (deriv p) 0)⁻¹`. -/
theorem deriv_deriv_restrictedPressure_at_deriv_zero {M : Type*} {p : ℝ → ℝ} {F I : M → ℝ}
    {m : ℝ → M} (hp : ContDiffAt ℝ 2 p 0) (hσ2 : 0 < deriv (deriv p) 0)
    (h_le : ∀ᶠ t in 𝓝 0, ∀ μ : M, F μ + t * I μ ≤ p t)
    (h_eq : ∀ᶠ t in 𝓝 0, F (m t) + t * I (m t) = p t) :
    deriv (deriv (restrictedPressure F I)) (deriv p 0) = -(deriv (deriv p) 0)⁻¹ :=
  (restrictedPressure_local_duality_core hp hσ2 h_le h_eq).2.2.2

/-- Strict concavity of `restrictedPressure F I` at `deriv p 0`:
`deriv (deriv (restrictedPressure F I)) (deriv p 0) < 0`. -/
theorem deriv_deriv_restrictedPressure_neg {M : Type*} {p : ℝ → ℝ} {F I : M → ℝ} {m : ℝ → M}
    (hp : ContDiffAt ℝ 2 p 0) (hσ2 : 0 < deriv (deriv p) 0)
    (h_le : ∀ᶠ t in 𝓝 0, ∀ μ : M, F μ + t * I μ ≤ p t)
    (h_eq : ∀ᶠ t in 𝓝 0, F (m t) + t * I (m t) = p t) :
    deriv (deriv (restrictedPressure F I)) (deriv p 0) < 0 := by
  rw [deriv_deriv_restrictedPressure_at_deriv_zero hp hσ2 h_le h_eq]
  exact neg_lt_zero.mpr (inv_pos.mpr hσ2)

/-- **Sharp Local Rühr–Sarig Bound (Observable-Neighborhood Form)**: under a local variational
inequality `∀ᶠ t in 𝓝 0, ∀ μ, F μ + t * I μ ≤ p t` with `C^2` pressure `p` and
`0 < deriv (deriv p) 0`, for every `ε > 0` there exists `δ > 0` such that every `μ` with
`|I μ - deriv p 0| < δ` satisfies
`|I μ - deriv p 0| ≤ (1 + ε) * Real.sqrt (2 * deriv (deriv p) 0) * Real.sqrt (p 0 - F μ)`. -/
theorem local_ruhr_sarig_bound_of_abs_sub_lt {M : Type*} {p : ℝ → ℝ} {F I : M → ℝ}
    (hp : ContDiffAt ℝ 2 p 0) (hσ2 : 0 < deriv (deriv p) 0)
    (h_le : ∀ᶠ t in 𝓝 0, ∀ μ : M, F μ + t * I μ ≤ p t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ μ : M, |I μ - deriv p 0| < δ →
      |I μ - deriv p 0| ≤
        (1 + ε) * Real.sqrt (2 * deriv (deriv p) 0) * Real.sqrt (p 0 - F μ) := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp h_le
  obtain ⟨δ, hδ_pos, hδ⟩ := local_legendre_lower_bound hp hσ2 hr_pos hε
  refine ⟨δ, hδ_pos, fun μ hμ ↦ ?_⟩
  obtain ⟨t, ht_Ioo, ht_bound⟩ := hδ (I μ) hμ
  have htr : dist t 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ht_Ioo
  exact (ht_bound (F μ) (hr htr μ)).2

/-- **Sharp Local Rühr–Sarig Bound (Pure Pressure-Gap Form)**: combining the local variational
inequality with any coarse global bound `|I μ - deriv p 0| ≤ C * Real.sqrt (p 0 - F μ)` yields,
for every `ε > 0`, a pressure-gap threshold `δ > 0` such that `p 0 - F μ < δ` implies
`|I μ - deriv p 0| ≤ (1 + ε) * Real.sqrt (2 * deriv (deriv p) 0) * Real.sqrt (p 0 - F μ)`. -/
theorem local_ruhr_sarig_bound_of_pressure_gap {M : Type*} {p : ℝ → ℝ} {F I : M → ℝ}
    (hp : ContDiffAt ℝ 2 p 0) (hσ2 : 0 < deriv (deriv p) 0)
    (h_le : ∀ᶠ t in 𝓝 0, ∀ μ : M, F μ + t * I μ ≤ p t)
    (h_glob : ∃ C ≥ 0, ∀ μ : M, |I μ - deriv p 0| ≤ C * Real.sqrt (p 0 - F μ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ μ : M, p 0 - F μ < δ →
      |I μ - deriv p 0| ≤
        (1 + ε) * Real.sqrt (2 * deriv (deriv p) 0) * Real.sqrt (p 0 - F μ) := by
  obtain ⟨δ₀, hδ₀_pos, hloc⟩ := local_ruhr_sarig_bound_of_abs_sub_lt hp hσ2 h_le hε
  obtain ⟨C, hC_nonneg, hC⟩ := h_glob
  have hC1_pos : 0 < C + 1 := by linarith
  refine ⟨(δ₀ / (C + 1)) ^ 2, by positivity, fun μ hgap ↦ ?_⟩
  have hsqrt_lt : Real.sqrt (p 0 - F μ) < δ₀ / (C + 1) :=
    (Real.sqrt_lt' (by positivity)).mpr hgap
  have hI_lt : |I μ - deriv p 0| < δ₀ := by
    have h1 : C * Real.sqrt (p 0 - F μ) ≤ C * (δ₀ / (C + 1)) :=
      mul_le_mul_of_nonneg_left hsqrt_lt.le hC_nonneg
    have h2 : C * (δ₀ / (C + 1)) < δ₀ := by
      rw [mul_div_assoc', div_lt_iff₀ hC1_pos]
      nlinarith
    exact lt_of_le_of_lt (le_trans (hC μ) h1) h2
  exact hloc μ hI_lt

end LocalLegendreDuality

/-! ### 4. Concrete Bernoulli witnesses for `p t = Real.log (1 + Real.exp t)` -/

section Witnesses

private lemma bernoulli_pressure_derivs :
    AnalyticAt ℝ (fun t : ℝ ↦ Real.log (1 + Real.exp t)) 0 ∧
    deriv (fun t : ℝ ↦ Real.log (1 + Real.exp t)) 0 = 1 / 2 ∧
    deriv (deriv (fun t : ℝ ↦ Real.log (1 + Real.exp t))) 0 = 1 / 4 := by
  let p : ℝ → ℝ := fun t ↦ Real.log (1 + Real.exp t)
  have hpos : ∀ t : ℝ, 0 < 1 + Real.exp t := fun t ↦ by positivity
  have hp_an : AnalyticAt ℝ p 0 :=
    ((Real.contDiffAt_log.mpr (ne_of_gt (hpos 0))).comp 0
      (contDiffAt_const.add Real.contDiff_exp.contDiffAt) : ContDiffAt ℝ ω p 0).analyticAt
  have hd1 : ∀ t : ℝ, deriv p t = Real.exp t / (1 + Real.exp t) := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp s) (Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp s))
        ((1 + Real.exp t)⁻¹ * Real.exp t) t :=
      HasDerivAt.comp t (Real.hasDerivAt_log (ne_of_gt (hpos t))) h1
    change deriv (fun s : ℝ ↦ Real.log (1 + Real.exp s)) t = _
    rw [h2.deriv]
    ring
  have hd1_eq : deriv p = fun t : ℝ ↦ Real.exp t / (1 + Real.exp t) := funext hd1
  have hd2_0 : deriv (deriv p) 0 = 1 / 4 := by
    rw [hd1_eq]
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp s) (Real.exp 0) 0 := by
      simpa using (Real.hasDerivAt_exp 0).const_add 1
    have hq : HasDerivAt (fun s : ℝ ↦ Real.exp s / (1 + Real.exp s))
        ((Real.exp 0 * (1 + Real.exp 0) - Real.exp 0 * Real.exp 0) / (1 + Real.exp 0) ^ 2) 0 :=
      (Real.hasDerivAt_exp 0).div hden (ne_of_gt (hpos 0))
    rw [hq.deriv]
    norm_num
  refine ⟨hp_an, ?_, hd2_0⟩
  rw [hd1 0]
  norm_num

/-- Concrete derivative and sharp-constant verification for `p t = Real.log (1 + Real.exp t)`:
`deriv p 0 = 1 / 2`, `deriv (deriv p) 0 = 1 / 4`, and
`Real.sqrt (2 * deriv (deriv p) 0) = 1 / Real.sqrt 2`. -/
theorem bernoulli_log_pressure_witness :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.log (1 + Real.exp t)) 0 ∧
    deriv (fun t : ℝ ↦ Real.log (1 + Real.exp t)) 0 = 1 / 2 ∧
    deriv (deriv (fun t : ℝ ↦ Real.log (1 + Real.exp t))) 0 = 1 / 4 ∧
    Real.sqrt (2 * deriv (deriv (fun t : ℝ ↦ Real.log (1 + Real.exp t))) 0) =
      1 / Real.sqrt 2 := by
  obtain ⟨han, hd1, hd2⟩ := bernoulli_pressure_derivs
  refine ⟨han.contDiffAt, hd1, hd2, ?_⟩
  rw [hd2, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Concrete variational witness on the Bernoulli family `Set.Ioo (0 : ℝ) 1` with binary Shannon
entropy `F x = -(x * log x + (1 - x) * log (1 - x))` and observable `I x = x`:
`restrictedPressure F I` is real-analytic at `1 / 2` with
`restrictedPressure F I (1 / 2) = Real.log 2`, `deriv (restrictedPressure F I) (1 / 2) = 0`,
`deriv (deriv (restrictedPressure F I)) (1 / 2) = -4`, and the sharp local Rühr–Sarig bound holds
with constant `1 / Real.sqrt 2`. -/
theorem bernoulli_restrictedPressure_witness :
    let F : Set.Ioo (0 : ℝ) 1 → ℝ :=
      fun x ↦ -(x.val * Real.log x.val + (1 - x.val) * Real.log (1 - x.val))
    let I : Set.Ioo (0 : ℝ) 1 → ℝ := fun x ↦ x.val
    AnalyticAt ℝ (restrictedPressure F I) (1 / 2) ∧
    restrictedPressure F I (1 / 2) = Real.log 2 ∧
    deriv (restrictedPressure F I) (1 / 2) = 0 ∧
    deriv (deriv (restrictedPressure F I)) (1 / 2) = -4 ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x : Set.Ioo (0 : ℝ) 1, |I x - 1 / 2| < δ →
      |I x - 1 / 2| ≤ (1 + ε) * (1 / Real.sqrt 2) * Real.sqrt (Real.log 2 - F x) := by
  intro F I
  let p : ℝ → ℝ := fun t ↦ Real.log (1 + Real.exp t)
  obtain ⟨hp_an, hd1, hd2⟩ := bernoulli_pressure_derivs
  obtain ⟨hp_cd, _, _, hconst⟩ := bernoulli_log_pressure_witness
  have hσ2 : 0 < deriv (deriv p) 0 := by rw [hd2]; norm_num
  have h_le_all : ∀ t : ℝ, ∀ x : Set.Ioo (0 : ℝ) 1, F x + t * I x ≤ p t := by
    intro t x
    have hx0 : 0 < x.val := x.property.1
    have hx1 : 0 < 1 - x.val := sub_pos.mpr x.property.2
    set q : ℝ := Real.exp t / (1 + Real.exp t)
    have hden : 0 < 1 + Real.exp t := by positivity
    have hq0 : 0 < q := div_pos (Real.exp_pos t) hden
    have h1q : 1 - q = 1 / (1 + Real.exp t) := by
      simp only [q]
      field_simp [ne_of_gt hden]
      ring
    have h1q0 : 0 < 1 - q := by rw [h1q]; positivity
    have hlogq : Real.log q = t - p t := by
      simp only [q, p]
      rw [Real.log_div (ne_of_gt (Real.exp_pos t)) (ne_of_gt hden), Real.log_exp]
    have hlog1q : Real.log (1 - q) = -p t := by
      rw [h1q, Real.log_div one_ne_zero (ne_of_gt hden), Real.log_one, zero_sub]
    have hb1 : Real.log (q / x.val) ≤ q / x.val - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hq0 hx0)
    have hb2 : Real.log ((1 - q) / (1 - x.val)) ≤ (1 - q) / (1 - x.val) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos h1q0 hx1)
    rw [Real.log_div (ne_of_gt hq0) (ne_of_gt hx0), hlogq] at hb1
    rw [Real.log_div (ne_of_gt h1q0) (ne_of_gt hx1), hlog1q] at hb2
    have hm1 := mul_le_mul_of_nonneg_left hb1 hx0.le
    have hm2 := mul_le_mul_of_nonneg_left hb2 hx1.le
    have hmul1 : x.val * (q / x.val - 1) = q - x.val := by
      field_simp [ne_of_gt hx0]
    have hmul2 : (1 - x.val) * ((1 - q) / (1 - x.val) - 1) = x.val - q := by
      field_simp [ne_of_gt hx1]
      ring
    rw [hmul1] at hm1
    rw [hmul2] at hm2
    dsimp only [F, I]
    linarith
  let m : ℝ → Set.Ioo (0 : ℝ) 1 := fun t ↦
    ⟨Real.exp t / (1 + Real.exp t), by
      have hden : 0 < 1 + Real.exp t := by positivity
      exact ⟨div_pos (Real.exp_pos t) hden, (div_lt_one hden).mpr (by linarith)⟩⟩
  have h_eq_all : ∀ t : ℝ, F (m t) + t * I (m t) = p t := by
    intro t
    have hden : 0 < 1 + Real.exp t := by positivity
    set q : ℝ := Real.exp t / (1 + Real.exp t)
    have h1q : 1 - q = 1 / (1 + Real.exp t) := by
      simp only [q]
      field_simp [ne_of_gt hden]
      ring
    have hlogq : Real.log q = t - p t := by
      simp only [q, p]
      rw [Real.log_div (ne_of_gt (Real.exp_pos t)) (ne_of_gt hden), Real.log_exp]
    have hlog1q : Real.log (1 - q) = -p t := by
      rw [h1q, Real.log_div one_ne_zero (ne_of_gt hden), Real.log_one, zero_sub]
    change -(q * Real.log q + (1 - q) * Real.log (1 - q)) + t * q = p t
    rw [hlogq, hlog1q]
    ring
  have h_le : ∀ᶠ t in 𝓝 0, ∀ x : Set.Ioo (0 : ℝ) 1, F x + t * I x ≤ p t :=
    Eventually.of_forall h_le_all
  have h_eq : ∀ᶠ t in 𝓝 0, F (m t) + t * I (m t) = p t :=
    Eventually.of_forall h_eq_all
  have hp0 : Real.log (1 + Real.exp 0) = Real.log 2 := by
    rw [Real.exp_zero]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [hd1] using analyticAt_restrictedPressure hp_an hσ2 h_le h_eq
  · have h := restrictedPressure_at_deriv_zero hp_cd hσ2 h_le h_eq
    rwa [hd1, hp0] at h
  · simpa [hd1] using deriv_restrictedPressure_at_deriv_zero hp_cd hσ2 h_le h_eq
  · have h := deriv_deriv_restrictedPressure_at_deriv_zero hp_cd hσ2 h_le h_eq
    rw [hd1, hd2] at h
    norm_num at h
    exact h
  · intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := local_ruhr_sarig_bound_of_abs_sub_lt hp_cd hσ2 h_le hε
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    have hx' : |I x - deriv p 0| < δ := by rwa [hd1]
    have hb := hδ x hx'
    rwa [hd1, hconst, hp0] at hb

/-- Concrete Banach-algebra perturbation witness on `Fin 2 → ℝ`: the $2 \times 2$ all-ones Ruelle
transfer operator `L₀ v i = v 0 + v 1` twisted by `ψ = ![0, 1]` yields a real-analytic eigenbranch
at `0` whose log-eigenvalue satisfies `deriv p 0 = 1 / 2` and `deriv (deriv p) 0 = 1 / 4`. -/
theorem bernoulli_transfer_greenKubo_witness :
    let sumCLM : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
    let L₀ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      ContinuousLinearMap.smulRight sumCLM (fun _ ↦ (1 : ℝ))
    let ψ : Fin 2 → ℝ := ![0, 1]
    let h₀ : Fin 2 → ℝ := fun _ ↦ 1
    let ν₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := (2 : ℝ)⁻¹ • sumCLM
    ∃ (h : ℝ → (Fin 2 → ℝ)) (lam : ℝ → ℝ),
      AnalyticAt ℝ h 0 ∧
      AnalyticAt ℝ lam 0 ∧
      h 0 = h₀ ∧
      lam 0 = 2 ∧
      (∀ᶠ t in 𝓝 0, L₀ (NormedSpace.exp (t • ψ) * h t) = lam t • h t ∧
        ν₀ (h t) = 1 ∧ 0 < lam t) ∧
      deriv (fun t ↦ Real.log (lam t)) 0 = 1 / 2 ∧
      deriv (deriv (fun t ↦ Real.log (lam t))) 0 = 1 / 4 := by
  intro sumCLM L₀ ψ h₀ ν₀
  have hL₀ : L₀ h₀ = (2 : ℝ) • h₀ := by
    ext i
    simp [L₀, sumCLM, h₀]
    norm_num
  have hνh : ν₀ h₀ = 1 := by
    simp [ν₀, sumCLM, h₀]
    norm_num
  have hνL : ν₀.comp L₀ = (2 : ℝ) • ν₀ := by
    ext v
    simp [L₀, ν₀, sumCLM]
    ring
  have hU_zero : (2 : ℝ)⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀ = 0 := by
    ext v i
    simp [L₀, ν₀, sumCLM, h₀]
    ring
  have hU_sum :
      Summable (fun n : ℕ ↦ ‖((2 : ℝ)⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀) ^ n‖) := by
    rw [hU_zero]
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  obtain ⟨h, lam, hh_an, hlam_an, hh0, hlam0, h_ev, _, hp'0, _, hp''0⟩ :=
    exists_contDiffAt_simpleEigenvalue_mul_exp_greenKubo (ψ := ψ) (show (0 : ℝ) < 2 by norm_num)
      hL₀ hνh hνL hU_sum
  have hνψ : ν₀ (ψ * h₀) = 1 / 2 := by
    simp [ν₀, sumCLM, ψ, h₀]
  have hzero_term : ∀ n : ℕ,
      ν₀ ((ψ - (ν₀ (ψ * h₀)) • (1 : Fin 2 → ℝ)) *
        (((2 : ℝ)⁻¹ • L₀) ^ (n + 1)) ((ψ - (ν₀ (ψ * h₀)) • (1 : Fin 2 → ℝ)) * h₀)) = 0 := by
    intro n
    have hLψ₀ : L₀ ((ψ - (ν₀ (ψ * h₀)) • (1 : Fin 2 → ℝ)) * h₀) = 0 := by
      ext i
      rw [hνψ]
      change ((ψ 0 - (1 / 2 : ℝ) * 1) * h₀ 0 + (ψ 1 - (1 / 2 : ℝ) * 1) * h₀ 1) * 1 = 0
      simp [ψ, h₀]
      norm_num
    have hpow : (((2 : ℝ)⁻¹ • L₀) ^ (n + 1)) ((ψ - (ν₀ (ψ * h₀)) • (1 : Fin 2 → ℝ)) * h₀) = 0 := by
      rw [pow_succ]
      change (((2 : ℝ)⁻¹ • L₀) ^ n)
        ((2 : ℝ)⁻¹ • L₀ ((ψ - (ν₀ (ψ * h₀)) • (1 : Fin 2 → ℝ)) * h₀)) = 0
      rw [hLψ₀, smul_zero, map_zero]
    rw [hpow, mul_zero, map_zero]
  have hvar : ν₀ ((ψ - (ν₀ (ψ * h₀)) • (1 : Fin 2 → ℝ)) ^ 2 * h₀) = 1 / 4 := by
    rw [hνψ]
    change (2 : ℝ)⁻¹ * (((ψ 0 - (1 / 2 : ℝ) * 1) ^ 2 * h₀ 0) +
      ((ψ 1 - (1 / 2 : ℝ) * 1) ^ 2 * h₀ 1)) = 1 / 4
    simp [ψ, h₀]
    norm_num
  refine ⟨h, lam, hh_an, hlam_an, hh0, hlam0, h_ev, ?_, ?_⟩
  · rw [hp'0, hνψ]
  · rw [hp''0, hvar]
    simp [hzero_term]

end Witnesses

end Dynamics
