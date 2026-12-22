module

public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Nonholonomic Constraints: Explicit Form, Homogeneity, Quadratic, and Velocity-Only Systems

Coordinate calculus, transpositional identities, and commutation criteria for specialized classes
of nonholonomic constraints on $\mathbb{R}^n$ (`Fin n → ℝ`), building on
`PaperLib.Dynamics.Hamiltonian.Nonholonomic.Basic`.

## Main declarations

- **Explicit coordinate splitting** ($n = m + \kappa$, $v_{m+\nu} = \alpha_\nu(q, v_m, t)$):
  `PaperLib.Dynamics.projFirst`, `PaperLib.Dynamics.projLast`,
  `PaperLib.Dynamics.explicitConstraint`, `PaperLib.Dynamics.velPartial_explicitConstraint_castAdd`,
  `PaperLib.Dynamics.velPartial_explicitConstraint_natAdd`,
  `PaperLib.Dynamics.posPartial_explicitConstraint`,
  `PaperLib.Dynamics.lagrangianDeriv_explicitConstraint_castAdd`,
  `PaperLib.Dynamics.lagrangianDeriv_explicitConstraint_natAdd`,
  `PaperLib.Dynamics.cetaevVar_explicitConstraint`, `PaperLib.Dynamics.totalVar_explicitConstraint`,
  `PaperLib.Dynamics.transpositionalRule_explicitConstraint`,
  `PaperLib.Dynamics.hamelBoltzmannCoeff`, `PaperLib.Dynamics.explicitLinearTimeCoeff`,
  `PaperLib.Dynamics.explicitLinearTimeCoeff_eq_zero_of_autonomous`,
  `PaperLib.Dynamics.transpositionalRule_explicitLinear`, and
  `PaperLib.Dynamics.commutationError_natAdd_explicitLinear`.
- **Positive-homogeneous constraints and Euler's theorem**:
  `PaperLib.Dynamics.IsPositiveHomogeneousVel`, `PaperLib.Dynamics.euler_homogeneous_velPartial_eq`,
  `PaperLib.Dynamics.euler_homogeneous_velPartial_eq_zero_of_eq_zero`,
  `PaperLib.Dynamics.deriv_mem_cetaevSubspace_of_isPositiveHomogeneousVel`, and
  `PaperLib.Dynamics.isPositiveHomogeneousVel_one_of_implicit_homogeneous`.
- **Quadratic homogeneous velocity constraints**:
  `PaperLib.Dynamics.quadraticVelConstraint`,
  `PaperLib.Dynamics.isPositiveHomogeneousVel_two_quadraticVelConstraint`,
  `PaperLib.Dynamics.velPartial_quadraticVelConstraint`,
  `PaperLib.Dynamics.cetaevVar_quadraticVelConstraint`,
  `PaperLib.Dynamics.transpositionalRule_quadraticVelConstraint`, and
  `PaperLib.Dynamics.sum_lagrangianDeriv_sub_transpositionalMatrix_quadraticVelConstraint`.
- **Velocity-only constraints** ($g_\nu(v, t)$): `PaperLib.Dynamics.velOnlyConstraint`,
  `PaperLib.Dynamics.posPartial_velOnlyConstraint_eq_zero`,
  `PaperLib.Dynamics.cetaevVar_velOnlyConstraint_eq_dotProduct`,
  `PaperLib.Dynamics.totalVar_velOnlyConstraint_eq_dotProduct`,
  `PaperLib.Dynamics.lagrangianDeriv_velOnlyConstraint_eq_deriv`,
  `PaperLib.Dynamics.transpositionalRule_velOnlyConstraint`,
  `PaperLib.Dynamics.forall_cetaev_velOnlyConstraint_iff_deriv_velPartial_eq_sum`,
  `PaperLib.Dynamics.deriv_velPartial_eq_sum_of_cetaev_totalVar_commutation`, and
  `PaperLib.Dynamics.commutationError_mem_cetaevSubspace_velOnlyConstraint`.

## References

* Federico Talamucci, *Transpositional rule for constrained systems*, arXiv:2601.00032 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

open scoped Matrix Topology

private lemma deriv_pi_apply {n : ℕ} {f : ℝ → Fin n → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (i : Fin n) : deriv (fun s ↦ f s i) t = deriv f t i :=
  ((hasFDerivAt_apply (𝕜 := ℝ) i (f t)).comp_hasDerivAt t hf.hasDerivAt).deriv

/-! ### Explicit coordinate splitting -/

section ExplicitConstraints

variable {m κ : ℕ}

/-- Projection onto the first `m` independent velocity coordinates of `Fin (m + κ) → ℝ`. -/
def projFirst (m κ : ℕ) (v : Fin (m + κ) → ℝ) : Fin m → ℝ :=
  fun r ↦ v (Fin.castAdd κ r)

theorem projFirst_def (m κ : ℕ) (v : Fin (m + κ) → ℝ) :
    projFirst m κ v = fun r ↦ v (Fin.castAdd κ r) := by rfl

@[simp, grind =] theorem projFirst_apply (m κ : ℕ) (v : Fin (m + κ) → ℝ) (r : Fin m) :
    projFirst m κ v r = v (Fin.castAdd κ r) := by rfl

/-- Projection onto the last `κ` dependent velocity coordinates of `Fin (m + κ) → ℝ`. -/
def projLast (m κ : ℕ) (v : Fin (m + κ) → ℝ) : Fin κ → ℝ :=
  fun ν ↦ v (Fin.natAdd m ν)

theorem projLast_def (m κ : ℕ) (v : Fin (m + κ) → ℝ) :
    projLast m κ v = fun ν ↦ v (Fin.natAdd m ν) := by rfl

@[simp, grind =] theorem projLast_apply (m κ : ℕ) (v : Fin (m + κ) → ℝ) (ν : Fin κ) :
    projLast m κ v ν = v (Fin.natAdd m ν) := by rfl

/-- Explicit nonholonomic constraint $g_\nu(q, v, t) = v_{m+\nu} - \alpha_\nu(q, v_m, t)$. -/
def explicitConstraint (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ) :
    Fin κ → (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ :=
  fun ν q v t ↦ v (Fin.natAdd m ν) - α ν q (projFirst m κ v) t

theorem explicitConstraint_def
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ) : explicitConstraint α =
      fun ν q v t ↦ v (Fin.natAdd m ν) - α ν q (projFirst m κ v) t := by rfl

@[simp, grind =] theorem explicitConstraint_apply
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (q v : Fin (m + κ) → ℝ) (t : ℝ) :
    explicitConstraint α ν q v t = v (Fin.natAdd m ν) - α ν q (projFirst m κ v) t := by rfl

private lemma castAdd_ne_natAdd (m κ : ℕ) (r : Fin m) (μ : Fin κ) :
    Fin.castAdd κ r ≠ Fin.natAdd m μ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private def projFirstCLM (m κ : ℕ) : (Fin (m + κ) → ℝ) →L[ℝ] (Fin m → ℝ) where
  toFun := projFirst m κ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun r ↦ continuous_apply (Fin.castAdd κ r)

private lemma projFirstCLM_single_castAdd (m κ : ℕ) (r : Fin m) :
    projFirstCLM m κ (Pi.single (Fin.castAdd κ r) (1 : ℝ)) = Pi.single r (1 : ℝ) := by
  ext s
  change (Pi.single (M := fun _ : Fin (m + κ) ↦ ℝ) (Fin.castAdd κ r) (1 : ℝ)) (Fin.castAdd κ s) =
    Pi.single (M := fun _ : Fin m ↦ ℝ) r (1 : ℝ) s
  by_cases hrs : s = r
  · subst hrs; simp
  · have hne : Fin.castAdd κ s ≠ Fin.castAdd κ r := by
      intro h; have hv := congrArg Fin.val h; simp only [Fin.val_castAdd] at hv
      exact hrs (Fin.ext hv)
    rw [Pi.single_eq_of_ne (M := fun _ : Fin (m + κ) ↦ ℝ) hne,
      Pi.single_eq_of_ne (M := fun _ : Fin m ↦ ℝ) hrs]

private lemma projFirstCLM_single_natAdd (m κ : ℕ) (μ : Fin κ) :
    projFirstCLM m κ (Pi.single (Fin.natAdd m μ) (1 : ℝ)) = 0 := by
  ext r
  change (Pi.single (M := fun _ : Fin (m + κ) ↦ ℝ) (Fin.natAdd m μ) (1 : ℝ)) (Fin.castAdd κ r) = 0
  exact Pi.single_eq_of_ne (M := fun _ : Fin (m + κ) ↦ ℝ) (castAdd_ne_natAdd m κ r μ) (1 : ℝ)

private lemma differentiableAt_comp_projFirst_iff (f : (Fin m → ℝ) → ℝ) (v : Fin (m + κ) → ℝ) :
    DifferentiableAt ℝ (fun v' ↦ f (projFirst m κ v')) v ↔
      DifferentiableAt ℝ f (projFirst m κ v) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp v (projFirstCLM m κ).differentiableAt⟩
  let lift : (Fin m → ℝ) → Fin (m + κ) → ℝ := fun w ↦ Fin.addCases w (projLast m κ v)
  have hlift_eq : lift (projFirst m κ v) = v := by
    ext i
    induction i using Fin.addCases with
    | left r => exact Fin.addCases_left r
    | right μ => exact Fin.addCases_right μ
  have hlift_diff : DifferentiableAt ℝ lift (projFirst m κ v) :=
    differentiableAt_pi.mpr fun i ↦ by
      induction i using Fin.addCases with
      | left r =>
        simpa only [lift, Fin.addCases_left] using differentiableAt_pi.mp differentiableAt_id r
      | right μ =>
        simpa only [lift, Fin.addCases_right] using differentiableAt_const (projLast m κ v μ)
  have hcomp : (fun v' ↦ f (projFirst m κ v')) ∘ lift = f :=
    funext fun w ↦ congrArg f (funext fun r ↦ by simp [lift, projFirst])
  rw [← hcomp]
  have h' : DifferentiableAt ℝ (fun v' ↦ f (projFirst m κ v')) (lift (projFirst m κ v)) := by
    rwa [hlift_eq]
  exact DifferentiableAt.comp (projFirst m κ v) h' hlift_diff

private lemma partialDeriv_comp_projFirst (f : (Fin m → ℝ) → ℝ) (v : Fin (m + κ) → ℝ)
    (hf : DifferentiableAt ℝ f (projFirst m κ v)) :
    (∀ r : Fin m, partialDeriv (Fin.castAdd κ r) (fun v' ↦ f (projFirst m κ v')) v =
      partialDeriv r f (projFirst m κ v)) ∧
    (∀ μ : Fin κ, partialDeriv (Fin.natAdd m μ) (fun v' ↦ f (projFirst m κ v')) v = 0) := by
  have hcomp : HasFDerivAt (fun v' ↦ f (projFirst m κ v'))
      ((fderiv ℝ f (projFirst m κ v)).comp (projFirstCLM m κ)) v :=
    hf.hasFDerivAt.comp v (projFirstCLM m κ).hasFDerivAt
  refine ⟨fun r ↦ ?_, fun μ ↦ ?_⟩
  · rw [partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      projFirstCLM_single_castAdd, partialDeriv_apply]
  · rw [partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      projFirstCLM_single_natAdd, map_zero]

/-- Velocity partial derivative of `explicitConstraint α ν` with respect to an independent
coordinate `Fin.castAdd κ r`. -/
theorem velPartial_explicitConstraint_castAdd
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r : Fin m) (q v : Fin (m + κ) → ℝ) (t : ℝ) :
    velPartial (Fin.castAdd κ r) (explicitConstraint α ν) q v t =
      -partialDeriv r (fun v' ↦ α ν q v' t) (projFirst m κ v) := by
  rw [velPartial_apply]
  simp only [explicitConstraint_apply]
  by_cases hα : DifferentiableAt ℝ (fun v' ↦ α ν q v' t) (projFirst m κ v)
  · have hcomp := (differentiableAt_comp_projFirst_iff (fun v' ↦ α ν q v' t) v).mpr hα
    rw [partialDeriv_sub (Fin.castAdd κ r) (differentiableAt_pi.mp differentiableAt_id _) hcomp,
      partialDeriv_coord_of_ne (castAdd_ne_natAdd m κ r ν),
      (partialDeriv_comp_projFirst (fun v' ↦ α ν q v' t) v hα).1 r, zero_sub]
  · have hcomp : ¬ DifferentiableAt ℝ (fun v' ↦ α ν q (projFirst m κ v') t) v :=
      fun h ↦ hα ((differentiableAt_comp_projFirst_iff (fun v' ↦ α ν q v' t) v).mp h)
    have hnot :
        ¬ DifferentiableAt ℝ (fun v' ↦ v' (Fin.natAdd m ν) - α ν q (projFirst m κ v') t) v := by
      intro hd
      have hid : DifferentiableAt ℝ (fun v' : Fin (m + κ) → ℝ ↦ v' (Fin.natAdd m ν)) v :=
        differentiableAt_pi.mp differentiableAt_id (Fin.natAdd m ν)
      exact hcomp (by convert hid.sub hd using 1; ext v'; dsimp only [Pi.sub_apply]; ring)
    rw [partialDeriv_apply, partialDeriv_apply, fderiv_zero_of_not_differentiableAt hnot,
      fderiv_zero_of_not_differentiableAt hα]
    simp only [zero_apply, neg_zero]

/-- Velocity partial derivative of `explicitConstraint α ν` with respect to a dependent
coordinate `Fin.natAdd m μ`. -/
theorem velPartial_explicitConstraint_natAdd
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (ν μ : Fin κ) {q v : Fin (m + κ) → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ (fun v' ↦ α ν q v' t) (projFirst m κ v)) :
    velPartial (Fin.natAdd m μ) (explicitConstraint α ν) q v t =
      if ν = μ then 1 else 0 := by
  rw [velPartial_apply]
  simp only [explicitConstraint_apply]
  have hcomp := (differentiableAt_comp_projFirst_iff (fun v' ↦ α ν q v' t) v).mpr hα
  rw [partialDeriv_sub (Fin.natAdd m μ) (differentiableAt_pi.mp differentiableAt_id _) hcomp,
    (partialDeriv_comp_projFirst (fun v' ↦ α ν q v' t) v hα).2 μ, sub_zero]
  by_cases hνμ : ν = μ
  · subst hνμ; rw [partialDeriv_coord_self]; simp
  · have hne : Fin.natAdd m μ ≠ Fin.natAdd m ν := by
      intro h; have hv := congrArg Fin.val h; simp only [Fin.val_natAdd] at hv
      exact hνμ (Fin.ext (by omega)).symm
    rw [partialDeriv_coord_of_ne hne]; simp [hνμ]

/-- Sum of dependent-coordinate velocity partials of `explicitConstraint α ν` against `f`. -/
theorem sum_velPartial_explicitConstraint_natAdd
    {α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ}
    {ν : Fin κ} {q v : Fin (m + κ) → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ (fun v' ↦ α ν q v' t) (projFirst m κ v)) (f : Fin κ → ℝ) :
    (∑ μ : Fin κ, velPartial (Fin.natAdd m μ) (explicitConstraint α ν) q v t * f μ) = f ν := by
  have hterm : ∀ μ : Fin κ,
      velPartial (Fin.natAdd m μ) (explicitConstraint α ν) q v t * f μ =
        if ν = μ then f μ else 0 := fun μ ↦ by
    rw [velPartial_explicitConstraint_natAdd α ν μ hα, ite_mul, one_mul, zero_mul]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Configuration partial derivative of `explicitConstraint α ν` with respect to `i`. -/
theorem posPartial_explicitConstraint
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (i : Fin (m + κ)) (q v : Fin (m + κ) → ℝ) (t : ℝ) :
    posPartial i (explicitConstraint α ν) q v t =
      -partialDeriv i (fun q' ↦ α ν q' (projFirst m κ v) t) q := by
  rw [posPartial_apply]
  simp only [explicitConstraint_apply]
  by_cases hα : DifferentiableAt ℝ (fun q' ↦ α ν q' (projFirst m κ v) t) q
  · rw [partialDeriv_sub i (differentiableAt_const _) hα, partialDeriv_const, zero_sub]
  · have hnot :
        ¬ DifferentiableAt ℝ (fun q' ↦ v (Fin.natAdd m ν) - α ν q' (projFirst m κ v) t) q := by
      intro hd
      have hsub := (differentiableAt_const (v (Fin.natAdd m ν))).sub hd
      exact hα (by convert hsub using 1; ext q'; dsimp only [Pi.sub_apply]; ring)
    rw [partialDeriv_apply, partialDeriv_apply, fderiv_zero_of_not_differentiableAt hnot,
      fderiv_zero_of_not_differentiableAt hα]
    simp only [zero_apply, neg_zero]

/-- Lagrangian derivative of `explicitConstraint α ν` with respect to an independent coordinate
`Fin.castAdd κ r`. -/
theorem lagrangianDeriv_explicitConstraint_castAdd
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r : Fin m) (q : ℝ → Fin (m + κ) → ℝ) (t : ℝ) :
    lagrangianDeriv (Fin.castAdd κ r) (explicitConstraint α ν) q t =
      -(deriv (fun s ↦ partialDeriv r (fun v' ↦ α ν (q s) v' s) (projFirst m κ (deriv q s))) t -
        partialDeriv (Fin.castAdd κ r) (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t)) := by
  rw [lagrangianDeriv_apply, posPartial_explicitConstraint]
  have hvel :
      (fun s ↦ velPartial (Fin.castAdd κ r) (explicitConstraint α ν) (q s) (deriv q s) s) =
      -fun s ↦ partialDeriv r (fun v' ↦ α ν (q s) v' s) (projFirst m κ (deriv q s)) :=
    funext fun s ↦ velPartial_explicitConstraint_castAdd α ν r (q s) (deriv q s) s
  rw [hvel, deriv.neg]; ring

/-- Lagrangian derivative of `explicitConstraint α ν` with respect to a dependent coordinate
`Fin.natAdd m μ`. -/
theorem lagrangianDeriv_explicitConstraint_natAdd
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (ν μ : Fin κ) {q : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hα : ∀ᶠ s in 𝓝 t,
      DifferentiableAt ℝ (fun v' ↦ α ν (q s) v' s) (projFirst m κ (deriv q s))) :
    lagrangianDeriv (Fin.natAdd m μ) (explicitConstraint α ν) q t =
      partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) := by
  rw [lagrangianDeriv_apply, posPartial_explicitConstraint]
  have hev :
      (fun s ↦ velPartial (Fin.natAdd m μ) (explicitConstraint α ν) (q s) (deriv q s) s) =ᶠ[𝓝 t]
      fun _ ↦ if ν = μ then (1 : ℝ) else 0 :=
    hα.mono fun s hs ↦ velPartial_explicitConstraint_natAdd α ν μ hs
  rw [hev.deriv_eq, deriv_const, zero_sub, neg_neg]

/-- Twice continuous differentiability of `explicitConstraint α ν` from $C^2$ regularity of
`α ν`. -/
theorem contDiffAt_explicitConstraint
    {α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ}
    {ν : Fin κ} {q : Fin (m + κ) → ℝ} {v : Fin (m + κ) → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q, projFirst m κ v, t)) :
    ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) × ℝ ↦
        explicitConstraint α ν p.1 p.2.1 p.2.2) (q, v, t) := by
  have h1 : ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) × ℝ ↦ p.2.1 (Fin.natAdd m ν)) (q, v, t) :=
    ((contDiff_apply ℝ (fun _ : Fin (m + κ) ↦ ℝ) (Fin.natAdd m ν)).comp
      (contDiff_fst.comp contDiff_snd)).contDiffAt
  have hmap : ContDiff ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) × ℝ ↦
        (p.1, projFirst m κ p.2.1, p.2.2)) :=
    contDiff_fst.prodMk (((projFirstCLM m κ).contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))
  have hcomp : ContDiffAt ℝ 2
      ((fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2) ∘
        (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) × ℝ ↦
          (p.1, projFirst m κ p.2.1, p.2.2))) (q, v, t) :=
    hα.comp (q, v, t) hmap.contDiffAt
  exact h1.sub hcomp

/-- Velocity differentiability of `α ν` along a $C^2$ trajectory in a neighborhood of `t`. -/
theorem eventually_differentiableAt_explicit_vel
    {α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ}
    {ν : Fin κ} {q : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    ∀ᶠ s in 𝓝 t,
      DifferentiableAt ℝ (fun v' ↦ α ν (q s) v' s) (projFirst m κ (deriv q s)) := by
  have hev : ∀ᶠ p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ in
      𝓝 (q t, projFirst m κ (deriv q t), t),
      DifferentiableAt ℝ
        (fun p' : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p'.1 p'.2.1 p'.2.2) p :=
    (hα.eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hcurve : ContinuousAt
      (fun s : ℝ ↦ (q s, projFirst m κ (deriv q s), s)) t :=
    hq.continuousAt.prodMk
      (((projFirstCLM m κ).continuous.continuousAt.comp hdq.continuousAt).prodMk
        continuousAt_id)
  refine (hcurve.tendsto.eventually hev).mono fun s hs ↦ ?_
  rw [show (fun v' ↦ α ν (q s) v' s) =
    (fun p' : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p'.1 p'.2.1 p'.2.2) ∘
      (fun v' ↦ (q s, v', s)) from rfl]
  exact DifferentiableAt.comp (f := fun v' : Fin m → ℝ ↦ (q s, v', s))
    (projFirst m κ (deriv q s)) hs
    ((hasFDerivAt_const (𝕜 := ℝ) (q s) _).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) _).prodMk (hasFDerivAt_const (𝕜 := ℝ) s _))).differentiableAt

/-- Četaev variation of `explicitConstraint α ν`. -/
theorem cetaevVar_explicitConstraint
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {ν : Fin κ} {q dq : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ (fun v' ↦ α ν (q t) v' t) (projFirst m κ (deriv q t))) :
    cetaevVar (explicitConstraint α ν) q dq t =
      dq t (Fin.natAdd m ν) -
        ∑ r : Fin m, partialDeriv r (fun v' ↦ α ν (q t) v' t) (projFirst m κ (deriv q t)) *
          dq t (Fin.castAdd κ r) := by
  rw [cetaevVar_apply, Fin.sum_univ_add, sum_velPartial_explicitConstraint_natAdd hα]
  simp only [velPartial_explicitConstraint_castAdd, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Isochronous total variation of `explicitConstraint α ν`. -/
theorem totalVar_explicitConstraint
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {ν : Fin κ} {q dq ddq : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ (fun v' ↦ α ν (q t) v' t) (projFirst m κ (deriv q t))) :
    totalVar (explicitConstraint α ν) q dq ddq t =
      ddq t (Fin.natAdd m ν) -
        ∑ r : Fin m, partialDeriv r (fun v' ↦ α ν (q t) v' t) (projFirst m κ (deriv q t)) *
          ddq t (Fin.castAdd κ r) -
        ∑ i : Fin (m + κ),
          partialDeriv i (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) * dq t i := by
  rw [totalVar_apply,
    Fin.sum_univ_add
      (f := fun i ↦ velPartial i (explicitConstraint α ν) (q t) (deriv q t) t * ddq t i),
    sum_velPartial_explicitConstraint_natAdd hα]
  simp only [posPartial_explicitConstraint, velPartial_explicitConstraint_castAdd,
    neg_mul, Finset.sum_neg_distrib]
  ring

/-- Fundamental transpositional rule specialized to `explicitConstraint α ν`. -/
theorem transpositionalRule_explicitConstraint
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {ν : Fin κ} {q dq ddq : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) :
    totalVar (explicitConstraint α ν) q dq ddq t -
        deriv (fun s ↦ cetaevVar (explicitConstraint α ν) q dq s) t =
      (ddq t (Fin.natAdd m ν) - deriv (fun s ↦ dq s (Fin.natAdd m ν)) t) -
        ∑ r : Fin m, partialDeriv r (fun v' ↦ α ν (q t) v' t) (projFirst m κ (deriv q t)) *
          (ddq t (Fin.castAdd κ r) - deriv (fun s ↦ dq s (Fin.castAdd κ r)) t) +
        ∑ r : Fin m,
          (deriv (fun s ↦ partialDeriv r (fun v' ↦ α ν (q s) v' s) (projFirst m κ (deriv q s))) t -
            partialDeriv (Fin.castAdd κ r)
              (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t)) *
            dq t (Fin.castAdd κ r) -
        ∑ μ : Fin κ,
          partialDeriv (Fin.natAdd m μ)
            (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
            dq t (Fin.natAdd m μ) := by
  have hev := eventually_differentiableAt_explicit_vel hα hq hdq_q
  rw [transpositionalRule (contDiffAt_explicitConstraint hα) hq hdq_q hdq,
    Fin.sum_univ_add, Fin.sum_univ_add,
    sum_velPartial_explicitConstraint_natAdd hev.self_of_nhds
      (fun μ ↦ ddq t (Fin.natAdd m μ) - deriv (fun s ↦ dq s (Fin.natAdd m μ)) t)]
  simp only [velPartial_explicitConstraint_castAdd, lagrangianDeriv_explicitConstraint_castAdd,
    lagrangianDeriv_explicitConstraint_natAdd α ν _ hev, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Hamel–Boltzmann three-index symbols $\beta_{sr}^{m+\nu}$ for the explicit linear constraint
$\dot{q}_{m+\nu} = \sum_{s=1}^m \xi_{\nu, s}(q, t)\,\dot{q}_s + \eta_\nu(q, t)$. -/
noncomputable def hamelBoltzmannCoeff
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (s r : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ) : ℝ :=
  partialDeriv (Fin.castAdd κ s) (fun q' ↦ ξ ν r q' t) q -
    partialDeriv (Fin.castAdd κ r) (fun q' ↦ ξ ν s q' t) q +
    ∑ μ : Fin κ,
      (partialDeriv (Fin.natAdd m μ) (fun q' ↦ ξ ν r q' t) q * ξ μ s q t -
        partialDeriv (Fin.natAdd m μ) (fun q' ↦ ξ ν s q' t) q * ξ μ r q t)

theorem hamelBoltzmannCoeff_def
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (s r : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ) :
    hamelBoltzmannCoeff ξ ν s r q t =
      partialDeriv (Fin.castAdd κ s) (fun q' ↦ ξ ν r q' t) q -
        partialDeriv (Fin.castAdd κ r) (fun q' ↦ ξ ν s q' t) q +
        ∑ μ : Fin κ,
          (partialDeriv (Fin.natAdd m μ) (fun q' ↦ ξ ν r q' t) q * ξ μ s q t -
            partialDeriv (Fin.natAdd m μ) (fun q' ↦ ξ ν s q' t) q * ξ μ r q t) := by rfl

theorem hamelBoltzmannCoeff_apply
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (s r : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ) :
    hamelBoltzmannCoeff ξ ν s r q t =
      partialDeriv (Fin.castAdd κ s) (fun q' ↦ ξ ν r q' t) q -
        partialDeriv (Fin.castAdd κ r) (fun q' ↦ ξ ν s q' t) q +
        ∑ μ : Fin κ,
          (partialDeriv (Fin.natAdd m μ) (fun q' ↦ ξ ν r q' t) q * ξ μ s q t -
            partialDeriv (Fin.natAdd m μ) (fun q' ↦ ξ ν s q' t) q * ξ μ r q t) := by rfl

/-- Time-dependent transpositional coefficient $\gamma_r^\nu$ for the explicit linear
constraint $\dot{q}_{m+\nu} = \sum_{s=1}^m \xi_{\nu, s}(q, t)\,\dot{q}_s + \eta_\nu(q, t)$. -/
noncomputable def explicitLinearTimeCoeff
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (η : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ) : ℝ :=
  deriv (fun τ ↦ ξ ν r q τ) t -
    partialDeriv (Fin.castAdd κ r) (fun q' ↦ η ν q' t) q +
    ∑ μ : Fin κ,
      (partialDeriv (Fin.natAdd m μ) (fun q' ↦ ξ ν r q' t) q * η μ q t -
        partialDeriv (Fin.natAdd m μ) (fun q' ↦ η ν q' t) q * ξ μ r q t)

theorem explicitLinearTimeCoeff_def
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (η : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ) :
    explicitLinearTimeCoeff ξ η ν r q t =
      deriv (fun τ ↦ ξ ν r q τ) t -
        partialDeriv (Fin.castAdd κ r) (fun q' ↦ η ν q' t) q +
        ∑ μ : Fin κ,
          (partialDeriv (Fin.natAdd m μ) (fun q' ↦ ξ ν r q' t) q * η μ q t -
            partialDeriv (Fin.natAdd m μ) (fun q' ↦ η ν q' t) q * ξ μ r q t) := by rfl

theorem explicitLinearTimeCoeff_apply
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (η : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ) :
    explicitLinearTimeCoeff ξ η ν r q t =
      deriv (fun τ ↦ ξ ν r q τ) t -
        partialDeriv (Fin.castAdd κ r) (fun q' ↦ η ν q' t) q +
        ∑ μ : Fin κ,
          (partialDeriv (Fin.natAdd m μ) (fun q' ↦ ξ ν r q' t) q * η μ q t -
            partialDeriv (Fin.natAdd m μ) (fun q' ↦ η ν q' t) q * ξ μ r q t) := by rfl

/-- For autonomous linear constraints ($\eta = 0$ and $\partial_t \xi = 0$), the time
transpositional coefficient `explicitLinearTimeCoeff` vanishes identically. -/
theorem explicitLinearTimeCoeff_eq_zero_of_autonomous
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (η : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ)
    (hη : ∀ μ q', η μ q' t = 0) (hξ : deriv (fun τ ↦ ξ ν r q τ) t = 0) :
    explicitLinearTimeCoeff ξ η ν r q t = 0 := by
  rw [explicitLinearTimeCoeff_apply, hξ]
  simp only [partialDeriv_const, hη, mul_zero, zero_mul, sub_self, Finset.sum_const_zero, add_zero]

private lemma contDiffAt_explicitLinear
    {ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ}
    {η : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ}
    {ν : Fin κ} {q : Fin (m + κ) → ℝ} {v_m : Fin m → ℝ} {t : ℝ}
    (hξ : ∀ s : Fin m, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ ξ ν s p.1 p.2) (q, t))
    (hη : ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ η ν p.1 p.2) (q, t)) :
    ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦
        ∑ s : Fin m, ξ ν s p.1 p.2.2 * p.2.1 s + η ν p.1 p.2.2) (q, v_m, t) := by
  have hqt : ContDiff ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ (p.1, p.2.2)) :=
    contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hsum : ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦
        ∑ s : Fin m, ξ ν s p.1 p.2.2 * p.2.1 s) (q, v_m, t) := by
    refine ContDiffAt.sum fun s _ ↦ ?_
    have h1 : ContDiffAt ℝ 2
        ((fun p : (Fin (m + κ) → ℝ) × ℝ ↦ ξ ν s p.1 p.2) ∘
          (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ (p.1, p.2.2))) (q, v_m, t) :=
      (hξ s).comp (q, v_m, t) hqt.contDiffAt
    have h2 : ContDiffAt ℝ 2
        (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ p.2.1 s) (q, v_m, t) :=
      ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) s).comp
        (contDiff_fst.comp contDiff_snd)).contDiffAt
    exact h1.mul h2
  have hη' : ContDiffAt ℝ 2
      ((fun p : (Fin (m + κ) → ℝ) × ℝ ↦ η ν p.1 p.2) ∘
        (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ (p.1, p.2.2))) (q, v_m, t) :=
    hη.comp (q, v_m, t) hqt.contDiffAt
  exact hsum.add hη'

private lemma partialDeriv_vel_explicitLinear
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (η : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r : Fin m) (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) :
    partialDeriv r (fun v' ↦ ∑ s : Fin m, ξ ν s q t * v' s + η ν q t) v_m = ξ ν r q t := by
  have hterm : ∀ s : Fin m, DifferentiableAt ℝ (fun v' : Fin m → ℝ ↦ ξ ν s q t * v' s) v_m :=
    fun s ↦ (differentiableAt_pi.mp differentiableAt_id s).const_mul _
  rw [partialDeriv_add r (DifferentiableAt.fun_sum fun s _ ↦ hterm s) (differentiableAt_const _),
    partialDeriv_const, add_zero, partialDeriv_finset_sum Finset.univ r fun s _ ↦ hterm s,
    Finset.sum_eq_single_of_mem r (Finset.mem_univ r) fun s _ hsr ↦ by
      rw [partialDeriv_const_mul, partialDeriv_coord_of_ne hsr.symm, mul_zero],
    partialDeriv_const_mul, partialDeriv_coord_self, mul_one]

private lemma partialDeriv_pos_explicitLinear
    {ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ}
    {η : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ}
    {ν : Fin κ} {q : Fin (m + κ) → ℝ} {t : ℝ} (i : Fin (m + κ)) (v_m : Fin m → ℝ)
    (hξ : ∀ s : Fin m, DifferentiableAt ℝ (fun q' ↦ ξ ν s q' t) q)
    (hη : DifferentiableAt ℝ (fun q' ↦ η ν q' t) q) :
    partialDeriv i (fun q' ↦ ∑ s : Fin m, ξ ν s q' t * v_m s + η ν q' t) q =
      ∑ s : Fin m, partialDeriv i (fun q' ↦ ξ ν s q' t) q * v_m s +
        partialDeriv i (fun q' ↦ η ν q' t) q := by
  have hterm : ∀ s : Fin m,
      DifferentiableAt ℝ (fun q' : Fin (m + κ) → ℝ ↦ ξ ν s q' t * v_m s) q :=
    fun s ↦ (hξ s).mul_const (v_m s)
  rw [partialDeriv_add i (DifferentiableAt.fun_sum fun s _ ↦ hterm s) hη,
    partialDeriv_finset_sum Finset.univ i fun s _ ↦ hterm s]
  refine congrArg (· + partialDeriv i (fun q' ↦ η ν q' t) q)
    (Finset.sum_congr rfl fun s _ ↦ ?_)
  have hmul : (fun q' : Fin (m + κ) → ℝ ↦ ξ ν s q' t * v_m s) =
      fun q' ↦ v_m s * ξ ν s q' t := funext fun q' ↦ mul_comm _ _
  rw [hmul, partialDeriv_const_mul, mul_comm]

private lemma deriv_along_stateTime {d : ℕ}
    {f : (Fin d → ℝ) → ℝ → ℝ} {q : ℝ → Fin d → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun p : (Fin d → ℝ) × ℝ ↦ f p.1 p.2) (q t, t))
    (hq : DifferentiableAt ℝ q t) :
    deriv (fun τ ↦ f (q τ) τ) t =
      ∑ i : Fin d, partialDeriv i (fun q' ↦ f q' t) (q t) * deriv q t i +
        deriv (fun τ ↦ f (q t) τ) t := by
  let g : (Fin d → ℝ) × ℝ → ℝ := fun p ↦ f p.1 p.2
  have hc := HasFDerivAt.comp (f := fun τ : ℝ ↦ (q τ, τ)) t hf.hasFDerivAt
    (hq.hasDerivAt.hasFDerivAt.prodMk (hasDerivAt_id t).hasFDerivAt)
  have hd : deriv (fun τ ↦ f (q τ) τ) t = fderiv ℝ g (q t, t) (deriv q t, 1) := by
    simpa [Function.comp_def, g] using hc.hasDerivAt.deriv
  have hdecomp : (deriv q t, (1 : ℝ)) =
      (∑ i : Fin d, deriv q t i • ((Pi.single i (1 : ℝ) : Fin d → ℝ), (0 : ℝ))) +
        ((0 : Fin d → ℝ), (1 : ℝ)) := by
    apply Prod.ext
    · ext j
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [hd, hdecomp]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
  · have hpos := congrArg (fun L ↦ L (Pi.single i (1 : ℝ)))
      (HasFDerivAt.comp (f := fun q' : Fin d → ℝ ↦ (q', t)) (q t) hf.hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q t) t)).fderiv
    rw [mul_comm]; refine congrArg (· * deriv q t i) ?_
    simpa [Function.comp_def, partialDeriv_apply, g] using hpos.symm
  · have htime := (HasFDerivAt.comp (f := fun τ : ℝ ↦ (q t, τ)) t hf.hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (q t) t)).hasDerivAt.deriv
    simpa [Function.comp_def, g] using htime.symm

private lemma differentiableAt_state_slice {d : ℕ}
    {f : (Fin d → ℝ) → ℝ → ℝ} {q : Fin d → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun p : (Fin d → ℝ) × ℝ ↦ f p.1 p.2) (q, t)) :
    DifferentiableAt ℝ (fun q' ↦ f q' t) q := by
  rw [show (fun q' ↦ f q' t) =
    (fun p : (Fin d → ℝ) × ℝ ↦ f p.1 p.2) ∘ (fun q' ↦ (q', t)) from rfl]
  exact DifferentiableAt.comp (f := fun q' : Fin d → ℝ ↦ (q', t)) q hf
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q t).differentiableAt

/-- General transpositional identity for an explicit linear constraint
$\alpha_\nu(q, v_m, t) = \sum_{s=1}^m \xi_{\nu, s}(q, t)\,v_{m, s} + \eta_\nu(q, t)$
along a trajectory satisfying the constraints at `t`. -/
theorem transpositionalRule_explicitLinear
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (η : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) {q dq ddq : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hξ : ∀ μ : Fin κ, ∀ s : Fin m, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ ξ μ s p.1 p.2) (q t, t))
    (hη : ∀ μ : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ η μ p.1 p.2) (q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hq_constr : ∀ μ : Fin κ,
      explicitConstraint (fun μ' q' v_m τ ↦ ∑ s : Fin m, ξ μ' s q' τ * v_m s + η μ' q' τ)
        μ (q t) (deriv q t) t = 0) :
    let α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ :=
      fun μ q' v_m τ ↦ ∑ s : Fin m, ξ μ s q' τ * v_m s + η μ q' τ
    totalVar (explicitConstraint α ν) q dq ddq t -
        deriv (fun τ ↦ cetaevVar (explicitConstraint α ν) q dq τ) t =
      (ddq t (Fin.natAdd m ν) - deriv (fun τ ↦ dq τ (Fin.natAdd m ν)) t) -
        ∑ r : Fin m, ξ ν r (q t) t *
          (ddq t (Fin.castAdd κ r) - deriv (fun τ ↦ dq τ (Fin.castAdd κ r)) t) +
        ∑ r : Fin m,
          (∑ s : Fin m, hamelBoltzmannCoeff ξ ν s r (q t) t * deriv q t (Fin.castAdd κ s) +
            explicitLinearTimeCoeff ξ η ν r (q t) t) * dq t (Fin.castAdd κ r) -
        ∑ μ : Fin κ,
          partialDeriv (Fin.natAdd m μ)
            (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
            cetaevVar (explicitConstraint α μ) q dq t := by
  intro α
  have hα_c2 : ∀ μ : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α μ p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t) :=
    fun μ ↦ contDiffAt_explicitLinear (hξ μ) (hη μ)
  have htr := transpositionalRule_explicitConstraint α (ddq := ddq) (hα_c2 ν) hq hdq_q hdq
  have hvel_eq : ∀ μ r τ,
      partialDeriv r (fun v' ↦ α μ (q τ) v' τ) (projFirst m κ (deriv q τ)) = ξ μ r (q τ) τ :=
    fun μ r τ ↦ partialDeriv_vel_explicitLinear ξ η μ r (q τ) (projFirst m κ (deriv q τ)) τ
  simp only [hvel_eq] at htr
  have hdq_nat : ∀ μ : Fin κ, dq t (Fin.natAdd m μ) =
      cetaevVar (explicitConstraint α μ) q dq t +
        ∑ r : Fin m, ξ μ r (q t) t * dq t (Fin.castAdd κ r) := fun μ ↦ by
    have hc := cetaevVar_explicitConstraint α (q := q) (dq := dq)
      (eventually_differentiableAt_explicit_vel (hα_c2 μ) hq hdq_q).self_of_nhds
    simp only [hvel_eq] at hc
    linarith
  have hξ_diff : ∀ μ s, DifferentiableAt ℝ (fun q' ↦ ξ μ s q' t) (q t) :=
    fun μ s ↦ differentiableAt_state_slice ((hξ μ s).differentiableAt (by norm_num))
  have hη_diff : ∀ μ, DifferentiableAt ℝ (fun q' ↦ η μ q' t) (q t) :=
    fun μ ↦ differentiableAt_state_slice ((hη μ).differentiableAt (by norm_num))
  have hq_nat : ∀ μ : Fin κ, deriv q t (Fin.natAdd m μ) =
      ∑ s : Fin m, ξ μ s (q t) t * deriv q t (Fin.castAdd κ s) + η μ (q t) t := fun μ ↦ by
    have hc := hq_constr μ
    simp only [explicitConstraint_apply, projFirst_apply, sub_eq_zero] at hc
    exact hc
  have hderiv_ξ : ∀ r : Fin m, deriv (fun τ ↦ ξ ν r (q τ) τ) t =
      ∑ s : Fin m, partialDeriv (Fin.castAdd κ s) (fun q' ↦ ξ ν r q' t) (q t) *
        deriv q t (Fin.castAdd κ s) +
      ∑ μ : Fin κ, partialDeriv (Fin.natAdd m μ) (fun q' ↦ ξ ν r q' t) (q t) *
        (∑ s : Fin m, ξ μ s (q t) t * deriv q t (Fin.castAdd κ s) + η μ (q t) t) +
      deriv (fun τ ↦ ξ ν r (q t) τ) t := fun r ↦ by
    rw [deriv_along_stateTime ((hξ ν r).differentiableAt (by norm_num)) hq, Fin.sum_univ_add]
    simp only [hq_nat]
  have hpos_cast : ∀ r : Fin m,
      partialDeriv (Fin.castAdd κ r) (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) =
      ∑ s : Fin m, partialDeriv (Fin.castAdd κ r) (fun q' ↦ ξ ν s q' t) (q t) *
        deriv q t (Fin.castAdd κ s) +
      partialDeriv (Fin.castAdd κ r) (fun q' ↦ η ν q' t) (q t) := fun r ↦ by
    simpa [α, projFirst_apply] using
      partialDeriv_pos_explicitLinear (Fin.castAdd κ r) (projFirst m κ (deriv q t))
        (hξ_diff ν) (hη_diff ν)
  have hpos_nat : ∀ μ : Fin κ,
      partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) =
      ∑ s : Fin m, partialDeriv (Fin.natAdd m μ) (fun q' ↦ ξ ν s q' t) (q t) *
        deriv q t (Fin.castAdd κ s) +
      partialDeriv (Fin.natAdd m μ) (fun q' ↦ η ν q' t) (q t) := fun μ ↦ by
    simpa [α, projFirst_apply] using
      partialDeriv_pos_explicitLinear (Fin.natAdd m μ) (projFirst m κ (deriv q t))
        (hξ_diff ν) (hη_diff ν)
  rw [htr]
  have hlast :
      (∑ μ : Fin κ,
        partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
          dq t (Fin.natAdd m μ)) =
      (∑ μ : Fin κ,
        partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
          cetaevVar (explicitConstraint α μ) q dq t) +
      ∑ r : Fin m,
        (∑ μ : Fin κ,
          (∑ s : Fin m, partialDeriv (Fin.natAdd m μ) (fun q' ↦ ξ ν s q' t) (q t) *
            deriv q t (Fin.castAdd κ s) +
            partialDeriv (Fin.natAdd m μ) (fun q' ↦ η ν q' t) (q t)) * ξ μ r (q t) t) *
          dq t (Fin.castAdd κ r) := by
    have h1 :
        (∑ μ : Fin κ,
          partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
            dq t (Fin.natAdd m μ)) =
        (∑ μ : Fin κ,
          partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
            cetaevVar (explicitConstraint α μ) q dq t) +
        ∑ μ : Fin κ,
          partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
            (∑ r : Fin m, ξ μ r (q t) t * dq t (Fin.castAdd κ r)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [hdq_nat μ, mul_add]
    rw [h1]
    refine congrArg (_ + ·) ?_
    simp only [hpos_nat, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hlast]
  have hmid :
      (∑ r : Fin m,
        (deriv (fun τ ↦ ξ ν r (q τ) τ) t -
          partialDeriv (Fin.castAdd κ r)
            (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t)) *
          dq t (Fin.castAdd κ r)) -
      (∑ r : Fin m,
        (∑ μ : Fin κ,
          (∑ s : Fin m, partialDeriv (Fin.natAdd m μ) (fun q' ↦ ξ ν s q' t) (q t) *
            deriv q t (Fin.castAdd κ s) +
            partialDeriv (Fin.natAdd m μ) (fun q' ↦ η ν q' t) (q t)) * ξ μ r (q t) t) *
          dq t (Fin.castAdd κ r)) =
      ∑ r : Fin m,
        (∑ s : Fin m, hamelBoltzmannCoeff ξ ν s r (q t) t * deriv q t (Fin.castAdd κ s) +
          explicitLinearTimeCoeff ξ η ν r (q t) t) * dq t (Fin.castAdd κ r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← sub_mul]
    refine congrArg (· * dq t (Fin.castAdd κ r)) ?_
    rw [hderiv_ξ r, hpos_cast r]
    simp only [hamelBoltzmannCoeff_apply, explicitLinearTimeCoeff_apply, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
    have hswap1 :
        (∑ μ : Fin κ, ∑ s : Fin m,
          partialDeriv (Fin.natAdd m μ) (fun q' ↦ ξ ν r q' t) (q t) *
            (ξ μ s (q t) t * deriv q t (Fin.castAdd κ s))) =
        ∑ s : Fin m, (∑ μ : Fin κ,
          partialDeriv (Fin.natAdd m μ) (fun q' ↦ ξ ν r q' t) (q t) * ξ μ s (q t) t) *
            deriv q t (Fin.castAdd κ s) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      ring
    have hswap2 :
        (∑ μ : Fin κ,
          (∑ s : Fin m, partialDeriv (Fin.natAdd m μ) (fun q' ↦ ξ ν s q' t) (q t) *
            deriv q t (Fin.castAdd κ s)) * ξ μ r (q t) t) =
        ∑ s : Fin m, (∑ μ : Fin κ,
          partialDeriv (Fin.natAdd m μ) (fun q' ↦ ξ ν s q' t) (q t) * ξ μ r (q t) t) *
            deriv q t (Fin.castAdd κ s) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
      ring
    rw [hswap1, hswap2]
    ring
  linarith

/-- Specialization of `transpositionalRule_explicitLinear` under Četaev condition $(A)$ on a
neighborhood of `t` and total-variation compatibility $(B)$ at `t`. -/
theorem commutationError_natAdd_explicitLinear
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (η : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) {q dq ddq : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hξ : ∀ μ : Fin κ, ∀ s : Fin m, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ ξ μ s p.1 p.2) (q t, t))
    (hη : ∀ μ : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ η μ p.1 p.2) (q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hq_constr : ∀ μ : Fin κ,
      explicitConstraint (fun μ' q' v_m τ ↦ ∑ s : Fin m, ξ μ' s q' τ * v_m s + η μ' q' τ)
        μ (q t) (deriv q t) t = 0)
    (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev
      (explicitConstraint (fun μ' q' v_m τ ↦ ∑ s : Fin m, ξ μ' s q' τ * v_m s + η μ' q' τ))
      q dq s)
    (htot : SatisfiesTotalVar
      (explicitConstraint (fun μ' q' v_m τ ↦ ∑ s : Fin m, ξ μ' s q' τ * v_m s + η μ' q' τ))
      q dq ddq t) :
    ddq t (Fin.natAdd m ν) - deriv (fun τ ↦ dq τ (Fin.natAdd m ν)) t =
      ∑ r : Fin m, ξ ν r (q t) t *
        (ddq t (Fin.castAdd κ r) - deriv (fun τ ↦ dq τ (Fin.castAdd κ r)) t) -
      ∑ r : Fin m,
        (∑ s : Fin m, hamelBoltzmannCoeff ξ ν s r (q t) t * deriv q t (Fin.castAdd κ s) +
          explicitLinearTimeCoeff ξ η ν r (q t) t) * dq t (Fin.castAdd κ r) := by
  let α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ :=
    fun μ q' v_m τ ↦ ∑ s : Fin m, ξ μ s q' τ * v_m s + η μ q' τ
  have htr := transpositionalRule_explicitLinear ξ η ν (ddq := ddq) hξ hη hq hdq_q hdq hq_constr
  dsimp only at htr
  have hderiv0 : deriv (fun τ ↦ cetaevVar (explicitConstraint α ν) q dq τ) t = 0 := by
    have hev0 : (fun τ ↦ cetaevVar (explicitConstraint α ν) q dq τ) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      hcetaev.mono fun τ hτ ↦ (satisfiesCetaev_iff.mp hτ) ν
    rw [hev0.deriv_eq, deriv_const]
  have hcet_t : ∀ μ : Fin κ, cetaevVar (explicitConstraint α μ) q dq t = 0 :=
    satisfiesCetaev_iff.mp hcetaev.self_of_nhds
  have htotν : totalVar (explicitConstraint α ν) q dq ddq t = 0 :=
    (satisfiesTotalVar_iff.mp htot) ν
  rw [htotν, hderiv0, sub_zero] at htr
  have hzero_sum :
      (∑ μ : Fin κ,
        partialDeriv (Fin.natAdd m μ)
          (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
          cetaevVar (explicitConstraint α μ) q dq t) = 0 :=
    Finset.sum_eq_zero fun μ _ ↦ by rw [hcet_t μ, mul_zero]
  rw [hzero_sum, sub_zero] at htr
  linarith

end ExplicitConstraints

/-! ### Positive-homogeneous constraints and Euler's theorem -/

section PositiveHomogeneous

variable {n : ℕ}

/-- Positive homogeneity of degree `p : ℝ` in velocity:
$F(q, \lambda v, t) = \lambda^p F(q, v, t)$ for all $\lambda > 0$. -/
def IsPositiveHomogeneousVel (p : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) : Prop :=
  ∀ q v t (lam : ℝ), 0 < lam → F q (lam • v) t = lam ^ p * F q v t

theorem isPositiveHomogeneousVel_def (p : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) :
    IsPositiveHomogeneousVel p F ↔
      ∀ q v t (lam : ℝ), 0 < lam → F q (lam • v) t = lam ^ p * F q v t := Iff.rfl

theorem isPositiveHomogeneousVel_iff
    {p : ℝ} {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} :
    IsPositiveHomogeneousVel p F ↔
      ∀ q v t (lam : ℝ), 0 < lam → F q (lam • v) t = lam ^ p * F q v t := Iff.rfl

/-- Euler's homogeneous function theorem for velocity partial derivatives:
$\sum_i v_i \,\partial_{v_i} F(q, v, t) = p\,F(q, v, t)$. -/
theorem euler_homogeneous_velPartial_eq {p : ℝ}
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ}
    (hF : IsPositiveHomogeneousVel p F) (hv : DifferentiableAt ℝ (fun v' ↦ F q v' t) v) :
    ∑ i : Fin n, v i * velPartial i F q v t = p * F q v t := by
  have hcurve : HasDerivAt (fun lam : ℝ ↦ F q (lam • v) t)
      (fderiv ℝ (fun v' ↦ F q v' t) v v) 1 := by
    have hsmul : HasDerivAt (fun lam : ℝ ↦ lam • v) v (1 : ℝ) := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
    have hv1 : DifferentiableAt ℝ (fun v' ↦ F q v' t) ((1 : ℝ) • v) := by
      simpa using hv
    simpa [Function.comp_def] using hv1.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hsmul
  have hrpow : HasDerivAt (fun lam : ℝ ↦ lam ^ p * F q v t) (p * F q v t) 1 := by
    have hr := (Real.hasDerivAt_rpow_const (p := p) (x := (1 : ℝ)) (Or.inl one_ne_zero)).mul_const
      (F q v t)
    simpa using hr
  have hev : (fun lam : ℝ ↦ F q (lam • v) t) =ᶠ[𝓝 (1 : ℝ)]
      fun lam : ℝ ↦ lam ^ p * F q v t :=
    Filter.Eventually.mono (Ioi_mem_nhds one_pos) fun lam hlam ↦ hF q v t lam hlam
  have heq := (hcurve.congr_of_eventuallyEq hev.symm).unique hrpow
  rw [fderiv_apply_eq_dotProduct_grad, dotProduct] at heq
  simpa only [grad_apply, velPartial_apply, mul_comm] using heq

/-- Along the zero locus $F(q, v, t) = 0$, Euler's identity gives
$\sum_i v_i \,\partial_{v_i} F(q, v, t) = 0$. -/
theorem euler_homogeneous_velPartial_eq_zero_of_eq_zero {p : ℝ}
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ}
    (hF : IsPositiveHomogeneousVel p F) (hv : DifferentiableAt ℝ (fun v' ↦ F q v' t) v)
    (h0 : F q v t = 0) :
    ∑ i : Fin n, v i * velPartial i F q v t = 0 := by
  rw [euler_homogeneous_velPartial_eq hF hv, h0, mul_zero]

/-- For a system of velocity-homogeneous constraints vanishing at `(q, v, t)`, the velocity `v`
belongs to the Četaev virtual-displacement subspace `cetaevSubspace g q v t`. -/
theorem deriv_mem_cetaevSubspace_of_isPositiveHomogeneousVel {κ : ℕ} {p : Fin κ → ℝ}
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ}
    (hg : ∀ ν : Fin κ, IsPositiveHomogeneousVel (p ν) (g ν))
    (hd : ∀ ν : Fin κ, DifferentiableAt ℝ (fun v' ↦ g ν q v' t) v)
    (h0 : ∀ ν : Fin κ, g ν q v t = 0) :
    v ∈ cetaevSubspace g q v t := by
  rw [mem_cetaevSubspace_iff_dotProduct]
  intro ν
  simpa only [dotProduct, mul_comm] using
    euler_homogeneous_velPartial_eq_zero_of_eq_zero (hg ν) (hd ν) (h0 ν)

/-- An explicit graph $v_{m+\nu} = \alpha_\nu(q, v_m, t)$ uniquely solving a system of
positively homogeneous constraints $G_\mu(q, v_m, u, t) = 0$ is positively homogeneous of degree `1`
in $v_m$ and satisfies Euler's identity $\sum_k v_{m, k}\,\partial_{v_k}\alpha_\nu = \alpha_\nu$. -/
theorem isPositiveHomogeneousVel_one_of_implicit_homogeneous
    {m κ : ℕ} {p : Fin κ → ℝ}
    {G : Fin κ → (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ}
    {α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ}
    (hG : ∀ ν : Fin κ, IsPositiveHomogeneousVel (p ν) (G ν))
    (hα : ∀ (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (u : Fin κ → ℝ),
      (∀ μ : Fin κ, G μ q (Fin.addCases v_m u) t = 0) ↔ u = fun ν ↦ α ν q v_m t)
    {q : Fin (m + κ) → ℝ} {v_m : Fin m → ℝ} {t : ℝ} (ν : Fin κ)
    (hdα : DifferentiableAt ℝ (fun v' ↦ α ν q v' t) v_m) :
    (∀ lam : ℝ, 0 < lam → α ν q (lam • v_m) t = lam * α ν q v_m t) ∧
      ∑ k : Fin m, v_m k * partialDeriv k (fun v' ↦ α ν q v' t) v_m = α ν q v_m t := by
  have hhom : ∀ (v' : Fin m → ℝ) (lam : ℝ), 0 < lam →
      α ν q (lam • v') t = lam * α ν q v' t := by
    intro v' lam hlam
    let u₀ : Fin κ → ℝ := fun μ ↦ α μ q v' t
    have hG0 : ∀ μ : Fin κ, G μ q (Fin.addCases v' u₀) t = 0 :=
      (hα q v' t u₀).mpr rfl
    have hsmul_cases :
        (Fin.addCases (lam • v') (fun μ ↦ lam * u₀ μ) : Fin (m + κ) → ℝ) =
          lam • (Fin.addCases v' u₀ : Fin (m + κ) → ℝ) := by
      ext i
      by_cases hi : (i : ℕ) < m
      · obtain ⟨r, hr⟩ : ∃ r : Fin m, i = Fin.castAdd κ r := ⟨⟨i, hi⟩, Fin.ext rfl⟩
        rw [hr]
        simp [Fin.addCases_left, Pi.smul_apply, smul_eq_mul]
      · obtain ⟨μ, hμ⟩ : ∃ μ : Fin κ, i = Fin.natAdd m μ :=
          ⟨⟨i - m, by omega⟩, Fin.ext (by simp; omega)⟩
        rw [hμ]
        simp [Fin.addCases_right, Pi.smul_apply, smul_eq_mul]
    have hG1 : ∀ μ : Fin κ, G μ q (Fin.addCases (lam • v') (fun μ' ↦ lam * u₀ μ')) t = 0 := by
      intro μ
      rw [hsmul_cases, hG μ q (Fin.addCases v' u₀) t lam hlam, hG0 μ, mul_zero]
    have hu1 := (hα q (lam • v') t (fun μ' ↦ lam * u₀ μ')).mp hG1
    exact (congrFun hu1 ν).symm
  refine ⟨hhom v_m, ?_⟩
  let F : (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ := fun _ v' _ ↦ α ν q v' t
  have hF : IsPositiveHomogeneousVel 1 F := by
    intro _ v' _ lam hlam
    simp only [F, Real.rpow_one]
    exact hhom v' lam hlam
  simpa [F, velPartial_apply, Real.rpow_one] using
    euler_homogeneous_velPartial_eq (F := F) (q := v_m) (v := v_m) (t := t) hF hdα

end PositiveHomogeneous

/-! ### Quadratic homogeneous velocity constraints -/

section QuadraticConstraints

variable {n : ℕ}

/-- Homogeneous quadratic velocity constraint
$F(q, v, t) = \sum_{i, k} \gamma_{ik}(q)\,v_i v_k$. -/
def quadraticVelConstraint (γ : Fin n → Fin n → (Fin n → ℝ) → ℝ) :
    (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ :=
  fun q v _ ↦ ∑ i : Fin n, ∑ k : Fin n, γ i k q * v i * v k

theorem quadraticVelConstraint_def (γ : Fin n → Fin n → (Fin n → ℝ) → ℝ) :
    quadraticVelConstraint γ =
      fun q v _ ↦ ∑ i : Fin n, ∑ k : Fin n, γ i k q * v i * v k := by rfl

@[simp, grind =] theorem quadraticVelConstraint_apply
    (γ : Fin n → Fin n → (Fin n → ℝ) → ℝ) (q v : Fin n → ℝ) (t : ℝ) :
    quadraticVelConstraint γ q v t = ∑ i : Fin n, ∑ k : Fin n, γ i k q * v i * v k := by rfl

/-- Any homogeneous quadratic velocity constraint is positively homogeneous of degree `2`. -/
theorem isPositiveHomogeneousVel_two_quadraticVelConstraint
    (γ : Fin n → Fin n → (Fin n → ℝ) → ℝ) :
    IsPositiveHomogeneousVel 2 (quadraticVelConstraint γ) := by
  intro q v t lam _
  simp only [quadraticVelConstraint_apply, Pi.smul_apply, smul_eq_mul, Real.rpow_two,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Velocity partial derivative of `quadraticVelConstraint γ`:
$\partial_{v_j} F(q, v, t) = \sum_i (\gamma_{ji}(q) + \gamma_{ij}(q))\,v_i$. -/
theorem velPartial_quadraticVelConstraint
    (γ : Fin n → Fin n → (Fin n → ℝ) → ℝ) (j : Fin n) (q v : Fin n → ℝ) (t : ℝ) :
    velPartial j (quadraticVelConstraint γ) q v t =
      ∑ i : Fin n, (γ j i q + γ i j q) * v i := by
  rw [velPartial_apply]
  simp only [quadraticVelConstraint_apply]
  have hterm : ∀ i k : Fin n,
      DifferentiableAt ℝ (fun v' : Fin n → ℝ ↦ γ i k q * v' i * v' k) v := fun i k ↦
    ((differentiableAt_pi.mp differentiableAt_id i).const_mul (γ i k q)).mul
      (differentiableAt_pi.mp differentiableAt_id k)
  rw [partialDeriv_finset_sum Finset.univ j fun i _ ↦
    DifferentiableAt.fun_sum fun k _ ↦ hterm i k]
  have hinner : ∀ i : Fin n,
      partialDeriv j (fun v' : Fin n → ℝ ↦ ∑ k : Fin n, γ i k q * v' i * v' k) v =
        (if j = i then ∑ k : Fin n, γ i k q * v k else 0) + γ i j q * v i := fun i ↦ by
    rw [partialDeriv_finset_sum Finset.univ j fun k _ ↦ hterm i k]
    have hprod : ∀ k : Fin n,
        partialDeriv j (fun v' : Fin n → ℝ ↦ γ i k q * v' i * v' k) v =
          (if j = i then γ i k q * v k else 0) + (if j = k then γ i k q * v i else 0) := by
      intro k
      rw [partialDeriv_mul j ((differentiableAt_pi.mp differentiableAt_id i).const_mul (γ i k q))
        (differentiableAt_pi.mp differentiableAt_id k), partialDeriv_const_mul]
      by_cases hji : j = i <;> by_cases hjk : j = k
      · subst hji; subst hjk
        rw [partialDeriv_coord_self]; simp
      · subst hji
        rw [partialDeriv_coord_self, partialDeriv_coord_of_ne hjk]; simp [hjk]
      · subst hjk
        rw [partialDeriv_coord_of_ne hji, partialDeriv_coord_self]; simp [hji]
      · rw [partialDeriv_coord_of_ne hji, partialDeriv_coord_of_ne hjk]; simp [hji, hjk]
    simp only [hprod, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hji : j = i <;> simp [hji]
  simp only [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    add_mul]

/-- Četaev variation of `quadraticVelConstraint γ`. -/
theorem cetaevVar_quadraticVelConstraint
    (γ : Fin n → Fin n → (Fin n → ℝ) → ℝ) (q dq : ℝ → Fin n → ℝ) (t : ℝ) :
    cetaevVar (quadraticVelConstraint γ) q dq t =
      ∑ j : Fin n, ∑ i : Fin n, (γ j i (q t) + γ i j (q t)) * deriv q t i * dq t j := by
  rw [cetaevVar_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [velPartial_quadraticVelConstraint, Finset.sum_mul]

private lemma contDiffAt_quadraticVelConstraint
    {γ : Fin n → Fin n → (Fin n → ℝ) → ℝ} {q v : Fin n → ℝ} {t : ℝ}
    (hγ : ∀ i k : Fin n, ContDiffAt ℝ 2 (γ i k) q) :
    ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ quadraticVelConstraint γ p.1 p.2.1 p.2.2)
      (q, v, t) := by
  simp only [quadraticVelConstraint_apply]
  refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun k _ ↦ ?_
  have h1 : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ γ i k p.1) (q, v, t) :=
    (hγ i k).comp (q, v, t) contDiff_fst.contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ p.2.1 i) (q, v, t) :=
    ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  have h3 : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ p.2.1 k) (q, v, t) :=
    ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) k).comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  exact (h1.mul h2).mul h3

/-- Fundamental transpositional rule specialized to `quadraticVelConstraint γ`. -/
theorem transpositionalRule_quadraticVelConstraint
    (γ : Fin n → Fin n → (Fin n → ℝ) → ℝ) {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hγ : ∀ i k : Fin n, ContDiffAt ℝ 2 (γ i k) (q t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) :
    totalVar (quadraticVelConstraint γ) q dq ddq t -
        deriv (fun s ↦ cetaevVar (quadraticVelConstraint γ) q dq s) t =
      ∑ j : Fin n, (∑ i : Fin n, (γ j i (q t) + γ i j (q t)) * deriv q t i) *
        (ddq t j - deriv (fun s ↦ dq s j) t) -
      ∑ j : Fin n, lagrangianDeriv j (quadraticVelConstraint γ) q t * dq t j := by
  rw [transpositionalRule (contDiffAt_quadraticVelConstraint hγ) hq hdq_q hdq]
  simp only [velPartial_quadraticVelConstraint]

/-- Under $(A)$ on a neighborhood of `t`, $(B)$ at `t`, and transpositional matrix relation $(C)$
(`SatisfiesTranspositionalMatrix W dq ddq t`), the Lagrangian derivative and transpositional matrix
pairings along `quadraticVelConstraint γ` cancel:
$\sum_k \bigl(\mathcal{D}_k F(q)(t) - \sum_j \partial_{v_j} F\,W_{jk}\bigr)\,\delta q_k(t) = 0$. -/
theorem sum_lagrangianDeriv_sub_transpositionalMatrix_quadraticVelConstraint
    (γ : Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hγ : ∀ i k : Fin n, ContDiffAt ℝ 2 (γ i k) (q t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hcetaev : ∀ᶠ s in 𝓝 t,
      SatisfiesCetaev (fun _ : Fin 1 ↦ quadraticVelConstraint γ) q dq s)
    (htot : SatisfiesTotalVar (fun _ : Fin 1 ↦ quadraticVelConstraint γ) q dq ddq t)
    (hW : SatisfiesTranspositionalMatrix W dq ddq t) :
    ∑ k : Fin n,
      (lagrangianDeriv k (quadraticVelConstraint γ) q t -
        ∑ j : Fin n,
          (∑ i : Fin n, (γ j i (q t) + γ i j (q t)) * deriv q t i) * W j k) *
        dq t k = 0 := by
  have hmat := velJacobian_mul_transpositionalMatrix_mulVec
    (g := fun _ : Fin 1 ↦ quadraticVelConstraint γ)
    (fun _ ↦ contDiffAt_quadraticVelConstraint hγ) hq hdq_q hdq hcetaev htot hW
  have h0 := congrFun hmat 0
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, velJacobian_apply,
    lagrangianDerivMatrix_apply, velPartial_quadraticVelConstraint] at h0
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h0
  rw [← neg_zero, ← h0, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end QuadraticConstraints

/-! ### Velocity-only constraints -/

section VelOnlyConstraints

variable {κ n : ℕ}

/-- Purely velocity-and-time-dependent constraint $g_\nu(q, v, t) = h_\nu(v, t)$. -/
def velOnlyConstraint (h : Fin κ → (Fin n → ℝ) → ℝ → ℝ) :
    Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ :=
  fun ν _ v t ↦ h ν v t

theorem velOnlyConstraint_def (h : Fin κ → (Fin n → ℝ) → ℝ → ℝ) :
    velOnlyConstraint h = fun ν _ v t ↦ h ν v t := by rfl

@[simp, grind =] theorem velOnlyConstraint_apply
    (h : Fin κ → (Fin n → ℝ) → ℝ → ℝ) (ν : Fin κ) (q v : Fin n → ℝ) (t : ℝ) :
    velOnlyConstraint h ν q v t = h ν v t := by rfl

/-- Configuration partial derivatives of a velocity-only constraint vanish identically. -/
theorem posPartial_velOnlyConstraint_eq_zero
    (h : Fin κ → (Fin n → ℝ) → ℝ → ℝ) (ν : Fin κ) (i : Fin n) (q v : Fin n → ℝ) (t : ℝ) :
    posPartial i (velOnlyConstraint h ν) q v t = 0 := by
  rw [posPartial_apply]
  exact partialDeriv_const i (h ν v t) q

/-- Velocity partial derivative of a velocity-only constraint equals the velocity partial of
`h ν`. -/
theorem velPartial_velOnlyConstraint
    (h : Fin κ → (Fin n → ℝ) → ℝ → ℝ) (ν : Fin κ) (i : Fin n) (q v : Fin n → ℝ) (t : ℝ) :
    velPartial i (velOnlyConstraint h ν) q v t = partialDeriv i (fun v' ↦ h ν v' t) v := by
  simp only [velPartial_apply, velOnlyConstraint_apply]

/-- Četaev variation of a velocity-only constraint as a dot product with the velocity gradient. -/
theorem cetaevVar_velOnlyConstraint_eq_dotProduct
    (h : Fin κ → (Fin n → ℝ) → ℝ → ℝ) (ν : Fin κ) (q dq : ℝ → Fin n → ℝ) (t : ℝ) :
    cetaevVar (velOnlyConstraint h ν) q dq t =
      dotProduct (grad (fun v' ↦ h ν v' t) (deriv q t)) (dq t) := by
  simp only [cetaevVar_apply, velPartial_velOnlyConstraint, dotProduct, grad_apply]

/-- Isochronous total variation of a velocity-only constraint as a dot product with the velocity
gradient. -/
theorem totalVar_velOnlyConstraint_eq_dotProduct
    (h : Fin κ → (Fin n → ℝ) → ℝ → ℝ) (ν : Fin κ) (q dq ddq : ℝ → Fin n → ℝ) (t : ℝ) :
    totalVar (velOnlyConstraint h ν) q dq ddq t =
      dotProduct (grad (fun v' ↦ h ν v' t) (deriv q t)) (ddq t) := by
  simp only [totalVar_apply, posPartial_velOnlyConstraint_eq_zero, zero_mul,
    Finset.sum_const_zero, zero_add, velPartial_velOnlyConstraint, dotProduct, grad_apply]

/-- Lagrangian derivative of a velocity-only constraint reduces to the time derivative of the
velocity partial derivative:
$\mathcal{D}_i(h_\nu)(q)(t) = \frac{d}{dt}\bigl(\partial_{v_i} h_\nu(\dot{q}(t), t)\bigr)$. -/
theorem lagrangianDeriv_velOnlyConstraint_eq_deriv
    (h : Fin κ → (Fin n → ℝ) → ℝ → ℝ) (ν : Fin κ) (i : Fin n) (q : ℝ → Fin n → ℝ) (t : ℝ) :
    lagrangianDeriv i (velOnlyConstraint h ν) q t =
      deriv (fun s ↦ partialDeriv i (fun v' ↦ h ν v' s) (deriv q s)) t := by
  simp only [lagrangianDeriv_apply, posPartial_velOnlyConstraint_eq_zero, sub_zero,
    velPartial_velOnlyConstraint]

private lemma contDiffAt_velOnlyConstraint
    {h : Fin κ → (Fin n → ℝ) → ℝ → ℝ} {ν : Fin κ} {q v : Fin n → ℝ} {t : ℝ}
    (hh : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ h ν p.1 p.2) (v, t)) :
    ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ velOnlyConstraint h ν p.1 p.2.1 p.2.2)
      (q, v, t) :=
  hh.comp (q, v, t) contDiff_snd.contDiffAt

/-- Fundamental transpositional rule specialized to velocity-only constraints. -/
theorem transpositionalRule_velOnlyConstraint
    (h : Fin κ → (Fin n → ℝ) → ℝ → ℝ) (ν : Fin κ)
    {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hh : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ h ν p.1 p.2) (deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) :
    dotProduct (grad (fun v' ↦ h ν v' t) (deriv q t)) (ddq t) -
        deriv (fun s ↦ dotProduct (grad (fun v' ↦ h ν v' s) (deriv q s)) (dq s)) t =
      ∑ i : Fin n, partialDeriv i (fun v' ↦ h ν v' t) (deriv q t) *
        (ddq t i - deriv (fun s ↦ dq s i) t) -
      ∑ i : Fin n, deriv (fun s ↦ partialDeriv i (fun v' ↦ h ν v' s) (deriv q s)) t * dq t i := by
  have hcet : (fun s ↦ dotProduct (grad (fun v' ↦ h ν v' s) (deriv q s)) (dq s)) =
      fun s ↦ cetaevVar (velOnlyConstraint h ν) q dq s :=
    funext fun s ↦ (cetaevVar_velOnlyConstraint_eq_dotProduct h ν q dq s).symm
  rw [← totalVar_velOnlyConstraint_eq_dotProduct h ν q dq ddq t, hcet,
    transpositionalRule (contDiffAt_velOnlyConstraint hh) hq hdq_q hdq]
  simp only [velPartial_velOnlyConstraint, lagrangianDeriv_velOnlyConstraint_eq_deriv]

/-- Orthogonal complement characterization of Lagrange multipliers for velocity-only constraints:
$\frac{d}{dt}\bigl(\partial_{v_i} h_\nu(\dot{q}(t), t)\bigr) = \sum_\mu \varrho_\mu \partial_{v_i}
h_\mu(\dot{q}(t), t)$ if and only if
$\sum_i \frac{d}{dt}\bigl(\partial_{v_i} h_\nu(\dot{q}(t), t)\bigr)\,\delta q_i = 0$
for every Četaev virtual displacement $\delta q$. -/
theorem forall_cetaev_velOnlyConstraint_iff_deriv_velPartial_eq_sum
    (h : Fin κ → (Fin n → ℝ) → ℝ → ℝ) (q : ℝ → Fin n → ℝ) (t : ℝ) (ν : Fin κ) :
    (∀ dq : Fin n → ℝ,
      (∀ μ : Fin κ, ∑ i : Fin n, partialDeriv i (fun v' ↦ h μ v' t) (deriv q t) * dq i = 0) →
        ∑ i : Fin n,
          deriv (fun s ↦ partialDeriv i (fun v' ↦ h ν v' s) (deriv q s)) t * dq i = 0) ↔
    ∃ ϱ : Fin κ → ℝ, ∀ i : Fin n,
      deriv (fun s ↦ partialDeriv i (fun v' ↦ h ν v' s) (deriv q s)) t =
        ∑ μ : Fin κ, ϱ μ * partialDeriv i (fun v' ↦ h μ v' t) (deriv q t) := by
  simpa only [velPartial_velOnlyConstraint, lagrangianDeriv_velOnlyConstraint_eq_deriv] using
    forall_cetaev_sum_lagrangianDeriv_eq_zero_iff_exists_multipliers
      (velOnlyConstraint h) q t ν

/-- If every Četaev virtual displacement `w` at `t` extends to a variation `(dq, ddq)` with
`dq t = w` satisfying $(A)$ on a neighborhood of `t`, $(B)$ at `t`, and Lagrange commutation
$(C_0)$ at `t`, then $\frac{d}{dt}\bigl(\partial_{v_i} h_\nu(\dot{q}(t), t)\bigr)$ is a linear
combination of the velocity gradients $\partial_{v_i} h_\mu(\dot{q}(t), t)$. -/
theorem deriv_velPartial_eq_sum_of_cetaev_totalVar_commutation
    (h : Fin κ → (Fin n → ℝ) → ℝ → ℝ) (q : ℝ → Fin n → ℝ) (t : ℝ) (ν : Fin κ)
    (hh : ∀ μ : Fin κ,
      ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ h μ p.1 p.2) (deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hcomm_all : ∀ w : Fin n → ℝ,
      (∀ μ : Fin κ, ∑ i : Fin n, partialDeriv i (fun v' ↦ h μ v' t) (deriv q t) * w i = 0) →
      ∃ dq ddq : ℝ → Fin n → ℝ, dq t = w ∧ DifferentiableAt ℝ dq t ∧
        (∀ᶠ s in 𝓝 t, SatisfiesCetaev (velOnlyConstraint h) q dq s) ∧
        SatisfiesTotalVar (velOnlyConstraint h) q dq ddq t ∧
        SatisfiesCommutation dq ddq t) :
    ∃ ϱ : Fin κ → ℝ, ∀ i : Fin n,
      deriv (fun s ↦ partialDeriv i (fun v' ↦ h ν v' s) (deriv q s)) t =
        ∑ μ : Fin κ, ϱ μ * partialDeriv i (fun v' ↦ h μ v' t) (deriv q t) := by
  rw [← forall_cetaev_velOnlyConstraint_iff_deriv_velPartial_eq_sum]
  intro w hw
  obtain ⟨dq, ddq, rfl, hdq, hcet, htot, hcomm⟩ := hcomm_all w hw
  have hmat := lagrangianDerivMatrix_mulVec_eq_zero_of_commutation
    (fun μ ↦ contDiffAt_velOnlyConstraint (hh μ)) hq hdq_q hdq hcet htot hcomm
  have hν := congrFun hmat ν
  simpa only [Matrix.mulVec, dotProduct, lagrangianDerivMatrix_apply,
    lagrangianDeriv_velOnlyConstraint_eq_deriv, Pi.zero_apply] using hν

/-- Conversely, when $\frac{d}{dt}\bigl(\partial_{v_i} h_\nu(\dot{q}(t), t)\bigr) =
\sum_\mu \varrho_{\nu\mu} \partial_{v_i} h_\mu(\dot{q}(t), t)$, under $(A)$ on a neighborhood of
`t` and $(B)$ at `t`, the commutation error `ddq t - deriv dq t` lies in `cetaevSubspace`. -/
theorem commutationError_mem_cetaevSubspace_velOnlyConstraint
    (h : Fin κ → (Fin n → ℝ) → ℝ → ℝ) {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hh : ∀ μ : Fin κ,
      ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ h μ p.1 p.2) (deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev (velOnlyConstraint h) q dq s)
    (htot : SatisfiesTotalVar (velOnlyConstraint h) q dq ddq t)
    (hmult : ∃ ϱ : Fin κ → Fin κ → ℝ, ∀ ν : Fin κ, ∀ i : Fin n,
      deriv (fun s ↦ partialDeriv i (fun v' ↦ h ν v' s) (deriv q s)) t =
        ∑ μ : Fin κ, ϱ ν μ * partialDeriv i (fun v' ↦ h μ v' t) (deriv q t)) :
    ddq t - deriv dq t ∈ cetaevSubspace (velOnlyConstraint h) (q t) (deriv q t) t := by
  obtain ⟨ϱ, hϱ⟩ := hmult
  refine commutationError_mem_cetaevSubspace
    (fun μ ↦ contDiffAt_velOnlyConstraint (hh μ)) hq hdq_q hdq hcetaev htot ?_
  ext ν
  simp only [Matrix.mulVec, dotProduct, lagrangianDerivMatrix_apply,
    lagrangianDeriv_velOnlyConstraint_eq_deriv, Pi.zero_apply, hϱ ν, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  have hcet := (satisfiesCetaev_iff.mp hcetaev.self_of_nhds) μ
  rw [cetaevVar_apply] at hcet
  simp only [velPartial_velOnlyConstraint] at hcet
  have hmul : (∑ x : Fin n, ϱ ν μ * partialDeriv x (fun v' ↦ h μ v' t) (deriv q t) * dq t x) =
      ϱ ν μ * ∑ x : Fin n, partialDeriv x (fun v' ↦ h μ v' t) (deriv q t) * dq t x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  rw [hmul, hcet, mul_zero]

end VelOnlyConstraints

end PaperLib.Dynamics
