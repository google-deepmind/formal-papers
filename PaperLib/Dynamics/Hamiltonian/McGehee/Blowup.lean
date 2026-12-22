module

public import PaperLib.Dynamics.Hamiltonian.McGehee.Potential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# McGehee Polar Blow-Up and Total-Collision Manifold

This module develops McGehee's polar blow-up of total collision and the dynamics on the
total-collision manifold for the Newtonian $N$-body problem on an arbitrary real inner-product
space $E$:

- **Blown-up vector field, coordinates, and collision manifold**: McGehee's regularized vector
  field `Dynamics.mcgeheeVectorField`, the total-collision manifold predicate
  `Dynamics.IsOnCollisionManifold`, and the polar blow-up coordinate map `Dynamics.mcgeheeCoords`.
- **Blow-up ODE and rescaled energy relation**: derivation of the blown-up ODE, unit-sphere
  normalization, tangentiality, and rescaled energy identity along time-rescaled Newtonian
  trajectories (`Dynamics.mcgehee_blowup_ode`, `Dynamics.mcgehee_blowup_ode_q`).
- **Collision-manifold invariance and Lyapunov monotonicity**: global flow invariance of
  `Dynamics.IsOnCollisionManifold`, the Lyapunov radial-velocity derivative law
  $v'(\tau) = \frac{1}{2}\|u(\tau)\|_M^2$, and monotonicity of $v$ for positive masses
  (`Dynamics.isOnCollisionManifold_of_hasDerivAt`,
  `Dynamics.hasDerivAt_mcgehee_vel_of_isOnCollisionManifold`,
  `Dynamics.monotone_mcgehee_vel_of_isOnCollisionManifold`,
  `Dynamics.mcgehee_collisionManifold_invariance`).
- **Equilibrium classification and two-body examples**: exact characterization of
  collision-manifold equilibria via normalized central configurations
  (`Dynamics.mcgeheeVectorField_eq_zero_iff_of_isOnCollisionManifold`,
  `Dynamics.isOnCollisionManifold_and_mcgeheeVectorField_eq_zero_iff`), strict positivity of the
  equilibrium radial velocity for $N \ge 2$ positive masses, and explicit two-body examples on and
  off the total-collision manifold in nontrivial spaces.

## Main declarations

- `Dynamics.mcgeheeVectorField`, `Dynamics.IsOnCollisionManifold`, `Dynamics.mcgeheeCoords`:
  McGehee blown-up vector field, total-collision manifold, and polar blow-up coordinates.
- `Dynamics.mcgehee_blowup_ode`, `Dynamics.mcgehee_blowup_ode_q`: derivation of the McGehee polar
  blow-up ODE, sphere normalization, tangentiality, and rescaled energy identity.
- `Dynamics.isOnCollisionManifold_of_hasDerivAt`,
  `Dynamics.hasDerivAt_mcgehee_vel_of_isOnCollisionManifold`,
  `Dynamics.monotone_mcgehee_vel_of_isOnCollisionManifold`,
  `Dynamics.mcgehee_collisionManifold_invariance`: total-collision manifold invariance and Lyapunov
  monotonicity of the rescaled radial velocity.
- `Dynamics.mcgeheeVectorField_eq_zero_iff_of_isOnCollisionManifold`,
  `Dynamics.isOnCollisionManifold_and_mcgeheeVectorField_eq_zero_iff`,
  `Dynamics.IsCentralConfiguration.sqrt_two_mul_newtonianPotential_pos`: equilibrium classification
  on the total-collision manifold via central configurations.
- `Dynamics.exists_isOnCollisionManifold_and_eq_zero_fin_two`,
  `Dynamics.exists_not_isOnCollisionManifold_fin_two`: two-body existence examples of states on
  and off the total-collision manifold in nontrivial real inner-product spaces.

## References

* Alexei Tsygvintsev, *On some collinear configurations in the planar three-body problem*,
  arXiv:2211.02512 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

section McGeheeBlowup

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### McGehee polar blow-up and total-collision manifold -/

/-- McGehee's regularized polar blow-up vector field in $(r, s, v, u)$ coordinates on
$\mathbb{R} \times (\mathrm{Fin}\, N \to E) \times \mathbb{R} \times (\mathrm{Fin}\, N \to E)$,
under the time rescaling $dt = r^{3/2} d\tau$. -/
noncomputable def mcgeheeVectorField (m : Fin N → ℝ)
    (z : ℝ × (Fin N → E) × ℝ × (Fin N → E)) :
    ℝ × (Fin N → E) × ℝ × (Fin N → E) :=
  (z.1 * z.2.2.1, z.2.2.2,
    (1 / 2) * z.2.2.1 ^ 2 + massNormSq m z.2.2.2 - newtonianPotential m z.2.1,
    -((1 / 2) * z.2.2.1) • z.2.2.2 - massNormSq m z.2.2.2 • z.2.1 +
      sphericalNewtonianGrad m z.2.1)

/-- Definitional equality for `Dynamics.mcgeheeVectorField`. -/
lemma mcgeheeVectorField_def (m : Fin N → ℝ) (z : ℝ × (Fin N → E) × ℝ × (Fin N → E)) :
    mcgeheeVectorField m z =
      (z.1 * z.2.2.1, z.2.2.2,
        (1 / 2) * z.2.2.1 ^ 2 + massNormSq m z.2.2.2 - newtonianPotential m z.2.1,
        -((1 / 2) * z.2.2.1) • z.2.2.2 - massNormSq m z.2.2.2 • z.2.1 +
          sphericalNewtonianGrad m z.2.1) := by rfl

/-- Evaluation of `Dynamics.mcgeheeVectorField` on a coordinate tuple $(r, s, v, u)$. -/
@[simp, grind =]
lemma mcgeheeVectorField_apply (m : Fin N → ℝ) (r : ℝ) (s : Fin N → E) (v : ℝ) (u : Fin N → E) :
    mcgeheeVectorField m (r, s, v, u) =
      (r * v, u, (1 / 2) * v ^ 2 + massNormSq m u - newtonianPotential m s,
        -((1 / 2) * v) • u - massNormSq m u • s + sphericalNewtonianGrad m s) := by rfl

/-- McGehee's total-collision manifold $\Lambda$: the blown-up boundary $r = 0$ where $s$ is
collision-free with $\|s\|_M = 1$, $u$ is mass-orthogonal to $s$, and the zero-scale energy
relation $v^2 + \|u\|_M^2 = 2 U(s)$ holds. -/
def IsOnCollisionManifold (m : Fin N → ℝ) (z : ℝ × (Fin N → E) × ℝ × (Fin N → E)) : Prop :=
  z.1 = 0 ∧ IsCollisionFree z.2.1 ∧ massNorm m z.2.1 = 1 ∧
    massInner m z.2.1 z.2.2.2 = 0 ∧
    z.2.2.1 ^ 2 + massNormSq m z.2.2.2 = 2 * newtonianPotential m z.2.1

/-- Definitional equality for `Dynamics.IsOnCollisionManifold`. -/
lemma isOnCollisionManifold_def (m : Fin N → ℝ) (z : ℝ × (Fin N → E) × ℝ × (Fin N → E)) :
    IsOnCollisionManifold m z =
      (z.1 = 0 ∧ IsCollisionFree z.2.1 ∧ massNorm m z.2.1 = 1 ∧
        massInner m z.2.1 z.2.2.2 = 0 ∧
        z.2.2.1 ^ 2 + massNormSq m z.2.2.2 = 2 * newtonianPotential m z.2.1) := by rfl

/-- Unfolding characterization of `Dynamics.IsOnCollisionManifold`. -/
lemma isOnCollisionManifold_iff {m : Fin N → ℝ} {z : ℝ × (Fin N → E) × ℝ × (Fin N → E)} :
    IsOnCollisionManifold m z ↔
      z.1 = 0 ∧ IsCollisionFree z.2.1 ∧ massNorm m z.2.1 = 1 ∧
        massInner m z.2.1 z.2.2.2 = 0 ∧
        z.2.2.1 ^ 2 + massNormSq m z.2.2.2 = 2 * newtonianPotential m z.2.1 := by rfl

/-- Tuple characterization of `Dynamics.IsOnCollisionManifold` at $(r, s, v, u)$. -/
lemma isOnCollisionManifold_mk {m : Fin N → ℝ} {r : ℝ} {s : Fin N → E} {v : ℝ} {u : Fin N → E} :
    IsOnCollisionManifold m (r, s, v, u) ↔
      r = 0 ∧ IsCollisionFree s ∧ massNorm m s = 1 ∧ massInner m s u = 0 ∧
        v ^ 2 + massNormSq m u = 2 * newtonianPotential m s := by rfl

/-- McGehee polar blow-up coordinate map sending position-velocity state $(q, pv)$ to
$(r, s, v, u)$ with $r = \|q\|_M$, $s = r^{-1} q$, $v = r^{1/2} \langle s, pv \rangle_M =
r^{-1/2} \langle q, pv \rangle_M$, and $u = r^{1/2} pv - v s$. -/
noncomputable def mcgeheeCoords (m : Fin N → ℝ) (q pv : Fin N → E) :
    ℝ × (Fin N → E) × ℝ × (Fin N → E) :=
  let r := massNorm m q
  let s := r⁻¹ • q
  let v := r ^ (1 / 2 : ℝ) * massInner m s pv
  let u := r ^ (1 / 2 : ℝ) • pv - v • s
  (r, s, v, u)

/-- Definitional equality for `Dynamics.mcgeheeCoords`. -/
lemma mcgeheeCoords_def (m : Fin N → ℝ) (q pv : Fin N → E) :
    mcgeheeCoords m q pv =
      (massNorm m q, (massNorm m q)⁻¹ • q,
        (massNorm m q) ^ (1 / 2 : ℝ) * massInner m ((massNorm m q)⁻¹ • q) pv,
        (massNorm m q) ^ (1 / 2 : ℝ) • pv -
          ((massNorm m q) ^ (1 / 2 : ℝ) * massInner m ((massNorm m q)⁻¹ • q) pv) •
            ((massNorm m q)⁻¹ • q)) := by rfl

/-- Radial coordinate $r = \|q\|_M$ of `Dynamics.mcgeheeCoords`. -/
@[simp, grind =]
lemma mcgeheeCoords_fst (m : Fin N → ℝ) (q pv : Fin N → E) :
    (mcgeheeCoords m q pv).1 = massNorm m q := by rfl

/-- Normalized shape coordinate $s = r^{-1} q$ of `Dynamics.mcgeheeCoords`. -/
@[simp, grind =]
lemma mcgeheeCoords_snd_fst (m : Fin N → ℝ) (q pv : Fin N → E) :
    (mcgeheeCoords m q pv).2.1 = (massNorm m q)⁻¹ • q := by rfl

/-- Rescaled radial velocity coordinate $v = r^{1/2} \langle s, pv \rangle_M$ of
`Dynamics.mcgeheeCoords`. -/
@[simp, grind =]
lemma mcgeheeCoords_snd_snd_fst (m : Fin N → ℝ) (q pv : Fin N → E) :
    (mcgeheeCoords m q pv).2.2.1 =
      (massNorm m q) ^ (1 / 2 : ℝ) * massInner m ((massNorm m q)⁻¹ • q) pv := by rfl

/-- Rescaled tangential velocity coordinate $u = r^{1/2} pv - v s$ of `Dynamics.mcgeheeCoords`. -/
@[simp, grind =]
lemma mcgeheeCoords_snd_snd_snd (m : Fin N → ℝ) (q pv : Fin N → E) :
    (mcgeheeCoords m q pv).2.2.2 =
      (massNorm m q) ^ (1 / 2 : ℝ) • pv -
        ((massNorm m q) ^ (1 / 2 : ℝ) * massInner m ((massNorm m q)⁻¹ • q) pv) •
          ((massNorm m q)⁻¹ • q) := by rfl

/-- Equivalence of the two expressions $r^{1/2} \langle r^{-1} q, pv \rangle_M$ and
$r^{-1/2} \langle q, pv \rangle_M$ for McGehee's radial velocity away from total collision. -/
lemma rpow_half_mul_massInner_inv_smul {m : Fin N → ℝ} {q pv : Fin N → E}
    (hr : 0 < massNorm m q) :
    (massNorm m q) ^ (1 / 2 : ℝ) * massInner m ((massNorm m q)⁻¹ • q) pv =
      (massNorm m q) ^ (-(1 / 2 : ℝ)) * massInner m q pv := by
  set R := massNorm m q
  rw [massInner_smul_left, ← mul_assoc]
  congr 1
  rw [← Real.rpow_neg_one R, ← Real.rpow_add hr]
  norm_num

/-! #### Part (i): McGehee polar blow-up ODE and rescaled energy relation -/

private lemma hasDerivAt_rpow_half {r : ℝ → ℝ} {v τ : ℝ} (hr : 0 < r τ)
    (hdr : HasDerivAt r (r τ * v) τ) :
    HasDerivAt (fun t ↦ r t ^ (1 / 2 : ℝ)) ((1 / 2) * v * r τ ^ (1 / 2 : ℝ)) τ := by
  refine (hdr.rpow_const (Or.inl hr.ne')).congr_deriv ?_
  have hexp : r τ * r τ ^ ((1 / 2 : ℝ) - 1) = r τ ^ (1 / 2 : ℝ) := by
    calc r τ * r τ ^ ((1 / 2 : ℝ) - 1)
        = r τ ^ (1 : ℝ) * r τ ^ ((1 / 2 : ℝ) - 1) := by rw [Real.rpow_one]
      _ = r τ ^ ((1 : ℝ) + ((1 / 2 : ℝ) - 1)) := (Real.rpow_add hr _ _).symm
      _ = r τ ^ (1 / 2 : ℝ) := by norm_num
  calc r τ * v * (1 / 2 : ℝ) * r τ ^ ((1 / 2 : ℝ) - 1)
      = (1 / 2) * v * (r τ * r τ ^ ((1 / 2 : ℝ) - 1)) := by ring
    _ = (1 / 2) * v * r τ ^ (1 / 2 : ℝ) := by rw [hexp]

/-- **McGehee Polar Blow-Up Theorem, Part (i)** (sphere normalization, tangentiality, rescaled
energy relation, and blown-up ODE): away from collisions and total collision, a time-rescaled
Newtonian trajectory $q'(\tau) = r(\tau)^{3/2} pv(\tau)$,
$pv'(\tau) = r(\tau)^{3/2} \nabla_M U(q(\tau))$ transforms under McGehee polar coordinates into an
integral curve of `mcgeheeVectorField m` satisfying $\|s(\tau)\|_M = 1$,
$\langle s(\tau), u(\tau) \rangle_M = 0$, and
$v(\tau)^2 + \|u(\tau)\|_M^2 - 2 U(s(\tau)) = 2 r(\tau) H(q(\tau), pv(\tau))$. -/
theorem mcgehee_blowup_ode (m : Fin N → ℝ) {q pv : ℝ → Fin N → E} {τ : ℝ}
    (hq : IsCollisionFree (q τ)) (hr : 0 < massNorm m (q τ))
    (hdq : HasDerivAt q ((massNorm m (q τ) ^ (3 / 2 : ℝ)) • pv τ) τ)
    (hdpv : HasDerivAt pv ((massNorm m (q τ) ^ (3 / 2 : ℝ)) • newtonianGrad m (q τ)) τ) :
    let r : ℝ → ℝ := fun t ↦ massNorm m (q t)
    let s : ℝ → Fin N → E := fun t ↦ (r t)⁻¹ • q t
    let v : ℝ → ℝ := fun t ↦ (r t) ^ (1 / 2 : ℝ) * massInner m (s t) (pv t)
    let u : ℝ → Fin N → E := fun t ↦ (r t) ^ (1 / 2 : ℝ) • pv t - v t • s t
    massNorm m (s τ) = 1 ∧
      massInner m (s τ) (u τ) = 0 ∧
      v τ ^ 2 + massNormSq m (u τ) - 2 * newtonianPotential m (s τ) =
        2 * r τ * newtonianEnergy m (q τ) (pv τ) ∧
      HasDerivAt (fun t ↦ (r t, s t, v t, u t))
        (mcgeheeVectorField m (r τ, s τ, v τ, u τ)) τ := by
  intro r s v u
  have hr' : 0 < r τ := hr
  have hR_ne : r τ ≠ 0 := hr'.ne'
  have hR_inv_pos : 0 < (r τ)⁻¹ := inv_pos.mpr hr'
  have hq_eq_rs : q τ = r τ • s τ := by simp [s, smul_smul, mul_inv_cancel₀ hR_ne]
  have hs_cf : IsCollisionFree (s τ) := hq.smul hR_inv_pos.ne'
  -- 1. Sphere normalization: `massNorm m (s τ) = 1`
  have hs_norm : massNorm m (s τ) = 1 := by
    dsimp only [s]
    rw [massNorm_smul, abs_of_pos hR_inv_pos]
    exact inv_mul_cancel₀ hR_ne
  have hs_normSq : massNormSq m (s τ) = 1 := massNormSq_eq_one_of_massNorm_eq_one hs_norm
  -- 2. Tangentiality: `massInner m (s τ) (u τ) = 0`
  have hsu : massInner m (s τ) (u τ) = 0 := by
    dsimp only [u, v]
    rw [massInner_sub_right, massInner_smul_right, massInner_smul_right, ← massNormSq_def,
      hs_normSq, mul_one, sub_self]
  -- Useful rpow identities at `r τ > 0`
  have hrpow_sq : (r τ ^ (1 / 2 : ℝ)) ^ 2 = r τ := by
    rw [sq, ← Real.rpow_add hr']; norm_num
  have hrpow_inv_32 : (r τ)⁻¹ * r τ ^ (3 / 2 : ℝ) = r τ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hr']; norm_num
  have hrpow_12_32 : r τ ^ (1 / 2 : ℝ) * r τ ^ (3 / 2 : ℝ) = r τ ^ 2 := by
    calc r τ ^ (1 / 2 : ℝ) * r τ ^ (3 / 2 : ℝ)
        = r τ ^ ((1 / 2 : ℝ) + (3 / 2 : ℝ)) := (Real.rpow_add hr' _ _).symm
      _ = r τ ^ (2 : ℝ) := by norm_num
      _ = r τ ^ 2 := Real.rpow_two (r τ)
  have h12_32_cancel : r τ ^ (1 / 2 : ℝ) * (r τ ^ (3 / 2 : ℝ) * (r τ ^ 2)⁻¹) = 1 := by
    rw [← mul_assoc, hrpow_12_32, mul_inv_cancel₀ (pow_ne_zero 2 hR_ne)]
  -- 3. Rescaled energy relation
  have hpv_decomp : r τ ^ (1 / 2 : ℝ) • pv τ = u τ + v τ • s τ := by simp [u]
  have henergy : v τ ^ 2 + massNormSq m (u τ) - 2 * newtonianPotential m (s τ) =
      2 * r τ * newtonianEnergy m (q τ) (pv τ) := by
    have hkin : v τ ^ 2 + massNormSq m (u τ) = r τ * massNormSq m (pv τ) := by
      have h1 : massNormSq m (r τ ^ (1 / 2 : ℝ) • pv τ) = r τ * massNormSq m (pv τ) := by
        rw [massNormSq_smul, hrpow_sq]
      rw [hpv_decomp, massNormSq_add, massInner_smul_right, massInner_comm m (u τ) (s τ), hsu,
        massNormSq_smul, hs_normSq] at h1
      linarith
    have hpot : newtonianPotential m (s τ) = r τ * newtonianPotential m (q τ) := by
      dsimp only [s]
      rw [newtonianPotential_smul hR_inv_pos, inv_inv]
    rw [hkin, hpot, newtonianEnergy_def]
    ring
  -- 4a. Derivative of `r`: `r' = r * v`
  have hdr_raw : HasDerivAt r ((r τ)⁻¹ * massInner m (q τ) ((r τ ^ (3 / 2 : ℝ)) • pv τ)) τ :=
    hasDerivAt_massNorm m hr hdq
  have hdr : HasDerivAt r (r τ * v τ) τ := by
    refine hdr_raw.congr_deriv ?_
    rw [hq_eq_rs, massInner_smul_left, massInner_smul_right]
    dsimp only [v]
    calc (r τ)⁻¹ * (r τ * (r τ ^ (3 / 2 : ℝ) * massInner m (s τ) (pv τ)))
        = r τ * (((r τ)⁻¹ * r τ ^ (3 / 2 : ℝ)) * massInner m (s τ) (pv τ)) := by ring
      _ = r τ * (r τ ^ (1 / 2 : ℝ) * massInner m (s τ) (pv τ)) := by rw [hrpow_inv_32]
  -- 4b. Derivative of `s`: `s' = u`
  have hdq' : HasDerivAt q ((r τ ^ (3 / 2 : ℝ)) • pv τ) τ := hdq
  have hdpv' : HasDerivAt pv ((r τ ^ (3 / 2 : ℝ)) • newtonianGrad m (q τ)) τ := hdpv
  have hds : HasDerivAt s (u τ) τ := by
    have hd_inv : HasDerivAt (fun t ↦ (r t)⁻¹) (-((r τ)⁻¹ * v τ)) τ := by
      refine (hdr.inv hR_ne).congr_deriv ?_
      field_simp [hR_ne]
    refine (hd_inv.smul hdq').congr_deriv ?_
    rw [hq_eq_rs, smul_smul, smul_smul, hrpow_inv_32]
    have hcancel : -((r τ)⁻¹ * v τ) * r τ = -v τ := by field_simp [hR_ne]
    rw [hcancel]
    dsimp only [u]
    module
  -- 4c. Derivative of `v`: `v' = (1 / 2) * v ^ 2 + massNormSq m u - newtonianPotential m s`
  have hdr_half : HasDerivAt (fun t ↦ r t ^ (1 / 2 : ℝ)) ((1 / 2) * v τ * r τ ^ (1 / 2 : ℝ)) τ :=
    hasDerivAt_rpow_half hr' hdr
  have hgrad_scale : newtonianGrad m (q τ) = (r τ ^ 2)⁻¹ • newtonianGrad m (s τ) := by
    rw [hq_eq_rs, newtonianGrad_smul hr']
  have hdv :
      HasDerivAt v ((1 / 2) * v τ ^ 2 + massNormSq m (u τ) - newtonianPotential m (s τ)) τ := by
    have hinner_spv := hasDerivAt_massInner m hds hdpv'
    refine (hdr_half.mul hinner_spv).congr_deriv ?_
    have hterm_u : r τ ^ (1 / 2 : ℝ) * massInner m (u τ) (pv τ) = massNormSq m (u τ) := by
      rw [← massInner_smul_right, hpv_decomp, massInner_add_right, ← massNormSq_def,
        massInner_smul_right, massInner_comm m (u τ) (s τ), hsu, mul_zero, add_zero]
    have hterm_grad :
        r τ ^ (1 / 2 : ℝ) * massInner m (s τ) ((r τ ^ (3 / 2 : ℝ)) • newtonianGrad m (q τ)) =
          -newtonianPotential m (s τ) := by
      rw [hgrad_scale, smul_smul, massInner_smul_right, massInner_comm,
        massInner_newtonianGrad_self m hs_cf]
      linear_combination h12_32_cancel * (-newtonianPotential m (s τ))
    have hv_def : (1 / 2) * v τ * r τ ^ (1 / 2 : ℝ) * massInner m (s τ) (pv τ) =
        (1 / 2) * v τ ^ 2 := by
      dsimp only [v]
      ring
    linear_combination hv_def + hterm_u + hterm_grad
  -- 4d. Derivative of `u`: `u' = -((1/2)*v) • u - massNormSq m u • s + sphericalNewtonianGrad m s`
  have hdu : HasDerivAt u
      (-((1 / 2) * v τ) • u τ - massNormSq m (u τ) • s τ + sphericalNewtonianGrad m (s τ)) τ := by
    refine ((hdr_half.smul hdpv').sub (hdv.smul hds)).congr_deriv ?_
    have hpv_term : r τ ^ (1 / 2 : ℝ) • (r τ ^ (3 / 2 : ℝ) • newtonianGrad m (q τ)) =
        newtonianGrad m (s τ) := by
      rw [hgrad_scale, smul_smul, smul_smul, hrpow_12_32,
        mul_inv_cancel₀ (pow_ne_zero 2 hR_ne), one_smul]
    have hhalf_term : ((1 / 2) * v τ * r τ ^ (1 / 2 : ℝ)) • pv τ =
        ((1 / 2) * v τ) • (u τ + v τ • s τ) := by
      rw [mul_smul, hpv_decomp]
    rw [hpv_term, hhalf_term, sphericalNewtonianGrad_def]
    module
  exact ⟨hs_norm, hsu, henergy, hdr.prodMk (hds.prodMk (hdv.prodMk hdu))⟩

/-- Variant of `mcgehee_blowup_ode` writing the radial velocity directly as
$v(t) = r(t)^{-1/2} \langle q(t), pv(t) \rangle_M$. -/
theorem mcgehee_blowup_ode_q (m : Fin N → ℝ) {q pv : ℝ → Fin N → E} {τ : ℝ}
    (hq : IsCollisionFree (q τ)) (hr : 0 < massNorm m (q τ))
    (hdq : HasDerivAt q ((massNorm m (q τ) ^ (3 / 2 : ℝ)) • pv τ) τ)
    (hdpv : HasDerivAt pv ((massNorm m (q τ) ^ (3 / 2 : ℝ)) • newtonianGrad m (q τ)) τ) :
    let r : ℝ → ℝ := fun t ↦ massNorm m (q t)
    let s : ℝ → Fin N → E := fun t ↦ (r t)⁻¹ • q t
    let v : ℝ → ℝ := fun t ↦ (r t) ^ (-(1 / 2 : ℝ)) * massInner m (q t) (pv t)
    let u : ℝ → Fin N → E := fun t ↦ (r t) ^ (1 / 2 : ℝ) • pv t - v t • s t
    massNorm m (s τ) = 1 ∧
      massInner m (s τ) (u τ) = 0 ∧
      v τ ^ 2 + massNormSq m (u τ) - 2 * newtonianPotential m (s τ) =
        2 * r τ * newtonianEnergy m (q τ) (pv τ) ∧
      HasDerivAt (fun t ↦ (r t, s t, v t, u t))
        (mcgeheeVectorField m (r τ, s τ, v τ, u τ)) τ := by
  intro r s v u
  obtain ⟨hs_norm, hsu, henergy, hderiv⟩ := mcgehee_blowup_ode m hq hr hdq hdpv
  let v₁ : ℝ → ℝ := fun t ↦ (r t) ^ (1 / 2 : ℝ) * massInner m (s t) (pv t)
  let u₁ : ℝ → Fin N → E := fun t ↦ (r t) ^ (1 / 2 : ℝ) • pv t - v₁ t • s t
  change massInner m (s τ) (u₁ τ) = 0 at hsu
  change v₁ τ ^ 2 + massNormSq m (u₁ τ) - 2 * newtonianPotential m (s τ) =
    2 * r τ * newtonianEnergy m (q τ) (pv τ) at henergy
  change HasDerivAt (fun t ↦ (r t, s t, v₁ t, u₁ t))
    (mcgeheeVectorField m (r τ, s τ, v₁ τ, u₁ τ)) τ at hderiv
  have hv_tau : v₁ τ = v τ := rpow_half_mul_massInner_inv_smul hr
  have hu_tau : u₁ τ = u τ := by dsimp only [u₁, u]; rw [hv_tau]
  have hr_cont : ContinuousAt r τ := (hasDerivAt_massNorm m hr hdq).continuousAt
  have hr_pos_ev : ∀ᶠ t in nhds τ, 0 < r t :=
    hr_cont.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds hr)
  have hev : (fun t ↦ (r t, s t, v t, u t)) =ᶠ[nhds τ] fun t ↦ (r t, s t, v₁ t, u₁ t) := by
    filter_upwards [hr_pos_ev] with t ht
    have hvt : v t = v₁ t := (rpow_half_mul_massInner_inv_smul ht).symm
    have hut : u t = u₁ t := by dsimp only [u, u₁]; rw [hvt]
    rw [hvt, hut]
  rw [hu_tau] at hsu
  rw [hv_tau, hu_tau] at henergy hderiv
  exact ⟨hs_norm, hsu, henergy, hderiv.congr_of_eventuallyEq hev⟩

/-! #### Part (ii): Total-collision manifold invariance and Lyapunov monotonicity -/

private lemma eq_zero_of_hasDerivAt_abs_le_nonneg {S S' K : ℝ → ℝ}
    (hS0 : S 0 = 0) (hS_nn : ∀ t, 0 ≤ S t) (hK : Continuous K)
    (hd : ∀ t, HasDerivAt S (S' t) t) (hb : ∀ t, |S' t| ≤ K t * S t)
    {T : ℝ} (hT : 0 ≤ T) : S T = 0 := by
  obtain ⟨M', hM'⟩ := isCompact_Icc.bddAbove_image (K := Set.Icc 0 T) hK.continuousOn
  let M : ℝ := max M' 0
  have hM_bound : ∀ t ∈ Set.Icc 0 T, K t ≤ M := fun t ht ↦
    (hM' (Set.mem_image_of_mem K ht)).trans (le_max_left _ _)
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-M * t) * S t
  have hφ_deriv : ∀ t, HasDerivAt φ (Real.exp (-M * t) * (S' t - M * S t)) t := by
    intro t
    have hexp : HasDerivAt (fun s ↦ Real.exp (-M * s)) (-M * Real.exp (-M * t)) t := by
      refine ((Real.hasDerivAt_exp (-M * t)).comp t
        ((hasDerivAt_id t).const_mul (-M))).congr_deriv ?_
      ring
    refine (hexp.mul (hd t)).congr_deriv ?_
    ring
  have hanti : AntitoneOn φ (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hφ_deriv t).deriv]
    have ht_mem : t ∈ Set.Icc 0 T := interior_subset ht
    have hle1 : S' t ≤ K t * S t := (le_abs_self _).trans (hb t)
    have hle2 : K t * S t ≤ M * S t :=
      mul_le_mul_of_nonneg_right (hM_bound t ht_mem) (hS_nn t)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hφT_le : φ T ≤ 0 := by
    have := hanti (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
    simpa [φ, hS0] using this
  have hφT_ge : 0 ≤ φ T := mul_nonneg (Real.exp_pos _).le (hS_nn T)
  have hφT_eq : Real.exp (-M * T) * S T = 0 := le_antisymm hφT_le hφT_ge
  exact (mul_eq_zero.mp hφT_eq).resolve_left (Real.exp_pos _).ne'

private lemma eq_zero_of_hasDerivAt_abs_le {S S' K : ℝ → ℝ}
    (hS0 : S 0 = 0) (hS_nn : ∀ t, 0 ≤ S t) (hK : Continuous K)
    (hd : ∀ t, HasDerivAt S (S' t) t) (hb : ∀ t, |S' t| ≤ K t * S t) (T : ℝ) :
    S T = 0 := by
  rcases le_total 0 T with hT | hT
  · exact eq_zero_of_hasDerivAt_abs_le_nonneg hS0 hS_nn hK hd hb hT
  · have hd_neg : ∀ t, HasDerivAt (fun s ↦ S (-s)) (-S' (-t)) t := fun t ↦
      ((hd (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
    have h := eq_zero_of_hasDerivAt_abs_le_nonneg (S := fun s ↦ S (-s))
      (S' := fun s ↦ -S' (-s)) (K := fun s ↦ K (-s))
      (by simpa using hS0) (fun t ↦ hS_nn (-t)) (hK.comp continuous_neg)
      hd_neg (fun t ↦ by simpa [abs_neg] using hb (-t)) (neg_nonneg.mpr hT)
    simpa using h

private lemma hasDerivAt_fst_of_prod {α β : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] {f : ℝ → α × β} {f' : α × β} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ (f s).1) f'.1 t :=
  (ContinuousLinearMap.fst ℝ α β).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_snd_of_prod {α β : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] {f : ℝ → α × β} {f' : α × β} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ (f s).2) f'.2 t :=
  (ContinuousLinearMap.snd ℝ α β).hasFDerivAt.comp_hasDerivAt t hf

/-- **Invariance of the total-collision manifold**: any global collision-free integral curve of
`mcgeheeVectorField m` starting on `IsOnCollisionManifold m` at $\tau = 0$ remains on
`IsOnCollisionManifold m` for all $\tau \in \mathbb{R}$. -/
theorem isOnCollisionManifold_of_hasDerivAt (m : Fin N → ℝ)
    {z : ℝ → ℝ × (Fin N → E) × ℝ × (Fin N → E)}
    (hs : ∀ τ, IsCollisionFree (z τ).2.1)
    (hz : ∀ τ, HasDerivAt z (mcgeheeVectorField m (z τ)) τ)
    (hz0 : IsOnCollisionManifold m (z 0)) (τ : ℝ) :
    IsOnCollisionManifold m (z τ) := by
  let r : ℝ → ℝ := fun t ↦ (z t).1
  let s : ℝ → Fin N → E := fun t ↦ (z t).2.1
  let v : ℝ → ℝ := fun t ↦ (z t).2.2.1
  let u : ℝ → Fin N → E := fun t ↦ (z t).2.2.2
  have hdr : ∀ t, HasDerivAt r (r t * v t) t := fun t ↦ hasDerivAt_fst_of_prod (hz t)
  have hds : ∀ t, HasDerivAt s (u t) t := fun t ↦
    hasDerivAt_fst_of_prod (hasDerivAt_snd_of_prod (hz t))
  have hdv : ∀ t, HasDerivAt v
      ((1 / 2) * v t ^ 2 + massNormSq m (u t) - newtonianPotential m (s t)) t := fun t ↦
    hasDerivAt_fst_of_prod (hasDerivAt_snd_of_prod (hasDerivAt_snd_of_prod (hz t)))
  have hdu : ∀ t, HasDerivAt u
      (-((1 / 2) * v t) • u t - massNormSq m (u t) • s t + sphericalNewtonianGrad m (s t)) t :=
    fun t ↦ hasDerivAt_snd_of_prod (hasDerivAt_snd_of_prod (hasDerivAt_snd_of_prod (hz t)))
  have hv_cont : Continuous v := Differentiable.continuous fun t ↦ (hdv t).differentiableAt
  have hdU : ∀ t, HasDerivAt (fun x ↦ newtonianPotential m (s x))
      (massInner m (newtonianGrad m (s t)) (u t)) t := fun t ↦
    hasDerivAt_newtonianPotential_comp m (hs t) (hds t)
  have hU_cont : Continuous (fun t ↦ newtonianPotential m (s t)) :=
    Differentiable.continuous fun t ↦ (hdU t).differentiableAt
  have hdu_sq : ∀ t, HasDerivAt (fun x ↦ massNormSq m (u x))
      (2 * massInner m (u t)
        (-((1 / 2) * v t) • u t - massNormSq m (u t) • s t + sphericalNewtonianGrad m (s t))) t :=
    fun t ↦ hasDerivAt_massNormSq m (hdu t)
  have hu_sq_cont : Continuous (fun t ↦ massNormSq m (u t)) :=
    Differentiable.continuous fun t ↦ (hdu_sq t).differentiableAt
  obtain ⟨hr0, _, hs0_norm, hsu0, henergy0⟩ := hz0
  -- Step 1: `r τ = 0` from `(r^2)' = 2 v r^2` and `r 0 = 0`
  have hr_eq : r τ = 0 := by
    have hdr2 : ∀ t, HasDerivAt (fun x ↦ r x ^ 2) (2 * v t * r t ^ 2) t := fun t ↦ by
      refine ((hdr t).pow 2).congr_deriv ?_
      ring
    have hr2_0 : r 0 ^ 2 = 0 := by dsimp only [r]; rw [hr0, sq, zero_mul]
    have hK2 : Continuous fun t ↦ |2 * v t| := (continuous_const.mul hv_cont).abs
    have hS : r τ ^ 2 = 0 := eq_zero_of_hasDerivAt_abs_le
      hr2_0 (fun _ ↦ sq_nonneg _) hK2 hdr2
      (fun t ↦ by rw [abs_mul, abs_of_nonneg (sq_nonneg (r t))]) τ
    exact sq_eq_zero_iff.mp hS
  -- Step 2: `A = massNormSq m s - 1 = 0` and `B = massInner m s u = 0`
  let A : ℝ → ℝ := fun t ↦ massNormSq m (s t) - 1
  let B : ℝ → ℝ := fun t ↦ massInner m (s t) (u t)
  have hA0 : A 0 = 0 := by
    dsimp only [A, s]
    rw [massNormSq_eq_one_of_massNorm_eq_one hs0_norm, sub_self]
  have hB0 : B 0 = 0 := hsu0
  have hdA : ∀ t, HasDerivAt A (2 * B t) t := fun t ↦
    (hasDerivAt_massNormSq m (hds t)).sub_const 1
  have hdB : ∀ t, HasDerivAt B
      ((newtonianPotential m (s t) - massNormSq m (u t)) * A t - (1 / 2) * v t * B t) t := by
    intro t
    refine (hasDerivAt_massInner m (hds t) (hdu t)).congr_deriv ?_
    rw [sphericalNewtonianGrad_def, massInner_add_right, massInner_sub_right,
      massInner_smul_right, massInner_smul_right, massInner_add_right, massInner_smul_right,
      ← massNormSq_def, ← massNormSq_def, massInner_comm m (s t) (newtonianGrad m (s t)),
      massInner_newtonianGrad_self m (hs t)]
    dsimp only [A, B]
    ring
  have hAB_zero : ∀ t, A t ^ 2 + B t ^ 2 = 0 := by
    let coeff : ℝ → ℝ := fun t ↦ 2 + newtonianPotential m (s t) - massNormSq m (u t)
    have hK_cont : Continuous (fun t ↦ |coeff t| + |v t|) :=
      ((continuous_const.add hU_cont).sub hu_sq_cont).abs.add hv_cont.abs
    have hdAB : ∀ t, HasDerivAt (fun x ↦ A x ^ 2 + B x ^ 2)
        (2 * coeff t * A t * B t - v t * B t ^ 2) t := fun t ↦ by
      refine (((hdA t).pow 2).add ((hdB t).pow 2)).congr_deriv ?_
      dsimp only [coeff]
      ring
    refine eq_zero_of_hasDerivAt_abs_le (by simp [hA0, hB0])
      (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hK_cont hdAB ?_
    intro t
    have h2ab : |2 * A t * B t| ≤ A t ^ 2 + B t ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (A t + B t), sq_nonneg (A t - B t)]
    have hb2 : B t ^ 2 ≤ A t ^ 2 + B t ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    calc |2 * coeff t * A t * B t - v t * B t ^ 2|
        ≤ |2 * coeff t * A t * B t| + |v t * B t ^ 2| := abs_sub _ _
      _ = |coeff t| * |2 * A t * B t| + |v t| * B t ^ 2 := by
          rw [show 2 * coeff t * A t * B t = coeff t * (2 * A t * B t) by ring,
            abs_mul (coeff t), abs_mul (v t), abs_of_nonneg (sq_nonneg (B t))]
      _ ≤ |coeff t| * (A t ^ 2 + B t ^ 2) + |v t| * (A t ^ 2 + B t ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h2ab (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hb2 (abs_nonneg _))
      _ = (|coeff t| + |v t|) * (A t ^ 2 + B t ^ 2) := by ring
  have hA_eq : ∀ t, A t = 0 := fun t ↦
    sq_eq_zero_iff.mp (by nlinarith [hAB_zero t, sq_nonneg (A t), sq_nonneg (B t)])
  have hB_eq : ∀ t, B t = 0 := fun t ↦
    sq_eq_zero_iff.mp (by nlinarith [hAB_zero t, sq_nonneg (A t), sq_nonneg (B t)])
  have hs_norm : massNorm m (s τ) = 1 := by
    have hsq1 : massNormSq m (s τ) = 1 := sub_eq_zero.mp (hA_eq τ)
    rw [massNorm_def, hsq1, Real.sqrt_one]
  -- Step 3: `C = v^2 + massNormSq m u - 2 * U(s) = 0` from `C' = v * C` and `C 0 = 0`
  let C : ℝ → ℝ := fun t ↦ v t ^ 2 + massNormSq m (u t) - 2 * newtonianPotential m (s t)
  have hdC : ∀ t, HasDerivAt C (v t * C t) t := by
    intro t
    refine ((((hdv t).pow 2).add (hdu_sq t)).sub ((hdU t).const_mul 2)).congr_deriv ?_
    have hus : massInner m (u t) (s t) = 0 := by rw [massInner_comm]; exact hB_eq t
    rw [sphericalNewtonianGrad_def, massInner_add_right, massInner_sub_right,
      massInner_smul_right, massInner_smul_right, massInner_add_right, massInner_smul_right,
      ← massNormSq_def, hus, massInner_comm m (u t) (newtonianGrad m (s t))]
    dsimp only [C]
    ring
  have hdC2 : ∀ t, HasDerivAt (fun x ↦ C x ^ 2) (2 * v t * C t ^ 2) t := fun t ↦ by
    refine ((hdC t).pow 2).congr_deriv ?_
    ring
  have hC0 : C 0 ^ 2 = 0 := by
    have hc : C 0 = 0 := sub_eq_zero.mpr henergy0
    rw [hc, sq, zero_mul]
  have hK2 : Continuous fun t ↦ |2 * v t| := (continuous_const.mul hv_cont).abs
  have hC_tau : C τ = 0 := sq_eq_zero_iff.mp <| eq_zero_of_hasDerivAt_abs_le
    hC0 (fun _ ↦ sq_nonneg _) hK2 hdC2
    (fun t ↦ by rw [abs_mul, abs_of_nonneg (sq_nonneg (C t))]) τ
  exact ⟨hr_eq, hs τ, hs_norm, hB_eq τ, sub_eq_zero.mp hC_tau⟩

/-- On the total-collision manifold, the radial velocity satisfies the Lyapunov derivative law
$v'(\tau) = \frac{1}{2} \|u(\tau)\|_M^2$. -/
theorem hasDerivAt_mcgehee_vel_of_isOnCollisionManifold (m : Fin N → ℝ)
    {z : ℝ → ℝ × (Fin N → E) × ℝ × (Fin N → E)}
    (hs : ∀ τ, IsCollisionFree (z τ).2.1)
    (hz : ∀ τ, HasDerivAt z (mcgeheeVectorField m (z τ)) τ)
    (hz0 : IsOnCollisionManifold m (z 0)) (τ : ℝ) :
    HasDerivAt (fun t ↦ (z t).2.2.1) ((1 / 2) * massNormSq m (z τ).2.2.2) τ := by
  have hinv := isOnCollisionManifold_of_hasDerivAt m hs hz hz0 τ
  have hdv := hasDerivAt_fst_of_prod (hasDerivAt_snd_of_prod (hasDerivAt_snd_of_prod (hz τ)))
  refine hdv.congr_deriv ?_
  rw [mcgeheeVectorField_def]
  dsimp only
  linarith [hinv.2.2.2.2]

/-- **McGehee Lyapunov monotonicity**: for positive masses, the rescaled radial velocity $v$ is
monotone non-decreasing along every collision-free flow line on the total-collision manifold. -/
theorem monotone_mcgehee_vel_of_isOnCollisionManifold {m : Fin N → ℝ} (hm : ∀ a, 0 < m a)
    {z : ℝ → ℝ × (Fin N → E) × ℝ × (Fin N → E)}
    (hs : ∀ τ, IsCollisionFree (z τ).2.1)
    (hz : ∀ τ, HasDerivAt z (mcgeheeVectorField m (z τ)) τ)
    (hz0 : IsOnCollisionManifold m (z 0)) :
    Monotone (fun τ ↦ (z τ).2.2.1) := by
  have hdv : ∀ τ, HasDerivAt (fun t ↦ (z t).2.2.1) ((1 / 2) * massNormSq m (z τ).2.2.2) τ :=
    hasDerivAt_mcgehee_vel_of_isOnCollisionManifold m hs hz hz0
  refine monotone_of_deriv_nonneg (fun τ ↦ (hdv τ).differentiableAt) fun τ ↦ ?_
  rw [(hdv τ).deriv]
  exact mul_nonneg (by norm_num) (massNormSq_nonneg (fun a ↦ (hm a).le) _)

/-- **McGehee Polar Blow-Up Theorem, Part (ii)** (total-collision manifold invariance and
Lyapunov monotonicity): along any global collision-free flow line starting on
`IsOnCollisionManifold m` with positive masses, the state remains on `IsOnCollisionManifold m` for
all $\tau$, satisfies $v'(\tau) = \frac{1}{2} \|u(\tau)\|_M^2$, and has `Monotone v`. -/
theorem mcgehee_collisionManifold_invariance {m : Fin N → ℝ} (hm : ∀ a, 0 < m a)
    {z : ℝ → ℝ × (Fin N → E) × ℝ × (Fin N → E)}
    (hs : ∀ τ, IsCollisionFree (z τ).2.1)
    (hz : ∀ τ, HasDerivAt z (mcgeheeVectorField m (z τ)) τ)
    (hz0 : IsOnCollisionManifold m (z 0)) :
    (∀ τ, IsOnCollisionManifold m (z τ)) ∧
      (∀ τ, HasDerivAt (fun t ↦ (z t).2.2.1) ((1 / 2) * massNormSq m (z τ).2.2.2) τ) ∧
      Monotone (fun τ ↦ (z τ).2.2.1) :=
  ⟨isOnCollisionManifold_of_hasDerivAt m hs hz hz0,
    hasDerivAt_mcgehee_vel_of_isOnCollisionManifold m hs hz hz0,
    monotone_mcgehee_vel_of_isOnCollisionManifold hm hs hz hz0⟩

/-! #### Part (iii): Equilibrium classification on the total-collision manifold -/

/-- **McGehee Polar Blow-Up Theorem, Part (iii)** (classification of rest points on the
total-collision manifold): a point $(r, s, v, u)$ on `IsOnCollisionManifold m` is an equilibrium of
`mcgeheeVectorField m` if and only if $r = 0$, $u = 0$, $s$ is a normalized central configuration,
and $v = \pm \sqrt{2 U(s)}$. -/
theorem mcgeheeVectorField_eq_zero_iff_of_isOnCollisionManifold {m : Fin N → ℝ}
    {r : ℝ} {s : Fin N → E} {v : ℝ} {u : Fin N → E}
    (hz : IsOnCollisionManifold m (r, s, v, u)) :
    mcgeheeVectorField m (r, s, v, u) = 0 ↔
      r = 0 ∧ u = 0 ∧ IsCentralConfiguration m s ∧
        (v = Real.sqrt (2 * newtonianPotential m s) ∨
          v = -Real.sqrt (2 * newtonianPotential m s)) := by
  rw [isOnCollisionManifold_mk] at hz
  obtain ⟨hr0, hs_cf, hs_norm, _, henergy⟩ := hz
  constructor
  · intro hvf
    simp only [mcgeheeVectorField_apply, Prod.mk_eq_zero] at hvf
    obtain ⟨_, hu0, _, hu_eq⟩ := hvf
    subst hu0
    simp only [massNormSq_zero, smul_zero, zero_smul, sub_zero, zero_add, add_zero] at hu_eq henergy
    have h2U_nn : 0 ≤ 2 * newtonianPotential m s := by linarith [sq_nonneg v]
    have hv_sq : v ^ 2 = Real.sqrt (2 * newtonianPotential m s) ^ 2 := by
      rw [Real.sq_sqrt h2U_nn, henergy]
    exact ⟨hr0, rfl, isCentralConfiguration_iff.mpr ⟨hs_cf, hs_norm, hu_eq⟩,
      sq_eq_sq_iff_eq_or_eq_neg.mp hv_sq⟩
  · rintro ⟨_, rfl, hcc, _⟩
    subst hr0
    simp only [massNormSq_zero, add_zero] at henergy
    simp only [mcgeheeVectorField_apply, zero_mul, massNormSq_zero, smul_zero, zero_smul,
      sub_zero, zero_add, hcc.sphericalNewtonianGrad_eq_zero, Prod.mk_eq_zero, true_and, and_true]
    linarith

/-- Unconditional characterization of collision-manifold equilibria for nonnegative masses:
$(r, s, v, u)$ lies on `IsOnCollisionManifold m` and vanishes under `mcgeheeVectorField m` if and
only if $r = 0$, $u = 0$, $s$ is a central configuration, and $v = \pm \sqrt{2 U(s)}$. -/
theorem isOnCollisionManifold_and_mcgeheeVectorField_eq_zero_iff {m : Fin N → ℝ}
    (hm : ∀ a, 0 ≤ m a) {r : ℝ} {s : Fin N → E} {v : ℝ} {u : Fin N → E} :
    IsOnCollisionManifold m (r, s, v, u) ∧ mcgeheeVectorField m (r, s, v, u) = 0 ↔
      r = 0 ∧ u = 0 ∧ IsCentralConfiguration m s ∧
        (v = Real.sqrt (2 * newtonianPotential m s) ∨
          v = -Real.sqrt (2 * newtonianPotential m s)) := by
  refine ⟨fun ⟨hz, hvf⟩ ↦ (mcgeheeVectorField_eq_zero_iff_of_isOnCollisionManifold hz).mp hvf, ?_⟩
  rintro ⟨rfl, rfl, hcc, hv⟩
  have h2U_nn : 0 ≤ 2 * newtonianPotential m s :=
    mul_nonneg zero_le_two (newtonianPotential_nonneg hm s)
  have hv_sq : v ^ 2 = 2 * newtonianPotential m s := by
    rcases hv with rfl | rfl
    · exact Real.sq_sqrt h2U_nn
    · rw [neg_sq, Real.sq_sqrt h2U_nn]
  have hz : IsOnCollisionManifold m (0, s, v, 0) := by
    rw [isOnCollisionManifold_mk]
    exact ⟨rfl, hcc.isCollisionFree, hcc.massNorm_eq_one, massInner_zero_right m s, by simp [hv_sq]⟩
  exact ⟨hz, (mcgeheeVectorField_eq_zero_iff_of_isOnCollisionManifold hz).mpr ⟨rfl, rfl, hcc, hv⟩⟩

/-- For $N \ge 2$ positive masses, every central configuration $s$ yields two strictly nonzero,
distinct equilibrium velocities $\pm \sqrt{2 U(s)}$ on the total-collision manifold. -/
theorem IsCentralConfiguration.sqrt_two_mul_newtonianPotential_pos {m : Fin N → ℝ}
    (hm : ∀ a, 0 < m a) (hN : 2 ≤ N) {s : Fin N → E} (hs : IsCentralConfiguration m s) :
    0 < Real.sqrt (2 * newtonianPotential m s) :=
  Real.sqrt_pos.mpr (mul_pos zero_lt_two (newtonianPotential_pos hm hN hs.isCollisionFree))

/-- Every nontrivial real inner-product space admits a positive-mass two-body equilibrium on the
McGehee total-collision manifold. -/
theorem exists_isOnCollisionManifold_and_eq_zero_fin_two [Nontrivial E] :
    ∃ (m : Fin 2 → ℝ) (z : ℝ × (Fin 2 → E) × ℝ × (Fin 2 → E)),
      (∀ a, 0 < m a) ∧ IsOnCollisionManifold m z ∧ mcgeheeVectorField m z = 0 := by
  obtain ⟨m, s, hm, hs⟩ := exists_isCentralConfiguration_fin_two (E := E)
  refine ⟨m, (0, s, Real.sqrt (2 * newtonianPotential m s), 0), hm, ?_⟩
  exact (isOnCollisionManifold_and_mcgeheeVectorField_eq_zero_iff (fun a ↦ (hm a).le)).mpr
    ⟨rfl, rfl, hs, Or.inl rfl⟩

/-- Every nontrivial real inner-product space admits a positive-mass two-body state not lying on
the McGehee total-collision manifold. -/
theorem exists_not_isOnCollisionManifold_fin_two [Nontrivial E] :
    ∃ (m : Fin 2 → ℝ) (z : ℝ × (Fin 2 → E) × ℝ × (Fin 2 → E)),
      (∀ a, 0 < m a) ∧ ¬ IsOnCollisionManifold m z := by
  obtain ⟨m, s, hm, _⟩ := exists_isCentralConfiguration_fin_two (E := E)
  exact ⟨m, (1, s, 0, 0), hm, fun h ↦ one_ne_zero h.1⟩

end McGeheeBlowup

end Dynamics
