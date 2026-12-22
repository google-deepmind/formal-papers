module

public import PaperLib.Dynamics.Hamiltonian.McGehee.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Newtonian Self-Potential, Gradients, Energy, and Central Configurations

This module develops the Newtonian self-potential calculus, mass-metric gradients, central
configurations, energy conservation, and Lagrange–Jacobi virial identities for the Newtonian
$N$-body problem on an arbitrary real inner-product space $E$:

- **Newtonian potential and gradients**: the Newtonian self-potential `Dynamics.newtonianPotential`,
  its mass-metric gradient `Dynamics.newtonianGrad`, the inertia-sphere projected gradient
  `Dynamics.sphericalNewtonianGrad`, total mechanical energy `Dynamics.newtonianEnergy`, and the
  central configuration predicate `Dynamics.IsCentralConfiguration`.
- **Homogeneity, Fréchet calculus, Euler identity, and conservation laws**: degree $-1$ and $-2$
  scaling laws (`Dynamics.newtonianPotential_smul`, `Dynamics.newtonianGrad_smul`), the Fréchet
  derivative `Dynamics.hasFDerivAt_newtonianPotential` away from collisions, Euler's homogeneity
  identity `Dynamics.massInner_newtonianGrad_self`, tangentiality on the unit inertia sphere
  `Dynamics.massInner_sphericalNewtonianGrad_self`, conservation of mechanical energy
  `Dynamics.newtonianEnergy_congr`, and the Lagrange–Jacobi virial identity
  `Dynamics.hasDerivAt_massInner_vel`.
- **Two-body witnesses**: strict positivity `Dynamics.newtonianPotential_pos` for $N \ge 2$
  positive masses, together with explicit symmetric central and asymmetric non-central two-body
  configurations on any nontrivial real inner-product space
  (`Dynamics.exists_isCentralConfiguration_fin_two`,
  `Dynamics.exists_not_isCentralConfiguration_fin_two`).

## Main declarations

- `Dynamics.newtonianPotential`, `Dynamics.newtonianPotential_pos`,
  `Dynamics.newtonianPotential_smul`: Newtonian self-potential, strict positivity for $N \ge 2$,
  and degree $-1$ homogeneity.
- `Dynamics.newtonianGrad`, `Dynamics.sphericalNewtonianGrad`, `Dynamics.newtonianGrad_smul`:
  mass-metric gradient, inertia-sphere projected gradient, and degree $-2$ homogeneity.
- `Dynamics.newtonianEnergy`, `Dynamics.IsCentralConfiguration`: mechanical energy and normalized
  central configuration predicate.
- `Dynamics.hasFDerivAt_newtonianPotential`, `Dynamics.fderiv_newtonianPotential_apply`,
  `Dynamics.hasDerivAt_newtonianPotential_comp`: Fréchet and curve derivatives of the Newtonian
  potential away from collisions.
- `Dynamics.massInner_newtonianGrad_self`, `Dynamics.massInner_sphericalNewtonianGrad_self`:
  Euler's homogeneity identity and tangentiality on the unit inertia sphere.
- `Dynamics.hasDerivAt_newtonianEnergy`, `Dynamics.newtonianEnergy_congr`,
  `Dynamics.hasDerivAt_massInner_vel`, `Dynamics.hasDerivAt_massInner_vel_eq_two_mul_energy_add`:
  energy conservation and the Lagrange–Jacobi virial identity.
- `Dynamics.exists_isCentralConfiguration_fin_two`,
  `Dynamics.exists_not_isCentralConfiguration_fin_two`: non-vacuity and non-tautology two-body
  witnesses on nontrivial real inner-product spaces.

## References

* Alexei Tsygvintsev, *On some collinear configurations in the planar three-body problem*,
  arXiv:2211.02512 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open scoped InnerProductSpace

/-! ### Newtonian potential, gradients, energy, and central configurations -/

section NewtonianPotential

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Newtonian self-potential $U(q) = \sum_{a < b} m_a m_b / \|q_a - q_b\|$. -/
noncomputable def newtonianPotential (m : Fin N → ℝ) (q : Fin N → E) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
    m p.1 * m p.2 / ‖q p.1 - q p.2‖

/-- Definitional equality for `Dynamics.newtonianPotential`. -/
lemma newtonianPotential_def (m : Fin N → ℝ) (q : Fin N → E) :
    newtonianPotential m q =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        m p.1 * m p.2 / ‖q p.1 - q p.2‖ := by rfl

/-- The Newtonian self-potential vanishes identically for the zero mass vector. -/
@[simp, grind =]
lemma newtonianPotential_zero_mass (q : Fin N → E) : newtonianPotential 0 q = 0 := by
  simp [newtonianPotential]

/-- The Newtonian self-potential is invariant under spatial inversion $q \mapsto -q$. -/
@[simp, grind =]
lemma newtonianPotential_neg (m : Fin N → ℝ) (q : Fin N → E) :
    newtonianPotential m (-q) = newtonianPotential m q := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hn : ‖(-q) p.1 - (-q) p.2‖ = ‖q p.1 - q p.2‖ := by
    rw [Pi.neg_apply, Pi.neg_apply, ← neg_sub (q p.2) (q p.1), sub_neg_eq_add, neg_add_eq_sub,
      norm_neg]
  rw [hn]

/-- Nonnegativity of `Dynamics.newtonianPotential` for nonnegative masses. -/
lemma newtonianPotential_nonneg {m : Fin N → ℝ} (hm : ∀ a, 0 ≤ m a) (q : Fin N → E) :
    0 ≤ newtonianPotential m q :=
  Finset.sum_nonneg fun p _ ↦ div_nonneg (mul_nonneg (hm p.1) (hm p.2)) (norm_nonneg _)

/-- Strict positivity of the Newtonian self-potential for $N \ge 2$ positive masses on any
collision-free configuration. -/
theorem newtonianPotential_pos {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) (hN : 2 ≤ N)
    {q : Fin N → E} (hq : IsCollisionFree q) :
    0 < newtonianPotential m q := by
  rw [newtonianPotential_def]
  refine Finset.sum_pos (fun p hp ↦ ?_) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact div_pos (mul_pos (hm p.1) (hm p.2)) (hq.norm_sub_pos (ne_of_lt hp))
  · refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [Fin.mk_lt_mk]

end NewtonianPotential

section NewtonianGrad

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mass-metric gradient $(\nabla_M U(q))_a = \sum_{b \ne a} (m_b / \|q_a - q_b\|^3)(q_b - q_a)$
of the Newtonian potential, i.e., the Newtonian gravitational acceleration of each body. -/
noncomputable def newtonianGrad (m : Fin N → ℝ) (q : Fin N → E) : Fin N → E :=
  fun a ↦ ∑ b ∈ Finset.univ.erase a, (m b / ‖q a - q b‖ ^ 3) • (q b - q a)

/-- Definitional equality for `Dynamics.newtonianGrad`. -/
lemma newtonianGrad_def (m : Fin N → ℝ) (q : Fin N → E) :
    newtonianGrad m q =
      fun a ↦ ∑ b ∈ Finset.univ.erase a, (m b / ‖q a - q b‖ ^ 3) • (q b - q a) := by rfl

/-- Componentwise evaluation of `Dynamics.newtonianGrad`. -/
@[simp, grind =]
lemma newtonianGrad_apply (m : Fin N → ℝ) (q : Fin N → E) (a : Fin N) :
    newtonianGrad m q a = ∑ b ∈ Finset.univ.erase a, (m b / ‖q a - q b‖ ^ 3) • (q b - q a) := by rfl

/-- The Newtonian mass-metric gradient vanishes identically for the zero mass vector. -/
@[simp, grind =]
lemma newtonianGrad_zero_mass (q : Fin N → E) : newtonianGrad 0 q = 0 := by
  ext a
  simp [newtonianGrad]

/-- The Newtonian mass-metric gradient is odd under spatial inversion $q \mapsto -q$. -/
@[simp, grind =]
lemma newtonianGrad_neg (m : Fin N → ℝ) (q : Fin N → E) :
    newtonianGrad m (-q) = -newtonianGrad m q := by
  ext a
  simp only [newtonianGrad_apply, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hnorm : ‖-q a - -q b‖ = ‖q a - q b‖ := by
    rw [← neg_sub (q b) (q a), sub_neg_eq_add, neg_add_eq_sub, norm_neg]
  have hvec : -q b - -q a = -(q b - q a) := by abel
  rw [hnorm, hvec, smul_neg]

/-- Spherical mass-metric gradient $\nabla_M(U|_S)(s) = \nabla_M U(s) + U(s) s$ tangential to the
unit inertia sphere $\|s\|_M = 1$. -/
noncomputable def sphericalNewtonianGrad (m : Fin N → ℝ) (s : Fin N → E) : Fin N → E :=
  newtonianGrad m s + newtonianPotential m s • s

/-- Definitional equality for `Dynamics.sphericalNewtonianGrad`. -/
lemma sphericalNewtonianGrad_def (m : Fin N → ℝ) (s : Fin N → E) :
    sphericalNewtonianGrad m s = newtonianGrad m s + newtonianPotential m s • s := by rfl

/-- Componentwise evaluation of `Dynamics.sphericalNewtonianGrad`. -/
@[simp, grind =]
lemma sphericalNewtonianGrad_apply (m : Fin N → ℝ) (s : Fin N → E) (a : Fin N) :
    sphericalNewtonianGrad m s a = newtonianGrad m s a + newtonianPotential m s • s a := by rfl

/-- The spherical Newtonian gradient vanishes identically for the zero mass vector. -/
@[simp, grind =]
lemma sphericalNewtonianGrad_zero_mass (s : Fin N → E) : sphericalNewtonianGrad 0 s = 0 := by
  simp [sphericalNewtonianGrad]

/-- The spherical Newtonian gradient is odd under spatial inversion $s \mapsto -s$. -/
@[simp, grind =]
lemma sphericalNewtonianGrad_neg (m : Fin N → ℝ) (s : Fin N → E) :
    sphericalNewtonianGrad m (-s) = -sphericalNewtonianGrad m s := by
  rw [sphericalNewtonianGrad, newtonianGrad_neg, newtonianPotential_neg, smul_neg,
    sphericalNewtonianGrad, neg_add]

/-- Degree $-1$ homogeneity of the Newtonian potential under positive dilations:
$U(r q) = r^{-1} U(q)$ for $r > 0$. -/
theorem newtonianPotential_smul {r : ℝ} (hr : 0 < r) (m : Fin N → ℝ) (q : Fin N → E) :
    newtonianPotential m (r • q) = r⁻¹ * newtonianPotential m q := by
  rw [newtonianPotential_def, newtonianPotential_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hnorm : ‖(r • q) p.1 - (r • q) p.2‖ = r * ‖q p.1 - q p.2‖ := by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
  rw [hnorm, div_mul_eq_div_div, inv_mul_eq_div, div_right_comm]

/-- Degree $-2$ homogeneity of the Newtonian mass-metric gradient under positive dilations:
$\nabla_M U(r q) = r^{-2} \nabla_M U(q)$ for $r > 0$. -/
theorem newtonianGrad_smul {r : ℝ} (hr : 0 < r) (m : Fin N → ℝ) (q : Fin N → E) :
    newtonianGrad m (r • q) = (r ^ 2)⁻¹ • newtonianGrad m q := by
  ext a
  simp only [newtonianGrad_apply, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hnorm : ‖r • q a - r • q b‖ = r * ‖q a - q b‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
  rw [hnorm, ← smul_sub r (q b) (q a), smul_smul, smul_smul]
  congr 1
  field_simp [hr.ne']

end NewtonianGrad

section EnergyAndCentralConfig

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mechanical energy $H(q, v) = \frac{1}{2} \|v\|_M^2 - U(q)$ of the Newtonian $N$-body problem
in position-velocity variables. -/
noncomputable def newtonianEnergy (m : Fin N → ℝ) (q v : Fin N → E) : ℝ :=
  (1 / 2) * massNormSq m v - newtonianPotential m q

/-- Definitional equality for `Dynamics.newtonianEnergy`. -/
lemma newtonianEnergy_def (m : Fin N → ℝ) (q v : Fin N → E) :
    newtonianEnergy m q v = (1 / 2) * massNormSq m v - newtonianPotential m q := by rfl

/-- At zero velocity, the Newtonian mechanical energy equals $-U(q)$. -/
@[simp, grind =]
lemma newtonianEnergy_zero_vel (m : Fin N → ℝ) (q : Fin N → E) :
    newtonianEnergy m q 0 = -newtonianPotential m q := by simp [newtonianEnergy]

/-- Algebraic Lagrange–Jacobi rewriting $\|v\|_M^2 - U(q) = 2 H(q, v) + U(q)$. -/
theorem massNormSq_sub_newtonianPotential (m : Fin N → ℝ) (q v : Fin N → E) :
    massNormSq m v - newtonianPotential m q =
      2 * newtonianEnergy m q v + newtonianPotential m q := by
  rw [newtonianEnergy_def]
  ring

/-- A configuration $s : \mathrm{Fin}\, N \to E$ is a normalized central configuration for mass
vector $m$ if it is collision-free, lies on the unit inertia sphere $\|s\|_M = 1$, and satisfies
$\nabla_M U(s) + U(s) s = 0$. -/
def IsCentralConfiguration (m : Fin N → ℝ) (s : Fin N → E) : Prop :=
  IsCollisionFree s ∧ massNorm m s = 1 ∧ sphericalNewtonianGrad m s = 0

/-- Definitional equality for `Dynamics.IsCentralConfiguration`. -/
lemma isCentralConfiguration_def (m : Fin N → ℝ) (s : Fin N → E) :
    IsCentralConfiguration m s =
      (IsCollisionFree s ∧ massNorm m s = 1 ∧ sphericalNewtonianGrad m s = 0) := by rfl

/-- Unfolding characterization of `Dynamics.IsCentralConfiguration`. -/
@[simp, grind =]
lemma isCentralConfiguration_iff {m : Fin N → ℝ} {s : Fin N → E} :
    IsCentralConfiguration m s ↔
      IsCollisionFree s ∧ massNorm m s = 1 ∧ sphericalNewtonianGrad m s = 0 := by rfl

/-- Every central configuration is collision-free. -/
lemma IsCentralConfiguration.isCollisionFree {m : Fin N → ℝ} {s : Fin N → E}
    (hs : IsCentralConfiguration m s) : IsCollisionFree s :=
  hs.1

/-- Every normalized central configuration has unit mass norm $\|s\|_M = 1$. -/
lemma IsCentralConfiguration.massNorm_eq_one {m : Fin N → ℝ} {s : Fin N → E}
    (hs : IsCentralConfiguration m s) : massNorm m s = 1 :=
  hs.2.1

/-- Every central configuration is a critical point of the potential on the unit inertia sphere. -/
lemma IsCentralConfiguration.sphericalNewtonianGrad_eq_zero {m : Fin N → ℝ} {s : Fin N → E}
    (hs : IsCentralConfiguration m s) : sphericalNewtonianGrad m s = 0 :=
  hs.2.2

/-- Eigenconfiguration equation $\nabla_M U(s) = -U(s) s$ for a central configuration. -/
lemma IsCentralConfiguration.newtonianGrad_eq {m : Fin N → ℝ} {s : Fin N → E}
    (hs : IsCentralConfiguration m s) :
    newtonianGrad m s = -(newtonianPotential m s • s) :=
  eq_neg_of_add_eq_zero_left hs.sphericalNewtonianGrad_eq_zero

/-- Spatial inversion $s \mapsto -s$ preserves normalized central configurations. -/
lemma IsCentralConfiguration.neg {m : Fin N → ℝ} {s : Fin N → E}
    (hs : IsCentralConfiguration m s) : IsCentralConfiguration m (-s) :=
  ⟨hs.isCollisionFree.neg, by simp [hs.massNorm_eq_one],
    by simp [hs.sphericalNewtonianGrad_eq_zero]⟩

/-! ### Fréchet derivative, Euler's identity, tangentiality, and energy laws -/

private lemma sum_add_swap_filter_lt (F : Fin N → Fin N → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), (F p.1 p.2 + F p.2 p.1) =
      ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, F a b := by
  rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
  have hswap : (∑ p : Fin N × Fin N, if p.1 < p.2 then F p.2 p.1 else 0) =
      ∑ p : Fin N × Fin N, if p.2 < p.1 then F p.1 p.2 else 0 :=
    Fintype.sum_equiv (Equiv.prodComm (Fin N) (Fin N)) _ _ (fun _ ↦ rfl)
  rw [hswap, ← Finset.sum_add_distrib]
  have htrich : (∑ x : Fin N × Fin N,
      ((if x.1 < x.2 then F x.1 x.2 else 0) + if x.2 < x.1 then F x.1 x.2 else 0)) =
      ∑ x : Fin N × Fin N, if x.1 ≠ x.2 then F x.1 x.2 else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases lt_trichotomy x.1 x.2 with hlt | heq | hgt
    · simp [hlt, lt_asymm hlt, ne_of_lt hlt]
    · simp [heq]
    · simp [hgt, lt_asymm hgt, ne_of_gt hgt]
  rw [htrich, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext b
  simp [ne_comm]

/-- Fréchet derivative of the Newtonian potential at any collision-free configuration $q$: its
differential is $\delta q \mapsto \langle \nabla_M U(q), \delta q \rangle_M$. -/
theorem hasFDerivAt_newtonianPotential (m : Fin N → ℝ) {q : Fin N → E}
    (hq : IsCollisionFree q) :
    HasFDerivAt (newtonianPotential m) (massInnerSL m (newtonianGrad m q)) q := by
  let projE := fun a : Fin N ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) a
  have hpair : ∀ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      HasFDerivAt (fun y : Fin N → E ↦ m p.1 * m p.2 / ‖y p.1 - y p.2‖)
        ((-(m p.1 * m p.2 / ‖q p.1 - q p.2‖ ^ 3)) •
          ((innerSL ℝ (q p.1 - q p.2)).comp (projE p.1 - projE p.2))) q := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hsub : q p.1 - q p.2 ≠ 0 := hq.sub_ne_zero (ne_of_lt hp)
    have hnorm : ‖q p.1 - q p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hsub
    have hproj : HasFDerivAt (fun y : Fin N → E ↦ y p.1 - y p.2) (projE p.1 - projE p.2) q :=
      (projE p.1 - projE p.2).hasFDerivAt
    have hinv := ((hasDerivAt_inv hnorm).comp_hasFDerivAt (q p.1 - q p.2)
      (TauCeti.hasFDerivAt_norm_of_ne hsub)).comp q hproj
    refine (hinv.const_mul (m p.1 * m p.2)).congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp [div_eq_mul_inv]) |>.congr_fderiv ?_
    ext δq
    simp only [projE, smul_apply, ContinuousLinearMap.comp_apply,
      sub_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp
  refine (HasFDerivAt.sum hpair).congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp [newtonianPotential]) |>.congr_fderiv ?_
  ext δq
  simp only [projE, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, massInnerSL_apply,
    massInner_def, newtonianGrad, sum_inner, real_inner_smul_left, Finset.mul_sum]
  rw [← sum_add_swap_filter_lt (fun a b ↦ m a * (m b / ‖q a - q b‖ ^ 3 * ⟪q b - q a, δq a⟫_ℝ))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [norm_sub_rev (q p.2) (q p.1)]
  have hi1 : ⟪q p.1 - q p.2, δq p.1 - δq p.2⟫_ℝ =
      -⟪q p.2 - q p.1, δq p.1⟫_ℝ - ⟪q p.1 - q p.2, δq p.2⟫_ℝ := by
    rw [inner_sub_right, ← neg_sub (q p.2) (q p.1), inner_neg_left]
  rw [hi1]
  ring

/-- Evaluation of the Fréchet derivative of `newtonianPotential m` at a collision-free
configuration $q$ on direction $\delta q$ equals `massInner m (newtonianGrad m q) δq`. -/
theorem fderiv_newtonianPotential_apply (m : Fin N → ℝ) {q : Fin N → E}
    (hq : IsCollisionFree q) (δq : Fin N → E) :
    fderiv ℝ (newtonianPotential m) q δq = massInner m (newtonianGrad m q) δq := by
  rw [(hasFDerivAt_newtonianPotential m hq).fderiv, massInnerSL_apply]

/-- Chain rule for the Newtonian potential along a differentiable collision-free curve. -/
theorem hasDerivAt_newtonianPotential_comp (m : Fin N → ℝ) {q : ℝ → Fin N → E}
    {q' : Fin N → E} {t : ℝ} (hq : IsCollisionFree (q t)) (hd : HasDerivAt q q' t) :
    HasDerivAt (fun s ↦ newtonianPotential m (q s))
      (massInner m (newtonianGrad m (q t)) q') t := by
  simpa [Function.comp_def] using
    (hasFDerivAt_newtonianPotential m hq).comp_hasDerivAt t hd

/-- **Euler's homogeneity identity** for the Newtonian potential: at any collision-free
configuration $q$, $\langle \nabla_M U(q), q \rangle_M = -U(q)$. -/
theorem massInner_newtonianGrad_self (m : Fin N → ℝ) {q : Fin N → E}
    (hq : IsCollisionFree q) :
    massInner m (newtonianGrad m q) q = -newtonianPotential m q := by
  simp only [massInner_def, newtonianGrad_apply, sum_inner, real_inner_smul_left, Finset.mul_sum]
  rw [← sum_add_swap_filter_lt (fun a b ↦ m a * (m b / ‖q a - q b‖ ^ 3 * ⟪q b - q a, q a⟫_ℝ)),
    newtonianPotential_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hne : ‖q p.1 - q p.2‖ ≠ 0 := hq.norm_sub_ne_zero (ne_of_lt hp)
  rw [norm_sub_rev (q p.2) (q p.1)]
  have hinner : ⟪q p.2 - q p.1, q p.1⟫_ℝ + ⟪q p.1 - q p.2, q p.2⟫_ℝ = -‖q p.1 - q p.2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← neg_sub (q p.1) (q p.2), inner_neg_left]
    simp only [inner_sub_left, inner_sub_right]
    ring
  calc m p.1 * (m p.2 / ‖q p.1 - q p.2‖ ^ 3 * ⟪q p.2 - q p.1, q p.1⟫_ℝ) +
        m p.2 * (m p.1 / ‖q p.1 - q p.2‖ ^ 3 * ⟪q p.1 - q p.2, q p.2⟫_ℝ)
      = m p.1 * m p.2 / ‖q p.1 - q p.2‖ ^ 3 *
          (⟪q p.2 - q p.1, q p.1⟫_ℝ + ⟪q p.1 - q p.2, q p.2⟫_ℝ) := by ring
    _ = m p.1 * m p.2 / ‖q p.1 - q p.2‖ ^ 3 * (-‖q p.1 - q p.2‖ ^ 2) := by rw [hinner]
    _ = -(m p.1 * m p.2 / ‖q p.1 - q p.2‖) := by field_simp [hne]

/-- **Tangentiality of the spherical Newtonian gradient**: at any collision-free configuration $s$
on the unit inertia sphere $\|s\|_M = 1$, $\langle \nabla_M U(s) + U(s) s, s \rangle_M = 0$. -/
theorem massInner_sphericalNewtonianGrad_self (m : Fin N → ℝ) {s : Fin N → E}
    (hs : IsCollisionFree s) (hnorm : massNorm m s = 1) :
    massInner m (sphericalNewtonianGrad m s) s = 0 := by
  rw [sphericalNewtonianGrad_def, massInner_add_left, massInner_smul_left,
    massInner_newtonianGrad_self m hs, ← massNormSq_def,
    massNormSq_eq_one_of_massNorm_eq_one hnorm, mul_one, neg_add_cancel]

/-- Pointwise time derivative of the Newtonian energy vanishes along any solution of Newton's
equations $\dot q = v$, $\dot v = \nabla_M U(q)$. -/
theorem hasDerivAt_newtonianEnergy (m : Fin N → ℝ) {q v : ℝ → Fin N → E} {t : ℝ}
    (hq : IsCollisionFree (q t)) (hdq : HasDerivAt q (v t) t)
    (hdv : HasDerivAt v (newtonianGrad m (q t)) t) :
    HasDerivAt (fun s ↦ newtonianEnergy m (q s) (v s)) 0 t := by
  have hkin := (hasDerivAt_massNormSq m hdv).const_mul (1 / 2 : ℝ)
  have hpot := hasDerivAt_newtonianPotential_comp m hq hdq
  refine (hkin.sub hpot).congr_deriv ?_
  rw [massInner_comm m (v t) (newtonianGrad m (q t))]
  ring

/-- **Conservation of total mechanical energy** along any global collision-free Newtonian
$N$-body trajectory. -/
theorem newtonianEnergy_congr (m : Fin N → ℝ) {q v : ℝ → Fin N → E}
    (hq : ∀ t, IsCollisionFree (q t)) (hdq : ∀ t, HasDerivAt q (v t) t)
    (hdv : ∀ t, HasDerivAt v (newtonianGrad m (q t)) t) (t s : ℝ) :
    newtonianEnergy m (q t) (v t) = newtonianEnergy m (q s) (v s) := by
  have hd : ∀ τ, HasDerivAt (fun u ↦ newtonianEnergy m (q u) (v u)) 0 τ :=
    fun τ ↦ hasDerivAt_newtonianEnergy m (hq τ) (hdq τ) (hdv τ)
  exact is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt) (fun τ ↦ (hd τ).deriv) t s

/-- **Lagrange–Jacobi virial identity**: along a collision-free Newtonian trajectory,
$\frac{d}{dt} \langle q(t), v(t) \rangle_M = \|v(t)\|_M^2 - U(q(t))$. -/
theorem hasDerivAt_massInner_vel (m : Fin N → ℝ) {q v : ℝ → Fin N → E} {t : ℝ}
    (hq : IsCollisionFree (q t)) (hdq : HasDerivAt q (v t) t)
    (hdv : HasDerivAt v (newtonianGrad m (q t)) t) :
    HasDerivAt (fun s ↦ massInner m (q s) (v s))
      (massNormSq m (v t) - newtonianPotential m (q t)) t := by
  refine (hasDerivAt_massInner m hdq hdv).congr_deriv ?_
  rw [← massNormSq_def, massInner_comm m (q t) (newtonianGrad m (q t)),
    massInner_newtonianGrad_self m hq, sub_eq_add_neg]

/-- Energy form of the Lagrange–Jacobi virial identity:
$\frac{d}{dt} \langle q(t), v(t) \rangle_M = 2 H(q(t), v(t)) + U(q(t))$. -/
theorem hasDerivAt_massInner_vel_eq_two_mul_energy_add (m : Fin N → ℝ) {q v : ℝ → Fin N → E}
    {t : ℝ} (hq : IsCollisionFree (q t)) (hdq : HasDerivAt q (v t) t)
    (hdv : HasDerivAt v (newtonianGrad m (q t)) t) :
    HasDerivAt (fun s ↦ massInner m (q s) (v s))
      (2 * newtonianEnergy m (q t) (v t) + newtonianPotential m (q t)) t := by
  rw [← massNormSq_sub_newtonianPotential]
  exact hasDerivAt_massInner_vel m hq hdq hdv

/-! ### Explicit two-body central and non-central configuration witnesses -/

private lemma filter_lt_fin_two :
    Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp

private lemma erase_zero_fin_two : Finset.univ.erase (0 : Fin 2) = {1} := by
  ext a; fin_cases a <;> simp

private lemma erase_one_fin_two : Finset.univ.erase (1 : Fin 2) = {0} := by
  ext a; fin_cases a <;> simp

/-- For any unit vector $v \in E$, the symmetric two-body configuration $![-v, v]$ with equal
masses $m = (1/2, 1/2)$ is a normalized central configuration. -/
theorem isCentralConfiguration_pair_neg_self {v : E} (hv : ‖v‖ = 1) :
    IsCentralConfiguration (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![-v, v] := by
  set m : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  set s : Fin 2 → E := ![-v, v]
  have hdiff10 : s 1 - s 0 = (2 : ℝ) • v := by
    simp only [s, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    module
  have hdiff01 : s 0 - s 1 = -((2 : ℝ) • v) := by
    simp only [s, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    module
  have hnorm01 : ‖s 0 - s 1‖ = 2 := by
    rw [hdiff01, norm_neg, norm_smul, Real.norm_of_nonneg zero_le_two, hv, mul_one]
  have hnorm10 : ‖s 1 - s 0‖ = 2 := by
    rw [norm_sub_rev, hnorm01]
  refine ⟨?_, ?_, ?_⟩
  · rw [isCollisionFree_iff, Fin.forall_fin_two]
    refine ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ absurd rfl h, fun _ heq ↦ ?_⟩,
      Fin.forall_fin_two.mpr ⟨fun _ heq ↦ ?_, fun h ↦ absurd rfl h⟩⟩
    · have h0 : ‖s 0 - s 1‖ = 0 := by rw [heq, sub_self, norm_zero]
      linarith [hnorm01]
    · have h0 : ‖s 1 - s 0‖ = 0 := by rw [heq, sub_self, norm_zero]
      linarith [hnorm10]
  · have hsq : massNormSq m s = 1 := by
      simp only [massNormSq_eq_sum, m, s, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_neg, hv]
      norm_num
    rw [massNorm_def, hsq, Real.sqrt_one]
  · have hU : newtonianPotential m s = 1 / 8 := by
      rw [newtonianPotential_def, filter_lt_fin_two, Finset.sum_singleton, hnorm01]
      norm_num [m]
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [sphericalNewtonianGrad_apply, newtonianGrad_apply, erase_zero_fin_two,
        Finset.sum_singleton, hnorm01, hdiff10, hU, smul_smul]
      have hs0 : s 0 = -v := rfl
      have hm1 : m 1 = 1 / 2 := rfl
      rw [hs0, hm1, Pi.zero_apply, smul_neg]
      have hc : (1 / 2 : ℝ) / 2 ^ 3 * 2 = 1 / 8 := by norm_num
      rw [hc, add_neg_cancel]
    · rw [sphericalNewtonianGrad_apply, newtonianGrad_apply, erase_one_fin_two,
        Finset.sum_singleton, hnorm10, hdiff01, hU, smul_neg, smul_smul]
      have hs1 : s 1 = v := rfl
      have hm0 : m 0 = 1 / 2 := rfl
      rw [hs1, hm0, Pi.zero_apply]
      have hc : (1 / 2 : ℝ) / 2 ^ 3 * 2 = 1 / 8 := by norm_num
      rw [hc, neg_add_cancel]

/-- For any unit vector $v \in E$, the asymmetric two-body configuration $![0, \sqrt{2}\, v]$ is
collision-free. -/
theorem isCollisionFree_pair_zero_sqrt_two {v : E} (hv : ‖v‖ = 1) :
    IsCollisionFree ![0, Real.sqrt 2 • v] := by
  have hne : Real.sqrt 2 • v ≠ 0 := by
    intro h
    have hn : ‖Real.sqrt 2 • v‖ = 0 := by rw [h, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), hv, mul_one] at hn
    exact (Real.sqrt_pos.mpr zero_lt_two).ne' hn
  rw [isCollisionFree_iff, Fin.forall_fin_two]
  exact ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ absurd rfl h, fun _ ↦ hne.symm⟩,
    Fin.forall_fin_two.mpr ⟨fun _ ↦ hne, fun h ↦ absurd rfl h⟩⟩

/-- For any unit vector $v \in E$, the asymmetric two-body configuration $![0, \sqrt{2}\, v]$ has
unit mass norm for equal masses $m = (1/2, 1/2)$. -/
theorem massNorm_pair_zero_sqrt_two {v : E} (hv : ‖v‖ = 1) :
    massNorm (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![0, Real.sqrt 2 • v] = 1 := by
  have hsq : massNormSq (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![0, Real.sqrt 2 • v] = 1 := by
    simp only [massNormSq_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_zero, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), hv,
      mul_one, Real.sq_sqrt zero_le_two]
    norm_num
  rw [massNorm_def, hsq, Real.sqrt_one]

/-- For any unit vector $v \in E$, the collision-free unit-mass-norm configuration
$![0, \sqrt{2}\, v]$ is **not** a central configuration for equal masses $m = (1/2, 1/2)$, because
its center of mass does not lie at the origin. -/
theorem not_isCentralConfiguration_pair_zero_sqrt_two {v : E} (hv : ‖v‖ = 1) :
    ¬ IsCentralConfiguration (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![0, Real.sqrt 2 • v] := by
  intro hcc
  have h0 := congr_fun hcc.sphericalNewtonianGrad_eq_zero 0
  simp only [sphericalNewtonianGrad_apply, newtonianGrad_apply, erase_zero_fin_two,
    Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_sub, sub_zero, norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), hv,
    mul_one, smul_zero, add_zero, Pi.zero_apply, smul_smul] at h0
  have hcoef_zero : (1 / 2 : ℝ) / Real.sqrt 2 ^ 3 * Real.sqrt 2 = 0 := by
    have hn := congr_arg norm h0
    rw [norm_smul, hv, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero] at hn
    exact hn
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hcoef : (1 / 2 : ℝ) / Real.sqrt 2 ^ 3 * Real.sqrt 2 = 1 / 4 := by
    calc (1 / 2 : ℝ) / Real.sqrt 2 ^ 3 * Real.sqrt 2
        = (1 / 2) / (Real.sqrt 2 ^ 2 * Real.sqrt 2) * Real.sqrt 2 := by ring
      _ = (1 / 2) / (2 * Real.sqrt 2) * Real.sqrt 2 := by rw [hsq2]
      _ = 1 / 4 := by field_simp [hpos.ne']; ring
  linarith

/-- Non-vacuity witness: every nontrivial real inner-product space admits a positive-mass two-body
normalized central configuration. -/
theorem exists_isCentralConfiguration_fin_two [Nontrivial E] :
    ∃ (m : Fin 2 → ℝ) (s : Fin 2 → E), (∀ a, 0 < m a) ∧ IsCentralConfiguration m s := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let v : E := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  exact ⟨fun _ ↦ 1 / 2, ![-v, v], fun _ ↦ by norm_num, isCentralConfiguration_pair_neg_self hv⟩

/-- Non-tautology witness: every nontrivial real inner-product space admits a positive-mass
collision-free unit-mass-norm two-body configuration that is not a central configuration. -/
theorem exists_not_isCentralConfiguration_fin_two [Nontrivial E] :
    ∃ (m : Fin 2 → ℝ) (s : Fin 2 → E),
      (∀ a, 0 < m a) ∧ IsCollisionFree s ∧ massNorm m s = 1 ∧ ¬ IsCentralConfiguration m s := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let v : E := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  exact ⟨fun _ ↦ 1 / 2, ![0, Real.sqrt 2 • v], fun _ ↦ by norm_num,
    isCollisionFree_pair_zero_sqrt_two hv, massNorm_pair_zero_sqrt_two hv,
    not_isCentralConfiguration_pair_zero_sqrt_two hv⟩

end EnergyAndCentralConfig

end Dynamics
