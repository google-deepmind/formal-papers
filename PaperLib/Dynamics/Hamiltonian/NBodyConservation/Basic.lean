module

public import PaperLib.Dynamics.NBody.Homothetic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Conservation Laws and Planar Complex Area for Newtonian $N$-Body Trajectories

Coordinate-free conservation laws and virial identities along Newtonian $N$-body solutions
`Dynamics.IsNewtonianSolutionOn m q I` on arbitrary order-connected intervals
$I \subseteq \mathbb{R}$, together with the planar complex area form
`PaperLib.Dynamics.complexAreaCLM` and its collinearity criterion.

## Main declarations

- `PaperLib.Dynamics.linearMomentum`, `PaperLib.Dynamics.barycenter_eq_smul_linearMomentum`,
  `PaperLib.Dynamics.barycenter_eq_zero_iff_linearMomentum_eq_zero`: total linear momentum and its
  exact relation to `Dynamics.barycenter`.
- `PaperLib.Dynamics.hasDerivAt_linearMomentum`,
  `PaperLib.Dynamics.linearMomentum_eq_of_isNewtonianSolutionOn`,
  `PaperLib.Dynamics.hasDerivAt_linearMomentum_pos`,
  `PaperLib.Dynamics.linearMomentum_pos_eq_of_isNewtonianSolutionOn`,
  `PaperLib.Dynamics.barycenter_eq_of_isNewtonianSolutionOn`,
  `PaperLib.Dynamics.linearMomentum_pos_eq_zero_of_isNewtonianSolutionOn`,
  `PaperLib.Dynamics.barycenter_eq_zero_of_isNewtonianSolutionOn`: conservation of linear momentum,
  affine evolution and conservation of the mass moment and barycenter on order-connected subsets
  $I$.
- `PaperLib.Dynamics.hasDerivAt_newtonianEnergy_of_isNewtonianSolutionOn`,
  `PaperLib.Dynamics.newtonianEnergy_eq_of_isNewtonianSolutionOn`,
  `PaperLib.Dynamics.hasDerivAt_massInner_vel_of_isNewtonianSolutionOn`: energy conservation and
  the Lagrange–Jacobi virial identity along Newtonian solutions on order-connected subsets $I$.
- `PaperLib.Dynamics.angularMomentumBilin`, `PaperLib.Dynamics.sum_smul_bilin_newtonianGrad`,
  `PaperLib.Dynamics.hasDerivAt_angularMomentumBilin`,
  `PaperLib.Dynamics.angularMomentumBilin_eq_of_isNewtonianSolutionOn`: general continuous-bilinear
  angular momentum for alternating maps $B : E \to_L E \to_L F$ and its conservation via
  internal-torque cancellation.
- `PaperLib.Dynamics.complexAreaCLM`, `PaperLib.Dynamics.norm_complexAreaCLM_le`,
  `PaperLib.Dynamics.abs_complexAreaCLM_le`, `PaperLib.Dynamics.complexAreaCLM_self`,
  `PaperLib.Dynamics.complexAreaCLM_swap`,
  `PaperLib.Dynamics.complexAreaCLM_eq_zero_iff_exists_smul`,
  `PaperLib.Dynamics.collinear_insert_zero_iff_complexAreaCLM_eq_zero`,
  `PaperLib.Dynamics.angularMomentumComplex`,
  `PaperLib.Dynamics.hasDerivAt_angularMomentumComplex`,
  `PaperLib.Dynamics.angularMomentumComplex_eq_of_isNewtonianSolutionOn`: the planar complex area
  form on $\mathbb{C}$, collinearity with $0$ via vanishing area pairings, and planar complex
  angular momentum conservation.
- `PaperLib.Dynamics.isNewtonianSolutionOn_circularTwoBody`,
  `PaperLib.Dynamics.linearMomentum_circularTwoBody`,
  `PaperLib.Dynamics.barycenter_circularTwoBody`,
  `PaperLib.Dynamics.angularMomentumComplex_circularTwoBody`,
  `PaperLib.Dynamics.newtonianEnergy_circularTwoBody`,
  `PaperLib.Dynamics.not_collinear_zero_one_I`, `PaperLib.Dynamics.collinear_zero_one_two`,
  `PaperLib.Dynamics.not_isNewtonianSolutionOn_const_pair_neg_self`: rotating equal-mass circular
  two-body Kepler orbit and non-collinearity / non-solution witnesses.

## References

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Springer New York, 1989,
  `doi:10.1007/978-1-4757-2063-1`.
- C. L. Siegel and J. K. Moser, *Lectures on Celestial Mechanics*, Springer Berlin Heidelberg, 1971,
  `doi:10.1007/978-3-642-87284-6`.
- K. R. Meyer and D. C. Offin,
  *Introduction to Hamiltonian Dynamical Systems and the N-Body Problem*,
  Springer International Publishing, 2017, `doi:10.1007/978-3-319-53691-0`.
- D. Saari, *Collisions, Rings, and Other Newtonian N-Body Problems*, American Mathematical Society,
  2005, ISBN 9780821832509, `doi:10.1090/cbms/104`.
- B. Cordani, *The Kepler Problem*, Birkhäuser Basel, 2003, `doi:10.1007/978-3-0348-8051-0`.
* Alexei Tsygvintsev, *On some collinear configurations in the planar three-body problem*,
  arXiv:2211.02512 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics
open scoped InnerProductSpace

/-! ### Linear momentum and barycenter bridge -/

section LinearMomentumMonoid

variable {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Total linear momentum $P(m, v) = \sum_k m_k v_k$ of an $N$-body velocity (or position) tuple
$v : \mathrm{Fin}\, N \to E$ with mass vector $m : \mathrm{Fin}\, N \to \mathbb{R}$. -/
def linearMomentum (m : Fin N → ℝ) (v : Fin N → E) : E :=
  ∑ k, m k • v k

lemma linearMomentum_def (m : Fin N → ℝ) (v : Fin N → E) :
    linearMomentum m v = ∑ k, m k • v k := by rfl

@[simp, grind =]
lemma linearMomentum_zero (m : Fin N → ℝ) : linearMomentum m (0 : Fin N → E) = 0 := by
  simp [linearMomentum_def]

@[simp, grind =]
lemma linearMomentum_zero_mass (v : Fin N → E) : linearMomentum 0 v = 0 := by
  simp [linearMomentum_def]

@[simp, grind =]
lemma linearMomentum_add (m : Fin N → ℝ) (v₁ v₂ : Fin N → E) :
    linearMomentum m (v₁ + v₂) = linearMomentum m v₁ + linearMomentum m v₂ := by
  simp only [linearMomentum_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

@[simp, grind =]
lemma linearMomentum_smul (m : Fin N → ℝ) (r : ℝ) (v : Fin N → E) :
    linearMomentum m (r • v) = r • linearMomentum m v := by
  simp only [linearMomentum_def, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, smul_smul, mul_comm]

@[simp, grind =]
lemma linearMomentum_smul_mass (c : ℝ) (m : Fin N → ℝ) (v : Fin N → E) :
    linearMomentum (c • m) v = c • linearMomentum m v := by
  simp only [linearMomentum_def, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ mul_smul c (m k) (v k)

@[simp, grind =]
lemma linearMomentum_comp_linearMap {F : Type*} [AddCommMonoid F] [Module ℝ F] (L : F →ₗ[ℝ] E)
    (m : Fin N → ℝ) (v : Fin N → F) :
    linearMomentum m (L ∘ v) = L (linearMomentum m v) := by
  simp only [linearMomentum_def, Function.comp_apply, map_sum, map_smul]

@[simp, grind =]
lemma linearMomentum_comp_equiv (σ : Fin N ≃ Fin N) (m : Fin N → ℝ) (v : Fin N → E) :
    linearMomentum (m ∘ σ) (v ∘ σ) = linearMomentum m v := by
  simp only [linearMomentum_def]
  simpa [Function.comp_apply] using Equiv.sum_comp σ (fun k ↦ m k • v k)

/-- Relation $c(m, q) = M(m)^{-1} P(m, q)$ between `Dynamics.barycenter` and
`PaperLib.Dynamics.linearMomentum`. -/
theorem barycenter_eq_smul_linearMomentum (m : Fin N → ℝ) (q : Fin N → E) :
    barycenter m q = (totalMass m)⁻¹ • linearMomentum m q := by
  rw [barycenter_def, linearMomentum_def]

/-- When the total mass is nonzero, `Dynamics.barycenter` vanishes if and only if
`PaperLib.Dynamics.linearMomentum` vanishes. -/
theorem barycenter_eq_zero_iff_linearMomentum_eq_zero {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {q : Fin N → E} :
    barycenter m q = 0 ↔ linearMomentum m q = 0 := by
  rw [barycenter_eq_smul_linearMomentum, smul_eq_zero]
  exact or_iff_right (inv_ne_zero hm)

end LinearMomentumMonoid

section LinearMomentumGroup

variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

@[simp, grind =]
lemma linearMomentum_neg (m : Fin N → ℝ) (v : Fin N → E) :
    linearMomentum m (-v) = -linearMomentum m v := by
  simpa using linearMomentum_smul m (-1 : ℝ) v

@[simp, grind =]
lemma linearMomentum_sub (m : Fin N → ℝ) (v₁ v₂ : Fin N → E) :
    linearMomentum m (v₁ - v₂) = linearMomentum m v₁ - linearMomentum m v₂ := by
  rw [sub_eq_add_neg, linearMomentum_add, linearMomentum_neg, sub_eq_add_neg]

end LinearMomentumGroup

/-! ### Conservation on order-connected intervals -/

private lemma eq_of_hasDerivAt_zero_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {I : Set ℝ} (hI : I.OrdConnected) (hf : ∀ τ ∈ I, HasDerivAt f 0 τ)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : f t = f s := by
  have hle_eq : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a ≤ b → f b = f a := by
    intro a b ha hb hab
    have hsub : Set.Icc a b ⊆ I := hI.out ha hb
    have hbound := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (hf τ (hsub hτ)).hasDerivWithinAt)
      (fun _ _ ↦ by rw [norm_zero])
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    rw [zero_mul] at hbound
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbound (norm_nonneg _)))
  rcases le_total s t with hst | hts
  · exact hle_eq hs ht hst
  · exact (hle_eq ht hs hts).symm

section MomentumConservation

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along any Newtonian $N$-body solution, the time derivative of total linear momentum vanishes at
every point of $I$. -/
theorem hasDerivAt_linearMomentum {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ linearMomentum m (fun k ↦ deriv (fun u ↦ q u k) s)) 0 t := by
  have hsum := HasDerivAt.sum (u := Finset.univ)
    fun k _ ↦ (hsol.hasDerivAt_deriv ht k).const_smul (m k)
  refine (hsum.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [linearMomentum_def, Finset.sum_apply, Pi.smul_apply]
  · exact sum_smul_newtonianGrad m (q t)

/-- **Conservation of linear momentum** along any Newtonian $N$-body solution on an order-connected
set $I \subseteq \mathbb{R}$. -/
theorem linearMomentum_eq_of_isNewtonianSolutionOn {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} (hI : I.OrdConnected) (hsol : IsNewtonianSolutionOn m q I)
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    linearMomentum m (fun k ↦ deriv (fun u ↦ q u k) t) =
      linearMomentum m (fun k ↦ deriv (fun u ↦ q u k) t₀) :=
  eq_of_hasDerivAt_zero_on hI (fun _ hτ ↦ hasDerivAt_linearMomentum hsol hτ) ht₀ ht

/-- At every $t \in I$ along a Newtonian $N$-body solution, the mass moment
$s \mapsto P(m, q(s))$ has derivative equal to the linear momentum $P(m, \dot q(t))$. -/
theorem hasDerivAt_linearMomentum_pos {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ linearMomentum m (q s))
      (linearMomentum m (fun k ↦ deriv (fun u ↦ q u k) t)) t := by
  have hsum := HasDerivAt.sum (u := Finset.univ)
    fun k _ ↦ (hsol.differentiableAt ht k).hasDerivAt.const_smul (m k)
  refine (hsum.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [linearMomentum_def, Finset.sum_apply, Pi.smul_apply]
  · rw [linearMomentum_def]

/-- **Affine evolution of the mass moment** along any Newtonian $N$-body solution on an
order-connected set $I \subseteq \mathbb{R}$. -/
theorem linearMomentum_pos_eq_of_isNewtonianSolutionOn {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} (hI : I.OrdConnected) (hsol : IsNewtonianSolutionOn m q I)
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    linearMomentum m (q t) =
      linearMomentum m (q t₀) +
        (t - t₀) • linearMomentum m (fun k ↦ deriv (fun u ↦ q u k) t₀) := by
  let P₀ : E := linearMomentum m (fun k ↦ deriv (fun u ↦ q u k) t₀)
  let g : ℝ → E := fun s ↦ linearMomentum m (q s) - (s - t₀) • P₀
  have hg : ∀ τ ∈ I, HasDerivAt g 0 τ := fun τ hτ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ (s - t₀) • P₀) ((1 : ℝ) • P₀) τ :=
      ((hasDerivAt_id τ).sub_const t₀).smul_const P₀
    have hp := (hasDerivAt_linearMomentum_pos hsol hτ).sub hline
    refine hp.congr_deriv ?_
    rw [linearMomentum_eq_of_isNewtonianSolutionOn hI hsol hτ ht₀, one_smul, sub_self]
  have hconst := eq_of_hasDerivAt_zero_on hI hg ht₀ ht
  dsimp only [g] at hconst
  rw [sub_self, zero_smul, sub_zero] at hconst
  exact sub_eq_iff_eq_add.mp hconst

/-- **Affine evolution of the barycenter** along any Newtonian $N$-body solution with nonzero total
mass on an order-connected set $I \subseteq \mathbb{R}$. -/
theorem barycenter_eq_of_isNewtonianSolutionOn {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {q : ℝ → Fin N → E} {I : Set ℝ} (hI : I.OrdConnected)
    (hsol : IsNewtonianSolutionOn m q I) {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    barycenter m (q t) =
      barycenter m (q t₀) + (t - t₀) • barycenter m (fun k ↦ deriv (fun u ↦ q u k) t₀) := by
  refine smul_right_injective E hm ?_
  have hmul : ∀ x : E, totalMass m • ((totalMass m)⁻¹ • x) = x := fun x ↦ smul_inv_smul₀ hm x
  simp only [smul_add, smul_smul]
  rw [barycenter_eq_smul_linearMomentum, barycenter_eq_smul_linearMomentum,
    barycenter_eq_smul_linearMomentum, hmul, hmul, mul_comm (totalMass m) (t - t₀), ← smul_smul,
    hmul]
  exact linearMomentum_pos_eq_of_isNewtonianSolutionOn hI hsol ht ht₀

/-- If both the mass moment and total linear momentum vanish at some $t_0 \in I$, then the mass
moment vanishes identically on an order-connected solution interval $I$. -/
theorem linearMomentum_pos_eq_zero_of_isNewtonianSolutionOn {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} (hI : I.OrdConnected) (hsol : IsNewtonianSolutionOn m q I)
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I)
    (hq₀ : linearMomentum m (q t₀) = 0)
    (hv₀ : linearMomentum m (fun k ↦ deriv (fun u ↦ q u k) t₀) = 0) :
    linearMomentum m (q t) = 0 := by
  rw [linearMomentum_pos_eq_of_isNewtonianSolutionOn hI hsol ht ht₀, hq₀, hv₀, smul_zero, add_zero]

/-- If both the mass moment and total linear momentum vanish at some $t_0 \in I$, then the
barycenter vanishes identically on an order-connected solution interval $I$. -/
theorem barycenter_eq_zero_of_isNewtonianSolutionOn {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} (hI : I.OrdConnected) (hsol : IsNewtonianSolutionOn m q I)
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I)
    (hq₀ : linearMomentum m (q t₀) = 0)
    (hv₀ : linearMomentum m (fun k ↦ deriv (fun u ↦ q u k) t₀) = 0) :
    barycenter m (q t) = 0 := by
  rw [barycenter_eq_smul_linearMomentum,
    linearMomentum_pos_eq_zero_of_isNewtonianSolutionOn hI hsol ht ht₀ hq₀ hv₀, smul_zero]

end MomentumConservation

/-! ### Energy conservation and Lagrange–Jacobi virial law -/

section EnergyAndVirial

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise time derivative of mechanical energy vanishes along any Newtonian $N$-body
solution. -/
theorem hasDerivAt_newtonianEnergy_of_isNewtonianSolutionOn {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ} (hsol : IsNewtonianSolutionOn m q I) {t : ℝ}
    (ht : t ∈ I) :
    HasDerivAt (fun s ↦ newtonianEnergy m (q s) (fun k ↦ deriv (fun u ↦ q u k) s)) 0 t :=
  hasDerivAt_newtonianEnergy m (hsol.isCollisionFree ht)
    (hasDerivAt_pi.mpr fun k ↦ (hsol.differentiableAt ht k).hasDerivAt)
    (hasDerivAt_pi.mpr fun k ↦ hsol.hasDerivAt_deriv ht k)

/-- **Conservation of mechanical energy** along any Newtonian $N$-body solution on an
order-connected set $I \subseteq \mathbb{R}$. -/
theorem newtonianEnergy_eq_of_isNewtonianSolutionOn {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} (hI : I.OrdConnected) (hsol : IsNewtonianSolutionOn m q I)
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    newtonianEnergy m (q t) (fun k ↦ deriv (fun u ↦ q u k) t) =
      newtonianEnergy m (q t₀) (fun k ↦ deriv (fun u ↦ q u k) t₀) :=
  eq_of_hasDerivAt_zero_on hI
    (fun _ hτ ↦ hasDerivAt_newtonianEnergy_of_isNewtonianSolutionOn hsol hτ) ht₀ ht

/-- **Lagrange–Jacobi virial identity** along any Newtonian $N$-body solution on $I$. -/
theorem hasDerivAt_massInner_vel_of_isNewtonianSolutionOn {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ} (hsol : IsNewtonianSolutionOn m q I) {t : ℝ}
    (ht : t ∈ I) :
    HasDerivAt (fun s ↦ massInner m (q s) (fun k ↦ deriv (fun u ↦ q u k) s))
      (massNormSq m (fun k ↦ deriv (fun u ↦ q u k) t) - newtonianPotential m (q t)) t :=
  hasDerivAt_massInner_vel m (hsol.isCollisionFree ht)
    (hasDerivAt_pi.mpr fun k ↦ (hsol.differentiableAt ht k).hasDerivAt)
    (hasDerivAt_pi.mpr fun k ↦ hsol.hasDerivAt_deriv ht k)

end EnergyAndVirial

/-! ### Bilinear angular momentum -/

section AngularMomentumBilin

variable {N : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- General bilinear angular momentum $J_B(m, q, v) = \sum_k m_k B(q_k, v_k)$ associated with a
continuous bilinear map $B : E \to_L E \to_L F$. -/
def angularMomentumBilin (B : E →L[ℝ] E →L[ℝ] F) (m : Fin N → ℝ) (q v : Fin N → E) : F :=
  ∑ k, m k • B (q k) (v k)

lemma angularMomentumBilin_def (B : E →L[ℝ] E →L[ℝ] F) (m : Fin N → ℝ) (q v : Fin N → E) :
    angularMomentumBilin B m q v = ∑ k, m k • B (q k) (v k) := by rfl

@[simp, grind =]
lemma angularMomentumBilin_apply (B : E →L[ℝ] E →L[ℝ] F) (m : Fin N → ℝ) (q v : Fin N → E) :
    angularMomentumBilin B m q v = ∑ k, m k • B (q k) (v k) := by rfl

lemma angularMomentumBilin_zero_mass (B : E →L[ℝ] E →L[ℝ] F) (q v : Fin N → E) :
    angularMomentumBilin B 0 q v = 0 := by
  simp

lemma angularMomentumBilin_zero_left (B : E →L[ℝ] E →L[ℝ] F) (m : Fin N → ℝ) (v : Fin N → E) :
    angularMomentumBilin B m 0 v = 0 := by
  simp

lemma angularMomentumBilin_zero_right (B : E →L[ℝ] E →L[ℝ] F) (m : Fin N → ℝ) (q : Fin N → E) :
    angularMomentumBilin B m q 0 = 0 := by
  simp

lemma angularMomentumBilin_smul_mass (B : E →L[ℝ] E →L[ℝ] F) (c : ℝ) (m : Fin N → ℝ)
    (q v : Fin N → E) :
    angularMomentumBilin B (c • m) q v = c • angularMomentumBilin B m q v := by
  simp only [angularMomentumBilin_def, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ mul_smul c (m k) (B (q k) (v k))

lemma angularMomentumBilin_comp_equiv (B : E →L[ℝ] E →L[ℝ] F) (σ : Fin N ≃ Fin N)
    (m : Fin N → ℝ) (q v : Fin N → E) :
    angularMomentumBilin B (m ∘ σ) (q ∘ σ) (v ∘ σ) = angularMomentumBilin B m q v := by
  simp only [angularMomentumBilin_def]
  simpa [Function.comp_apply] using Equiv.sum_comp σ (fun k ↦ m k • B (q k) (v k))

private lemma bilin_skew_of_diag_eq_zero {B : E →L[ℝ] E →L[ℝ] F}
    (hB : ∀ x : E, B x x = 0) (x y : E) : B y x = -B x y := by
  have h : B (x + y) (x + y) = 0 := hB (x + y)
  simp only [map_add, add_apply, hB, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **Vanishing of total gravitational torque**: for any alternating continuous bilinear form $B$
($B(x, x) = 0$), $\sum_k m_k B(q_k, (\nabla_M U_m(q))_k) = 0$. -/
theorem sum_smul_bilin_newtonianGrad (B : E →L[ℝ] E →L[ℝ] F) (hB : ∀ x : E, B x x = 0)
    (m : Fin N → ℝ) (q : Fin N → E) :
    ∑ k, m k • B (q k) (newtonianGrad m q k) = 0 := by
  let G : Fin N → Fin N → F :=
    fun k j ↦ (m k * (m j / ‖q k - q j‖ ^ 3)) • B (q k) (q j)
  have hdiag : ∀ k, G k k = 0 := fun k ↦ by simp [G, hB]
  have hskew : ∀ k j, G j k = -G k j := fun k j ↦ by
    dsimp only [G]
    rw [norm_sub_rev (q j) (q k), mul_div_left_comm, bilin_skew_of_diag_eq_zero hB, smul_neg]
  have hrewrite : (∑ k, m k • B (q k) (newtonianGrad m q k)) = ∑ k, ∑ j, G k j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [newtonianGrad_apply, map_sum, Finset.smul_sum]
    have herase :
        (∑ j ∈ Finset.univ.erase k, m k • B (q k) ((m j / ‖q k - q j‖ ^ 3) • (q j - q k))) =
          ∑ j ∈ Finset.univ.erase k, G k j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_sub, hB (q k), sub_zero, smul_smul]
    rw [herase, ← add_zero (∑ j ∈ Finset.univ.erase k, G k j), ← hdiag k, add_comm,
      Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rw [hrewrite]
  have hneg : (∑ k, ∑ j, G k j) = -(∑ k, ∑ j, G k j) := by
    calc ∑ k, ∑ j, G k j
        = ∑ j, ∑ k, G k j := Finset.sum_comm
      _ = ∑ j, ∑ k, -G j k :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ hskew j k
      _ = -(∑ k, ∑ j, G k j) := by simp only [Finset.sum_neg_distrib]
  have htwo : (2 : ℝ) • (∑ k, ∑ j, G k j) = 0 := by
    rw [two_smul]
    nth_rw 2 [hneg]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Pointwise time derivative of bilinear angular momentum vanishes along any Newtonian $N$-body
solution when $B(x, x) = 0$ identically. -/
theorem hasDerivAt_angularMomentumBilin (B : E →L[ℝ] E →L[ℝ] F) (hB : ∀ x : E, B x x = 0)
    {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ} (hsol : IsNewtonianSolutionOn m q I)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt
      (fun s ↦ angularMomentumBilin B m (q s) (fun k ↦ deriv (fun u ↦ q u k) s)) 0 t := by
  have hterm : ∀ k : Fin N,
      HasDerivAt (fun s ↦ m k • B (q s k) (deriv (fun u ↦ q u k) s))
        (m k • B (q t k) (newtonianGrad m (q t) k)) t := fun k ↦ by
    have hbilin := B.hasDerivAt_of_bilinear
      (fun _ ↦ (hsol.differentiableAt ht k).hasDerivAt)
      (fun _ ↦ hsol.hasDerivAt_deriv ht k)
    rw [hB, add_zero] at hbilin
    exact hbilin.const_smul (m k)
  have hsum := HasDerivAt.sum (u := Finset.univ) fun k _ ↦ hterm k
  refine (hsum.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp [Finset.sum_apply]
  · exact sum_smul_bilin_newtonianGrad B hB m (q t)

/-- **Conservation of bilinear angular momentum** along any Newtonian $N$-body solution on an
order-connected set $I \subseteq \mathbb{R}$ for any alternating continuous bilinear map $B$. -/
theorem angularMomentumBilin_eq_of_isNewtonianSolutionOn (B : E →L[ℝ] E →L[ℝ] F)
    (hB : ∀ x : E, B x x = 0) {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hI : I.OrdConnected) (hsol : IsNewtonianSolutionOn m q I)
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    angularMomentumBilin B m (q t) (fun k ↦ deriv (fun u ↦ q u k) t) =
      angularMomentumBilin B m (q t₀) (fun k ↦ deriv (fun u ↦ q u k) t₀) :=
  eq_of_hasDerivAt_zero_on hI (fun _ hτ ↦ hasDerivAt_angularMomentumBilin B hB hsol hτ) ht₀ ht

end AngularMomentumBilin

/-! ### Planar complex area form, collinearity bridge, and planar angular momentum -/

section ComplexArea

private lemma complexArea_bound (z w : ℂ) : ‖z.re * w.im - z.im * w.re‖ ≤ 1 * ‖z‖ * ‖w‖ := by
  rw [one_mul, Real.norm_eq_abs]
  have hsq : (z.re * w.im - z.im * w.re) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re * w.re + z.im * w.im)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg z) (norm_nonneg w)))

/-- Planar signed-area continuous $\mathbb{R}$-bilinear form
$\omega(z, w) = \mathrm{Re}(z)\,\mathrm{Im}(w) - \mathrm{Im}(z)\,\mathrm{Re}(w)$ on $\mathbb{C}$. -/
noncomputable def complexAreaCLM : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun z w : ℂ ↦ z.re * w.im - z.im * w.re)
      (fun z₁ z₂ w ↦ by simp only [Complex.add_re, Complex.add_im]; ring)
      (fun c z w ↦ by simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring)
      (fun z w₁ w₂ ↦ by simp only [Complex.add_re, Complex.add_im]; ring)
      (fun c z w ↦ by simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring))
    1 complexArea_bound

lemma complexAreaCLM_def (z w : ℂ) :
    complexAreaCLM z w = z.re * w.im - z.im * w.re := by rfl

@[simp, grind =]
lemma complexAreaCLM_apply (z w : ℂ) :
    complexAreaCLM z w = z.re * w.im - z.im * w.re := by rfl

/-- Alternating property $\omega(z, z) = 0$ for `PaperLib.Dynamics.complexAreaCLM`. -/
@[grind =]
lemma complexAreaCLM_self (z : ℂ) : complexAreaCLM z z = 0 := by
  rw [complexAreaCLM_apply]
  ring

/-- Skew-symmetry $\omega(z, w) = -\omega(w, z)$ for `PaperLib.Dynamics.complexAreaCLM`. -/
lemma complexAreaCLM_swap (z w : ℂ) : complexAreaCLM z w = -complexAreaCLM w z := by
  rw [complexAreaCLM_apply, complexAreaCLM_apply]
  ring

/-- Operator-norm bound `‖PaperLib.Dynamics.complexAreaCLM‖ ≤ 1`. -/
theorem norm_complexAreaCLM_le : ‖complexAreaCLM‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one complexArea_bound

/-- Pointwise area bound $|\omega(z, w)| \le \|z\| \|w\|$ for
`PaperLib.Dynamics.complexAreaCLM`. -/
theorem abs_complexAreaCLM_le (z w : ℂ) : |complexAreaCLM z w| ≤ ‖z‖ * ‖w‖ := by
  have h := (complexAreaCLM.le_opNorm₂ z w).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right norm_complexAreaCLM_le (norm_nonneg z)) (norm_nonneg w)
  simpa only [Real.norm_eq_abs, one_mul] using h

/-- For $z \ne 0$, `PaperLib.Dynamics.complexAreaCLM z w = 0` holds if and only if $w$ is a real
scalar multiple of $z$. -/
theorem complexAreaCLM_eq_zero_iff_exists_smul {z w : ℂ} (hz : z ≠ 0) :
    complexAreaCLM z w = 0 ↔ ∃ c : ℝ, w = c • z := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [complexAreaCLM_apply] at h
    have hnorm : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
      have hpos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
      rw [Complex.normSq_apply, ← sq, ← sq] at hpos
      exact hpos.ne'
    refine ⟨(z.re * w.re + z.im * w.im) / (z.re ^ 2 + z.im ^ 2), Complex.ext ?_ ?_⟩
    · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      field_simp [hnorm]
      linear_combination -z.im * h
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      field_simp [hnorm]
      linear_combination z.re * h
  · rw [hc, map_smul, smul_eq_mul, complexAreaCLM_self, mul_zero]

/-- **Planar collinearity criterion via complex area**: `insert (0 : ℂ) s` is
$\mathbb{R}$-collinear if and only if `PaperLib.Dynamics.complexAreaCLM z w = 0` for all
$z, w \in s$. -/
theorem collinear_insert_zero_iff_complexAreaCLM_eq_zero (s : Set ℂ) :
    Collinear ℝ (insert (0 : ℂ) s) ↔ ∀ z ∈ s, ∀ w ∈ s, complexAreaCLM z w = 0 := by
  rw [collinear_iff_of_mem (Set.mem_insert (0 : ℂ) s)]
  refine ⟨fun ⟨v, hv⟩ z hz w hw ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨r₁, hr₁⟩ := hv z (Set.mem_insert_of_mem _ hz)
    obtain ⟨r₂, hr₂⟩ := hv w (Set.mem_insert_of_mem _ hw)
    rw [vadd_eq_add, add_zero] at hr₁ hr₂
    simp only [hr₁, hr₂, complexAreaCLM_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  · by_cases hzero : ∀ z ∈ s, z = 0
    · refine ⟨0, fun p hp ↦ ⟨0, ?_⟩⟩
      rcases Set.mem_insert_iff.mp hp with rfl | hp_s
      · simp
      · simp [hzero p hp_s]
    · push Not at hzero
      obtain ⟨z₀, hz₀, hz₀_ne⟩ := hzero
      refine ⟨z₀, fun p hp ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hp with rfl | hp_s
      · exact ⟨0, by simp⟩
      · obtain ⟨r, hr⟩ := (complexAreaCLM_eq_zero_iff_exists_smul hz₀_ne).mp (h z₀ hz₀ p hp_s)
        exact ⟨r, by simp [hr]⟩

/-- Planar complex angular momentum
$J_{\mathbb{C}}(m, q, v) = \sum_k m_k (x_k \dot y_k - y_k \dot x_k)$ specialized from
`PaperLib.Dynamics.angularMomentumBilin` with `PaperLib.Dynamics.complexAreaCLM`. -/
noncomputable def angularMomentumComplex {N : ℕ} (m : Fin N → ℝ) (q v : Fin N → ℂ) : ℝ :=
  angularMomentumBilin complexAreaCLM m q v

lemma angularMomentumComplex_def {N : ℕ} (m : Fin N → ℝ) (q v : Fin N → ℂ) :
    angularMomentumComplex m q v = angularMomentumBilin complexAreaCLM m q v := by rfl

@[simp, grind =]
lemma angularMomentumComplex_apply {N : ℕ} (m : Fin N → ℝ) (q v : Fin N → ℂ) :
    angularMomentumComplex m q v = ∑ k, m k * ((q k).re * (v k).im - (q k).im * (v k).re) := by
  simp [angularMomentumComplex_def]

/-- Pointwise time derivative of planar complex angular momentum vanishes along any Newtonian
$N$-body solution in $\mathbb{C}$. -/
theorem hasDerivAt_angularMomentumComplex {N : ℕ} {m : Fin N → ℝ} {q : ℝ → Fin N → ℂ}
    {I : Set ℝ} (hsol : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt
      (fun s ↦ angularMomentumComplex m (q s) (fun k ↦ deriv (fun u ↦ q u k) s)) 0 t := by
  simpa only [angularMomentumComplex_def] using
    hasDerivAt_angularMomentumBilin complexAreaCLM complexAreaCLM_self hsol ht

/-- **Conservation of planar complex angular momentum** along any Newtonian $N$-body solution in
$\mathbb{C}$ on an order-connected set $I \subseteq \mathbb{R}$. -/
theorem angularMomentumComplex_eq_of_isNewtonianSolutionOn {N : ℕ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → ℂ} {I : Set ℝ} (hI : I.OrdConnected) (hsol : IsNewtonianSolutionOn m q I)
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    angularMomentumComplex m (q t) (fun k ↦ deriv (fun u ↦ q u k) t) =
      angularMomentumComplex m (q t₀) (fun k ↦ deriv (fun u ↦ q u k) t₀) := by
  simpa only [angularMomentumComplex_def] using
    angularMomentumBilin_eq_of_isNewtonianSolutionOn complexAreaCLM complexAreaCLM_self hI hsol ht
      ht₀

end ComplexArea

/-! ### Domain-authentic circular orbit and negative witnesses -/

section Witnesses

private lemma hasDerivAt_cexp_I_half (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((s : ℂ) / 2)))
      (Complex.exp (Complex.I * ((t : ℂ) / 2)) * (Complex.I / 2)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((s : ℂ) / 2)) (Complex.I / 2) t := by
    have hreal : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) / 2)) (1 / 2 : ℂ) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).div_const (2 : ℂ)
    simpa [div_eq_mul_inv] using hreal.const_mul Complex.I
  exact hlin.cexp

private lemma norm_cexp_I_half (t : ℝ) : ‖Complex.exp (Complex.I * ((t : ℂ) / 2))‖ = 1 := by
  rw [show Complex.I * ((t : ℂ) / 2) = ↑(t / 2) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (t / 2)

private lemma norm_circular_diff (t : ℝ) :
    ‖Complex.exp (Complex.I * ((t : ℂ) / 2)) - -Complex.exp (Complex.I * ((t : ℂ) / 2))‖ = 2 := by
  have h : Complex.exp (Complex.I * ((t : ℂ) / 2)) - -Complex.exp (Complex.I * ((t : ℂ) / 2)) =
      (2 : ℝ) • Complex.exp (Complex.I * ((t : ℂ) / 2)) := by
    rw [sub_neg_eq_add, ← two_smul ℝ]
  rw [h, norm_smul, Real.norm_of_nonneg zero_le_two, norm_cexp_I_half, mul_one]

/-- The equal-mass rotating circular two-body Kepler orbit
$t \mapsto ![e^{it/2}, -e^{it/2}]$ in $\mathbb{C}$ solves Newton's equations globally on
$\mathbb{R}$. -/
theorem isNewtonianSolutionOn_circularTwoBody :
    IsNewtonianSolutionOn (fun _ : Fin 2 ↦ (1 : ℝ))
      (fun t ↦ ![Complex.exp (Complex.I * ((t : ℂ) / 2)),
        -Complex.exp (Complex.I * ((t : ℂ) / 2))]) Set.univ := by
  refine isNewtonianSolutionOn_iff.mpr fun t _ ↦ ?_
  let q : ℝ → Fin 2 → ℂ :=
    fun s ↦ ![Complex.exp (Complex.I * ((s : ℂ) / 2)), -Complex.exp (Complex.I * ((s : ℂ) / 2))]
  have h0_ne : q t 0 ≠ q t 1 := fun heq ↦ by
    have h0 : ‖q t 0 - q t 1‖ = 0 := by rw [heq, sub_self, norm_zero]
    dsimp [q] at h0
    linarith [norm_circular_diff t]
  have hcf : IsCollisionFree (q t) := isCollisionFree_iff.mpr fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact h0_ne | exact h0_ne.symm
  have hd0 : ∀ s : ℝ, HasDerivAt (fun u ↦ q u 0)
      (Complex.exp (Complex.I * ((s : ℂ) / 2)) * (Complex.I / 2)) s := hasDerivAt_cexp_I_half
  have hd1 : ∀ s : ℝ, HasDerivAt (fun u ↦ q u 1)
      (-(Complex.exp (Complex.I * ((s : ℂ) / 2)) * (Complex.I / 2))) s :=
    fun s ↦ (hasDerivAt_cexp_I_half s).neg
  have hdd0 : HasDerivAt (fun s ↦ deriv (fun u ↦ q u 0) s)
      ((Complex.exp (Complex.I * ((t : ℂ) / 2)) * (Complex.I / 2)) * (Complex.I / 2)) t := by
    have hev : (fun s : ℝ ↦ deriv (fun u ↦ q u 0) s) =
        fun s : ℝ ↦ Complex.exp (Complex.I * ((s : ℂ) / 2)) * (Complex.I / 2) :=
      funext fun s ↦ (hd0 s).deriv
    rw [hev]
    exact (hasDerivAt_cexp_I_half t).mul_const (Complex.I / 2)
  have hdd1 : HasDerivAt (fun s ↦ deriv (fun u ↦ q u 1) s)
      (-((Complex.exp (Complex.I * ((t : ℂ) / 2)) * (Complex.I / 2)) * (Complex.I / 2))) t := by
    have hev : (fun s : ℝ ↦ deriv (fun u ↦ q u 1) s) =
        fun s : ℝ ↦ -(Complex.exp (Complex.I * ((s : ℂ) / 2)) * (Complex.I / 2)) :=
      funext fun s ↦ (hd1 s).deriv
    rw [hev]
    exact ((hasDerivAt_cexp_I_half t).mul_const (Complex.I / 2)).neg
  have hI2 : (Complex.I / 2) * (Complex.I / 2) = (-1 / 4 : ℂ) := by
    calc (Complex.I / 2) * (Complex.I / 2)
        = (Complex.I * Complex.I) / 4 := by ring
      _ = (-1 : ℂ) / 4 := by rw [Complex.I_mul_I]
      _ = (-1 / 4 : ℂ) := by ring
  refine ⟨hcf, fun k ↦ ?_⟩
  match k with
  | 0 =>
    refine ⟨(hd0 t).differentiableAt, hdd0.congr_deriv ?_⟩
    rw [newtonianGrad_apply, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      Finset.sum_singleton]
    dsimp [q]
    rw [norm_circular_diff t, mul_assoc, hI2]
    norm_num [Complex.real_smul]
    ring
  | 1 =>
    refine ⟨(hd1 t).differentiableAt, hdd1.congr_deriv ?_⟩
    rw [newtonianGrad_apply, show Finset.univ.erase (1 : Fin 2) = {0} by decide,
      Finset.sum_singleton, norm_sub_rev]
    dsimp [q]
    rw [norm_circular_diff t, mul_assoc, hI2]
    norm_num [Complex.real_smul]
    ring

/-- The rotating circular two-body Kepler orbit has zero total linear momentum. -/
theorem linearMomentum_circularTwoBody (t : ℝ) :
    linearMomentum (fun _ : Fin 2 ↦ (1 : ℝ))
      (fun k ↦ deriv (fun u : ℝ ↦
        ![Complex.exp (Complex.I * ((u : ℂ) / 2)),
          -Complex.exp (Complex.I * ((u : ℂ) / 2))] k) t) = 0 := by
  have hd0 : deriv (fun u : ℝ ↦ Complex.exp (Complex.I * ((u : ℂ) / 2))) t =
      Complex.exp (Complex.I * ((t : ℂ) / 2)) * (Complex.I / 2) :=
    (hasDerivAt_cexp_I_half t).deriv
  have hd1 : deriv (fun u : ℝ ↦ -Complex.exp (Complex.I * ((u : ℂ) / 2))) t =
      -(Complex.exp (Complex.I * ((t : ℂ) / 2)) * (Complex.I / 2)) :=
    (hasDerivAt_cexp_I_half t).neg.deriv
  rw [linearMomentum_def, Fin.sum_univ_two]
  simp [hd0, hd1]

/-- The rotating circular two-body Kepler orbit has stationary barycenter at $0$. -/
theorem barycenter_circularTwoBody (t : ℝ) :
    barycenter (fun _ : Fin 2 ↦ (1 : ℝ))
      ![Complex.exp (Complex.I * ((t : ℂ) / 2)),
        -Complex.exp (Complex.I * ((t : ℂ) / 2))] = 0 := by
  rw [barycenter_eq_smul_linearMomentum, linearMomentum_def, Fin.sum_univ_two]
  simp

/-- The rotating circular two-body Kepler orbit has constant nonzero planar complex angular momentum
$J_{\mathbb{C}} = 1 \ne 0$. -/
theorem angularMomentumComplex_circularTwoBody (t : ℝ) :
    angularMomentumComplex (fun _ : Fin 2 ↦ (1 : ℝ))
      ![Complex.exp (Complex.I * ((t : ℂ) / 2)), -Complex.exp (Complex.I * ((t : ℂ) / 2))]
      (fun k ↦ deriv (fun u : ℝ ↦
        ![Complex.exp (Complex.I * ((u : ℂ) / 2)),
          -Complex.exp (Complex.I * ((u : ℂ) / 2))] k) t) = 1 := by
  set z : ℂ := Complex.exp (Complex.I * ((t : ℂ) / 2))
  have hd0 : deriv (fun u : ℝ ↦ Complex.exp (Complex.I * ((u : ℂ) / 2))) t = z * (Complex.I / 2) :=
    (hasDerivAt_cexp_I_half t).deriv
  have hd1 : deriv (fun u : ℝ ↦ -Complex.exp (Complex.I * ((u : ℂ) / 2))) t =
      -(z * (Complex.I / 2)) :=
    (hasDerivAt_cexp_I_half t).neg.deriv
  have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hsq : Complex.normSq z = 1 := by rw [← Complex.sq_norm, norm_cexp_I_half, one_pow]
    rwa [Complex.normSq_apply, ← sq, ← sq] at hsq
  rw [angularMomentumComplex_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hd0, hd1,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.I_re, Complex.I_im]
  linarith

/-- The rotating circular two-body Kepler orbit has constant mechanical energy $H = -1 / 4$. -/
theorem newtonianEnergy_circularTwoBody (t : ℝ) :
    newtonianEnergy (fun _ : Fin 2 ↦ (1 : ℝ))
      ![Complex.exp (Complex.I * ((t : ℂ) / 2)), -Complex.exp (Complex.I * ((t : ℂ) / 2))]
      (fun k ↦ deriv (fun u : ℝ ↦
        ![Complex.exp (Complex.I * ((u : ℂ) / 2)),
          -Complex.exp (Complex.I * ((u : ℂ) / 2))] k) t) = -1 / 4 := by
  set z : ℂ := Complex.exp (Complex.I * ((t : ℂ) / 2))
  have hd0 : deriv (fun u : ℝ ↦ Complex.exp (Complex.I * ((u : ℂ) / 2))) t = z * (Complex.I / 2) :=
    (hasDerivAt_cexp_I_half t).deriv
  have hd1 : deriv (fun u : ℝ ↦ -Complex.exp (Complex.I * ((u : ℂ) / 2))) t =
      -(z * (Complex.I / 2)) :=
    (hasDerivAt_cexp_I_half t).neg.deriv
  have hv_norm : ‖z * (Complex.I / 2)‖ = 1 / 2 := by
    rw [norm_mul, norm_cexp_I_half, one_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
  have hkin : massNormSq (fun _ : Fin 2 ↦ (1 : ℝ))
      (fun k ↦ deriv (fun u : ℝ ↦
        ![Complex.exp (Complex.I * ((u : ℂ) / 2)),
          -Complex.exp (Complex.I * ((u : ℂ) / 2))] k) t) = 1 / 2 := by
    rw [massNormSq_eq_sum, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hd0, hd1,
      norm_neg, hv_norm]
    norm_num
  have hpot : newtonianPotential (fun _ : Fin 2 ↦ (1 : ℝ))
      ![Complex.exp (Complex.I * ((t : ℂ) / 2)), -Complex.exp (Complex.I * ((t : ℂ) / 2))] =
      1 / 2 := by
    rw [newtonianPotential_def,
      show Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} by decide,
      Finset.sum_singleton]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_circular_diff t]
    norm_num
  rw [newtonianEnergy_def, hkin, hpot]
  norm_num

/-- Non-collinearity witness via `PaperLib.Dynamics.complexAreaCLM`: $\{0, 1, i\}$ is not
$\mathbb{R}$-collinear in $\mathbb{C}$. -/
theorem not_collinear_zero_one_I :
    ¬ Collinear ℝ (insert (0 : ℂ) (Set.range ![(1 : ℂ), Complex.I])) := by
  rw [collinear_insert_zero_iff_complexAreaCLM_eq_zero]
  intro h
  have h01 := h 1 ⟨0, rfl⟩ Complex.I ⟨1, rfl⟩
  simp at h01

/-- Collinearity witness via `PaperLib.Dynamics.complexAreaCLM`: $\{0, 1, 2\}$ is
$\mathbb{R}$-collinear in $\mathbb{C}$. -/
theorem collinear_zero_one_two :
    Collinear ℝ (insert (0 : ℂ) (Set.range ![(1 : ℂ), (2 : ℂ)])) := by
  rw [collinear_insert_zero_iff_complexAreaCLM_eq_zero]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  fin_cases i <;> fin_cases j <;> simp

/-- Non-solution witness: the stationary collision-free planar configuration $t \mapsto ![-1, 1]$ is
not a Newtonian solution on $\mathbb{R}$, even though its angular momentum vanishes. -/
theorem not_isNewtonianSolutionOn_const_pair_neg_self :
    ¬ IsNewtonianSolutionOn (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : ℝ ↦ ![(-1 : ℂ), 1]) Set.univ ∧
      angularMomentumComplex (fun _ : Fin 2 ↦ (1 : ℝ)) ![(-1 : ℂ), 1] 0 = 0 := by
  refine ⟨fun hsol ↦ ?_, by simp⟩
  have h0 : HasDerivAt (fun s ↦ deriv (fun _ : ℝ ↦ (-1 : ℂ)) s) 0 0 := by
    simpa only [deriv_const] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  have hgrad0 : newtonianGrad (fun _ : Fin 2 ↦ (1 : ℝ)) ![(-1 : ℂ), 1] 0 = 0 :=
    (hsol.hasDerivAt_deriv (Set.mem_univ 0) 0).unique h0
  rw [newtonianGrad_apply, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
    Finset.sum_singleton] at hgrad0
  simp only [Complex.real_smul, one_div, Matrix.cons_val_one, Matrix.cons_val_zero] at hgrad0
  norm_num at hgrad0

end Witnesses

end PaperLib.Dynamics
