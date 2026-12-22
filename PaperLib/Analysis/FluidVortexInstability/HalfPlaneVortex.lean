module

public import PaperLib.Analysis.FluidVortexInstability.KirchhoffVortex

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Routh–Kirchhoff Method-of-Images Point-Vortex Dynamics on the Upper Half-Plane

This module develops the method-of-images formulation for finitely many inviscid point vortices on
the open upper half-plane $\mathbb{R}^2_+ \cong \{z \in \mathbb{C}: \mathrm{Im}\,z > 0\}$ bounded
by an impermeable slip wall $\mathrm{Im}\,z = 0$. Reflecting each vortex at $z_k$ with circulation
$\Gamma_k$ to an opposite-signed mirror image at $\overline{z_k}$ with circulation $-\Gamma_k$
embeds upper half-plane Routh–Kirchhoff vortex dynamics into whole-plane Kirchhoff dynamics on
$\iota \oplus \iota$, yielding smoothness and local Lipschitz regularity of the half-plane velocity
field, the Routh–Kirchhoff logarithmic Hamiltonian with boundary self-interaction, symplectic
coordinate partial derivatives, conservation of horizontal impulse and energy, and uniform
horizontal translation of a single half-plane vortex.

## Main declarations

* `TauCeti.PDE.IsUpperHalfPlaneVortexConfig`, `TauCeti.PDE.upperHalfPlaneConfigSet`: collision-free
  configurations $z: \iota \to \mathbb{C}$ in the open upper half-plane $\mathrm{Im}\,z_j > 0$,
  forming an open subset of $\mathbb{C}^\iota$ when $\iota$ is finite.
* `TauCeti.PDE.mirrorCirculation`, `TauCeti.PDE.mirrorConfig`: doubled circulation tuple
  $(\Gamma, -\Gamma)$ and reflected position tuple $(z, \overline{z})$ on $\iota \oplus \iota$.
* `TauCeti.PDE.conj_planarBiotSavartKernel`: conjugation anti-equivariance
  $\overline{K(w)} = -K(\overline{w})$ of the planar Biot–Savart kernel.
* `TauCeti.PDE.halfPlaneVortexVelocity`, `TauCeti.PDE.IsHalfPlaneVortexTrajectoryOn`:
  Routh–Kirchhoff method-of-images velocity field and trajectory predicate on the upper half-plane,
  with smoothness (`TauCeti.PDE.contDiffOn_halfPlaneVortexVelocity`), local Lipschitz regularity
  (`TauCeti.PDE.locallyLipschitzOn_halfPlaneVortexVelocity`), and exact equivalence to whole-plane
  Kirchhoff trajectories of the mirror system
  (`TauCeti.PDE.isHalfPlaneVortexTrajectoryOn_iff_mirror`).
* `TauCeti.PDE.halfPlaneVortexHamiltonian`: Routh–Kirchhoff Hamiltonian
  $H^{\mathbb{H}}_\Gamma(z) = \frac{1}{2} H_{(\Gamma, -\Gamma)}(z, \overline{z})$, its explicit
  logarithmic decomposition (`TauCeti.PDE.halfPlaneVortexHamiltonian_eq_sum_erase`), symplectic
  Fréchet and coordinate derivatives (`TauCeti.PDE.hasFDerivAt_halfPlaneVortexHamiltonian`,
  `TauCeti.PDE.hasDerivAt_halfPlaneVortexHamiltonian_re`,
  `TauCeti.PDE.hasDerivAt_halfPlaneVortexHamiltonian_im`), horizontal translation invariance, and
  positive dilation law.
* `TauCeti.PDE.halfPlaneImpulse`, `TauCeti.PDE.IsHalfPlaneVortexTrajectoryOn.halfPlaneImpulse_eq`,
  `TauCeti.PDE.IsHalfPlaneVortexTrajectoryOn.halfPlaneVortexHamiltonian_eq`: horizontal impulse
  $I_\Gamma(z) = \sum_j \Gamma_j \mathrm{Im}\,z_j$ and exact conservation laws on convex time sets.
* `TauCeti.PDE.singleHalfPlaneVortex`,
  `TauCeti.PDE.isHalfPlaneVortexTrajectoryOn_singleHalfPlaneVortex`,
  `TauCeti.PDE.not_isHalfPlaneVortexTrajectoryOn_const_single`: uniform horizontal propagation of a
  single vortex parallel to the boundary at speed $\frac{|\gamma|}{4 \pi y_0}$, contrasted with the
  impossibility of stationary single-vortex equilibria for $\gamma \neq 0$.

## Source correspondence

* — module overview and upper
  half-plane method-of-images setup.
* — `TauCeti.PDE.IsUpperHalfPlaneVortexConfig`,
  `TauCeti.PDE.upperHalfPlaneConfigSet`, `TauCeti.PDE.mirrorCirculation`,
  `TauCeti.PDE.mirrorConfig`, `TauCeti.PDE.halfPlaneVortexVelocity`,
  `TauCeti.PDE.halfPlaneVortexVelocity_eq_sum_erase`, `TauCeti.PDE.IsHalfPlaneVortexTrajectoryOn`,
  `TauCeti.PDE.halfPlaneVortexHamiltonian`, `TauCeti.PDE.halfPlaneImpulse`.
* — `TauCeti.PDE.conj_planarBiotSavartKernel`,
  `TauCeti.PDE.isOpen_upperHalfPlaneConfigSet`,
  `TauCeti.PDE.IsUpperHalfPlaneVortexConfig.pairwise_ne_mirrorConfig`,
  `TauCeti.PDE.halfPlaneVortexVelocity_eq_kirchhoffVelocity_mirror_inl`,
  `TauCeti.PDE.kirchhoffVelocity_mirror_inr_eq_conj`,
  `TauCeti.PDE.contDiffOn_halfPlaneVortexVelocity`,
  `TauCeti.PDE.locallyLipschitzOn_halfPlaneVortexVelocity`,
  `TauCeti.PDE.isHalfPlaneVortexTrajectoryOn_iff_mirror`,
  `TauCeti.PDE.halfPlaneVortexHamiltonian_eq_sum_erase`,
  `TauCeti.PDE.hasFDerivAt_halfPlaneVortexHamiltonian`,
  `TauCeti.PDE.fderiv_halfPlaneVortexHamiltonian_apply`,
  `TauCeti.PDE.hasDerivAt_halfPlaneVortexHamiltonian_re`,
  `TauCeti.PDE.hasDerivAt_halfPlaneVortexHamiltonian_im`,
  `TauCeti.PDE.halfPlaneVortexHamiltonian_add_ofReal`,
  `TauCeti.PDE.halfPlaneVortexHamiltonian_smul_pos`,
  `TauCeti.PDE.linearImpulse_mirrorConfig`,
  `TauCeti.PDE.IsHalfPlaneVortexTrajectoryOn.halfPlaneImpulse_eq`,
  `TauCeti.PDE.IsHalfPlaneVortexTrajectoryOn.halfPlaneVortexHamiltonian_eq`.
* — `TauCeti.PDE.singleHalfPlaneVortex`,
  `TauCeti.PDE.isHalfPlaneVortexTrajectoryOn_singleHalfPlaneVortex`,
  `TauCeti.PDE.norm_deriv_singleHalfPlaneVortex`,
  `TauCeti.PDE.not_isHalfPlaneVortexTrajectoryOn_const_single`.

## References

* Boris Khesin, Hanchun Wang, *The Golden Ratio and Hydrodynamics*, arXiv:2104.02225 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open ContinuousLinearMap InnerProductSpace Set
open scoped ContDiff InnerProductSpace

/-! ### Configuration space, mirror reflection lift, and Biot–Savart conjugation symmetry -/

section HalfPlaneConfig

/-- **Conjugation anti-equivariance of the planar Biot–Savart kernel.** Reflecting across the real
axis reverses vortex orientation: $\overline{K(w)} = -K(\overline{w})$ for all $w \in \mathbb{C}$.
-/
@[simp, grind =]
theorem conj_planarBiotSavartKernel (w : ℂ) :
    starRingEnd ℂ (planarBiotSavartKernel w) = -planarBiotSavartKernel (starRingEnd ℂ w) := by
  rw [planarBiotSavartKernel_eq_smul, planarBiotSavartKernel_eq_smul, Complex.real_smul,
    Complex.real_smul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.norm_conj]
  ring

variable {ι : Type*}

/-- An indexed tuple $z : \iota \to \mathbb{C}$ is an admissible upper half-plane point-vortex
configuration if every vortex lies strictly above the boundary ($\mathrm{Im}\,z_j > 0$) and the
vortex centers are pairwise distinct. -/
def IsUpperHalfPlaneVortexConfig (z : ι → ℂ) : Prop :=
  (∀ j, 0 < (z j).im) ∧ Pairwise fun j k ↦ z j ≠ z k

/-- Definitional unfolding of `IsUpperHalfPlaneVortexConfig`. -/
theorem isUpperHalfPlaneVortexConfig_def (z : ι → ℂ) :
    IsUpperHalfPlaneVortexConfig z = ((∀ j, 0 < (z j).im) ∧ Pairwise fun j k ↦ z j ≠ z k) := rfl

@[simp, grind =]
theorem isUpperHalfPlaneVortexConfig_iff {z : ι → ℂ} :
    IsUpperHalfPlaneVortexConfig z ↔ (∀ j, 0 < (z j).im) ∧ Pairwise fun j k ↦ z j ≠ z k :=
  Iff.rfl

/-- Strict positivity of the vertical coordinate $\mathrm{Im}\,z_j > 0$ for each vortex in an
upper half-plane configuration. -/
theorem IsUpperHalfPlaneVortexConfig.im_pos {z : ι → ℂ}
    (hz : IsUpperHalfPlaneVortexConfig z) (j : ι) :
    0 < (z j).im :=
  hz.1 j

/-- Pairwise distinctness of vortex positions in an upper half-plane configuration. -/
theorem IsUpperHalfPlaneVortexConfig.pairwise_ne {z : ι → ℂ}
    (hz : IsUpperHalfPlaneVortexConfig z) :
    Pairwise fun j k ↦ z j ≠ z k :=
  hz.2

/-- Every vortex in the open upper half-plane is distinct from every mirror image in the open lower
half-plane: $z_j \neq \overline{z_k}$ for all $j, k \in \iota$. -/
theorem IsUpperHalfPlaneVortexConfig.ne_conj {z : ι → ℂ}
    (hz : IsUpperHalfPlaneVortexConfig z) (j k : ι) :
    z j ≠ starRingEnd ℂ (z k) := by
  intro h
  have him := congr_arg Complex.im h
  rw [Complex.conj_im] at him
  linarith [hz.im_pos j, hz.im_pos k]

/-- The open configuration space $\{z : \iota \to \mathbb{C} \mid \mathrm{Im}\,z_j > 0 \text{ and }
z_j \neq z_k \text{ for } j \neq k\}$ of collision-free point vortices in the upper half-plane. -/
def upperHalfPlaneConfigSet (ι : Type*) : Set (ι → ℂ) :=
  {z | IsUpperHalfPlaneVortexConfig z}

/-- Definitional unfolding of `upperHalfPlaneConfigSet`. -/
theorem upperHalfPlaneConfigSet_def (ι : Type*) :
    upperHalfPlaneConfigSet ι = {z | IsUpperHalfPlaneVortexConfig z} := rfl

@[simp, grind =]
theorem mem_upperHalfPlaneConfigSet_iff {z : ι → ℂ} :
    z ∈ upperHalfPlaneConfigSet ι ↔ IsUpperHalfPlaneVortexConfig z :=
  Iff.rfl

/-- **Openness of the upper half-plane configuration space.** For any finite index type $\iota$,
`upperHalfPlaneConfigSet ι` is open in $\mathbb{C}^\iota$. -/
theorem isOpen_upperHalfPlaneConfigSet [Finite ι] :
    IsOpen (upperHalfPlaneConfigSet ι) := by
  have heq : upperHalfPlaneConfigSet ι =
      (⋂ j : ι, {z : ι → ℂ | 0 < (z j).im}) ∩
        ⋂ j : ι, ⋂ k : {k : ι // j ≠ k}, {z : ι → ℂ | z j ≠ z k} := by
    ext z
    simp [upperHalfPlaneConfigSet, IsUpperHalfPlaneVortexConfig, Pairwise]
  rw [heq]
  refine IsOpen.inter ?_ ?_
  · exact isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply j))
  · exact isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun k ↦
      isOpen_ne_fun (continuous_apply j) (continuous_apply k.val)

/-- Doubled mirror circulation tuple $(\Gamma, -\Gamma) : \iota \oplus \iota \to \mathbb{R}$
assigning $-\Gamma_j$ to the reflected image of vortex $j$. -/
def mirrorCirculation (Γ : ι → ℝ) : ι ⊕ ι → ℝ :=
  Sum.elim Γ (-Γ)

/-- Definitional unfolding of `mirrorCirculation`. -/
theorem mirrorCirculation_def (Γ : ι → ℝ) :
    mirrorCirculation Γ = Sum.elim Γ (-Γ) := rfl

@[simp, grind =]
theorem mirrorCirculation_inl (Γ : ι → ℝ) (j : ι) :
    mirrorCirculation Γ (Sum.inl j) = Γ j := rfl

@[simp, grind =]
theorem mirrorCirculation_inr (Γ : ι → ℝ) (j : ι) :
    mirrorCirculation Γ (Sum.inr j) = -Γ j := rfl

/-- The doubled mirror system $(\Gamma, -\Gamma)$ always has zero net circulation. -/
@[grind =]
theorem totalCirculation_mirrorCirculation [Fintype ι] (Γ : ι → ℝ) :
    totalCirculation (mirrorCirculation Γ) = 0 := by
  rw [totalCirculation_apply, Fintype.sum_sum_type]
  simp [Finset.sum_neg_distrib]

/-- Doubled mirror vortex configuration $(z, \overline{z}) : \iota \oplus \iota \to \mathbb{C}$
placing opposite-signed image vortices at complex-conjugate positions in the lower half-plane. -/
def mirrorConfig (z : ι → ℂ) : ι ⊕ ι → ℂ :=
  Sum.elim z (fun j ↦ starRingEnd ℂ (z j))

/-- Definitional unfolding of `mirrorConfig`. -/
theorem mirrorConfig_def (z : ι → ℂ) :
    mirrorConfig z = Sum.elim z (fun j ↦ starRingEnd ℂ (z j)) := rfl

@[simp, grind =]
theorem mirrorConfig_inl (z : ι → ℂ) (j : ι) :
    mirrorConfig z (Sum.inl j) = z j := rfl

@[simp, grind =]
theorem mirrorConfig_inr (z : ι → ℂ) (j : ι) :
    mirrorConfig z (Sum.inr j) = starRingEnd ℂ (z j) := rfl

/-- **Collision-freeness of the mirror lift.** Whenever $z$ is an admissible upper half-plane
vortex configuration, all $2|\iota|$ positions in `mirrorConfig z` are pairwise distinct. -/
theorem IsUpperHalfPlaneVortexConfig.pairwise_ne_mirrorConfig {z : ι → ℂ}
    (hz : IsUpperHalfPlaneVortexConfig z) :
    Pairwise fun a b ↦ mirrorConfig z a ≠ mirrorConfig z b := by
  intro a b hab
  rcases a with j | j <;> rcases b with k | k
  · exact hz.pairwise_ne fun hjk ↦ hab (congrArg Sum.inl hjk)
  · exact hz.ne_conj j k
  · exact (hz.ne_conj k j).symm
  · simp only [mirrorConfig_inr]
    exact fun h ↦ hz.pairwise_ne (fun hjk ↦ hab (congrArg Sum.inr hjk))
      ((RingHom.injective (starRingEnd ℂ)) h)

end HalfPlaneConfig

/-! ### Half-plane Routh–Kirchhoff velocity, regularity, and mirror trajectory equivalence -/

section HalfPlaneVelocity

variable {ι : Type*} [Fintype ι]

/-- The Routh–Kirchhoff upper half-plane point-vortex velocity field at index $j \in \iota$,
combining direct Biot–Savart advection from physical vortices $z_k$ with opposite-circulation image
advection from reflected vortices $\overline{z_k}$:
$V^{\mathbb{H}}_\Gamma(z)_j = \sum_k \Gamma_k K(z_j - z_k)
- \sum_k \Gamma_k K(z_j - \overline{z_k})$. -/
def halfPlaneVortexVelocity (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) : ℂ :=
  ∑ k, Γ k • planarBiotSavartKernel (z j - z k) -
    ∑ k, Γ k • planarBiotSavartKernel (z j - starRingEnd ℂ (z k))

/-- Definitional unfolding of `halfPlaneVortexVelocity`. -/
theorem halfPlaneVortexVelocity_def (Γ : ι → ℝ) (z : ι → ℂ) :
    halfPlaneVortexVelocity Γ z = fun j ↦
      ∑ k, Γ k • planarBiotSavartKernel (z j - z k) -
        ∑ k, Γ k • planarBiotSavartKernel (z j - starRingEnd ℂ (z k)) := rfl

@[simp, grind =]
theorem halfPlaneVortexVelocity_apply (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) :
    halfPlaneVortexVelocity Γ z j =
      ∑ k, Γ k • planarBiotSavartKernel (z j - z k) -
        ∑ k, Γ k • planarBiotSavartKernel (z j - starRingEnd ℂ (z k)) := rfl

/-- Off-diagonal direct-interaction formula for `halfPlaneVortexVelocity`, isolating physical
pair interactions $k \neq j$ while retaining all image interactions (including $k = j$). -/
theorem halfPlaneVortexVelocity_eq_sum_erase [DecidableEq ι] (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) :
    halfPlaneVortexVelocity Γ z j =
      ∑ k ∈ Finset.univ.erase j, Γ k • planarBiotSavartKernel (z j - z k) -
        ∑ k, Γ k • planarBiotSavartKernel (z j - starRingEnd ℂ (z k)) := by
  rw [halfPlaneVortexVelocity_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  simp

/-- **Physical-component mirror velocity identity.** The upper half-plane velocity at $j$ equals
the whole-plane Kirchhoff velocity of the doubled mirror system evaluated at `Sum.inl j`. -/
theorem halfPlaneVortexVelocity_eq_kirchhoffVelocity_mirror_inl
    (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) :
    halfPlaneVortexVelocity Γ z j =
      kirchhoffVelocity (mirrorCirculation Γ) (mirrorConfig z) (Sum.inl j) := by
  rw [kirchhoffVelocity_apply, Fintype.sum_sum_type]
  simp [halfPlaneVortexVelocity_apply, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- **Image-component mirror velocity identity.** In the doubled mirror system, the whole-plane
Kirchhoff velocity at image index `Sum.inr j` is the complex conjugate of the physical half-plane
velocity at $j$, ensuring reflection equivariance across $\mathrm{Im}\,z = 0$. -/
theorem kirchhoffVelocity_mirror_inr_eq_conj (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) :
    kirchhoffVelocity (mirrorCirculation Γ) (mirrorConfig z) (Sum.inr j) =
      starRingEnd ℂ (halfPlaneVortexVelocity Γ z j) := by
  rw [kirchhoffVelocity_apply, Fintype.sum_sum_type, halfPlaneVortexVelocity_apply, map_sub,
    map_sum, map_sum]
  simp only [mirrorCirculation_inl, mirrorCirculation_inr, mirrorConfig_inl, mirrorConfig_inr,
    Complex.real_smul, Complex.ofReal_neg, map_mul, Complex.conj_ofReal,
    conj_planarBiotSavartKernel, map_sub, Complex.conj_conj, neg_mul, mul_neg,
    Finset.sum_neg_distrib]
  abel

/-- **Smoothness of the half-plane vortex velocity field.** For every smoothness order $n$,
`halfPlaneVortexVelocity Γ` is $C^n$ over $\mathbb{R}$ on `upperHalfPlaneConfigSet ι`. -/
theorem contDiffOn_halfPlaneVortexVelocity (Γ : ι → ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (halfPlaneVortexVelocity Γ) (upperHalfPlaneConfigSet ι) := by
  rw [contDiffOn_pi]
  intro j
  have hdir : ∀ k : ι, ContDiffOn ℝ n
      (fun z : ι → ℂ ↦ Γ k • planarBiotSavartKernel (z j - z k))
      (upperHalfPlaneConfigSet ι) := fun k ↦ by
    rcases eq_or_ne j k with rfl | hjk
    · simp only [sub_self, planarBiotSavartKernel_zero, smul_zero]
      exact contDiffOn_const
    · intro z hz
      have hne : z j - z k ≠ 0 := sub_ne_zero.mpr (hz.pairwise_ne hjk)
      have hsub : ContDiffAt ℝ n (fun w : ι → ℂ ↦ w j - w k) z :=
        (contDiffAt_apply ℝ _ j z).sub (contDiffAt_apply ℝ _ k z)
      exact ((contDiffAt_planarBiotSavartKernel hne).comp z hsub).const_smul (Γ k)
        |>.contDiffWithinAt
  have himg : ∀ k : ι, ContDiffOn ℝ n
      (fun z : ι → ℂ ↦ Γ k • planarBiotSavartKernel (z j - starRingEnd ℂ (z k)))
      (upperHalfPlaneConfigSet ι) := fun k z hz ↦ by
    have hne : z j - starRingEnd ℂ (z k) ≠ 0 := sub_ne_zero.mpr (hz.ne_conj j k)
    have hsub : ContDiffAt ℝ n (fun w : ι → ℂ ↦ w j - Complex.conjCLE (w k)) z :=
      (contDiffAt_apply ℝ _ j z).sub (Complex.conjCLE.contDiff.contDiffAt.comp z
        (contDiffAt_apply ℝ _ k z))
    exact ((contDiffAt_planarBiotSavartKernel hne).comp z hsub).const_smul (Γ k)
      |>.contDiffWithinAt
  simpa only [halfPlaneVortexVelocity_apply] using
    (ContDiffOn.sum fun k _ ↦ hdir k).sub (ContDiffOn.sum fun k _ ↦ himg k)

/-- **Local Lipschitz regularity of the half-plane vortex velocity field.** On the open
configuration space `upperHalfPlaneConfigSet ι`, `halfPlaneVortexVelocity Γ` is locally Lipschitz,
guaranteeing local well-posedness and maximal-solution uniqueness for the Routh–Kirchhoff ODE. -/
theorem locallyLipschitzOn_halfPlaneVortexVelocity (Γ : ι → ℝ) :
    LocallyLipschitzOn (upperHalfPlaneConfigSet ι) (halfPlaneVortexVelocity Γ) := by
  intro z hz
  have hc1 : ContDiffAt ℝ 1 (halfPlaneVortexVelocity Γ) z :=
    (contDiffOn_halfPlaneVortexVelocity Γ 1).contDiffAt
      (isOpen_upperHalfPlaneConfigSet.mem_nhds hz)
  obtain ⟨K, t, ht, hlip⟩ := hc1.exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩

/-- A time-indexed configuration $z : \mathbb{R} \to \iota \to \mathbb{C}$ is an upper half-plane
Routh–Kirchhoff point-vortex trajectory on $J \subseteq \mathbb{R}$ if $z(t)$ lies in
`upperHalfPlaneConfigSet ι` at every $t \in J$ and each coordinate $s \mapsto z_j(s)$ has
derivative `halfPlaneVortexVelocity Γ (z t) j` within $J$ at $t$. -/
def IsHalfPlaneVortexTrajectoryOn (Γ : ι → ℝ) (J : Set ℝ) (z : ℝ → ι → ℂ) : Prop :=
  (∀ t ∈ J, IsUpperHalfPlaneVortexConfig (z t)) ∧
    ∀ t ∈ J, ∀ j : ι, HasDerivWithinAt (fun s ↦ z s j) (halfPlaneVortexVelocity Γ (z t) j) J t

/-- Definitional unfolding of `IsHalfPlaneVortexTrajectoryOn`. -/
theorem isHalfPlaneVortexTrajectoryOn_def (Γ : ι → ℝ) (J : Set ℝ) (z : ℝ → ι → ℂ) :
    IsHalfPlaneVortexTrajectoryOn Γ J z =
      ((∀ t ∈ J, IsUpperHalfPlaneVortexConfig (z t)) ∧
        ∀ t ∈ J, ∀ j : ι,
          HasDerivWithinAt (fun s ↦ z s j) (halfPlaneVortexVelocity Γ (z t) j) J t) := rfl

@[simp, grind =]
theorem isHalfPlaneVortexTrajectoryOn_iff {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ} :
    IsHalfPlaneVortexTrajectoryOn Γ J z ↔
      (∀ t ∈ J, IsUpperHalfPlaneVortexConfig (z t)) ∧
        ∀ t ∈ J, ∀ j : ι,
          HasDerivWithinAt (fun s ↦ z s j) (halfPlaneVortexVelocity Γ (z t) j) J t :=
  Iff.rfl

/-- Characterization of global upper half-plane vortex trajectories on $\mathbb{R}$ (`Set.univ`)
via `HasDerivAt`. -/
theorem isHalfPlaneVortexTrajectoryOn_univ_iff {Γ : ι → ℝ} {z : ℝ → ι → ℂ} :
    IsHalfPlaneVortexTrajectoryOn Γ univ z ↔
      (∀ t : ℝ, IsUpperHalfPlaneVortexConfig (z t)) ∧
        ∀ t : ℝ, ∀ j : ι, HasDerivAt (fun s ↦ z s j) (halfPlaneVortexVelocity Γ (z t) j) t := by
  simp [IsHalfPlaneVortexTrajectoryOn]

/-- Admissibility of the configuration $z(t)$ at any time $t \in J$ along a half-plane vortex
trajectory. -/
theorem IsHalfPlaneVortexTrajectoryOn.config {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsHalfPlaneVortexTrajectoryOn Γ J z) {t : ℝ} (ht : t ∈ J) :
    IsUpperHalfPlaneVortexConfig (z t) :=
  hz.1 t ht

/-- Pointwise differential equation $z_j'(t) = V^{\mathbb{H}}_\Gamma(z(t))_j$ within $J$ along a
half-plane vortex trajectory. -/
theorem IsHalfPlaneVortexTrajectoryOn.hasDerivWithinAt {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsHalfPlaneVortexTrajectoryOn Γ J z) {t : ℝ} (ht : t ∈ J) (j : ι) :
    HasDerivWithinAt (fun s ↦ z s j) (halfPlaneVortexVelocity Γ (z t) j) J t :=
  hz.2 t ht j

/-- Restriction of a half-plane vortex trajectory from $J_2$ to any subset $J_1 \subseteq J_2$. -/
theorem IsHalfPlaneVortexTrajectoryOn.mono {Γ : ι → ℝ} {J₁ J₂ : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsHalfPlaneVortexTrajectoryOn Γ J₂ z) (hJ : J₁ ⊆ J₂) :
    IsHalfPlaneVortexTrajectoryOn Γ J₁ z :=
  ⟨fun t ht ↦ hz.1 t (hJ ht), fun t ht j ↦ (hz.2 t (hJ ht) j).mono hJ⟩

/-- **Mirror lift of a half-plane vortex trajectory.** Every upper half-plane Routh–Kirchhoff
trajectory lifts via `mirrorConfig` to a collision-free whole-plane Kirchhoff trajectory with
circulations `mirrorCirculation Γ`. -/
theorem IsHalfPlaneVortexTrajectoryOn.isKirchhoffVortexTrajectoryOn_mirror
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsHalfPlaneVortexTrajectoryOn Γ J z) :
    IsKirchhoffVortexTrajectoryOn (mirrorCirculation Γ) J (fun t ↦ mirrorConfig (z t)) := by
  rw [isKirchhoffVortexTrajectoryOn_iff]
  refine ⟨fun t ht ↦ (hz.config ht).pairwise_ne_mirrorConfig, fun t ht a ↦ ?_⟩
  rcases a with j | j
  · simpa only [mirrorConfig_inl, ← halfPlaneVortexVelocity_eq_kirchhoffVelocity_mirror_inl] using
      hz.hasDerivWithinAt ht j
  · rw [kirchhoffVelocity_mirror_inr_eq_conj]
    have hcomp := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      (hz.hasDerivWithinAt ht j)
    exact hcomp

/-- **Equivalence between upper half-plane trajectories and reflection-symmetric Kirchhoff
trajectories.** For curves $z : \mathbb{R} \to \iota \to \mathbb{C}$ remaining strictly in the open
upper half-plane on $J$, solving the Routh–Kirchhoff half-plane system is equivalent to
`t ↦ mirrorConfig (z t)` solving the whole-plane Kirchhoff system with `mirrorCirculation Γ`. -/
theorem isHalfPlaneVortexTrajectoryOn_iff_mirror
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ} (him : ∀ t ∈ J, ∀ j, 0 < (z t j).im) :
    IsHalfPlaneVortexTrajectoryOn Γ J z ↔
      IsKirchhoffVortexTrajectoryOn (mirrorCirculation Γ) J (fun t ↦ mirrorConfig (z t)) := by
  refine ⟨IsHalfPlaneVortexTrajectoryOn.isKirchhoffVortexTrajectoryOn_mirror, fun hmir ↦ ?_⟩
  rw [isKirchhoffVortexTrajectoryOn_iff] at hmir
  refine ⟨fun t ht ↦ ⟨him t ht, fun j k hjk ↦ ?_⟩, fun t ht j ↦ ?_⟩
  · have hne : mirrorConfig (z t) (Sum.inl j) ≠ mirrorConfig (z t) (Sum.inl k) :=
      hmir.1 t ht fun h ↦ hjk (Sum.inl.inj h)
    simpa only [mirrorConfig_inl] using hne
  · simpa only [mirrorConfig_inl, ← halfPlaneVortexVelocity_eq_kirchhoffVelocity_mirror_inl] using
      hmir.2 t ht (Sum.inl j)

end HalfPlaneVelocity

/-! ### Half-plane Routh–Kirchhoff Hamiltonian, log expansion, symplectic gradient, symmetries -/

section HalfPlaneHamiltonian

private def mirrorConfigCLM (ι : Type*) : (ι → ℂ) →L[ℝ] (ι ⊕ ι → ℂ) :=
  ContinuousLinearMap.pi fun a ↦
    Sum.casesOn a
      (fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) j)
      (fun j ↦ Complex.conjCLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) j))

private lemma mirrorConfigCLM_apply {ι : Type*} (z : ι → ℂ) :
    mirrorConfigCLM ι z = mirrorConfig z := by
  ext a
  rcases a with j | j <;> simp [mirrorConfigCLM]

variable {ι : Type*} [Fintype ι]

/-- The Routh–Kirchhoff point-vortex Hamiltonian on the upper half-plane, defined as half the
whole-plane Kirchhoff interaction energy of the doubled mirror configuration:
$H^{\mathbb{H}}_\Gamma(z) = \frac{1}{2} H_{(\Gamma, -\Gamma)}(z, \overline{z})$. -/
def halfPlaneVortexHamiltonian (Γ : ι → ℝ) (z : ι → ℂ) : ℝ :=
  (1 / 2 : ℝ) * kirchhoffHamiltonian (mirrorCirculation Γ) (mirrorConfig z)

/-- Definitional unfolding of `halfPlaneVortexHamiltonian`. -/
theorem halfPlaneVortexHamiltonian_def (Γ : ι → ℝ) :
    halfPlaneVortexHamiltonian Γ =
      fun z ↦ (1 / 2 : ℝ) * kirchhoffHamiltonian (mirrorCirculation Γ) (mirrorConfig z) := rfl

@[simp, grind =]
theorem halfPlaneVortexHamiltonian_apply (Γ : ι → ℝ) (z : ι → ℂ) :
    halfPlaneVortexHamiltonian Γ z =
      (1 / 2 : ℝ) * kirchhoffHamiltonian (mirrorCirculation Γ) (mirrorConfig z) := rfl

/-- **Explicit logarithmic decomposition of the Routh–Kirchhoff half-plane Hamiltonian.**
Separating vortex–image self-interaction ($k = j$), distinct physical pairs ($k \neq j$), and
distinct vortex–image pairs ($k \neq j$) gives
\[
  H^{\mathbb{H}}_\Gamma(z) = \frac{1}{4 \pi} \left(
    \sum_j \Gamma_j^2 \log \|z_j - \overline{z_j}\|
    - \sum_j \sum_{k \neq j} \Gamma_j \Gamma_k \log \|z_j - z_k\|
    + \sum_j \sum_{k \neq j} \Gamma_j \Gamma_k \log \|z_j - \overline{z_k}\| \right).
\] -/
theorem halfPlaneVortexHamiltonian_eq_sum_erase [DecidableEq ι] (Γ : ι → ℝ) (z : ι → ℂ) :
    halfPlaneVortexHamiltonian Γ z =
      (1 / (4 * Real.pi)) *
        (∑ j, (Γ j) ^ 2 * Real.log ‖z j - starRingEnd ℂ (z j)‖ -
          ∑ j, ∑ k ∈ Finset.univ.erase j, Γ j * Γ k * Real.log ‖z j - z k‖ +
          ∑ j, ∑ k ∈ Finset.univ.erase j, Γ j * Γ k * Real.log ‖z j - starRingEnd ℂ (z k)‖) := by
  rw [halfPlaneVortexHamiltonian_apply, kirchhoffHamiltonian_apply]
  simp only [Fintype.sum_sum_type, mirrorCirculation_inl, mirrorCirculation_inr, mirrorConfig_inl,
    mirrorConfig_inr]
  have hnorm_rr : ∀ j k : ι,
      ‖starRingEnd ℂ (z j) - starRingEnd ℂ (z k)‖ = ‖z j - z k‖ := fun j k ↦ by
    rw [← map_sub, Complex.norm_conj]
  have hnorm_rl : ∀ j k : ι,
      ‖starRingEnd ℂ (z j) - z k‖ = ‖z j - starRingEnd ℂ (z k)‖ := fun j k ↦ by
    rw [← Complex.norm_conj (starRingEnd ℂ (z j) - z k), map_sub, Complex.conj_conj]
  simp only [TauCeti.planarNewtonianKernel_def, hnorm_rr, hnorm_rl, Finset.sum_add_distrib]
  have hdiag_ll : (∑ j : ι, ∑ k : ι, Γ j * Γ k * (-(2 * Real.pi)⁻¹ * Real.log ‖z j - z k‖)) =
      ∑ j : ι, ∑ k ∈ Finset.univ.erase j,
        Γ j * Γ k * (-(2 * Real.pi)⁻¹ * Real.log ‖z j - z k‖) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    simp
  have hdiag_rr : (∑ j : ι, ∑ k : ι, -Γ j * -Γ k * (-(2 * Real.pi)⁻¹ * Real.log ‖z j - z k‖)) =
      ∑ j : ι, ∑ k ∈ Finset.univ.erase j,
        Γ j * Γ k * (-(2 * Real.pi)⁻¹ * Real.log ‖z j - z k‖) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [sub_self, norm_zero, Real.log_zero, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsplit_lr : (∑ j : ι, ∑ k : ι,
        Γ j * -Γ k * (-(2 * Real.pi)⁻¹ * Real.log ‖z j - starRingEnd ℂ (z k)‖)) =
      (∑ j : ι, (Γ j) ^ 2 * ((2 * Real.pi)⁻¹ * Real.log ‖z j - starRingEnd ℂ (z j)‖)) +
        ∑ j : ι, ∑ k ∈ Finset.univ.erase j,
          Γ j * Γ k * ((2 * Real.pi)⁻¹ * Real.log ‖z j - starRingEnd ℂ (z k)‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsplit_rl : (∑ j : ι, ∑ k : ι,
        -Γ j * Γ k * (-(2 * Real.pi)⁻¹ * Real.log ‖z j - starRingEnd ℂ (z k)‖)) =
      (∑ j : ι, (Γ j) ^ 2 * ((2 * Real.pi)⁻¹ * Real.log ‖z j - starRingEnd ℂ (z j)‖)) +
        ∑ j : ι, ∑ k ∈ Finset.univ.erase j,
          Γ j * Γ k * ((2 * Real.pi)⁻¹ * Real.log ‖z j - starRingEnd ℂ (z k)‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiag_ll, hdiag_rr, hsplit_lr, hsplit_rl]
  have hpull1 : (∑ j : ι, (Γ j) ^ 2 * ((2 * Real.pi)⁻¹ * Real.log ‖z j - starRingEnd ℂ (z j)‖)) =
      (2 * Real.pi)⁻¹ * ∑ j : ι, (Γ j) ^ 2 * Real.log ‖z j - starRingEnd ℂ (z j)‖ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hpull2 : (∑ j : ι, ∑ k ∈ Finset.univ.erase j,
        Γ j * Γ k * (-(2 * Real.pi)⁻¹ * Real.log ‖z j - z k‖)) =
      -(2 * Real.pi)⁻¹ *
        ∑ j : ι, ∑ k ∈ Finset.univ.erase j, Γ j * Γ k * Real.log ‖z j - z k‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hpull3 : (∑ j : ι, ∑ k ∈ Finset.univ.erase j,
        Γ j * Γ k * ((2 * Real.pi)⁻¹ * Real.log ‖z j - starRingEnd ℂ (z k)‖)) =
      (2 * Real.pi)⁻¹ *
        ∑ j : ι, ∑ k ∈ Finset.univ.erase j, Γ j * Γ k * Real.log ‖z j - starRingEnd ℂ (z k)‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpull1, hpull2, hpull3]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **Symplectic Fréchet derivative of the Routh–Kirchhoff half-plane Hamiltonian.** At every
admissible upper half-plane configuration $z$, $H^{\mathbb{H}}_\Gamma$ is Fréchet differentiable
with derivative $\dot{z} \mapsto \sum_j \Gamma_j \langle i V^{\mathbb{H}}_\Gamma(z)_j,
\dot{z}_j \rangle_{\mathbb{R}}$. -/
theorem hasFDerivAt_halfPlaneVortexHamiltonian (Γ : ι → ℝ) {z : ι → ℂ}
    (hz : IsUpperHalfPlaneVortexConfig z) :
    HasFDerivAt (halfPlaneVortexHamiltonian Γ)
      (∑ j, Γ j • (innerSL ℝ (Complex.I * halfPlaneVortexVelocity Γ z j)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) j)) z := by
  have hcomp : HasFDerivAt
      (fun w : ι → ℂ ↦ (1 / 2 : ℝ) * kirchhoffHamiltonian (mirrorCirculation Γ) (mirrorConfig w))
      ((1 / 2 : ℝ) • ((∑ a : ι ⊕ ι, mirrorCirculation Γ a •
        (innerSL ℝ (Complex.I * kirchhoffVelocity (mirrorCirculation Γ) (mirrorConfig z) a)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ⊕ ι ↦ ℂ) a)).comp
            (mirrorConfigCLM ι))) z := by
    have hK := hasFDerivAt_kirchhoffHamiltonian (mirrorCirculation Γ) hz.pairwise_ne_mirrorConfig
    have hM : HasFDerivAt (mirrorConfig (ι := ι)) (mirrorConfigCLM ι) z := by
      simpa only [funext mirrorConfigCLM_apply] using (mirrorConfigCLM ι).hasFDerivAt
    exact (hK.comp z hM).const_mul (1 / 2 : ℝ)
  rw [halfPlaneVortexHamiltonian_def]
  refine hcomp.congr_fderiv ?_
  ext dz
  simp only [smul_apply, comp_apply, add_apply, sum_apply, proj_apply, innerSL_apply_apply,
    mirrorConfigCLM_apply, Fintype.sum_sum_type, mirrorCirculation_inl, mirrorCirculation_inr,
    mirrorConfig_inl, mirrorConfig_inr, ← halfPlaneVortexVelocity_eq_kirchhoffVelocity_mirror_inl,
    kirchhoffVelocity_mirror_inr_eq_conj, smul_eq_mul]
  have hinr : ∀ j : ι,
      -Γ j * ⟪Complex.I * (starRingEnd ℂ) (halfPlaneVortexVelocity Γ z j),
          (starRingEnd ℂ) (dz j)⟫_ℝ =
        Γ j * ⟪Complex.I * halfPlaneVortexVelocity Γ z j, dz j⟫_ℝ := fun j ↦ by
    have hconj : ⟪Complex.I * (starRingEnd ℂ) (halfPlaneVortexVelocity Γ z j),
          (starRingEnd ℂ) (dz j)⟫_ℝ =
        -⟪Complex.I * halfPlaneVortexVelocity Γ z j, dz j⟫_ℝ := by
      simp only [Complex.inner, map_mul, Complex.conj_I, Complex.conj_conj, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hconj]
    ring
  simp_rw [hinr, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- At admissible upper half-plane configurations, `halfPlaneVortexHamiltonian Γ` is Fréchet
differentiable over $\mathbb{R}$. -/
theorem differentiableAt_halfPlaneVortexHamiltonian (Γ : ι → ℝ) {z : ι → ℂ}
    (hz : IsUpperHalfPlaneVortexConfig z) :
    DifferentiableAt ℝ (halfPlaneVortexHamiltonian Γ) z :=
  (hasFDerivAt_halfPlaneVortexHamiltonian Γ hz).differentiableAt

/-- **Symplectic gradient evaluation formula.** At any admissible upper half-plane configuration
$z$, $D H^{\mathbb{H}}_\Gamma(z)(\dot{z}) = \sum_j \Gamma_j \langle i V^{\mathbb{H}}_\Gamma(z)_j,
\dot{z}_j \rangle_{\mathbb{R}}$. -/
theorem fderiv_halfPlaneVortexHamiltonian_apply (Γ : ι → ℝ) {z : ι → ℂ}
    (hz : IsUpperHalfPlaneVortexConfig z) (dz : ι → ℂ) :
    fderiv ℝ (halfPlaneVortexHamiltonian Γ) z dz =
      ∑ j, Γ j * ⟪Complex.I * halfPlaneVortexVelocity Γ z j, dz j⟫_ℝ := by
  rw [(hasFDerivAt_halfPlaneVortexHamiltonian Γ hz).fderiv]
  simp only [sum_apply, smul_apply, comp_apply, proj_apply, innerSL_apply_apply, smul_eq_mul]

/-- **Skew-transpose symplectic gradient formula.** At any admissible upper half-plane configuration
$z$, $D H^{\mathbb{H}}_\Gamma(z)(\dot{z}) = -\sum_j \Gamma_j \langle V^{\mathbb{H}}_\Gamma(z)_j,
i \dot{z}_j \rangle_{\mathbb{R}}$. -/
theorem fderiv_halfPlaneVortexHamiltonian_apply_eq_neg_sum (Γ : ι → ℝ) {z : ι → ℂ}
    (hz : IsUpperHalfPlaneVortexConfig z) (dz : ι → ℂ) :
    fderiv ℝ (halfPlaneVortexHamiltonian Γ) z dz =
      -∑ j, Γ j * ⟪halfPlaneVortexVelocity Γ z j, Complex.I * dz j⟫_ℝ := by
  rw [fderiv_halfPlaneVortexHamiltonian_apply Γ hz dz, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hskew : ⟪Complex.I * halfPlaneVortexVelocity Γ z j, dz j⟫_ℝ =
      -⟪halfPlaneVortexVelocity Γ z j, Complex.I * dz j⟫_ℝ := by
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hskew, mul_neg]

/-- **Horizontal coordinate partial derivative of the half-plane Hamiltonian.** Varying the real
part $x_j = \mathrm{Re}\,z_j$ while holding $y_j = \mathrm{Im}\,z_j$ and all other vortices fixed
gives $\frac{\partial H^{\mathbb{H}}_\Gamma}{\partial x_j}(z) =
-\Gamma_j \mathrm{Im}(V^{\mathbb{H}}_\Gamma(z)_j)$. -/
theorem hasDerivAt_halfPlaneVortexHamiltonian_re [DecidableEq ι] (Γ : ι → ℝ) {z : ι → ℂ}
    (hz : IsUpperHalfPlaneVortexConfig z) (j : ι) :
    HasDerivAt
      (fun x : ℝ ↦
        halfPlaneVortexHamiltonian Γ
          (Function.update z j (Complex.ofReal x + Complex.ofReal (z j).im * Complex.I)))
      (-Γ j * (halfPlaneVortexVelocity Γ z j).im) (z j).re := by
  have hcoord : HasDerivAt
      (fun x : ℝ ↦ Complex.ofReal x + Complex.ofReal (z j).im * Complex.I) 1 (z j).re := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := (z j).re)).add_const
      (Complex.ofReal (z j).im * Complex.I)
  have hupd : HasDerivAt
      (fun x : ℝ ↦ Function.update z j (Complex.ofReal x + Complex.ofReal (z j).im * Complex.I))
      (Pi.single j 1) (z j).re := by
    rw [hasDerivAt_pi]
    intro k
    rcases eq_or_ne k j with rfl | hkj
    · simpa only [Function.update_self, Pi.single_eq_same] using hcoord
    · simpa only [Function.update_of_ne hkj, Pi.single_eq_of_ne hkj] using
        hasDerivAt_const (z j).re (z k)
  have hbase : Function.update z j
      (Complex.ofReal (z j).re + Complex.ofReal (z j).im * Complex.I) = z := by
    rw [Complex.re_add_im, Function.update_eq_self]
  have hH := hasFDerivAt_halfPlaneVortexHamiltonian Γ hz
  rw [← hbase] at hH
  refine (hH.comp_hasDerivAt (z j).re hupd).congr_deriv ?_
  rw [hbase]
  simp only [sum_apply, smul_apply, comp_apply, proj_apply, innerSL_apply_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, Complex.inner, one_mul, map_mul, Complex.conj_I,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im]
    ring
  · intro k _ hkj
    simp [Pi.single_eq_of_ne hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **Vertical coordinate partial derivative of the half-plane Hamiltonian.** Varying the imaginary
part $y_j = \mathrm{Im}\,z_j$ while holding $x_j = \mathrm{Re}\,z_j$ and all other vortices fixed
gives $\frac{\partial H^{\mathbb{H}}_\Gamma}{\partial y_j}(z) =
\Gamma_j \mathrm{Re}(V^{\mathbb{H}}_\Gamma(z)_j)$. -/
theorem hasDerivAt_halfPlaneVortexHamiltonian_im [DecidableEq ι] (Γ : ι → ℝ) {z : ι → ℂ}
    (hz : IsUpperHalfPlaneVortexConfig z) (j : ι) :
    HasDerivAt
      (fun y : ℝ ↦
        halfPlaneVortexHamiltonian Γ
          (Function.update z j (Complex.ofReal (z j).re + Complex.ofReal y * Complex.I)))
      (Γ j * (halfPlaneVortexVelocity Γ z j).re) (z j).im := by
  have hcoord : HasDerivAt
      (fun y : ℝ ↦ Complex.ofReal (z j).re + Complex.ofReal y * Complex.I)
      Complex.I (z j).im := by
    have hmul : HasDerivAt (fun y : ℝ ↦ Complex.ofReal y * Complex.I) Complex.I (z j).im := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := (z j).im)).mul_const Complex.I
    simpa using hmul.const_add (Complex.ofReal (z j).re)
  have hupd : HasDerivAt
      (fun y : ℝ ↦ Function.update z j (Complex.ofReal (z j).re + Complex.ofReal y * Complex.I))
      (Pi.single j Complex.I) (z j).im := by
    rw [hasDerivAt_pi]
    intro k
    rcases eq_or_ne k j with rfl | hkj
    · simpa only [Function.update_self, Pi.single_eq_same] using hcoord
    · simpa only [Function.update_of_ne hkj, Pi.single_eq_of_ne hkj] using
        hasDerivAt_const (z j).im (z k)
  have hbase : Function.update z j
      (Complex.ofReal (z j).re + Complex.ofReal (z j).im * Complex.I) = z := by
    rw [Complex.re_add_im, Function.update_eq_self]
  have hH := hasFDerivAt_halfPlaneVortexHamiltonian Γ hz
  rw [← hbase] at hH
  refine (hH.comp_hasDerivAt (z j).im hupd).congr_deriv ?_
  rw [hbase]
  simp only [sum_apply, smul_apply, comp_apply, proj_apply, innerSL_apply_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, Complex.inner, map_mul, Complex.conj_I, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im]
    ring
  · intro k _ hkj
    simp [Pi.single_eq_of_ne hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **Horizontal translation invariance of the half-plane Hamiltonian.** Shifting all vortices
parallel to the boundary $\mathrm{Im}\,z = 0$ by $a \in \mathbb{R}$ leaves
`halfPlaneVortexHamiltonian` invariant. -/
theorem halfPlaneVortexHamiltonian_add_ofReal (Γ : ι → ℝ) (z : ι → ℂ) (a : ℝ) :
    halfPlaneVortexHamiltonian Γ (fun j ↦ z j + Complex.ofReal a) =
      halfPlaneVortexHamiltonian Γ z := by
  rw [halfPlaneVortexHamiltonian_apply, halfPlaneVortexHamiltonian_apply,
    kirchhoffHamiltonian_apply, kirchhoffHamiltonian_apply]
  congr 2
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hshift : ∀ d : ι ⊕ ι,
      mirrorConfig (fun j ↦ z j + Complex.ofReal a) d = mirrorConfig z d + Complex.ofReal a := by
    intro d
    rcases d with j | j <;> simp [Complex.conj_ofReal]
  rw [hshift b, hshift c, add_sub_add_right_eq_sub]

/-- **Positive dilation law for the half-plane Hamiltonian.** Scaling an admissible upper
half-plane configuration by $c > 0$ shifts `halfPlaneVortexHamiltonian` additively by
$\frac{\sum_j \Gamma_j^2}{4 \pi} \log c$. -/
theorem halfPlaneVortexHamiltonian_smul_pos (Γ : ι → ℝ) {z : ι → ℂ}
    (hz : IsUpperHalfPlaneVortexConfig z) {c : ℝ} (hc : 0 < c) :
    halfPlaneVortexHamiltonian Γ (fun j ↦ c • z j) =
      halfPlaneVortexHamiltonian Γ z + (∑ j, (Γ j) ^ 2) / (4 * Real.pi) * Real.log c := by
  classical
  have hmir_smul : ∀ a : ι ⊕ ι,
      mirrorConfig (fun j ↦ c • z j) a = (c : ℂ) * mirrorConfig z a := fun a ↦ by
    rcases a with j | j <;> simp [Complex.real_smul]
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hpair := hz.pairwise_ne_mirrorConfig
  rw [halfPlaneVortexHamiltonian_apply, halfPlaneVortexHamiltonian_apply,
    kirchhoffHamiltonian_eq_sum_erase, kirchhoffHamiltonian_eq_sum_erase]
  have hexp : ∀ a : ι ⊕ ι, ∀ b ∈ Finset.univ.erase a,
      mirrorCirculation Γ a * mirrorCirculation Γ b *
          TauCeti.planarNewtonianKernel
            (mirrorConfig (fun j ↦ c • z j) a - mirrorConfig (fun j ↦ c • z j) b) =
        mirrorCirculation Γ a * mirrorCirculation Γ b *
            TauCeti.planarNewtonianKernel (mirrorConfig z a - mirrorConfig z b) +
          mirrorCirculation Γ a * mirrorCirculation Γ b *
            TauCeti.planarNewtonianKernel (c : ℂ) := fun a b hb ↦ by
    have hab : mirrorConfig z a - mirrorConfig z b ≠ 0 :=
      sub_ne_zero.mpr (hpair (Finset.ne_of_mem_erase hb).symm)
    rw [hmir_smul a, hmir_smul b, ← mul_sub, TauCeti.planarNewtonianKernel_mul hc_ne hab]
    ring
  have hsum_split :
      (∑ a : ι ⊕ ι, ∑ b ∈ Finset.univ.erase a,
        mirrorCirculation Γ a * mirrorCirculation Γ b *
          TauCeti.planarNewtonianKernel
            (mirrorConfig (fun j ↦ c • z j) a - mirrorConfig (fun j ↦ c • z j) b)) =
      (∑ a : ι ⊕ ι, ∑ b ∈ Finset.univ.erase a,
        mirrorCirculation Γ a * mirrorCirculation Γ b *
          TauCeti.planarNewtonianKernel (mirrorConfig z a - mirrorConfig z b)) +
      (∑ a : ι ⊕ ι, ∑ b ∈ Finset.univ.erase a,
        mirrorCirculation Γ a * mirrorCirculation Γ b) *
          TauCeti.planarNewtonianKernel (c : ℂ) := by
    trans (∑ a : ι ⊕ ι, ∑ b ∈ Finset.univ.erase a,
      (mirrorCirculation Γ a * mirrorCirculation Γ b *
          TauCeti.planarNewtonianKernel (mirrorConfig z a - mirrorConfig z b) +
        mirrorCirculation Γ a * mirrorCirculation Γ b *
          TauCeti.planarNewtonianKernel (c : ℂ)))
    · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦ hexp a b hb
    · simp only [Finset.sum_add_distrib, Finset.sum_mul]
  have hsum_coeff :
      (∑ a : ι ⊕ ι, ∑ b ∈ Finset.univ.erase a,
        mirrorCirculation Γ a * mirrorCirculation Γ b) = -2 * ∑ j : ι, (Γ j) ^ 2 := by
    have hinner : ∀ a : ι ⊕ ι,
        (∑ b ∈ Finset.univ.erase a, mirrorCirculation Γ a * mirrorCirculation Γ b) =
          -(mirrorCirculation Γ a) ^ 2 := fun a ↦ by
      have htot : ∑ b : ι ⊕ ι, mirrorCirculation Γ b = 0 := by
        simpa only [totalCirculation_apply] using totalCirculation_mirrorCirculation Γ
      have herase : ∑ b ∈ Finset.univ.erase a, mirrorCirculation Γ b = -mirrorCirculation Γ a := by
        have hadd := Finset.add_sum_erase Finset.univ (mirrorCirculation Γ) (Finset.mem_univ a)
        linarith
      rw [← Finset.mul_sum, herase]
      ring
    simp_rw [hinner]
    rw [Fintype.sum_sum_type]
    simp only [mirrorCirculation_inl, mirrorCirculation_inr, even_two.neg_pow,
      Finset.sum_neg_distrib]
    ring
  have hGc : TauCeti.planarNewtonianKernel (c : ℂ) = -(2 * Real.pi)⁻¹ * Real.log c := by
    rw [TauCeti.planarNewtonianKernel_def, Complex.norm_real, Real.norm_of_nonneg hc.le]
  rw [hsum_split, hsum_coeff, hGc]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end HalfPlaneHamiltonian

/-! ### Horizontal Noether impulse, conservation laws, and single-vortex uniform propagation -/

section HalfPlaneImpulse

variable {ι : Type*} [Fintype ι]

/-- The horizontal Noether impulse $I_\Gamma(z) = \sum_{j \in \iota} \Gamma_j \mathrm{Im}\,z_j$
associated with horizontal translation symmetry on the upper half-plane. -/
def halfPlaneImpulse (Γ : ι → ℝ) (z : ι → ℂ) : ℝ :=
  ∑ j, Γ j * (z j).im

/-- Definitional unfolding of `halfPlaneImpulse`. -/
theorem halfPlaneImpulse_def (Γ : ι → ℝ) :
    halfPlaneImpulse Γ = fun z ↦ ∑ j, Γ j * (z j).im := rfl

@[simp, grind =]
theorem halfPlaneImpulse_apply (Γ : ι → ℝ) (z : ι → ℂ) :
    halfPlaneImpulse Γ z = ∑ j, Γ j * (z j).im := rfl

/-- **Mirror linear-impulse relation.** The complex linear impulse of the doubled mirror system is
purely imaginary and equals $2 i I_\Gamma(z)$, encoding horizontal translation conservation while
the wall absorbs vertical impulse. -/
theorem linearImpulse_mirrorConfig (Γ : ι → ℝ) (z : ι → ℂ) :
    linearImpulse (mirrorCirculation Γ) (mirrorConfig z) =
      Complex.ofReal (2 * halfPlaneImpulse Γ z) * Complex.I := by
  rw [linearImpulse_apply, Fintype.sum_sum_type, halfPlaneImpulse_apply]
  simp only [mirrorCirculation_inl, mirrorCirculation_inr, mirrorConfig_inl, mirrorConfig_inr,
    neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sub, Complex.sub_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Along any upper half-plane vortex trajectory on $J$, `halfPlaneImpulse Γ` has zero derivative
within $J$. -/
theorem IsHalfPlaneVortexTrajectoryOn.hasDerivWithinAt_halfPlaneImpulse
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsHalfPlaneVortexTrajectoryOn Γ J z) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ halfPlaneImpulse Γ (z s)) 0 J t := by
  have hmir := hz.isKirchhoffVortexTrajectoryOn_mirror.hasDerivWithinAt_linearImpulse ht
  simp only [linearImpulse_mirrorConfig] at hmir
  have hre := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hmir
  have hscale := hre.const_mul (1 / 2 : ℝ)
  simp only [map_zero, mul_zero] at hscale
  exact hscale.congr (fun s _ ↦ by simp) (by simp)

/-- Along any upper half-plane vortex trajectory on $J$, `halfPlaneVortexHamiltonian Γ` has zero
derivative within $J$. -/
theorem IsHalfPlaneVortexTrajectoryOn.hasDerivWithinAt_halfPlaneVortexHamiltonian
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsHalfPlaneVortexTrajectoryOn Γ J z) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ halfPlaneVortexHamiltonian Γ (z s)) 0 J t := by
  simpa only [halfPlaneVortexHamiltonian_apply, mul_zero] using
    (hz.isKirchhoffVortexTrajectoryOn_mirror.hasDerivWithinAt_kirchhoffHamiltonian ht).const_mul
      (1 / 2 : ℝ)

/-- **Conservation of horizontal impulse.** Along any upper half-plane vortex trajectory on a
convex time set $J \subseteq \mathbb{R}$, $I_\Gamma(z(t_1)) = I_\Gamma(z(t_2))$ for all
$t_1, t_2 \in J$. -/
theorem IsHalfPlaneVortexTrajectoryOn.halfPlaneImpulse_eq
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsHalfPlaneVortexTrajectoryOn Γ J z) (hJ : Convex ℝ J)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    halfPlaneImpulse Γ (z t₁) = halfPlaneImpulse Γ (z t₂) := by
  have hlin := hz.isKirchhoffVortexTrajectoryOn_mirror.linearImpulse_eq hJ ht₁ ht₂
  rw [linearImpulse_mirrorConfig, linearImpulse_mirrorConfig] at hlin
  have hreal := Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hlin)
  linarith

/-- **Conservation of the Routh–Kirchhoff half-plane Hamiltonian.** Along any upper half-plane
vortex trajectory on a convex time set $J \subseteq \mathbb{R}$,
$H^{\mathbb{H}}_\Gamma(z(t_1)) = H^{\mathbb{H}}_\Gamma(z(t_2))$ for all $t_1, t_2 \in J$. -/
theorem IsHalfPlaneVortexTrajectoryOn.halfPlaneVortexHamiltonian_eq
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsHalfPlaneVortexTrajectoryOn Γ J z) (hJ : Convex ℝ J)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    halfPlaneVortexHamiltonian Γ (z t₁) = halfPlaneVortexHamiltonian Γ (z t₂) := by
  rw [halfPlaneVortexHamiltonian_apply, halfPlaneVortexHamiltonian_apply,
    hz.isKirchhoffVortexTrajectoryOn_mirror.kirchhoffHamiltonian_eq hJ ht₁ ht₂]

end HalfPlaneImpulse

section SingleHalfPlaneVortex

/-- Single point-vortex trajectory on the upper half-plane (`Fin 1`) with circulation $\gamma$,
initial horizontal coordinate $x_0$, constant altitude $y_0 > 0$, and uniform horizontal drift
velocity $\frac{\gamma}{4 \pi y_0}$ induced by its mirror image at $\overline{z_0} = x_0 - i y_0$:
$z_0(t) = \left(x_0 + \frac{\gamma}{4 \pi y_0} t\right) + i y_0$. -/
def singleHalfPlaneVortex (γ x₀ y₀ t : ℝ) : Fin 1 → ℂ :=
  fun _ ↦ Complex.ofReal (x₀ + γ / (4 * Real.pi * y₀) * t) + Complex.ofReal y₀ * Complex.I

/-- Definitional unfolding of `singleHalfPlaneVortex`. -/
theorem singleHalfPlaneVortex_def (γ x₀ y₀ t : ℝ) :
    singleHalfPlaneVortex γ x₀ y₀ t =
      fun _ ↦ Complex.ofReal (x₀ + γ / (4 * Real.pi * y₀) * t) + Complex.ofReal y₀ * Complex.I :=
  rfl

@[simp, grind =]
theorem singleHalfPlaneVortex_apply (γ x₀ y₀ t : ℝ) (j : Fin 1) :
    singleHalfPlaneVortex γ x₀ y₀ t j =
      Complex.ofReal (x₀ + γ / (4 * Real.pi * y₀) * t) + Complex.ofReal y₀ * Complex.I := rfl

private lemma planarBiotSavartKernel_two_mul_im_I {y₀ : ℝ} (hy₀ : 0 < y₀) :
    planarBiotSavartKernel ((2 : ℂ) * Complex.ofReal y₀ * Complex.I) =
      Complex.ofReal (-(4 * Real.pi * y₀)⁻¹) := by
  have hnorm : ‖(2 : ℂ) * Complex.ofReal y₀ * Complex.I‖ = 2 * y₀ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hy₀.le,
      Complex.norm_I, mul_one]
  have hI2 : Complex.I * ((2 : ℂ) * Complex.ofReal y₀ * Complex.I) =
      -(2 : ℂ) * Complex.ofReal y₀ := by
    calc Complex.I * ((2 : ℂ) * Complex.ofReal y₀ * Complex.I)
        = (2 : ℂ) * Complex.ofReal y₀ * Complex.I ^ 2 := by ring
      _ = -(2 : ℂ) * Complex.ofReal y₀ := by rw [Complex.I_sq]; ring
  rw [planarBiotSavartKernel_eq_smul, hnorm, Complex.real_smul, hI2]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hyc : Complex.ofReal y₀ ≠ 0 := Complex.ofReal_ne_zero.mpr hy₀.ne'
  push_cast
  field_simp
  ring

/-- **Global half-plane trajectory of a single vortex parallel to the boundary.** For every
circulation $\gamma \in \mathbb{R}$, initial abscissa $x_0 \in \mathbb{R}$, and altitude $y_0 > 0$,
`singleHalfPlaneVortex γ x₀ y₀` solves the Routh–Kirchhoff half-plane system on all of $\mathbb{R}$.
-/
theorem isHalfPlaneVortexTrajectoryOn_singleHalfPlaneVortex
    (γ x₀ : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    IsHalfPlaneVortexTrajectoryOn (fun _ : Fin 1 ↦ γ) univ (singleHalfPlaneVortex γ x₀ y₀) := by
  rw [isHalfPlaneVortexTrajectoryOn_univ_iff]
  refine ⟨fun t ↦ ⟨fun j ↦ ?_, fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk⟩, fun t j ↦ ?_⟩
  · simp only [singleHalfPlaneVortex_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im]
    linarith
  · let v := γ / (4 * Real.pi * y₀)
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.ofReal (x₀ + v * s)) (Complex.ofReal v) t := by
      have hreal : HasDerivAt (fun s : ℝ ↦ x₀ + v * s) v t := by
        simpa using ((hasDerivAt_id t).const_mul v).const_add x₀
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hreal).congr_deriv (by simp)
    simp only [singleHalfPlaneVortex_apply]
    refine (hlin.add_const (Complex.ofReal y₀ * Complex.I)).congr_deriv ?_
    rw [halfPlaneVortexVelocity_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [singleHalfPlaneVortex_apply, sub_self, planarBiotSavartKernel_zero, smul_zero,
      zero_sub]
    have hdiff : Complex.ofReal (x₀ + γ / (4 * Real.pi * y₀) * t) + Complex.ofReal y₀ * Complex.I -
        starRingEnd ℂ
          (Complex.ofReal (x₀ + γ / (4 * Real.pi * y₀) * t) + Complex.ofReal y₀ * Complex.I) =
        (2 : ℂ) * Complex.ofReal y₀ * Complex.I := by
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hdiff, planarBiotSavartKernel_two_mul_im_I hy₀, Complex.real_smul]
    simp only [v, div_eq_mul_inv]
    push_cast
    ring

/-- **Uniform propagation speed of a single half-plane vortex.** At altitude $y_0 > 0$, a single
vortex of circulation $\gamma$ translates parallel to the boundary at constant speed
$\frac{|\gamma|}{4 \pi y_0}$. -/
theorem norm_deriv_singleHalfPlaneVortex (γ x₀ : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) (t : ℝ) :
    ‖deriv (fun s ↦ singleHalfPlaneVortex γ x₀ y₀ s 0) t‖ = |γ| / (4 * Real.pi * y₀) := by
  let v := γ / (4 * Real.pi * y₀)
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.ofReal (x₀ + v * s)) (Complex.ofReal v) t := by
    have hreal : HasDerivAt (fun s : ℝ ↦ x₀ + v * s) v t := by
      simpa using ((hasDerivAt_id t).const_mul v).const_add x₀
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hreal).congr_deriv (by simp)
  simp only [singleHalfPlaneVortex_apply]
  rw [(hlin.add_const (Complex.ofReal y₀ * Complex.I)).deriv, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi * y₀)]

/-- **Negative sharpness witness: no single vortex with nonzero circulation can remain stationary on
the upper half-plane.** Unlike whole-plane Kirchhoff dynamics (where a single isolated vortex is
stationary), the impermeable boundary induces a non-vanishing mirror velocity at every $y_0 > 0$
whenever $\gamma \neq 0$. -/
theorem not_isHalfPlaneVortexTrajectoryOn_const_single
    {γ : ℝ} (hγ : γ ≠ 0) (x₀ : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ¬ IsHalfPlaneVortexTrajectoryOn (fun _ : Fin 1 ↦ γ) univ
        (fun _ _ ↦ Complex.ofReal x₀ + Complex.ofReal y₀ * Complex.I) := by
  intro hz
  have hd0 := (isHalfPlaneVortexTrajectoryOn_univ_iff.mp hz).2 0 0
  have hv0 : halfPlaneVortexVelocity (fun _ : Fin 1 ↦ γ)
      (fun _ ↦ Complex.ofReal x₀ + Complex.ofReal y₀ * Complex.I) 0 = 0 :=
    hd0.unique (hasDerivAt_const 0 _)
  rw [halfPlaneVortexVelocity_apply, Fin.sum_univ_one, Fin.sum_univ_one] at hv0
  simp only [sub_self, planarBiotSavartKernel_zero, smul_zero, zero_sub, neg_eq_zero,
    smul_eq_zero, planarBiotSavartKernel_eq_zero_iff] at hv0
  rcases hv0 with hγ0 | hdiff
  · exact hγ hγ0
  · have him := congr_arg Complex.im hdiff
    simp only [Complex.sub_im, Complex.conj_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.zero_im, mul_one, mul_zero,
      add_zero, zero_add] at him
    linarith

end SingleHalfPlaneVortex

end TauCeti.PDE

end
