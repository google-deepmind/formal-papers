module

public import PaperLib.Dynamics.Hamiltonian.McGehee.Basic
public import PaperLib.Dynamics.Hamiltonian.McGehee.Blowup
public import PaperLib.Dynamics.Hamiltonian.McGehee.Potential

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Central Configuration Existence, Isometric Invariance, and Center-of-Mass Laws

This module establishes general existence and non-existence of normalized central configurations
for the Newtonian $N$-body problem with arbitrary particle count $N \ge 2$ and arbitrary positive
masses $m \in (0, \infty)^N$ on any nontrivial real inner-product space $E$, completing the
geometric and variational theory accompanying McGehee's total-collision blow-up:

- **Linear-isometric invariance**: `Dynamics.IsCollisionFree`, `Dynamics.massInner`,
  `Dynamics.massNormSq`, `Dynamics.massNorm`, `Dynamics.newtonianPotential`,
  `Dynamics.newtonianGrad`, `Dynamics.sphericalNewtonianGrad`, and
  `Dynamics.IsCentralConfiguration` are invariant/equivariant under post-composition with any real
  linear isometry $\iota : F \to_{\ell i} E$.
- **Total-force cancellation and center-of-mass law**: pairwise antisymmetry of Newtonian forces
  yields $\sum_a m_a (\nabla_M U_m(q))_a = 0$ (`Dynamics.sum_smul_newtonianGrad`), implying
  $\sum_a m_a (\nabla_{\mathcal{S}} U_m(s))_a = U_m(s) \sum_a m_a s_a$
  (`Dynamics.sum_smul_sphericalNewtonianGrad`) and hence $\sum_a m_a s_a = 0$ for every central
  configuration of $N \ge 2$ positive masses (`Dynamics.IsCentralConfiguration.sum_smul_eq_zero`).
- **Radial eigenconfiguration normalization**: any collision-free configuration satisfying
  $\nabla_M U_m(q) = -c q$ normalizes to a central configuration $\|q\|_M^{-1} q$
  (`Dynamics.isCentralConfiguration_inv_massNorm_smul`).
- **Collinear Moulton minimization and general $N \ge 2$ witnesses**: coercive minimization of
  $\frac{1}{2}\|x\|_M^2 + U_m(x)$ on the open strictly-increasing cone
  $\{x : \mathrm{Fin}\, N \to \mathbb{R} \mid \mathrm{StrictMono}\, x\}$ produces a strictly
  increasing collinear central configuration
  (`Dynamics.exists_strictMono_isCentralConfiguration_real`). Lifting along a unit vector in $E$
  yields `Dynamics.exists_isCentralConfiguration`, `Dynamics.exists_not_isCentralConfiguration`,
  `Dynamics.exists_central_and_not_central_configuration`, and general $N \ge 2$ rest points on
  McGehee's total-collision manifold (`Dynamics.exists_isOnCollisionManifold_and_eq_zero`).

## Main declarations

- `Dynamics.isCollisionFree_comp_linearIsometry_iff`,
  `Dynamics.massInner_comp_linearIsometry`, `Dynamics.massNormSq_comp_linearIsometry`,
  `Dynamics.massNorm_comp_linearIsometry`, `Dynamics.newtonianPotential_comp_linearIsometry`,
  `Dynamics.newtonianGrad_comp_linearIsometry`,
  `Dynamics.sphericalNewtonianGrad_comp_linearIsometry`,
  `Dynamics.isCentralConfiguration_comp_linearIsometry_iff`: invariance and equivariance of
  $N$-body mass geometry, potential, gradients, and central configurations under linear isometries.
- `Dynamics.sum_smul_newtonianGrad`, `Dynamics.sum_smul_sphericalNewtonianGrad`,
  `Dynamics.IsCentralConfiguration.sum_smul_eq_zero`: total gravitational force cancellation and
  vanishing center of mass for central configurations.
- `Dynamics.isCentralConfiguration_inv_massNorm_smul`: normalization of collision-free radial
  eigenconfigurations to unit-mass-norm central configurations.
- `Dynamics.exists_strictMono_isCentralConfiguration_real`: collinear Moulton existence of a
  strictly increasing central configuration on $\mathbb{R}$ for $N \ge 2$ positive masses.
- `Dynamics.exists_isCentralConfiguration`, `Dynamics.exists_not_isCentralConfiguration`,
  `Dynamics.exists_central_and_not_central_configuration`: existence of both central configurations
  and normalized collision-free non-central configurations for arbitrary $N \ge 2$ and arbitrary
  positive masses on any nontrivial real inner-product space.
- `Dynamics.exists_isOnCollisionManifold_and_eq_zero`: existence of total-collision manifold
  equilibria of `Dynamics.mcgeheeVectorField` for arbitrary $N \ge 2$ and positive masses.

## References

* Chunhua Deng, Shiqing Zhang, *Planar Symmetric Concave Central Configurations in Four-body
  Problem*, arXiv:1207.2372 (2012) (source licensed under CC BY 3.0).
-/

public section

namespace Dynamics

open scoped InnerProductSpace

/-! ### Invariance and equivariance under real linear isometries -/

section LinearIsometryPotential

variable {N : ℕ} {F E : Type*} [NormedAddCommGroup F] [Module ℝ F]
  [NormedAddCommGroup E] [Module ℝ E]

/-- Post-composition with any real linear isometry preserves `Dynamics.IsCollisionFree`. -/
@[grind =]
lemma isCollisionFree_comp_linearIsometry_iff (ι : F →ₗᵢ[ℝ] E) {q : Fin N → F} :
    IsCollisionFree (ι ∘ q) ↔ IsCollisionFree q := by
  simp only [isCollisionFree_iff, Function.comp_apply, ι.injective.ne_iff]

/-- Invariance of `Dynamics.newtonianPotential` under post-composition with a linear isometry. -/
@[simp, grind =]
lemma newtonianPotential_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin N → ℝ) (q : Fin N → F) :
    newtonianPotential m (ι ∘ q) = newtonianPotential m q := by
  rw [newtonianPotential_def, newtonianPotential_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, ← map_sub, ι.norm_map]

end LinearIsometryPotential

section LinearIsometryGrad

variable {N : ℕ} {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equivariance of `Dynamics.newtonianGrad` under post-composition with a linear isometry. -/
@[simp, grind =]
lemma newtonianGrad_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin N → ℝ) (q : Fin N → F) :
    newtonianGrad m (ι ∘ q) = ι ∘ newtonianGrad m q := by
  ext a
  simp only [Function.comp_apply, newtonianGrad_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← map_sub, ι.norm_map, map_smul, map_sub]

/-- Equivariance of `Dynamics.sphericalNewtonianGrad` under post-composition with a linear
isometry. -/
@[simp, grind =]
lemma sphericalNewtonianGrad_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin N → ℝ)
    (s : Fin N → F) :
    sphericalNewtonianGrad m (ι ∘ s) = ι ∘ sphericalNewtonianGrad m s := by
  ext a
  simp only [Function.comp_apply, sphericalNewtonianGrad_apply, newtonianGrad_comp_linearIsometry,
    newtonianPotential_comp_linearIsometry, map_add, map_smul]

end LinearIsometryGrad

section LinearIsometryInner

variable {N : ℕ} {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Invariance of `Dynamics.massInner` under post-composition with a linear isometry. -/
@[simp, grind =]
lemma massInner_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin N → ℝ) (q w : Fin N → F) :
    massInner m (ι ∘ q) (ι ∘ w) = massInner m q w := by
  simp only [massInner_def, Function.comp_apply, ι.inner_map_map]

/-- Invariance of `Dynamics.massNormSq` under post-composition with a linear isometry. -/
@[simp, grind =]
lemma massNormSq_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin N → ℝ) (q : Fin N → F) :
    massNormSq m (ι ∘ q) = massNormSq m q := by
  rw [massNormSq_def, massNormSq_def, massInner_comp_linearIsometry]

/-- Invariance of `Dynamics.massNorm` under post-composition with a linear isometry. -/
@[simp, grind =]
lemma massNorm_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin N → ℝ) (q : Fin N → F) :
    massNorm m (ι ∘ q) = massNorm m q := by
  rw [massNorm_def, massNorm_def, massNormSq_comp_linearIsometry]

/-- Post-composition with any real linear isometry preserves normalized central configurations
exactly. -/
@[grind =]
theorem isCentralConfiguration_comp_linearIsometry_iff (ι : F →ₗᵢ[ℝ] E) {m : Fin N → ℝ}
    {s : Fin N → F} :
    IsCentralConfiguration m (ι ∘ s) ↔ IsCentralConfiguration m s := by
  rw [isCentralConfiguration_iff, isCentralConfiguration_iff,
    isCollisionFree_comp_linearIsometry_iff, massNorm_comp_linearIsometry,
    sphericalNewtonianGrad_comp_linearIsometry]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    ext a
    exact ι.injective (by simpa [Function.comp_apply] using congr_fun h a)
  · intro h
    ext a
    simp [Function.comp_apply, h]

end LinearIsometryInner

/-! ### Total-force cancellation, center-of-mass vanishing, and radial normalization -/

section CenterOfMass

variable {N : ℕ} {E : Type*}

section NormedSpace

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Newton's third law for the gravitational gradient**: the mass-weighted sum of Newtonian
accelerations $\sum_a m_a (\nabla_M U_m(q))_a$ vanishes identically by pairwise antisymmetry. -/
theorem sum_smul_newtonianGrad (m : Fin N → ℝ) (q : Fin N → E) :
    ∑ a, m a • newtonianGrad m q a = 0 := by
  let F : Fin N → Fin N → E := fun a b ↦ (m a * (m b / ‖q a - q b‖ ^ 3)) • (q b - q a)
  have hdiag : ∀ a, F a a = 0 := fun a ↦ by simp [F]
  have hskew : ∀ a b, F b a = -F a b := fun a b ↦ by
    dsimp only [F]
    rw [norm_sub_rev (q b) (q a), mul_div_left_comm, ← neg_sub (q b) (q a), smul_neg]
  have hrewrite : (∑ a, m a • newtonianGrad m q a) = ∑ a, ∑ b, F a b := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [newtonianGrad_apply, Finset.smul_sum]
    have herase : (∑ b ∈ Finset.univ.erase a, m a • (m b / ‖q a - q b‖ ^ 3) • (q b - q a)) =
        ∑ b ∈ Finset.univ.erase a, F a b :=
      Finset.sum_congr rfl fun b _ ↦ smul_smul _ _ _
    rw [herase, ← add_zero (∑ b ∈ Finset.univ.erase a, F a b), ← hdiag a, add_comm,
      Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  rw [hrewrite]
  have hneg : (∑ a, ∑ b, F a b) = -(∑ a, ∑ b, F a b) := by
    calc ∑ a, ∑ b, F a b
        = ∑ b, ∑ a, F a b := Finset.sum_comm
      _ = ∑ b, ∑ a, -F b a :=
          Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ hskew b a
      _ = -(∑ a, ∑ b, F a b) := by simp only [Finset.sum_neg_distrib]
  have htwo : (2 : ℝ) • (∑ a, ∑ b, F a b) = 0 := by
    rw [two_smul]
    nth_rw 2 [hneg]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- The mass-weighted sum of the spherical Newtonian gradient equals the potential times the total
mass moment $\sum_a m_a s_a$. -/
theorem sum_smul_sphericalNewtonianGrad (m : Fin N → ℝ) (s : Fin N → E) :
    ∑ a, m a • sphericalNewtonianGrad m s a = newtonianPotential m s • ∑ a, m a • s a := by
  simp only [sphericalNewtonianGrad_apply, smul_add, Finset.sum_add_distrib,
    sum_smul_newtonianGrad, zero_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_smul, smul_smul, mul_comm]

end NormedSpace

section InnerProductSpace

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Center-of-mass vanishing**: every normalized central configuration of $N \ge 2$ positive
masses has its center of mass at the origin ($\sum_a m_a s_a = 0$). -/
theorem IsCentralConfiguration.sum_smul_eq_zero {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) (hN : 2 ≤ N)
    {s : Fin N → E} (hs : IsCentralConfiguration m s) :
    ∑ a, m a • s a = 0 := by
  have hsum := sum_smul_sphericalNewtonianGrad m s
  rw [hs.sphericalNewtonianGrad_eq_zero] at hsum
  simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero] at hsum
  have hU : 0 < newtonianPotential m s := newtonianPotential_pos hm hN hs.isCollisionFree
  exact (smul_eq_zero.mp hsum.symm).resolve_left hU.ne'

/-- **Radial normalization criterion**: if $q$ is a collision-free configuration of $N \ge 2$
positive masses satisfying $\nabla_M U_m(q) = -c q$ for some $c \in \mathbb{R}$, then its unit
inertia-sphere projection $\|q\|_M^{-1} q$ is a normalized central configuration. -/
theorem isCentralConfiguration_inv_massNorm_smul {m : Fin N → ℝ} (hm : ∀ a, 0 < m a)
    (hN : 2 ≤ N) {q : Fin N → E} (hq : IsCollisionFree q) {c : ℝ}
    (hgrad : newtonianGrad m q = -(c • q)) :
    IsCentralConfiguration m ((massNorm m q)⁻¹ • q) := by
  have hq_ne : q ≠ 0 := by
    intro h0
    have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp
    exact hq.ne h01 (by simp [h0])
  set r := massNorm m q
  have hr : 0 < r := (massNorm_pos_iff hm).mpr hq_ne
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  have hs_cf : IsCollisionFree (r⁻¹ • q) := hq.smul hr_inv.ne'
  have hs_norm : massNorm m (r⁻¹ • q) = 1 := by
    rw [massNorm_smul, abs_of_pos hr_inv, inv_mul_cancel₀ hr.ne']
  have hU_eq : newtonianPotential m q = c * r ^ 2 := by
    have heuler := massInner_newtonianGrad_self m hq
    rw [hgrad, massInner_neg_left, massInner_smul_left, ← massNormSq_def,
      ← sq_massNorm_of_pos hr] at heuler
    linarith
  refine isCentralConfiguration_iff.mpr ⟨hs_cf, hs_norm, ?_⟩
  rw [sphericalNewtonianGrad_def, newtonianGrad_smul hr_inv, newtonianPotential_smul hr_inv,
    inv_inv, hU_eq, hgrad, smul_neg, smul_smul]
  ext a
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply]
  have hcoef : ((r⁻¹ ^ 2)⁻¹ * c) • q a = (r * (c * r ^ 2)) • (r⁻¹ • q a) := by
    rw [smul_smul]
    congr 1
    field_simp [hr.ne']
  rw [hcoef, neg_add_cancel]

end InnerProductSpace

end CenterOfMass

/-! ### Collinear Moulton minimization and general $N \ge 2$ central configuration witnesses -/

section MoultonExistence

/-- **Collinear Moulton existence on $\mathbb{R}$**: for any $N \ge 2$ and any tuple of positive
masses $m : \mathrm{Fin}\, N \to \mathbb{R}$, there exists a strictly increasing normalized central
configuration $s : \mathrm{Fin}\, N \to \mathbb{R}$. -/
theorem exists_strictMono_isCentralConfiguration_real {N : ℕ} (hN : 2 ≤ N)
    {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) :
    ∃ s : Fin N → ℝ, StrictMono s ∧ IsCentralConfiguration m s := by
  let Ω : Set (Fin N → ℝ) := {x | StrictMono x}
  have hΩ_cf : ∀ {x : Fin N → ℝ}, StrictMono x → IsCollisionFree x := fun hx ↦
    isCollisionFree_iff.mpr fun a b hab ↦ hx.injective.ne hab
  have hΩ_open : IsOpen Ω := by
    have hΩ_eq : Ω = ⋂ (a : Fin N) (b : Fin N), {x : Fin N → ℝ | a < b → x a < x b} := by
      ext x
      simp [Ω, StrictMono]
    rw [hΩ_eq]
    refine isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦ ?_
    by_cases hab : a < b
    · simpa [hab] using isOpen_lt (continuous_apply a) (continuous_apply b)
    · simp [hab]
  let F : (Fin N → ℝ) → ℝ := fun x ↦ (1 / 2) * massNormSq m x + newtonianPotential m x
  let x₀ : Fin N → ℝ := fun a ↦ (a : ℝ)
  have hx₀ : StrictMono x₀ := fun a b hab ↦ Nat.cast_lt.mpr hab
  let C : ℝ := F x₀
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ (1 / 2) * massNormSq m x₀ :=
      mul_nonneg (by norm_num) (massNormSq_nonneg (fun a ↦ (hm a).le) x₀)
    have h2 : 0 < newtonianPotential m x₀ := newtonianPotential_pos hm hN (hΩ_cf hx₀)
    dsimp only [C, F]
    linarith
  let B : Fin N → ℝ := fun a ↦ Real.sqrt (2 * C / m a)
  let D : Set (Fin N → ℝ) :=
    (Set.univ.pi fun a ↦ Set.Icc (-B a) (B a)) ∩
      {x | ∀ a b : Fin N, a < b → m a * m b / C ≤ x b - x a}
  have hD_sub : D ⊆ Ω := by
    intro x hx a b hab
    have hgap_pos : 0 < m a * m b / C := div_pos (mul_pos (hm a) (hm b)) hC_pos
    linarith [hx.2 a b hab]
  have hD_compact : IsCompact D := by
    have hbox : IsCompact (Set.univ.pi fun a ↦ Set.Icc (-B a) (B a)) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hgap_closed :
        IsClosed {x : Fin N → ℝ | ∀ a b : Fin N, a < b → m a * m b / C ≤ x b - x a} := by
      have heq : {x : Fin N → ℝ | ∀ a b : Fin N, a < b → m a * m b / C ≤ x b - x a} =
          ⋂ (a : Fin N) (b : Fin N),
            {x : Fin N → ℝ | a < b → m a * m b / C ≤ x b - x a} := by
        ext x
        simp
      rw [heq]
      refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
      by_cases hab : a < b
      · simpa [hab] using
          isClosed_le continuous_const ((continuous_apply b).sub (continuous_apply a))
      · simp [hab]
    exact hbox.inter_right hgap_closed
  have hsublevel : ∀ x ∈ Ω, F x ≤ C → x ∈ D := by
    intro x hx hFx
    have hU_nn : 0 ≤ newtonianPotential m x := newtonianPotential_nonneg (fun a ↦ (hm a).le) x
    have hM_nn : 0 ≤ (1 / 2) * massNormSq m x :=
      mul_nonneg (by norm_num) (massNormSq_nonneg (fun a ↦ (hm a).le) x)
    refine ⟨fun a _ ↦ ?_, fun a b hab ↦ ?_⟩
    · have hsq_le : massNormSq m x ≤ 2 * C := by dsimp only [F] at hFx; linarith
      have hterm_le : m a * ‖x a‖ ^ 2 ≤ massNormSq m x := by
        rw [massNormSq_eq_sum]
        exact Finset.single_le_sum (f := fun i ↦ m i * ‖x i‖ ^ 2)
          (fun i _ ↦ mul_nonneg (hm i).le (sq_nonneg _)) (Finset.mem_univ a)
      have hdiv_le : ‖x a‖ ^ 2 ≤ 2 * C / m a :=
        (le_div_iff₀ (hm a)).mpr (by linarith)
      have habs_le : |x a| ≤ B a := by
        calc |x a| = ‖x a‖ := (Real.norm_eq_abs _).symm
          _ = Real.sqrt (‖x a‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (2 * C / m a) := Real.sqrt_le_sqrt hdiv_le
      exact abs_le.mp habs_le
    · have hU_le : newtonianPotential m x ≤ C := by dsimp only [F] at hFx; linarith
      have hp_mem : (a, b) ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2) := by
        simp [hab]
      have hpair_le : m a * m b / ‖x a - x b‖ ≤ newtonianPotential m x := by
        rw [newtonianPotential_def]
        exact Finset.single_le_sum
          (f := fun p : Fin N × Fin N ↦ m p.1 * m p.2 / ‖x p.1 - x p.2‖)
          (fun p _ ↦ div_nonneg (mul_nonneg (hm p.1).le (hm p.2).le) (norm_nonneg _)) hp_mem
      have hdiff_pos : 0 < x b - x a := sub_pos.mpr (hx hab)
      have hnorm_eq : ‖x a - x b‖ = x b - x a := by
        rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr (hx hab)), neg_sub]
      rw [hnorm_eq] at hpair_le
      have hmul_le : m a * m b ≤ (x b - x a) * C := by
        have := (div_le_iff₀ hdiff_pos).mp (hpair_le.trans hU_le)
        linarith
      exact (div_le_iff₀ hC_pos).mpr hmul_le
  have hF_cont : ContinuousOn F D := by
    have h1 : Continuous (fun x : Fin N → ℝ ↦ (1 / 2) * massNormSq m x) := by
      have heq : (fun x : Fin N → ℝ ↦ (1 / 2) * massNormSq m x) =
          fun x ↦ (1 / 2) * ∑ a, m a * ‖x a‖ ^ 2 := funext fun x ↦ by rw [massNormSq_eq_sum]
      rw [heq]
      fun_prop
    have h2 : ContinuousOn (newtonianPotential m) D := fun x hx ↦
      (hasFDerivAt_newtonianPotential m (hΩ_cf (hD_sub hx))).continuousAt.continuousWithinAt
    exact h1.continuousOn.add h2
  have hx₀_D : x₀ ∈ D := hsublevel x₀ hx₀ le_rfl
  obtain ⟨x₁, hx₁_D, hx₁_minD⟩ := hD_compact.exists_isMinOn ⟨x₀, hx₀_D⟩ hF_cont
  have hx₁_mono : StrictMono x₁ := hD_sub hx₁_D
  have hx₁_cf : IsCollisionFree x₁ := hΩ_cf hx₁_mono
  have hx₁_le_C : F x₁ ≤ C := hx₁_minD hx₀_D
  have hx₁_minΩ : IsMinOn F Ω x₁ := fun y hy ↦ by
    rcases le_or_gt (F y) C with hle | hgt
    · exact hx₁_minD (hsublevel y hy hle)
    · exact hx₁_le_C.trans hgt.le
  have hx₁_loc : IsLocalMin F x₁ := hx₁_minΩ.isLocalMin (hΩ_open.mem_nhds hx₁_mono)
  -- First-variation criticality along `t ↦ x₁ + t • δx` at `t = 0`
  let δx : Fin N → ℝ := x₁ + newtonianGrad m x₁
  let γ : ℝ → Fin N → ℝ := fun t ↦ x₁ + t • δx
  have hγ0 : γ 0 = x₁ := by simp [γ]
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hloc_γ : IsLocalMin (F ∘ γ) 0 := by
    have hx₁_loc' : IsLocalMin F (γ 0) := hγ0.symm ▸ hx₁_loc
    exact hx₁_loc'.comp_continuous hγ_cont.continuousAt
  have hγ_deriv : HasDerivAt γ δx 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const δx).const_add x₁).congr_deriv (one_smul ℝ δx)
  have hFγ_deriv : HasDerivAt (F ∘ γ) (massNormSq m δx) 0 := by
    have hd1 := (hasDerivAt_massNormSq m hγ_deriv).const_mul (1 / 2 : ℝ)
    have hd2 := hasDerivAt_newtonianPotential_comp m (hγ0.symm ▸ hx₁_cf) hγ_deriv
    refine (hd1.add hd2).congr_deriv ?_
    rw [hγ0, show (1 / 2 : ℝ) * (2 * massInner m x₁ δx) + massInner m (newtonianGrad m x₁) δx =
      massInner m x₁ δx + massInner m (newtonianGrad m x₁) δx by ring,
      ← massInner_add_left, ← massNormSq_def]
  have hδx_sq : massNormSq m δx = 0 := by
    have h0 := hloc_γ.deriv_eq_zero
    rwa [hFγ_deriv.deriv] at h0
  have hδx_zero : x₁ + newtonianGrad m x₁ = 0 := (massNormSq_eq_zero_iff hm).mp hδx_sq
  have hgrad_x₁ : newtonianGrad m x₁ = -((1 : ℝ) • x₁) := by
    rw [one_smul]
    exact eq_neg_of_add_eq_zero_right hδx_zero
  have hx₁_ne : x₁ ≠ 0 := by
    intro h0
    have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp
    exact hx₁_cf.ne h01 (by simp [h0])
  have hr_inv_pos : 0 < (massNorm m x₁)⁻¹ := inv_pos.mpr ((massNorm_pos_iff hm).mpr hx₁_ne)
  refine ⟨(massNorm m x₁)⁻¹ • x₁, fun a b hab ↦ ?_,
    isCentralConfiguration_inv_massNorm_smul hm hN hx₁_cf hgrad_x₁⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_lt_mul_of_pos_left (hx₁_mono hab) hr_inv_pos

private lemma nonempty_linearIsometry_real (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : Nonempty (ℝ →ₗᵢ[ℝ] E) := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  have he : ‖‖w‖⁻¹ • w‖ = 1 := by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  exact ⟨LinearIsometry.toSpanSingleton ℝ E he⟩

section GeneralSpace

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

/-- **General $N \ge 2$ central configuration existence**: for any $N \ge 2$, any nontrivial real
inner-product space $E$, and any positive masses $m : \mathrm{Fin}\, N \to \mathbb{R}$, there
exists a normalized central configuration $s : \mathrm{Fin}\, N \to E$. -/
theorem exists_isCentralConfiguration (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) :
    ∃ s : Fin N → E, IsCentralConfiguration m s := by
  obtain ⟨ι⟩ := nonempty_linearIsometry_real E
  obtain ⟨s₀, _, hs₀⟩ := exists_strictMono_isCentralConfiguration_real hN hm
  exact ⟨ι ∘ s₀, (isCentralConfiguration_comp_linearIsometry_iff ι).mpr hs₀⟩

/-- **General $N \ge 2$ non-central normalized configuration existence**: for any $N \ge 2$, any
nontrivial real inner-product space $E$, and any positive masses
$m : \mathrm{Fin}\, N \to \mathbb{R}$, there exists a collision-free unit-mass-norm configuration
$s : \mathrm{Fin}\, N \to E$ that is not a central configuration. -/
theorem exists_not_isCentralConfiguration (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) :
    ∃ s : Fin N → E, IsCollisionFree s ∧ massNorm m s = 1 ∧ ¬ IsCentralConfiguration m s := by
  obtain ⟨ι⟩ := nonempty_linearIsometry_real E
  let y : Fin N → ℝ := fun a ↦ (a : ℝ) + 1
  have hy_mono : StrictMono y := fun a b hab ↦ by
    dsimp only [y]
    have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    linarith
  have hy_cf : IsCollisionFree y :=
    isCollisionFree_iff.mpr fun a b hab ↦ hy_mono.injective.ne hab
  have hy_ne : y ≠ 0 := by
    intro h0
    have hy0 : y ⟨0, by omega⟩ = 0 := congr_fun h0 ⟨0, by omega⟩
    simp [y] at hy0
  have hr : 0 < massNorm m y := (massNorm_pos_iff hm).mpr hy_ne
  have hr_inv : 0 < (massNorm m y)⁻¹ := inv_pos.mpr hr
  let s₀ : Fin N → ℝ := (massNorm m y)⁻¹ • y
  have hs₀_cf : IsCollisionFree s₀ := hy_cf.smul hr_inv.ne'
  have hs₀_norm : massNorm m s₀ = 1 := by
    rw [massNorm_smul, abs_of_pos hr_inv, inv_mul_cancel₀ hr.ne']
  have hs₀_not : ¬ IsCentralConfiguration m s₀ := by
    intro hs₀_cc
    have hcm := hs₀_cc.sum_smul_eq_zero hm hN
    have hcm_pos : 0 < ∑ a : Fin N, m a • s₀ a := by
      refine Finset.sum_pos (fun a _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      dsimp only [s₀, y]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_pos (hm a) (mul_pos hr_inv (by positivity))
    exact hcm_pos.ne' hcm
  exact ⟨ι ∘ s₀, (isCollisionFree_comp_linearIsometry_iff ι).mpr hs₀_cf,
    by rw [massNorm_comp_linearIsometry, hs₀_norm],
    fun hs ↦ hs₀_not ((isCentralConfiguration_comp_linearIsometry_iff ι).mp hs)⟩

/-- **Combined existence of central and normalized non-central configurations**: for any $N \ge 2$,
any nontrivial real inner-product space $E$, and any positive mass vector
$m : \mathrm{Fin}\, N \to \mathbb{R}$, configuration space admits both a normalized central
configuration and a collision-free unit-mass-norm non-central configuration. -/
theorem exists_central_and_not_central_configuration (hN : 2 ≤ N)
    {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) :
    (∃ s : Fin N → E, IsCentralConfiguration m s) ∧
      ∃ s : Fin N → E, IsCollisionFree s ∧ massNorm m s = 1 ∧ ¬ IsCentralConfiguration m s :=
  ⟨exists_isCentralConfiguration hN hm, exists_not_isCentralConfiguration hN hm⟩

/-- **General $N \ge 2$ McGehee collision-manifold equilibrium existence**: for any $N \ge 2$, any
nontrivial real inner-product space $E$, and any positive masses $m : \mathrm{Fin}\, N \to
\mathbb{R}$, McGehee's total-collision manifold admits an equilibrium of `mcgeheeVectorField m`. -/
theorem exists_isOnCollisionManifold_and_eq_zero (hN : 2 ≤ N)
    {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) :
    ∃ z : ℝ × (Fin N → E) × ℝ × (Fin N → E),
      IsOnCollisionManifold m z ∧ mcgeheeVectorField m z = 0 := by
  obtain ⟨s, hs⟩ := exists_isCentralConfiguration (E := E) hN hm
  refine ⟨(0, s, Real.sqrt (2 * newtonianPotential m s), 0), ?_⟩
  exact (isOnCollisionManifold_and_mcgeheeVectorField_eq_zero_iff (fun a ↦ (hm a).le)).mpr
    ⟨rfl, rfl, hs, Or.inl rfl⟩

end GeneralSpace

end MoultonExistence

end Dynamics
