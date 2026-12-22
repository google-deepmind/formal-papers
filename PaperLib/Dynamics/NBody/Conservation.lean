module

public import PaperLib.Dynamics.NBody.BrakeOrbit
public import PaperLib.Dynamics.NBody.Homothetic
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.SecondOrder

/-!
# Newtonian $N$-Body Regularity, Conservation Laws, and Subspace Invariance

Regularity, Cauchy–Lipschitz trajectory uniqueness, absence of collision-free equilibria,
conservation laws (linear momentum, barycentric velocity, center-of-mass reduction, mechanical
energy, and planar angular momentum), and orthocomplemented affine-subspace invariance for the
Newtonian $N$-body problem on real normed and inner-product spaces:

- **Regularity, uniqueness, and absence of equilibria**: openness of collision-free configurations
  (`Dynamics.isOpen_setOf_isCollisionFree`), second-order ODE bridge
  (`Dynamics.isNewtonianSolutionOn_iff_isSecondOrderSolOn`), Galilean/isometric/permutation
  invariances, $C^\infty$ smoothness (`Dynamics.contDiffAt_newtonianGrad`), initial-value uniqueness
  (`Dynamics.IsNewtonianSolutionOn.eqOn_of_eq_of_deriv_eq`), and non-existence of equilibria
  (`Dynamics.newtonianGrad_ne_zero`, `Dynamics.not_isNewtonianSolutionOn_const`).
- **Center-of-mass subspace and barycentric motion**: `Dynamics.centerOfMassSubspace`,
  `Dynamics.sum_smul_deriv_eq_zero_of_isNewtonianSolutionOn_of_isBrakeAt`,
  `Dynamics.sum_smul_eq_zero_of_isNewtonianSolutionOn`, uniform barycentric motion and brake
  stationarity (`Dynamics.hasDerivAt_barycenter_of_isNewtonianSolutionOn`,
  `Dynamics.barycenter_congr_of_isNewtonianSolutionOn_of_isBrakeAt`), and barycentric reduction
  (`Dynamics.isNewtonianSolutionOn_sub_barycenter`).
- **Energy, planar angular momentum, and subspace invariance**:
  `Dynamics.newtonianEnergy_congr_of_isNewtonianSolutionOn`,
  `Dynamics.newtonianEnergy_neg_of_isNewtonianSolutionOn_of_isBrakeAt`,
  `Dynamics.planarAngularMomentum`,
  `Dynamics.planarAngularMomentum_congr_of_isNewtonianSolutionOn`,
  `Dynamics.planarAngularMomentum_eq_zero_of_isNewtonianSolutionOn_of_isBrakeAt`, and
  orthocomplemented affine-subspace invariance for positions and velocities
  (`Dynamics.mem_and_deriv_mem_submodule_of_isNewtonianSolutionOn`,
  `Dynamics.mem_submodule_of_isNewtonianSolutionOn`,
  `Dynamics.deriv_mem_submodule_of_isNewtonianSolutionOn`,
  `Dynamics.mem_submodule_zero_of_isNewtonianSolutionOn`).

## Main declarations

- `Dynamics.isOpen_setOf_isCollisionFree`, `Dynamics.isNewtonianSolutionOn_iff_isSecondOrderSolOn`,
  `Dynamics.isNewtonianSolutionOn_univ_iff_isSecondOrderSolOn`,
  `Dynamics.isNewtonianSolutionOn_add_const`, `Dynamics.isNewtonianSolutionOn_neg`,
  `Dynamics.isNewtonianSolutionOn_add_const_vec_iff`,
  `Dynamics.isNewtonianSolutionOn_comp_linearIsometry_add_const`,
  `Dynamics.isNewtonianSolutionOn_comp_affineIsometryEquiv_iff`,
  `Dynamics.isNewtonianSolutionOn_comp_equiv_iff`, `Dynamics.isNewtonianSolutionOn_comp_perm_iff`.
- `Dynamics.contDiffAt_newtonianGrad`, `Dynamics.IsNewtonianSolutionOn.eqOn_of_eq_of_deriv_eq`,
  `Dynamics.IsNewtonianSolutionOn.eqOn_of_eq_of_deriv_apply_eq`, `Dynamics.newtonianGrad_ne_zero`,
  `Dynamics.not_isNewtonianSolutionOn_const`.
- `Dynamics.centerOfMassSubspace`, `Dynamics.mem_centerOfMassSubspace_iff_barycenter_eq_zero`,
  `Dynamics.recenter_mem_centerOfMassSubspace`,
  `Dynamics.sum_smul_deriv_eq_zero_of_isNewtonianSolutionOn_of_isBrakeAt`,
  `Dynamics.sum_smul_eq_zero_of_isNewtonianSolutionOn`,
  `Dynamics.hasDerivAt_barycenter_of_isNewtonianSolutionOn`,
  `Dynamics.barycenter_congr_of_isNewtonianSolutionOn_of_isBrakeAt`,
  `Dynamics.isNewtonianSolutionOn_sub_barycenter`.
- `Dynamics.newtonianEnergy_congr_of_isNewtonianSolutionOn`,
  `Dynamics.newtonianEnergy_neg_of_isNewtonianSolutionOn_of_isBrakeAt`,
  `Dynamics.planarAngularMomentum`, `Dynamics.planarAngularMomentum_newtonianGrad`,
  `Dynamics.hasDerivAt_planarAngularMomentum`,
  `Dynamics.planarAngularMomentum_congr_of_isNewtonianSolutionOn`,
  `Dynamics.planarAngularMomentum_eq_zero_of_isNewtonianSolutionOn_of_isBrakeAt`.
- `Dynamics.mem_and_deriv_mem_submodule_of_isNewtonianSolutionOn`,
  `Dynamics.mem_submodule_of_isNewtonianSolutionOn`,
  `Dynamics.deriv_mem_submodule_of_isNewtonianSolutionOn`,
  `Dynamics.mem_submodule_zero_of_isNewtonianSolutionOn`.

## References

* Richard Montgomery, *Dropping Bodies*, arXiv:2207.02582 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open scoped ContDiff InnerProductSpace Topology

/-! ### Newtonian $N$-body regularity, second-order bridge, and symmetries -/

section CollisionFreeOpen

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- The set of collision-free $N$-body configurations in $\mathrm{Fin}\, N \to E$ is open. -/
theorem isOpen_setOf_isCollisionFree : IsOpen {q : Fin N → E | IsCollisionFree q} := by
  rw [show {q : Fin N → E | IsCollisionFree q} =
      ⋂ (a : Fin N) (b : Fin N), {q : Fin N → E | a ≠ b → q a ≠ q b} by
    ext q; simp [isCollisionFree_iff]]
  refine isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦ ?_
  by_cases hab : a = b
  · simp [hab]
  · simpa [hab] using isOpen_ne_fun (continuous_apply a) (continuous_apply b)

end CollisionFreeOpen

section NewtonianSecondOrderBridge

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma IsNewtonianSolutionOn.differentiableAt_pi {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hq : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) : DifferentiableAt ℝ q t :=
  _root_.differentiableAt_pi.mpr (hq.differentiableAt ht)

lemma IsNewtonianSolutionOn.hasDerivAt_pi {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hq : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt q (fun k ↦ deriv (fun u ↦ q u k) t) t :=
  _root_.hasDerivAt_pi.mpr fun k ↦ (hq.differentiableAt ht k).hasDerivAt

lemma IsNewtonianSolutionOn.deriv_apply {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hq : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) (k : Fin N) :
    deriv q t k = deriv (fun u ↦ q u k) t :=
  congr_fun (hq.hasDerivAt_pi ht).deriv k

/-- **Bridge between `Dynamics.IsNewtonianSolutionOn` and `Dynamics.IsSecondOrderSolOn`** on any
open set $I \subseteq \mathbb{R}$. -/
theorem isNewtonianSolutionOn_iff_isSecondOrderSolOn {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} (hI : IsOpen I) :
    IsNewtonianSolutionOn m q I ↔
      (∀ t ∈ I, IsCollisionFree (q t)) ∧ IsSecondOrderSolOn (newtonianGrad m) q I := by
  constructor
  · intro hq
    refine ⟨fun t ht ↦ hq.isCollisionFree ht, isSecondOrderSolOn_iff.mpr fun t ht ↦
      ⟨hq.differentiableAt_pi ht, ?_⟩⟩
    have hev : deriv q =ᶠ[𝓝 t] fun s k ↦ deriv (fun u ↦ q u k) s := by
      filter_upwards [hI.mem_nhds ht] with s hs using (hq.hasDerivAt_pi hs).deriv
    exact (_root_.hasDerivAt_pi.mpr (hq.hasDerivAt_deriv ht)).congr_of_eventuallyEq hev
  · rintro ⟨hcf, hsol⟩
    rw [isNewtonianSolutionOn_iff]
    intro t ht
    refine ⟨hcf t ht, fun k ↦ ⟨(_root_.differentiableAt_pi.mp (hsol.differentiableAt ht)) k, ?_⟩⟩
    have hev : (fun s ↦ deriv (fun u ↦ q u k) s) =ᶠ[𝓝 t] fun s ↦ deriv q s k := by
      filter_upwards [hI.mem_nhds ht] with s hs
        using ((_root_.hasDerivAt_pi.mp (hsol.hasDerivAt hs)) k).deriv
    exact ((_root_.hasDerivAt_pi.mp (hsol.hasDerivAt_deriv ht)) k).congr_of_eventuallyEq hev

/-- Global specialization of `Dynamics.isNewtonianSolutionOn_iff_isSecondOrderSolOn` on
`Set.univ`. -/
theorem isNewtonianSolutionOn_univ_iff_isSecondOrderSolOn {m : Fin N → ℝ} {q : ℝ → Fin N → E} :
    IsNewtonianSolutionOn m q Set.univ ↔
      (∀ t, IsCollisionFree (q t)) ∧ IsSecondOrderSolOn (newtonianGrad m) q Set.univ := by
  simpa using isNewtonianSolutionOn_iff_isSecondOrderSolOn (m := m) (q := q) isOpen_univ

/-- **Time-translation symmetry** of `Dynamics.IsNewtonianSolutionOn`. -/
theorem isNewtonianSolutionOn_add_const {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hq : IsNewtonianSolutionOn m q I) (t₀ : ℝ) :
    IsNewtonianSolutionOn m (fun t ↦ q (t + t₀)) {t | t + t₀ ∈ I} := by
  rw [isNewtonianSolutionOn_iff]
  intro t ht
  refine ⟨hq.isCollisionFree ht, fun k ↦
    ⟨(((hq.differentiableAt ht k).hasDerivAt).comp_add_const t t₀).differentiableAt, ?_⟩⟩
  rw [show (fun s ↦ deriv (fun u ↦ q (u + t₀) k) s) = fun s ↦ deriv (fun u ↦ q u k) (s + t₀) from
    funext fun s ↦ deriv_comp_add_const (fun u ↦ q u k) t₀ s]
  exact (hq.hasDerivAt_deriv ht k).comp_add_const t t₀

/-- **Time-reversal symmetry** of `Dynamics.IsNewtonianSolutionOn`. -/
theorem isNewtonianSolutionOn_neg {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hq : IsNewtonianSolutionOn m q I) :
    IsNewtonianSolutionOn m (fun t ↦ q (-t)) {t | -t ∈ I} := by
  rw [isNewtonianSolutionOn_iff]
  intro t ht
  refine ⟨hq.isCollisionFree ht, fun k ↦ ?_⟩
  have hd1 : HasDerivAt (fun s ↦ q (-s) k) (-deriv (fun u ↦ q u k) (-t)) t := by
    simpa [Function.comp_def] using
      ((hq.differentiableAt ht k).hasDerivAt).scomp t (hasDerivAt_neg t)
  refine ⟨hd1.differentiableAt, ?_⟩
  rw [show (fun s ↦ deriv (fun u ↦ q (-u) k) s) = fun s ↦ -deriv (fun u ↦ q u k) (-s) from
    funext fun s ↦ deriv_comp_neg (fun u ↦ q u k) s]
  have hd2 : HasDerivAt (fun s ↦ deriv (fun u ↦ q u k) (-s)) (-newtonianGrad m (q (-t)) k) t := by
    simpa [Function.comp_def] using (hq.hasDerivAt_deriv ht k).scomp t (hasDerivAt_neg t)
  exact hd2.neg.congr_deriv (neg_neg _)

/-- **Spatial-translation invariance** of `Dynamics.IsNewtonianSolutionOn`. -/
theorem isNewtonianSolutionOn_add_const_vec_iff {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (v₀ : E) :
    IsNewtonianSolutionOn m (fun t k ↦ q t k + v₀) I ↔ IsNewtonianSolutionOn m q I := by
  simp only [isNewtonianSolutionOn_iff, isCollisionFree_add_const_iff, newtonianGrad_add_const,
    deriv_add_const]
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  exact and_congr_left fun _ ↦ ⟨fun h ↦ by simpa using h.sub_const v₀, fun h ↦ h.add_const v₀⟩

/-- **Linear-isometry plus translation symmetry** of `Dynamics.IsNewtonianSolutionOn` on an open set
$I \subseteq \mathbb{R}$. -/
theorem isNewtonianSolutionOn_comp_linearIsometry_add_const {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗᵢ[ℝ] F) (v₀ : F)
    {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ} (hI : IsOpen I)
    (hq : IsNewtonianSolutionOn m q I) :
    IsNewtonianSolutionOn m (fun t k ↦ L (q t k) + v₀) I := by
  rw [isNewtonianSolutionOn_add_const_vec_iff, isNewtonianSolutionOn_iff]
  intro t ht
  refine ⟨(isCollisionFree_comp_linearIsometry_iff L).mpr (hq.isCollisionFree ht), fun k ↦ ?_⟩
  let Lk : E →L[ℝ] F := L.toContinuousLinearMap
  have hd1 : ∀ s ∈ I, HasDerivAt (fun u ↦ Lk (q u k)) (Lk (deriv (fun u ↦ q u k) s)) s :=
    fun s hs ↦ Lk.hasFDerivAt.comp_hasDerivAt s (hq.differentiableAt hs k).hasDerivAt
  refine ⟨(hd1 t ht).differentiableAt, ?_⟩
  have hev : (fun s ↦ deriv (fun u ↦ L (q u k)) s) =ᶠ[𝓝 t]
      fun s ↦ Lk (deriv (fun u ↦ q u k) s) := by
    filter_upwards [hI.mem_nhds ht] with s hs using (hd1 s hs).deriv
  change HasDerivAt _ (newtonianGrad m (L ∘ q t) k) t
  rw [newtonianGrad_comp_linearIsometry]
  exact (Lk.hasFDerivAt.comp_hasDerivAt t (hq.hasDerivAt_deriv ht k)).congr_of_eventuallyEq hev

/-- **Affine-isometry equivalence invariance** of `Dynamics.IsNewtonianSolutionOn`: post-composing
every particle position with any real affine isometric equivalence $R : E \simeq_{\mathrm{ai}} F$
preserves solutions on any subset $I \subseteq \mathbb{R}$. -/
theorem isNewtonianSolutionOn_comp_affineIsometryEquiv_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (R : E ≃ᵃⁱ[ℝ] F)
    {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ} :
    IsNewtonianSolutionOn m (fun t k ↦ R (q t k)) I ↔ IsNewtonianSolutionOn m q I := by
  rw [show (fun t k ↦ R (q t k)) = fun t k ↦ R.linearIsometryEquiv (q t k) + R 0 from
    funext fun t ↦ funext fun k ↦ by simpa [vadd_eq_add] using R.map_vadd (0 : E) (q t k),
    isNewtonianSolutionOn_add_const_vec_iff]
  let L := R.linearIsometryEquiv
  let Lc : E ≃L[ℝ] F := L.toContinuousLinearEquiv
  have hderiv : ∀ k, (fun s ↦ deriv (fun u ↦ L (q u k)) s) =
      fun s ↦ L (deriv (fun u ↦ q u k) s) := fun k ↦ funext fun s ↦ by
    by_cases hs : DifferentiableAt ℝ (fun u ↦ q u k) s
    · exact (Lc.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).deriv
    · rw [deriv_zero_of_not_differentiableAt hs, map_zero]
      exact deriv_zero_of_not_differentiableAt fun h ↦ hs (Lc.comp_differentiableAt_iff.mp h)
  rw [isNewtonianSolutionOn_iff, isNewtonianSolutionOn_iff]
  refine forall₂_congr fun t _ ↦
    and_congr (isCollisionFree_comp_linearIsometry_iff L.toLinearIsometry)
      (forall_congr' fun k ↦ ?_)
  refine and_congr Lc.comp_differentiableAt_iff ?_
  rw [hderiv k, show newtonianGrad m (fun j ↦ L (q t j)) k = L (newtonianGrad m (q t) k) by
    simpa [Function.comp_apply] using
      congr_fun (newtonianGrad_comp_linearIsometry L.toLinearIsometry m (q t)) k]
  exact ⟨fun h ↦ ((Lc.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h)
      |>.congr_of_eventuallyEq (.of_forall fun s ↦
        (L.symm_apply_apply (deriv (fun u ↦ q u k) s)).symm)).congr_deriv
      (L.symm_apply_apply _),
    fun h ↦ Lc.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h⟩

/-- **General permutation equivariance** of `Dynamics.IsNewtonianSolutionOn`: relabelling bodies and
masses simultaneously via $\sigma : \mathrm{Fin}\, N \simeq \mathrm{Fin}\, N$ preserves solutions on
$I$. -/
theorem isNewtonianSolutionOn_comp_equiv_iff (σ : Fin N ≃ Fin N) {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ} :
    IsNewtonianSolutionOn (m ∘ σ) (fun t ↦ q t ∘ σ) I ↔ IsNewtonianSolutionOn m q I := by
  simp only [isNewtonianSolutionOn_iff, isCollisionFree_comp_equiv_iff, newtonianGrad_comp_equiv,
    Function.comp_apply]
  exact forall₂_congr fun _ _ ↦ and_congr_right fun _ ↦
    ⟨fun h k ↦ by simpa using h (σ.symm k), fun h k ↦ h (σ k)⟩

/-- **Mass-preserving permutation symmetry** of `Dynamics.IsNewtonianSolutionOn`: any permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\, N)$ satisfying $m \circ \sigma = m$ maps solutions to
solutions for the same mass vector $m$. -/
theorem isNewtonianSolutionOn_comp_perm_iff {σ : Equiv.Perm (Fin N)} {m : Fin N → ℝ}
    (hσ : m ∘ σ = m) {q : ℝ → Fin N → E} {I : Set ℝ} :
    IsNewtonianSolutionOn m (fun t ↦ q t ∘ σ) I ↔ IsNewtonianSolutionOn m q I := by
  nth_rw 1 [← hσ]; exact isNewtonianSolutionOn_comp_equiv_iff σ

end NewtonianSecondOrderBridge

/-! ### Smoothness of the Newtonian gradient, uniqueness, and absence of equilibria -/

section NewtonianSmoothnessAndUniqueness

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Away from collisions, `Dynamics.newtonianGrad m` is $C^\infty$ smooth on any real inner-product
space. -/
theorem contDiffAt_newtonianGrad (m : Fin N → ℝ) {q : Fin N → E} (hq : IsCollisionFree q) :
    ContDiffAt ℝ ∞ (newtonianGrad m) q := by
  rw [contDiffAt_pi]
  intro a
  rw [show (fun y : Fin N → E ↦ newtonianGrad m y a) =
      fun y ↦ ∑ b ∈ Finset.univ.erase a, (m b / ‖y a - y b‖ ^ 3) • (y b - y a) from
    funext fun y ↦ newtonianGrad_apply m y a]
  refine ContDiffAt.sum fun b hb ↦ ?_
  have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
  have hsub : ∀ i j : Fin N, ContDiffAt ℝ ∞ (fun y : Fin N → E ↦ y i - y j) q :=
    fun i j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) j).contDiff.contDiffAt
  have hnorm : ContDiffAt ℝ ∞ (fun y : Fin N → E ↦ ‖y a - y b‖) q :=
    (contDiffAt_norm ℝ (hq.sub_ne_zero hab)).comp q (hsub a b)
  exact (contDiffAt_const.div (hnorm.pow 3)
    (pow_ne_zero 3 (hq.norm_sub_ne_zero hab))).smul (hsub b a)

/-- **Cauchy–Lipschitz uniqueness for Newtonian $N$-body trajectories**: two Newtonian solutions on
an open preconnected set $I \subseteq \mathbb{R}$ with identical positions and velocities at
$t_0 \in I$ coincide everywhere on $I$. -/
theorem IsNewtonianSolutionOn.eqOn_of_eq_of_deriv_eq {m : Fin N → ℝ} {q₁ q₂ : ℝ → Fin N → E}
    {I : Set ℝ} {t₀ : ℝ} (hq₁ : IsNewtonianSolutionOn m q₁ I)
    (hq₂ : IsNewtonianSolutionOn m q₂ I) (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (ht₀ : t₀ ∈ I) (heq_pos : q₁ t₀ = q₂ t₀) (heq_vel : deriv q₁ t₀ = deriv q₂ t₀) :
    Set.EqOn q₁ q₂ I := by
  have ⟨hcf₁, hsol₁⟩ := (isNewtonianSolutionOn_iff_isSecondOrderSolOn hI_open).mp hq₁
  have ⟨hcf₂, hsol₂⟩ := (isNewtonianSolutionOn_iff_isSecondOrderSolOn hI_open).mp hq₂
  exact (eqOn_of_isSecondOrderSolOn isOpen_setOf_isCollisionFree
    (fun _ hx ↦ (contDiffAt_newtonianGrad m hx).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
    hI_open hI_conn ht₀ hsol₁ hsol₂ hcf₁ hcf₂ heq_pos heq_vel).1

/-- Componentwise-velocity variant of `Dynamics.IsNewtonianSolutionOn.eqOn_of_eq_of_deriv_eq`. -/
theorem IsNewtonianSolutionOn.eqOn_of_eq_of_deriv_apply_eq {m : Fin N → ℝ}
    {q₁ q₂ : ℝ → Fin N → E} {I : Set ℝ} {t₀ : ℝ}
    (hq₁ : IsNewtonianSolutionOn m q₁ I) (hq₂ : IsNewtonianSolutionOn m q₂ I)
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (ht₀ : t₀ ∈ I)
    (heq_pos : q₁ t₀ = q₂ t₀)
    (heq_vel : ∀ a, deriv (fun s ↦ q₁ s a) t₀ = deriv (fun s ↦ q₂ s a) t₀) :
    Set.EqOn q₁ q₂ I :=
  hq₁.eqOn_of_eq_of_deriv_eq hq₂ hI_open hI_conn ht₀ heq_pos
    (funext fun a ↦ by rw [hq₁.deriv_apply ht₀ a, hq₂.deriv_apply ht₀ a, heq_vel a])

/-- **Absence of collision-free equilibria** for the Newtonian $N$-body potential: for $N \ge 2$
strictly positive masses, `newtonianGrad m q ≠ 0` at every collision-free configuration $q$. -/
theorem newtonianGrad_ne_zero (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ a, 0 < m a)
    {q : Fin N → E} (hq : IsCollisionFree q) : newtonianGrad m q ≠ 0 := by
  intro h0
  have heuler := massInner_newtonianGrad_self m hq
  rw [h0, massInner_zero_left] at heuler
  linarith [newtonianPotential_pos hm hN hq]

/-- **No stationary Newtonian $N$-body solutions**: for $N \ge 2$ strictly positive masses and any
nonempty time set $I \subseteq \mathbb{R}$, no constant configuration $t \mapsto q_0$ solves
Newton's equations on $I$. -/
theorem not_isNewtonianSolutionOn_const (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ a, 0 < m a)
    {I : Set ℝ} (hI : I.Nonempty) (q₀ : Fin N → E) :
    ¬ IsNewtonianSolutionOn m (fun _ ↦ q₀) I := by
  intro hsol
  obtain ⟨t₀, ht₀⟩ := hI
  refine newtonianGrad_ne_zero hN hm (hsol.isCollisionFree ht₀) (funext fun a ↦ ?_)
  exact (hsol.hasDerivAt_deriv ht₀ a).unique
    (by simpa [deriv_const'] using hasDerivAt_const t₀ (0 : E))

end NewtonianSmoothnessAndUniqueness

/-! ### Center-of-mass subspace and barycentric reduction -/

section CenterOfMassSubspace

variable {N : ℕ}

/-- The center-of-mass (zero total linear momentum) subspace
$\{q : \mathrm{Fin}\, N \to E \mid \sum_a m_a q_a = 0\}$ of an $N$-body configuration space. -/
def centerOfMassSubspace (m : Fin N → ℝ) (E : Type*) [AddCommGroup E] [Module ℝ E] :
    Submodule ℝ (Fin N → E) where
  carrier := {q | ∑ a, m a • q a = 0}
  add_mem' {q₁ q₂} h₁ h₂ := by
    change ∑ a, m a • (q₁ a + q₂ a) = 0
    rw [Finset.sum_congr rfl fun a _ ↦ smul_add (m a) (q₁ a) (q₂ a), Finset.sum_add_distrib,
      (h₁ : ∑ a, m a • q₁ a = 0), (h₂ : ∑ a, m a • q₂ a = 0), add_zero]
  zero_mem' := by simp
  smul_mem' c {q} hq := by
    change ∑ a, m a • (c • q a) = 0
    have h : (∑ a, m a • (c • q a)) = c • ∑ a, m a • q a := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ ↦ smul_comm (m a) c (q a)
    rw [h, (hq : ∑ a, m a • q a = 0), smul_zero]

/-- Carrier characterization of `Dynamics.centerOfMassSubspace`. -/
lemma centerOfMassSubspace_def (m : Fin N → ℝ) (E : Type*) [AddCommGroup E] [Module ℝ E] :
    (centerOfMassSubspace m E : Set (Fin N → E)) = {q | ∑ a, m a • q a = 0} := by rfl

@[simp, grind =]
lemma mem_centerOfMassSubspace_iff {m : Fin N → ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {q : Fin N → E} : q ∈ centerOfMassSubspace m E ↔ ∑ a, m a • q a = 0 := by rfl

/-- When the total mass is nonzero, membership in `Dynamics.centerOfMassSubspace` is equivalent to
vanishing of `Dynamics.barycenter`. -/
theorem mem_centerOfMassSubspace_iff_barycenter_eq_zero {m : Fin N → ℝ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (hm : totalMass m ≠ 0) {q : Fin N → E} :
    q ∈ centerOfMassSubspace m E ↔ barycenter m q = 0 :=
  (barycenter_eq_zero_iff hm).symm

/-- Recentering any configuration by its barycenter places it in `Dynamics.centerOfMassSubspace`
whenever the total mass is nonzero. -/
theorem recenter_mem_centerOfMassSubspace {m : Fin N → ℝ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (hm : totalMass m ≠ 0) (q : Fin N → E) :
    (fun a ↦ q a - barycenter m q) ∈ centerOfMassSubspace m E :=
  sum_smul_sub_barycenter hm q

lemma comp_linearMap_mem_centerOfMassSubspace {m : Fin N → ℝ} {F E : Type*} [AddCommGroup F]
    [Module ℝ F] [AddCommGroup E] [Module ℝ E] (L : F →ₗ[ℝ] E) {q : Fin N → F}
    (hq : q ∈ centerOfMassSubspace m F) : L ∘ q ∈ centerOfMassSubspace m E := by
  rw [mem_centerOfMassSubspace_iff] at hq ⊢
  simpa [Function.comp_apply, hq] using
    (show (∑ a, m a • L (q a)) = L (∑ a, m a • q a) by simp [map_sum, map_smul])

/-- Permutation invariance of `Dynamics.centerOfMassSubspace`. -/
@[grind =]
lemma comp_equiv_mem_centerOfMassSubspace_iff {m : Fin N → ℝ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (σ : Fin N ≃ Fin N) {q : Fin N → E} :
    q ∘ σ ∈ centerOfMassSubspace (m ∘ σ) E ↔ q ∈ centerOfMassSubspace m E := by
  simp only [mem_centerOfMassSubspace_iff, Function.comp_apply,
    Equiv.sum_comp σ (fun a ↦ m a • q a)]

end CenterOfMassSubspace

section BarycentricDynamics

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_sum_smul_pos {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hq : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∑ a, m a • q s a) (∑ a, m a • deriv q t a) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
    ((hq.differentiableAt ht a).hasDerivAt).const_smul (m a)
  exact hsum.congr_deriv (Finset.sum_congr rfl fun a _ ↦ by rw [hq.deriv_apply ht a])

private lemma hasDerivAt_sum_smul_vel {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hI : IsOpen I) (hq : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∑ a, m a • deriv q s a) 0 t := by
  have hev : (fun s ↦ ∑ a, m a • deriv q s a) =ᶠ[𝓝 t]
      fun s ↦ ∑ a, (m a • fun u ↦ deriv (fun w ↦ q w a) u) s := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [Pi.smul_apply]; rw [hq.deriv_apply hs a]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
    (hq.hasDerivAt_deriv ht a).const_smul (m a)
  exact (hsum.congr_deriv (sum_smul_newtonianGrad m (q t))).congr_of_eventuallyEq hev

private lemma sum_smul_deriv_congr_of_isNewtonianSolutionOn {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsNewtonianSolutionOn m q I) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    ∑ a, m a • deriv q t a = ∑ a, m a • deriv q s a := by
  have hd : ∀ τ ∈ I, HasDerivAt (fun u ↦ ∑ a, m a • deriv q u a) 0 τ :=
    fun τ hτ ↦ hasDerivAt_sum_smul_vel hI_open hq hτ
  exact hI_open.is_const_of_deriv_eq_zero hI_conn
    (fun τ hτ ↦ (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ (hd τ hτ).deriv) ht hs

/-- Every Newtonian $N$-body solution on an open preconnected set $I$ that admits a brake instant in
$I$ has identically zero total mass-weighted velocity $\sum_a m_a \dot{q}_a(t) = 0$ on $I$. -/
theorem sum_smul_deriv_eq_zero_of_isNewtonianSolutionOn_of_isBrakeAt {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ} {t₀ : ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (ht₀ : t₀ ∈ I)
    (hq : IsNewtonianSolutionOn m q I) (hb : IsBrakeAt q t₀) {t : ℝ} (ht : t ∈ I) :
    ∑ a, m a • deriv q t a = 0 := by
  rw [sum_smul_deriv_congr_of_isNewtonianSolutionOn hI_open hI_conn hq ht ht₀,
    isBrakeAt_iff.mp hb]
  simp

/-- **Center-of-mass subspace invariance**: if a Newtonian $N$-body solution on an open
preconnected set $I \subseteq \mathbb{R}$ satisfies $\sum_a m_a q_a(t_0) = 0$ and
$\sum_a m_a \dot{q}_a(t_0) = 0$ at $t_0 \in I$, then $\sum_a m_a q_a(t) = 0$ for all $t \in I$. -/
theorem sum_smul_eq_zero_of_isNewtonianSolutionOn {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} {t₀ : ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (ht₀ : t₀ ∈ I)
    (hq : IsNewtonianSolutionOn m q I)
    (hpos : ∑ a, m a • q t₀ a = 0) (hvel : ∑ a, m a • deriv (fun s ↦ q s a) t₀ = 0) :
    ∀ t ∈ I, ∑ a, m a • q t a = 0 := by
  have hvel₀ : ∑ a, m a • deriv q t₀ a = 0 := by
    rw [← hvel]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hq.deriv_apply ht₀ a]
  have hd : ∀ τ ∈ I, HasDerivAt (fun s ↦ ∑ a, m a • q s a) 0 τ := fun τ hτ ↦ by
    have hcongr := sum_smul_deriv_congr_of_isNewtonianSolutionOn hI_open hI_conn hq hτ ht₀
    rw [hvel₀] at hcongr
    exact (hasDerivAt_sum_smul_pos hq hτ).congr_deriv hcongr
  intro t ht
  simpa only [hpos] using hI_open.is_const_of_deriv_eq_zero hI_conn
    (fun τ hτ ↦ (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ (hd τ hτ).deriv) ht ht₀

/-- **Uniform barycentric motion**: along any Newtonian $N$-body solution on an open preconnected
set $I \subseteq \mathbb{R}$, the instantaneous barycenter $s \mapsto \mathrm{barycenter}\, m\,
(q(s))$ has constant velocity $\mathrm{barycenter}\, m\, (\dot{q}(t_0))$ at every $t \in I$ for
any reference instant $t_0 \in I$. -/
theorem hasDerivAt_barycenter_of_isNewtonianSolutionOn {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} {t t₀ : ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsNewtonianSolutionOn m q I) (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    HasDerivAt (fun s ↦ barycenter m (q s)) (barycenter m (deriv q t₀)) t := by
  rw [show (fun s ↦ barycenter m (q s)) = fun s ↦ (totalMass m)⁻¹ • ∑ a, m a • q s a from
    funext fun s ↦ barycenter_def m (q s),
    barycenter_def,
    ← sum_smul_deriv_congr_of_isNewtonianSolutionOn hI_open hI_conn hq ht ht₀]
  exact (hasDerivAt_sum_smul_pos hq ht).const_smul (totalMass m)⁻¹

/-- **Stationarity of the barycenter along brake solutions**: along any Newtonian $N$-body solution
on an open preconnected set $I \subseteq \mathbb{R}$ that admits a brake instant $t_0 \in I$, the
instantaneous barycenter is constant throughout $I$. -/
theorem barycenter_congr_of_isNewtonianSolutionOn_of_isBrakeAt {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ} {t₀ : ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsNewtonianSolutionOn m q I) (ht₀ : t₀ ∈ I) (hb : IsBrakeAt q t₀)
    {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    barycenter m (q t) = barycenter m (q s) := by
  have hd : ∀ τ ∈ I, HasDerivAt (fun u ↦ barycenter m (q u)) 0 τ := fun τ hτ ↦ by
    simpa [isBrakeAt_iff.mp hb] using
      hasDerivAt_barycenter_of_isNewtonianSolutionOn hI_open hI_conn hq hτ ht₀
  exact hI_open.is_const_of_deriv_eq_zero hI_conn
    (fun τ hτ ↦ (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ (hd τ hτ).deriv) ht hs

/-- **Barycentric reduction**: when `totalMass m ≠ 0` and $I \subseteq \mathbb{R}$ is open,
subtracting the instantaneous barycenter $c(m, q(t))$ from every body's position yields a
center-of-mass-zero Newtonian solution on $I$. -/
theorem isNewtonianSolutionOn_sub_barycenter {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {q : ℝ → Fin N → E} {I : Set ℝ} (hI : IsOpen I) (hq : IsNewtonianSolutionOn m q I) :
    IsNewtonianSolutionOn m (fun t a ↦ q t a - barycenter m (q t)) I := by
  rw [isNewtonianSolutionOn_iff]
  intro t ht
  have hcf : IsCollisionFree (fun a ↦ q t a - barycenter m (q t)) := by
    simpa [sub_eq_add_neg] using
      (isCollisionFree_add_const_iff (-barycenter m (q t))).mpr (hq.isCollisionFree ht)
  refine ⟨hcf, fun a ↦ ?_⟩
  have hrel : ∀ u, q u a - barycenter m (q u) =
      (totalMass m)⁻¹ • ∑ j, m j • (q u a - q u j) := fun u ↦ by
    rw [← totalMass_smul_sub_barycenter hm (q u) a, inv_smul_smul₀ hm]
  have hd_sub : ∀ s ∈ I, HasDerivAt (fun u ↦ q u a - barycenter m (q u))
      ((totalMass m)⁻¹ • ∑ j, m j • (deriv (fun u ↦ q u a) s - deriv (fun u ↦ q u j) s)) s :=
    fun s hs ↦ ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (((hq.differentiableAt hs a).hasDerivAt).sub
        ((hq.differentiableAt hs j).hasDerivAt)).const_smul (m j)).const_smul
      (totalMass m)⁻¹).congr_of_eventuallyEq (.of_forall hrel)
  refine ⟨(hd_sub t ht).differentiableAt, ?_⟩
  have hev : (fun s ↦ deriv (fun u ↦ q u a - barycenter m (q u)) s) =ᶠ[𝓝 t]
      fun s ↦ (totalMass m)⁻¹ •
        ∑ j, m j • (deriv (fun u ↦ q u a) s - deriv (fun u ↦ q u j) s) := by
    filter_upwards [hI.mem_nhds ht] with s hs using (hd_sub s hs).deriv
  have hd2_sum := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    ((hq.hasDerivAt_deriv ht a).sub
      (hq.hasDerivAt_deriv ht j)).const_smul (m j)).const_smul (totalMass m)⁻¹
  refine (hd2_sum.congr_deriv ?_).congr_of_eventuallyEq hev
  rw [show newtonianGrad m (fun j ↦ q t j - barycenter m (q t)) a = newtonianGrad m (q t) a by
    simp [sub_eq_add_neg]]
  simp only [smul_sub, Finset.sum_sub_distrib, sum_smul_newtonianGrad, sub_zero,
    ← Finset.sum_smul, ← totalMass_def, inv_smul_smul₀ hm]

/-- Global specialization of `Dynamics.isNewtonianSolutionOn_sub_barycenter` on `Set.univ`. -/
theorem isNewtonianSolutionOn_sub_barycenter_univ {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {q : ℝ → Fin N → E} (hq : IsNewtonianSolutionOn m q Set.univ) :
    IsNewtonianSolutionOn m (fun t a ↦ q t a - barycenter m (q t)) Set.univ :=
  isNewtonianSolutionOn_sub_barycenter hm isOpen_univ hq

end BarycentricDynamics

/-! ### Mechanical energy conservation, planar angular momentum, and subspace invariance -/

section EnergyConservation

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Conservation of total mechanical energy** along any Newtonian $N$-body solution on an open
preconnected set $I \subseteq \mathbb{R}$. -/
theorem newtonianEnergy_congr_of_isNewtonianSolutionOn {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsNewtonianSolutionOn m q I) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    newtonianEnergy m (q t) (deriv q t) = newtonianEnergy m (q s) (deriv q s) := by
  have ⟨hcf, hsol⟩ := (isNewtonianSolutionOn_iff_isSecondOrderSolOn hI_open).mp hq
  have hd : ∀ τ ∈ I, HasDerivAt (fun u ↦ newtonianEnergy m (q u) (deriv q u)) 0 τ :=
    fun τ hτ ↦ hasDerivAt_newtonianEnergy m (hcf τ hτ) (hsol.hasDerivAt hτ)
      (hsol.hasDerivAt_deriv hτ)
  exact hI_open.is_const_of_deriv_eq_zero hI_conn
    (fun τ hτ ↦ (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ (hd τ hτ).deriv) ht hs

/-- Any Newtonian $N$-body solution of $N \ge 2$ positive masses on an open preconnected set $I$
that admits a brake instant in $I$ has strictly negative mechanical energy throughout $I$. -/
theorem newtonianEnergy_neg_of_isNewtonianSolutionOn_of_isBrakeAt (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ a, 0 < m a) {q : ℝ → Fin N → E} {I : Set ℝ} {t₀ : ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (ht₀ : t₀ ∈ I)
    (hq : IsNewtonianSolutionOn m q I) (hb : IsBrakeAt q t₀) {t : ℝ} (ht : t ∈ I) :
    newtonianEnergy m (q t) (deriv q t) < 0 := by
  rw [newtonianEnergy_congr_of_isNewtonianSolutionOn hI_open hI_conn hq ht ht₀,
    isBrakeAt_iff.mp hb, newtonianEnergy_zero_vel, neg_lt_zero]
  exact newtonianPotential_pos hm hN (hq.isCollisionFree ht₀)

end EnergyConservation

section PlanarAngularMomentum

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)]

/-- Total planar angular momentum $J_o(m, q, v) = \sum_a m_a \omega_o(q_a, v_a)$ on an oriented
two-dimensional real inner-product space $(E, o)$, where $\omega_o$ is `o.areaForm`. -/
noncomputable def planarAngularMomentum (o : Orientation ℝ E (Fin 2)) (m : Fin N → ℝ)
    (q v : Fin N → E) : ℝ := ∑ a, m a * o.areaForm (q a) (v a)

lemma planarAngularMomentum_def (o : Orientation ℝ E (Fin 2)) (m : Fin N → ℝ)
    (q v : Fin N → E) :
    planarAngularMomentum o m q v = ∑ a, m a * o.areaForm (q a) (v a) := by rfl

@[simp, grind =] lemma planarAngularMomentum_zero_left (o : Orientation ℝ E (Fin 2))
    (m : Fin N → ℝ) (v : Fin N → E) : planarAngularMomentum o m 0 v = 0 := by
  simp [planarAngularMomentum_def]

@[simp, grind =] lemma planarAngularMomentum_zero_right (o : Orientation ℝ E (Fin 2))
    (m : Fin N → ℝ) (q : Fin N → E) : planarAngularMomentum o m q 0 = 0 := by
  simp [planarAngularMomentum_def]

@[simp, grind =] lemma planarAngularMomentum_zero_mass (o : Orientation ℝ E (Fin 2))
    (q v : Fin N → E) : planarAngularMomentum o 0 q v = 0 := by simp [planarAngularMomentum_def]

@[simp, grind =] lemma planarAngularMomentum_self (o : Orientation ℝ E (Fin 2)) (m : Fin N → ℝ)
    (q : Fin N → E) : planarAngularMomentum o m q q = 0 := by simp [planarAngularMomentum_def]

@[simp, grind =] lemma planarAngularMomentum_add_left (o : Orientation ℝ E (Fin 2))
    (m : Fin N → ℝ) (q₁ q₂ v : Fin N → E) :
    planarAngularMomentum o m (q₁ + q₂) v =
      planarAngularMomentum o m q₁ v + planarAngularMomentum o m q₂ v := by
  simp only [planarAngularMomentum_def, Pi.add_apply, map_add, LinearMap.add_apply, mul_add,
    Finset.sum_add_distrib]

@[simp, grind =] lemma planarAngularMomentum_add_right (o : Orientation ℝ E (Fin 2))
    (m : Fin N → ℝ) (q v₁ v₂ : Fin N → E) :
    planarAngularMomentum o m q (v₁ + v₂) =
      planarAngularMomentum o m q v₁ + planarAngularMomentum o m q v₂ := by
  simp only [planarAngularMomentum_def, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

@[simp, grind =] lemma planarAngularMomentum_smul_left (o : Orientation ℝ E (Fin 2))
    (m : Fin N → ℝ) (r : ℝ) (q v : Fin N → E) :
    planarAngularMomentum o m (r • q) v = r * planarAngularMomentum o m q v := by
  simp only [planarAngularMomentum_def, Pi.smul_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] lemma planarAngularMomentum_smul_right (o : Orientation ℝ E (Fin 2))
    (m : Fin N → ℝ) (r : ℝ) (q v : Fin N → E) :
    planarAngularMomentum o m q (r • v) = r * planarAngularMomentum o m q v := by
  simp only [planarAngularMomentum_def, Pi.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] lemma planarAngularMomentum_neg_left (o : Orientation ℝ E (Fin 2))
    (m : Fin N → ℝ) (q v : Fin N → E) :
    planarAngularMomentum o m (-q) v = -planarAngularMomentum o m q v := by
  simpa using planarAngularMomentum_smul_left o m (-1 : ℝ) q v

@[simp, grind =] lemma planarAngularMomentum_neg_right (o : Orientation ℝ E (Fin 2))
    (m : Fin N → ℝ) (q v : Fin N → E) :
    planarAngularMomentum o m q (-v) = -planarAngularMomentum o m q v := by
  simpa using planarAngularMomentum_smul_right o m (-1 : ℝ) q v

@[simp, grind =] lemma planarAngularMomentum_neg_orientation (o : Orientation ℝ E (Fin 2))
    (m : Fin N → ℝ) (q v : Fin N → E) :
    planarAngularMomentum (-o) m q v = -planarAngularMomentum o m q v := by
  simp [planarAngularMomentum_def, mul_neg, Finset.sum_neg_distrib]

lemma planarAngularMomentum_eq_massInner (o : Orientation ℝ E (Fin 2)) (m : Fin N → ℝ)
    (q v : Fin N → E) :
    planarAngularMomentum o m q v = massInner m (o.rightAngleRotation ∘ q) v := by
  simp [planarAngularMomentum_def, massInner_def]

/-- **Vanishing of total gravitational torque**: the planar angular momentum pairing of $q$ against
its Newtonian acceleration `newtonianGrad m q` vanishes identically by central-force
antisymmetry. -/
theorem planarAngularMomentum_newtonianGrad (o : Orientation ℝ E (Fin 2)) (m : Fin N → ℝ)
    (q : Fin N → E) : planarAngularMomentum o m q (newtonianGrad m q) = 0 := by
  let G : Fin N → Fin N → ℝ :=
    fun a b ↦ (m a * (m b / ‖q a - q b‖ ^ 3)) * o.areaForm (q a) (q b)
  have hdiag : ∀ a, G a a = 0 := fun a ↦ by simp [G]
  have hskew : ∀ a b, G b a = -G a b := fun a b ↦ by
    dsimp only [G]
    rw [norm_sub_rev (q b) (q a), mul_div_left_comm, o.areaForm_swap (q b) (q a), mul_neg]
  have hrewrite : planarAngularMomentum o m q (newtonianGrad m q) = ∑ a, ∑ b, G a b := by
    rw [planarAngularMomentum_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [newtonianGrad_apply, map_sum, Finset.mul_sum]
    have herase : (∑ b ∈ Finset.univ.erase a,
          m a * (o.areaForm (q a)) ((m b / ‖q a - q b‖ ^ 3) • (q b - q a))) =
        ∑ b ∈ Finset.univ.erase a, G a b :=
      Finset.sum_congr rfl fun b _ ↦ by
        simp only [G, map_smul, map_sub, o.areaForm_apply_self, sub_zero, smul_eq_mul, mul_assoc]
    rw [herase, ← add_zero (∑ b ∈ Finset.univ.erase a, G a b), ← hdiag a, add_comm,
      Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  rw [hrewrite]
  have hneg : (∑ a, ∑ b, G a b) = -(∑ a, ∑ b, G a b) := by
    calc ∑ a, ∑ b, G a b = ∑ b, ∑ a, G a b := Finset.sum_comm
      _ = ∑ b, ∑ a, -G b a :=
          Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ hskew b a
      _ = -(∑ a, ∑ b, G a b) := by simp only [Finset.sum_neg_distrib]
  linarith

/-- Pointwise time derivative of `Dynamics.planarAngularMomentum` vanishes along any solution of
Newton's equations $\dot{q} = v$, $\dot{v} = \nabla_M U_m(q)$. -/
theorem hasDerivAt_planarAngularMomentum (o : Orientation ℝ E (Fin 2)) (m : Fin N → ℝ)
    {q v : ℝ → Fin N → E} {t : ℝ}
    (hdq : HasDerivAt q (v t) t) (hdv : HasDerivAt v (newtonianGrad m (q t)) t) :
    HasDerivAt (fun s ↦ planarAngularMomentum o m (q s) (v s)) 0 t := by
  rw [show (fun s ↦ planarAngularMomentum o m (q s) (v s)) =
      fun s ↦ massInner m (o.rightAngleRotation ∘ q s) (v s) from
    funext fun s ↦ planarAngularMomentum_eq_massInner o m (q s) (v s)]
  let J : E →L[ℝ] E := o.rightAngleRotation.toLinearIsometry.toContinuousLinearMap
  have hdJq : HasDerivAt (fun s ↦ o.rightAngleRotation ∘ q s) (o.rightAngleRotation ∘ v t) t :=
    _root_.hasDerivAt_pi.mpr fun a ↦
      J.hasFDerivAt.comp_hasDerivAt t ((_root_.hasDerivAt_pi.mp hdq) a)
  refine (hasDerivAt_massInner m hdJq hdv).congr_deriv ?_
  rw [← planarAngularMomentum_eq_massInner, ← planarAngularMomentum_eq_massInner,
    planarAngularMomentum_self, planarAngularMomentum_newtonianGrad, add_zero]

/-- **Conservation of planar angular momentum** along any Newtonian $N$-body solution on an open
preconnected set $I \subseteq \mathbb{R}$. -/
theorem planarAngularMomentum_congr_of_isNewtonianSolutionOn (o : Orientation ℝ E (Fin 2))
    {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsNewtonianSolutionOn m q I) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    planarAngularMomentum o m (q t) (deriv q t) =
      planarAngularMomentum o m (q s) (deriv q s) := by
  have ⟨_, hsol⟩ := (isNewtonianSolutionOn_iff_isSecondOrderSolOn hI_open).mp hq
  have hd : ∀ τ ∈ I, HasDerivAt (fun u ↦ planarAngularMomentum o m (q u) (deriv q u)) 0 τ :=
    fun τ hτ ↦ hasDerivAt_planarAngularMomentum o m (hsol.hasDerivAt hτ)
      (hsol.hasDerivAt_deriv hτ)
  exact hI_open.is_const_of_deriv_eq_zero hI_conn
    (fun τ hτ ↦ (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ (hd τ hτ).deriv) ht hs

/-- Every planar Newtonian $N$-body solution on an open preconnected set $I$ that admits a brake
instant in $I$ has zero planar angular momentum throughout $I$. -/
theorem planarAngularMomentum_eq_zero_of_isNewtonianSolutionOn_of_isBrakeAt
    (o : Orientation ℝ E (Fin 2)) {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ} {t₀ : ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (ht₀ : t₀ ∈ I)
    (hq : IsNewtonianSolutionOn m q I) (hb : IsBrakeAt q t₀) {t : ℝ} (ht : t ∈ I) :
    planarAngularMomentum o m (q t) (deriv q t) = 0 := by
  rw [planarAngularMomentum_congr_of_isNewtonianSolutionOn o hI_open hI_conn hq ht ht₀,
    isBrakeAt_iff.mp hb, planarAngularMomentum_zero_right]

end PlanarAngularMomentum

section SubspaceInvariance

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma continuousAt_finset_sum_real {α : Type*} (u : Finset α) (g : α → ℝ → ℝ) {s : ℝ}
    (hg : ∀ i ∈ u, ContinuousAt (g i) s) : ContinuousAt (fun τ ↦ ∑ i ∈ u, g i τ) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i u hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i u)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma mem_and_deriv_mem_submodule_of_isSecondOrderSolOn_of_le
    {W : Submodule ℝ E} [W.HasOrthogonalProjection] {c : E}
    {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ} {t₀ t : ℝ}
    (hI_conn : IsPreconnected I) (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hle : t₀ ≤ t)
    (hcf : ∀ s ∈ I, IsCollisionFree (q s))
    (hsol : IsSecondOrderSolOn (newtonianGrad m) q I)
    (hpos : ∀ a, q t₀ a - c ∈ W) (hvel : ∀ a, deriv q t₀ a ∈ W) :
    ∀ a, q t a - c ∈ W ∧ deriv q t a ∈ W := by
  have hsub : Set.Icc t₀ t ⊆ I := hI_conn.Icc_subset ht₀ ht
  let P : E →L[ℝ] E := Wᗮ.starProjection
  have hP_zero : ∀ {u : E}, P u = 0 ↔ u ∈ W := fun {u} ↦ by
    rw [Submodule.starProjection_orthogonal_val, sub_eq_zero, eq_comm,
      Submodule.starProjection_eq_self_iff]
  let Pπ : (Fin N → E) →L[ℝ] (Fin N → E) :=
    ContinuousLinearMap.pi fun a ↦ P.comp (ContinuousLinearMap.proj a)
  let cπ : Fin N → E := fun _ ↦ c
  let y : ℝ → Fin N → E := fun s ↦ Pπ (q s - cπ)
  let v : ℝ → Fin N → E := fun s ↦ Pπ (deriv q s)
  let v' : ℝ → Fin N → E := fun s ↦ Pπ (newtonianGrad m (q s))
  have hy_deriv : ∀ s ∈ Set.Icc t₀ t, HasDerivWithinAt y (v s) (Set.Icc t₀ t) s := fun s hs ↦
    (Pπ.hasFDerivAt.comp_hasDerivAt s
      ((hsol.hasDerivAt (hsub hs)).sub_const cπ)).hasDerivWithinAt
  have hv_deriv : ∀ s ∈ Set.Icc t₀ t, HasDerivWithinAt v (v' s) (Set.Icc t₀ t) s := fun s hs ↦
    (Pπ.hasFDerivAt.comp_hasDerivAt s (hsol.hasDerivAt_deriv (hsub hs))).hasDerivWithinAt
  let φ : ℝ → ℝ := fun s ↦ ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, |m b| / ‖q s a - q s b‖ ^ 3
  have hφ_cont : ContinuousOn φ (Set.Icc t₀ t) := fun s hs ↦ by
    refine ContinuousAt.continuousWithinAt ?_
    have hqs : ContinuousAt q s := (hsol.differentiableAt (hsub hs)).continuousAt
    refine continuousAt_finset_sum_real _ _ fun a _ ↦
      continuousAt_finset_sum_real _ _ fun b hb ↦ ?_
    have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hqa : ContinuousAt (fun u ↦ q u a) s := (continuous_apply a).continuousAt.comp hqs
    have hqb : ContinuousAt (fun u ↦ q u b) s := (continuous_apply b).continuousAt.comp hqs
    exact continuousAt_const.div ((hqa.sub hqb).norm.pow 3)
      (pow_ne_zero 3 ((hcf s (hsub hs)).norm_sub_ne_zero hab))
  obtain ⟨sₘ, _, hsₘ_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨t₀, Set.left_mem_Icc.mpr hle⟩ hφ_cont
  have hφ_nn : ∀ s, 0 ≤ φ s := fun s ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    div_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) 3)
  have hbound : ∀ s ∈ Set.Icc t₀ t, ‖v' s‖ ≤ (2 * φ sₘ) * ‖y s‖ := fun s hs ↦ by
    refine (pi_norm_le_iff_of_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (hφ_nn sₘ)) (norm_nonneg _))).mpr fun a ↦ ?_
    have hv'a : v' s a = ∑ b ∈ Finset.univ.erase a,
        (m b / ‖q s a - q s b‖ ^ 3) • (y s b - y s a) := by
      simp only [v', y, Pπ, cπ, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Pi.sub_apply, newtonianGrad_apply, map_sum, map_smul]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [← map_sub, sub_sub_sub_cancel_right]
    rw [hv'a]
    calc ‖∑ b ∈ Finset.univ.erase a, (m b / ‖q s a - q s b‖ ^ 3) • (y s b - y s a)‖
        ≤ ∑ b ∈ Finset.univ.erase a, ‖(m b / ‖q s a - q s b‖ ^ 3) • (y s b - y s a)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ b ∈ Finset.univ.erase a, (|m b| / ‖q s a - q s b‖ ^ 3) * (2 * ‖y s‖) :=
          Finset.sum_le_sum fun b _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
            refine mul_le_mul_of_nonneg_left ?_
              (div_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) 3))
            linarith [norm_sub_le (y s b) (y s a), norm_le_pi_norm (y s) b,
              norm_le_pi_norm (y s) a]
      _ = (∑ b ∈ Finset.univ.erase a, |m b| / ‖q s a - q s b‖ ^ 3) * (2 * ‖y s‖) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ φ s * (2 * ‖y s‖) :=
          mul_le_mul_of_nonneg_right (Finset.single_le_sum
            (f := fun i : Fin N ↦ ∑ b ∈ Finset.univ.erase i, |m b| / ‖q s i - q s b‖ ^ 3)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              div_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) 3))
            (Finset.mem_univ a)) (mul_nonneg zero_le_two (norm_nonneg _))
      _ ≤ φ sₘ * (2 * ‖y s‖) :=
          mul_le_mul_of_nonneg_right (hsₘ_max hs) (mul_nonneg zero_le_two (norm_nonneg _))
      _ = (2 * φ sₘ) * ‖y s‖ := by ring
  have hexp := TauCeti.max_norm_le_exp_of_second_order hy_deriv hv_deriv hbound ⟨hle, le_rfl⟩
  rw [show y t₀ = 0 from funext fun a ↦ hP_zero.mpr (hpos a),
    show v t₀ = 0 from funext fun a ↦ hP_zero.mpr (hvel a),
    norm_zero, max_self, zero_mul] at hexp
  have hyt_zero : y t = 0 := norm_le_zero_iff.mp ((le_max_left ‖y t‖ ‖v t‖).trans hexp)
  have hvt_zero : v t = 0 := norm_le_zero_iff.mp ((le_max_right ‖y t‖ ‖v t‖).trans hexp)
  exact fun a ↦ ⟨hP_zero.mp (congr_fun hyt_zero a), hP_zero.mp (congr_fun hvt_zero a)⟩

/-- **Joint position-and-velocity affine-subspace invariance** of the Newtonian $N$-body problem: if
$W \subseteq E$ is a linear subspace admitting an orthogonal projection and at $t_0 \in I$ all
displaced positions $q_a(t_0) - c$ and velocities $\dot{q}_a(t_0)$ lie in $W$, then both
$q_a(t) - c \in W$ and $\dot{q}_a(t) \in W$ hold for all $t \in I$ and $a \in \mathrm{Fin}\, N$
along any open preconnected set $I \subseteq \mathbb{R}$. -/
theorem mem_and_deriv_mem_submodule_of_isNewtonianSolutionOn
    {W : Submodule ℝ E} [W.HasOrthogonalProjection] {c : E}
    {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ} {t₀ : ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (ht₀ : t₀ ∈ I)
    (hq : IsNewtonianSolutionOn m q I)
    (hpos : ∀ a, q t₀ a - c ∈ W) (hvel : ∀ a, deriv (fun s ↦ q s a) t₀ ∈ W) :
    ∀ t ∈ I, ∀ a, q t a - c ∈ W ∧ deriv (fun s ↦ q s a) t ∈ W := by
  have ⟨hcf, hsol⟩ := (isNewtonianSolutionOn_iff_isSecondOrderSolOn hI_open).mp hq
  have hvel' : ∀ a, deriv q t₀ a ∈ W := fun a ↦ by rw [hq.deriv_apply ht₀ a]; exact hvel a
  intro t ht a
  rw [← hq.deriv_apply ht a]
  rcases le_total t₀ t with hle | hle
  · exact mem_and_deriv_mem_submodule_of_isSecondOrderSolOn_of_le hI_conn ht₀ ht hle hcf hsol
      hpos hvel' a
  · have hneg_conn : IsPreconnected {s : ℝ | -s ∈ I} := by
      rw [show {s : ℝ | -s ∈ I} = Neg.neg '' I by
        ext s; refine ⟨fun hs ↦ ⟨-s, hs, neg_neg s⟩, fun ⟨u, hu, hus⟩ ↦ ?_⟩
        change -s ∈ I; rw [← hus, neg_neg]; exact hu]
      exact hI_conn.image Neg.neg continuous_neg.continuousOn
    have hvel_neg : ∀ b, deriv (fun s ↦ q (-s)) (-t₀) b ∈ W := fun b ↦ by
      rw [deriv_comp_neg, neg_neg, Pi.neg_apply]; exact W.neg_mem (hvel' b)
    have hboth := mem_and_deriv_mem_submodule_of_isSecondOrderSolOn_of_le hneg_conn
      (show -(-t₀) ∈ I by simpa using ht₀) (show -(-t) ∈ I by simpa using ht)
      (neg_le_neg hle) (fun s hs ↦ hcf (-s) hs) (isSecondOrderSolOn_neg hsol)
      (by simpa using hpos) hvel_neg a
    rw [deriv_comp_neg, neg_neg, Pi.neg_apply, W.neg_mem_iff] at hboth
    simpa using hboth

/-- **Affine-subspace and coplanarity invariance** of the Newtonian $N$-body problem: if
$W \subseteq E$ is a linear subspace admitting an orthogonal projection and at $t_0 \in I$ all
displaced positions $q_a(t_0) - c$ and velocities $\dot{q}_a(t_0)$ lie in $W$, then
$q_a(t) - c \in W$ for all $t \in I$ along any open preconnected set $I \subseteq \mathbb{R}$. -/
theorem mem_submodule_of_isNewtonianSolutionOn
    {W : Submodule ℝ E} [W.HasOrthogonalProjection] {c : E} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ} {t₀ : ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (ht₀ : t₀ ∈ I) (hq : IsNewtonianSolutionOn m q I)
    (hpos : ∀ a, q t₀ a - c ∈ W) (hvel : ∀ a, deriv (fun s ↦ q s a) t₀ ∈ W) :
    ∀ t ∈ I, ∀ a, q t a - c ∈ W := fun t ht a ↦
  (mem_and_deriv_mem_submodule_of_isNewtonianSolutionOn hI_open hI_conn ht₀ hq hpos hvel t ht a).1

/-- **Velocity subspace invariance** of the Newtonian $N$-body problem: if $W \subseteq E$ is a
linear subspace admitting an orthogonal projection and at $t_0 \in I$ all displaced positions
$q_a(t_0) - c$ and velocities $\dot{q}_a(t_0)$ lie in $W$, then $\dot{q}_a(t) \in W$ for all
$t \in I$ along any open preconnected set $I \subseteq \mathbb{R}$. -/
theorem deriv_mem_submodule_of_isNewtonianSolutionOn
    {W : Submodule ℝ E} [W.HasOrthogonalProjection] {c : E} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ} {t₀ : ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (ht₀ : t₀ ∈ I) (hq : IsNewtonianSolutionOn m q I)
    (hpos : ∀ a, q t₀ a - c ∈ W) (hvel : ∀ a, deriv (fun s ↦ q s a) t₀ ∈ W) :
    ∀ t ∈ I, ∀ a, deriv (fun s ↦ q s a) t ∈ W := fun t ht a ↦
  (mem_and_deriv_mem_submodule_of_isNewtonianSolutionOn hI_open hI_conn ht₀ hq hpos hvel t ht a).2

/-- Linear-subspace specialization ($c = 0$) of
`Dynamics.mem_submodule_of_isNewtonianSolutionOn`. -/
theorem mem_submodule_zero_of_isNewtonianSolutionOn
    {W : Submodule ℝ E} [W.HasOrthogonalProjection] {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} {t₀ : ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (ht₀ : t₀ ∈ I)
    (hq : IsNewtonianSolutionOn m q I)
    (hpos : ∀ a, q t₀ a ∈ W) (hvel : ∀ a, deriv (fun s ↦ q s a) t₀ ∈ W) :
    ∀ t ∈ I, ∀ a, q t a ∈ W := by
  simpa using mem_submodule_of_isNewtonianSolutionOn hI_open hI_conn ht₀ hq
    (c := 0) (by simpa using hpos) hvel

end SubspaceInvariance

end Dynamics
