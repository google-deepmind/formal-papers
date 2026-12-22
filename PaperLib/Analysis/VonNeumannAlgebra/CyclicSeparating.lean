module

public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
public import TauCeti.Analysis.VonNeumannAlgebra.Lattice

import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Centers, Factors, Cyclic–Separating Duality, and Polar Membership

This module develops centers, factors, cyclic–separating vector duality, continuous functional
calculus membership, bounded polar decomposition membership, and concrete $\mathbb{C}^2$ witnesses
for concrete von Neumann algebras `M : VonNeumannAlgebra H` on a complex Hilbert space `H`.

## Main declarations

- `VonNeumannAlgebra.center`, `VonNeumannAlgebra.IsFactor`, `VonNeumannAlgebra.center_commutant`,
  `VonNeumannAlgebra.isFactor_commutant_iff`, `VonNeumannAlgebra.isFactor_iff_sup_commutant_eq_top`,
  `VonNeumannAlgebra.isFactor_top`, `VonNeumannAlgebra.isFactor_bot`.
- `VonNeumannAlgebra.cyclicSubspace`, `VonNeumannAlgebra.IsCyclicVector`,
  `VonNeumannAlgebra.IsSeparatingVector`,
  `VonNeumannAlgebra.starProjection_cyclicSubspace_mem_commutant`,
  `VonNeumannAlgebra.isCyclicVector_iff_isSeparatingVector_commutant`,
  `VonNeumannAlgebra.isSeparatingVector_iff_isCyclicVector_commutant`.
- `VonNeumannAlgebra.cfc_mem`, `VonNeumannAlgebra.modulus_mem`, `VonNeumannAlgebra.polarFactor_mem`,
  `VonNeumannAlgebra.starProjection_ker_orthogonal_mem`,
  `VonNeumannAlgebra.starProjection_topologicalClosure_range_mem`.
- `VonNeumannAlgebra.diagTwoStarAlgHom`, `VonNeumannAlgebra.diagVonNeumannAlgebra`.

## References

* Mikaël Pichot, Erik Séguin, *Positive definite maps on amenable groups*, arXiv:2202.00597
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace InnerProduct

namespace VonNeumannAlgebra

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Center and Factors -/

/-- The **center** $Z(M) = M \cap M'$ of a concrete von Neumann algebra $M$. -/
noncomputable def center (M : VonNeumannAlgebra H) : VonNeumannAlgebra H := M ⊓ M.commutant

/-- Definitional unfolding of `VonNeumannAlgebra.center`. -/
theorem center_def (M : VonNeumannAlgebra H) : M.center = M ⊓ M.commutant := rfl

/-- An operator belongs to `M.center` iff it belongs to both `M` and `M.commutant`. -/
@[simp, grind =]
theorem mem_center_iff {M : VonNeumannAlgebra H} {x : H →L[ℂ] H} :
    x ∈ M.center ↔ x ∈ M ∧ x ∈ M.commutant := by rw [center_def, mem_inf]

/-- The underlying set of `M.center` is the intersection of `M` and `M.commutant`. -/
@[simp, norm_cast]
theorem coe_center (M : VonNeumannAlgebra H) :
    (M.center : Set (H →L[ℂ] H)) = (M : Set (H →L[ℂ] H)) ∩ M.commutant := by
  rw [center_def, coe_inf]

/-- The center of `M` is contained in `M`. -/
theorem center_le (M : VonNeumannAlgebra H) : M.center ≤ M := inf_le_left

/-- The center of `M` is contained in the commutant `M'`. -/
theorem center_le_commutant (M : VonNeumannAlgebra H) : M.center ≤ M.commutant := inf_le_right

/-- Every element of `M.center` commutes with every element of `M`. -/
theorem mul_comm_of_mem_center {M : VonNeumannAlgebra H} {z x : H →L[ℂ] H}
    (hz : z ∈ M.center) (hx : x ∈ M) : z * x = x * z :=
  (mem_commutant_iff.mp (mem_center_iff.mp hz).2 x hx).symm

/-- A concrete von Neumann algebra and its commutant have the same center: $Z(M') = Z(M)$. -/
@[simp]
theorem center_commutant (M : VonNeumannAlgebra H) : M.commutant.center = M.center := by
  rw [center_def, center_def, commutant_commutant, inf_comm]

/-- Taking the center of a concrete von Neumann algebra is idempotent. -/
@[simp]
theorem center_center (M : VonNeumannAlgebra H) : M.center.center = M.center := by
  nth_rw 1 [center_def]
  rw [center_def, commutant_inf, commutant_commutant, ← center_def, inf_eq_left]
  exact inf_le_left.trans le_sup_right

/-- The center of the full algebra $\mathcal{B}(H)$ is the scalar algebra $\bot$. -/
@[simp]
theorem center_top : (⊤ : VonNeumannAlgebra H).center = ⊥ := by
  rw [center_def, commutant_top, top_inf_eq]

/-- The center of the scalar algebra $\bot$ is $\bot$. -/
@[simp]
theorem center_bot : (⊥ : VonNeumannAlgebra H).center = ⊥ := by
  rw [center_def, commutant_bot, inf_top_eq]

/-- A concrete von Neumann algebra $M$ is a **factor** if its center consists only of scalar
multiples of the identity ($Z(M) = \bot$). -/
def IsFactor (M : VonNeumannAlgebra H) : Prop := M.center = ⊥

/-- Definitional unfolding of `VonNeumannAlgebra.IsFactor`. -/
theorem isFactor_def (M : VonNeumannAlgebra H) : M.IsFactor = (M.center = ⊥) := rfl

/-- A concrete von Neumann algebra `M` is a factor iff its center is `⊥`. -/
@[simp, grind =]
theorem isFactor_iff {M : VonNeumannAlgebra H} : M.IsFactor ↔ M.center = ⊥ := Iff.rfl

/-- A von Neumann algebra is a factor if and only if its commutant is a factor. -/
theorem isFactor_commutant_iff {M : VonNeumannAlgebra H} :
    M.commutant.IsFactor ↔ M.IsFactor := by rw [isFactor_iff, center_commutant, isFactor_iff]

/-- A von Neumann algebra $M$ is a factor if and only if $M \vee M' = \mathcal{B}(H)$. -/
theorem isFactor_iff_sup_commutant_eq_top {M : VonNeumannAlgebra H} :
    M.IsFactor ↔ M ⊔ M.commutant = ⊤ := by
  rw [isFactor_iff, center_def, ← commutant_eq_top_iff, commutant_inf, commutant_commutant,
    sup_comm]

/-- The full algebra $\mathcal{B}(H)$ is a factor. -/
theorem isFactor_top : (⊤ : VonNeumannAlgebra H).IsFactor := by simp

/-- The scalar algebra $\mathbb{C} 1_H$ is a factor. -/
theorem isFactor_bot : (⊥ : VonNeumannAlgebra H).IsFactor := by simp

/-! ### Cyclic Subspaces and Cyclic–Separating Duality -/

/-- The **cyclic subspace** $[M\xi] = \overline{\{x\xi : x \in M\}}$ generated by $\xi \in H$
under a concrete von Neumann algebra $M$. -/
noncomputable def cyclicSubspace (M : VonNeumannAlgebra H) (ξ : H) : Submodule ℂ H :=
  (M.toStarSubalgebra.toSubalgebra.toSubmodule.map
    (ContinuousLinearMap.apply ℂ H ξ).toLinearMap).topologicalClosure

/-- Definitional unfolding of `VonNeumannAlgebra.cyclicSubspace`. -/
theorem cyclicSubspace_def (M : VonNeumannAlgebra H) (ξ : H) :
    M.cyclicSubspace ξ =
      (M.toStarSubalgebra.toSubalgebra.toSubmodule.map
        (ContinuousLinearMap.apply ℂ H ξ).toLinearMap).topologicalClosure := rfl

/-- The underlying set of `M.cyclicSubspace ξ` is the norm closure of the orbit `{x ξ | x ∈ M}`. -/
theorem coe_cyclicSubspace (M : VonNeumannAlgebra H) (ξ : H) :
    (M.cyclicSubspace ξ : Set H) =
      closure ((fun x : H →L[ℂ] H ↦ x ξ) '' (M : Set (H →L[ℂ] H))) := by
  rw [cyclicSubspace_def, Submodule.topologicalClosure_coe, Submodule.map_coe]; rfl

/-- The cyclic subspace generated by the zero vector is trivial. -/
@[simp]
theorem cyclicSubspace_zero (M : VonNeumannAlgebra H) : M.cyclicSubspace 0 = ⊥ := by
  refine SetLike.coe_injective ?_
  rw [coe_cyclicSubspace, Submodule.bot_coe]
  have himg : ((fun x : H →L[ℂ] H ↦ x (0 : H)) '' (M : Set (H →L[ℂ] H))) = {0} := by
    ext v; simp only [Set.mem_image, map_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hv⟩ ↦ hv.symm, fun hv ↦ ⟨0, zero_mem M, hv.symm⟩⟩
  rw [himg, closure_singleton]

/-- Every cyclic subspace `M.cyclicSubspace ξ` is closed in `H`. -/
theorem isClosed_cyclicSubspace (M : VonNeumannAlgebra H) (ξ : H) :
    IsClosed (M.cyclicSubspace ξ : Set H) := Submodule.isClosed_topologicalClosure _

/-- Every cyclic subspace `M.cyclicSubspace ξ` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionCyclicSubspace (M : VonNeumannAlgebra H) (ξ : H) :
    (M.cyclicSubspace ξ).HasOrthogonalProjection :=
  have : CompleteSpace (M.cyclicSubspace ξ) := (M.isClosed_cyclicSubspace ξ).completeSpace_coe
  inferInstance

/-- For every `x ∈ M` and `ξ : H`, `x ξ` belongs to `M.cyclicSubspace ξ`. -/
theorem apply_mem_cyclicSubspace {M : VonNeumannAlgebra H} {x : H →L[ℂ] H}
    (hx : x ∈ M) (ξ : H) : x ξ ∈ M.cyclicSubspace ξ :=
  Submodule.le_topologicalClosure _ ⟨x, hx, rfl⟩

/-- Every vector `ξ` belongs to its own cyclic subspace `M.cyclicSubspace ξ`. -/
theorem self_mem_cyclicSubspace (M : VonNeumannAlgebra H) (ξ : H) :
    ξ ∈ M.cyclicSubspace ξ := by simpa using M.apply_mem_cyclicSubspace (one_mem M) ξ

/-- Cyclic subspaces are monotone in the von Neumann algebra. -/
theorem cyclicSubspace_mono {M N : VonNeumannAlgebra H} (hMN : M ≤ N) (ξ : H) :
    M.cyclicSubspace ξ ≤ N.cyclicSubspace ξ :=
  Submodule.topologicalClosure_mono (Submodule.map_mono hMN)

/-- For every $\xi \in H$, the orthogonal projection $P_{[M\xi]}$ onto the cyclic subspace
$[M\xi]$ belongs to the commutant $M'$. -/
theorem starProjection_cyclicSubspace_mem_commutant (M : VonNeumannAlgebra H) (ξ : H) :
    (M.cyclicSubspace ξ).starProjection ∈ M.commutant := by
  rw [mem_commutant_iff]
  have hinv (t : H →L[ℂ] H) (ht : t ∈ M) :
      M.cyclicSubspace ξ ∈ Module.End.invtSubmodule (t : Module.End ℂ H) := by
    rw [Module.End.mem_invtSubmodule]
    refine Submodule.topologicalClosure_minimal _ ?_
      ((M.isClosed_cyclicSubspace ξ).preimage t.continuous)
    rintro _ ⟨s, hs, rfl⟩; exact M.apply_mem_cyclicSubspace (mul_mem ht hs) ξ
  intro t ht
  have hadj : M.cyclicSubspace ξ ∈ Module.End.invtSubmodule (t.adjoint : Module.End ℂ H) := by
    simpa [← ContinuousLinearMap.star_eq_adjoint] using hinv (star t) (star_mem ht)
  exact (Submodule.isReducing_coe_iff_commute_starProjection.mp
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hinv t ht, hadj⟩)).eq.symm

/-- A vector $\xi \in H$ is **cyclic** for $M$ if $[M\xi] = H$. -/
def IsCyclicVector (M : VonNeumannAlgebra H) (ξ : H) : Prop := M.cyclicSubspace ξ = ⊤

/-- Definitional unfolding of `VonNeumannAlgebra.IsCyclicVector`. -/
theorem isCyclicVector_def (M : VonNeumannAlgebra H) (ξ : H) :
    M.IsCyclicVector ξ = (M.cyclicSubspace ξ = ⊤) := rfl

/-- A vector `ξ` is cyclic for `M` iff `M.cyclicSubspace ξ = ⊤`. -/
@[simp, grind =]
theorem isCyclicVector_iff {M : VonNeumannAlgebra H} {ξ : H} :
    M.IsCyclicVector ξ ↔ M.cyclicSubspace ξ = ⊤ := Iff.rfl

/-- If `ξ` is cyclic for `M` and `M ≤ N`, then `ξ` is cyclic for `N`. -/
theorem IsCyclicVector.mono {M N : VonNeumannAlgebra H} {ξ : H}
    (h : M.IsCyclicVector ξ) (hMN : M ≤ N) : N.IsCyclicVector ξ :=
  eq_top_iff.mpr (h ▸ cyclicSubspace_mono hMN ξ)

/-- A vector $\xi \in H$ is **separating** for $M$ if $x\xi = 0$ implies $x = 0$ for every
$x \in M$. -/
def IsSeparatingVector (M : VonNeumannAlgebra H) (ξ : H) : Prop :=
  ∀ ⦃x : H →L[ℂ] H⦄, x ∈ M → x ξ = 0 → x = 0

/-- Definitional unfolding of `VonNeumannAlgebra.IsSeparatingVector`. -/
theorem isSeparatingVector_def (M : VonNeumannAlgebra H) (ξ : H) :
    M.IsSeparatingVector ξ = (∀ ⦃x : H →L[ℂ] H⦄, x ∈ M → x ξ = 0 → x = 0) := rfl

/-- A vector `ξ` is separating for `M` iff every `x ∈ M` annihilating `ξ` vanishes. -/
@[simp, grind =]
theorem isSeparatingVector_iff {M : VonNeumannAlgebra H} {ξ : H} :
    M.IsSeparatingVector ξ ↔ ∀ ⦃x : H →L[ℂ] H⦄, x ∈ M → x ξ = 0 → x = 0 := Iff.rfl

/-- If `ξ` is separating for `N` and `M ≤ N`, then `ξ` is separating for `M`. -/
theorem IsSeparatingVector.antitone {M N : VonNeumannAlgebra H} {ξ : H}
    (h : N.IsSeparatingVector ξ) (hMN : M ≤ N) : M.IsSeparatingVector ξ :=
  fun _ hx ↦ h (hMN hx)

/-- **Cyclic–separating duality.** A vector $\xi \in H$ is cyclic for $M$ if and only if $\xi$ is
separating for the commutant $M'$. -/
theorem isCyclicVector_iff_isSeparatingVector_commutant {M : VonNeumannAlgebra H} {ξ : H} :
    M.IsCyclicVector ξ ↔ M.commutant.IsSeparatingVector ξ := by
  rw [isCyclicVector_iff, isSeparatingVector_iff]
  refine ⟨fun hcyc y hy hy0 ↦ ?_, fun hsep ↦ ?_⟩
  · have hker : M.cyclicSubspace ξ ≤ LinearMap.ker (y : H →ₗ[ℂ] H) := by
      refine Submodule.topologicalClosure_minimal _ ?_ y.isClosed_ker
      rintro _ ⟨x, hx, rfl⟩
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; change y (x ξ) = 0
      rw [← mul_apply_eq_comp, ← mem_commutant_iff.mp hy x hx, mul_apply_eq_comp, hy0, map_zero]
    rw [hcyc, top_le_iff] at hker; ext v
    exact LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top : v ∈ LinearMap.ker (y : H →ₗ[ℂ] H))
  · let p := (M.cyclicSubspace ξ).starProjection
    have hp : 1 - p ∈ M.commutant :=
      sub_mem (one_mem _) (M.starProjection_cyclicSubspace_mem_commutant ξ)
    have hp0 : (1 - p) ξ = 0 := by
      rw [sub_apply, one_apply_eq_self,
        Submodule.starProjection_eq_self_iff.mpr (M.self_mem_cyclicSubspace ξ), sub_self]
    have hp1 : p = 1 := (sub_eq_zero.mp (hsep hp hp0)).symm
    rw [eq_top_iff]; intro v _
    have hv : p v ∈ M.cyclicSubspace ξ := Submodule.starProjection_apply_mem _ v
    rwa [hp1, one_apply_eq_self] at hv

/-- **Separating–cyclic duality.** A vector $\xi \in H$ is separating for $M$ if and only if $\xi$
is cyclic for the commutant $M'$. -/
theorem isSeparatingVector_iff_isCyclicVector_commutant {M : VonNeumannAlgebra H} {ξ : H} :
    M.IsSeparatingVector ξ ↔ M.commutant.IsCyclicVector ξ := by
  rw [isCyclicVector_iff_isSeparatingVector_commutant, commutant_commutant]

/-! ### Continuous Functional Calculus and Polar Decomposition Membership -/

/-- A concrete von Neumann algebra `M` is closed under the continuous functional calculus over
`𝕜` (`ℝ` for self-adjoint operators, `ℂ` for normal operators): for every `a ∈ M` and `g : 𝕜 → 𝕜`,
`cfc g a ∈ M`. -/
theorem cfc_mem {𝕜 : Type*} {p : (H →L[ℂ] H) → Prop} [RCLike 𝕜] [SMul 𝕜 ℂ]
    [Algebra 𝕜 (H →L[ℂ] H)] [StarModule 𝕜 (H →L[ℂ] H)] [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)]
    [ContinuousFunctionalCalculus 𝕜 (H →L[ℂ] H) p]
    {M : VonNeumannAlgebra H} (g : 𝕜 → 𝕜) {a : H →L[ℂ] H} (ha : a ∈ M) :
    cfc g a ∈ M :=
  _root_.cfc_mem (𝕜' := ℂ) g ha

/-- For every operator $T$ in a concrete von Neumann algebra $M$, its modulus
$|T| = (T^* T)^{1/2}$ belongs to $M$. -/
theorem modulus_mem {M : VonNeumannAlgebra H} {T : H →L[ℂ] H} (hT : T ∈ M) :
    T.modulus ∈ M := by
  rw [← M.commutant_commutant, mem_commutant_iff]; intro y hy
  have hcomm : Commute y (T† ∘L T) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def, commute_iff_eq]
    exact (mem_commutant_iff.mp hy _ (mul_mem (star_mem hT) hT)).symm
  exact (T.commute_modulus_of_commute hcomm).eq

/-- For every operator $T$ in a concrete von Neumann algebra $M$, its canonical polar partial
isometry $u = T.\mathrm{polarFactor}$ (satisfying $T = u|T|$ and $\ker u = \ker T$) belongs to
$M$. -/
theorem polarFactor_mem {M : VonNeumannAlgebra H} {T : H →L[ℂ] H} (hT : T ∈ M) :
    T.polarFactor ∈ M := by
  rw [← M.commutant_commutant, mem_commutant_iff]
  have hunit (v : unitary M.commutant.toStarSubalgebra) :
      ((v : M.commutant.toStarSubalgebra) : H →L[ℂ] H) * T.polarFactor =
        T.polarFactor * ((v : M.commutant.toStarSubalgebra) : H →L[ℂ] H) := by
    let V : H →L[ℂ] H := (v : M.commutant.toStarSubalgebra)
    have hV : V ∈ M.commutant := (v : M.commutant.toStarSubalgebra).property
    have hV_star_mul : star V * V = 1 := congrArg Subtype.val (Unitary.coe_star_mul_self v)
    have hV_mul_star : V * star V = 1 := congrArg Subtype.val (Unitary.coe_mul_star_self v)
    have hTV : T * V = V * T := mem_commutant_iff.mp hV T hT
    have hT_starV : T * star V = star V * T := mem_commutant_iff.mp (star_mem hV) T hT
    have hmod_starV : T.modulus * star V = star V * T.modulus :=
      mem_commutant_iff.mp (star_mem hV) T.modulus (M.modulus_mem hT)
    have hpm : T.polarFactor * T.modulus = T := T.polarFactor_comp_modulus
    have hconj : V * T.polarFactor * star V = T.polarFactor := by
      refine ContinuousLinearMap.eq_polarFactor ?_ fun x hx ↦ ?_
      · rw [← ContinuousLinearMap.mul_def]
        calc V * T.polarFactor * star V * T.modulus
          _ = V * T.polarFactor * (star V * T.modulus) := by simp only [mul_assoc]
          _ = V * (T.polarFactor * T.modulus) * star V := by
            rw [← hmod_starV]; simp only [mul_assoc]
          _ = T * (V * star V) := by rw [hpm, ← hTV, mul_assoc]
          _ = T := by rw [hV_mul_star, mul_one]
      · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
        have hxv : star V x ∈ T.ker := by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← mul_apply_eq_comp,
            hT_starV, mul_apply_eq_comp, hx, map_zero]
        simp only [mul_apply_eq_comp]
        rw [T.polarFactor_apply_of_mem_ker hxv, map_zero]
    calc V * T.polarFactor = V * T.polarFactor * (star V * V) := by rw [hV_star_mul, mul_one]
      _ = (V * T.polarFactor * star V) * V := by simp only [mul_assoc]
      _ = T.polarFactor * V := by rw [hconj]
  intro y hy
  obtain ⟨u, c, hy_eq, -⟩ :=
    CStarAlgebra.exists_sum_four_unitary (⟨y, hy⟩ : M.commutant.toStarSubalgebra)
  have hy_val : y = ∑ i : Fin 4, c i • ((u i : M.commutant.toStarSubalgebra) : H →L[ℂ] H) := by
    simpa using congrArg Subtype.val hy_eq
  rw [hy_val, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_mul_assoc, mul_smul_comm, hunit (u i)]

/-- For every $T \in M$, the orthogonal projection $P_{(\ker T)^\perp} = u^* u$ onto the initial
space $(\ker T)^\perp$ belongs to $M$. -/
theorem starProjection_ker_orthogonal_mem {M : VonNeumannAlgebra H} {T : H →L[ℂ] H}
    (hT : T ∈ M) : T.kerᗮ.starProjection ∈ M := by
  rw [← T.adjoint_polarFactor_comp_polarFactor, ← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.mul_def]
  exact mul_mem (star_mem (M.polarFactor_mem hT)) (M.polarFactor_mem hT)

/-- For every $T \in M$, the orthogonal projection $P_{\overline{\mathrm{ran}\, T}} = u u^*$ onto
the closed range of $T$ belongs to $M$. -/
theorem starProjection_topologicalClosure_range_mem {M : VonNeumannAlgebra H} {T : H →L[ℂ] H}
    (hT : T ∈ M) : T.range.topologicalClosure.starProjection ∈ M := by
  rw [← T.polarFactor_comp_adjoint_polarFactor, ← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.mul_def]
  exact mul_mem (M.polarFactor_mem hT) (star_mem (M.polarFactor_mem hT))

end General

/-! ### Concrete Diagonal Algebra and Non-Vacuity Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section ConcreteTwoDim

/-- Coordinatewise diagonal multiplication `d ↦ diag(d 0, d 1)` on `EuclideanSpace ℂ (Fin 2)` as a
unital `⋆`-algebra homomorphism. -/
noncomputable def diagTwoStarAlgHom :
    (Fin 2 → ℂ) →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) where
  toFun d := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.piMap (fun i ↦ d i • ContinuousLinearMap.id ℂ ℂ) ∘L
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).toContinuousLinearMap
  map_one' := by ext v i; simp
  map_mul' d₁ d₂ := by ext v i; simp [mul_assoc]
  map_zero' := by ext v i; simp
  map_add' d₁ d₂ := by ext v i; simp [add_mul]
  commutes' c := by ext v i; simp [Algebra.algebraMap_eq_smul_one]
  map_star' d := by
    simp only [ContinuousLinearMap.star_eq_adjoint]
    rw [ContinuousLinearMap.eq_adjoint_iff]; intro v w
    have hfun (d' : Fin 2 → ℂ) (u : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
        ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm.toContinuousLinearMap ∘L
          ContinuousLinearMap.piMap (fun j ↦ d' j • ContinuousLinearMap.id ℂ ℂ) ∘L
            (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).toContinuousLinearMap) u i =
          d' i * u i := rfl
    simp only [PiLp.inner_apply, Fin.sum_univ_two, hfun, Pi.star_apply, RCLike.inner_apply,
      RCLike.star_def, map_mul, starRingEnd_self_apply]
    ring

/-- Coordinatewise action of `diagTwoStarAlgHom d` on `EuclideanSpace ℂ (Fin 2)`. -/
@[simp, grind =]
theorem diagTwoStarAlgHom_apply (d : Fin 2 → ℂ) (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    diagTwoStarAlgHom d v i = d i * v i := rfl

private lemma centralizer_range_diagTwoStarAlgHom :
    (Set.range diagTwoStarAlgHom).centralizer = Set.range diagTwoStarAlgHom := by
  refine Set.Subset.antisymm (fun T hT ↦ ?_) (fun T ⟨d₁, hd₁⟩ S ⟨d₂, hd₂⟩ ↦ ?_)
  · refine ⟨fun i ↦ T (PiLp.single 2 i 1) i, ?_⟩
    let p₀ : Fin 2 → ℂ := Pi.single 0 1
    have hp0 := hT (diagTwoStarAlgHom p₀) ⟨p₀, rfl⟩
    have he1 : diagTwoStarAlgHom p₀ (PiLp.single 2 1 (1 : ℂ)) = 0 := by
      ext k; fin_cases k <;> simp [p₀]
    have he0 : diagTwoStarAlgHom p₀ (PiLp.single 2 0 (1 : ℂ)) = PiLp.single 2 0 (1 : ℂ) := by
      ext k; fin_cases k <;> simp [p₀]
    have h01 : T (PiLp.single 2 1 (1 : ℂ)) 0 = 0 := by
      have hc := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0)
        (DFunLike.congr_fun hp0 (PiLp.single 2 1 (1 : ℂ)))
      simpa [mul_apply_eq_comp, he1, p₀] using hc
    have h10 : T (PiLp.single 2 0 (1 : ℂ)) 1 = 0 := by
      have hc := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1)
        (DFunLike.congr_fun hp0 (PiLp.single 2 0 (1 : ℂ)))
      have hp01 : p₀ 1 = 0 := Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0) (1 : ℂ)
      simpa [mul_apply_eq_comp, he0, hp01] using hc.symm
    ext v i
    have hv : v = v 0 • PiLp.single 2 0 (1 : ℂ) + v 1 • PiLp.single 2 1 (1 : ℂ) := by
      ext k; fin_cases k <;> simp
    conv_rhs => rw [hv]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      diagTwoStarAlgHom_apply]
    fin_cases i <;> simp [h01, h10, mul_comm]
  · subst hd₁ hd₂; rw [← map_mul, ← map_mul, mul_comm]

/-- The concrete abelian von Neumann algebra $\{\mathrm{diag}(\lambda_1, \lambda_2) :
\lambda_1, \lambda_2 \in \mathbb{C}\}$ acting on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def diagVonNeumannAlgebra : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) where
  toStarSubalgebra := diagTwoStarAlgHom.range
  centralizer_centralizer' := by
    change (Set.range diagTwoStarAlgHom).centralizer.centralizer = Set.range diagTwoStarAlgHom
    rw [centralizer_range_diagTwoStarAlgHom, centralizer_range_diagTwoStarAlgHom]

/-- Definitional unfolding of `diagVonNeumannAlgebra.toStarSubalgebra`. -/
theorem diagVonNeumannAlgebra_def :
    diagVonNeumannAlgebra.toStarSubalgebra = diagTwoStarAlgHom.range := rfl

/-- An operator on `EuclideanSpace ℂ (Fin 2)` belongs to `diagVonNeumannAlgebra` iff it acts
coordinatewise by multiplication by some `d : Fin 2 → ℂ`. -/
@[simp, grind =]
theorem mem_diagVonNeumannAlgebra_iff
    {T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)} :
    T ∈ diagVonNeumannAlgebra ↔
      ∃ d : Fin 2 → ℂ, ∀ (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2), T v i = d i * v i := by
  change T ∈ Set.range diagTwoStarAlgHom ↔ _
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨d, fun v i ↦ hd ▸ rfl⟩, fun ⟨d, hd⟩ ↦ ⟨d, ?_⟩⟩
  ext v i; exact (diagTwoStarAlgHom_apply d v i).trans (hd v i).symm

/-- The diagonal von Neumann algebra on `EuclideanSpace ℂ (Fin 2)` equals its own commutant. -/
@[simp]
theorem commutant_diagVonNeumannAlgebra :
    diagVonNeumannAlgebra.commutant = diagVonNeumannAlgebra :=
  SetLike.coe_injective (by rw [coe_commutant]; exact centralizer_range_diagTwoStarAlgHom)

/-- The center of `diagVonNeumannAlgebra` is `diagVonNeumannAlgebra` itself. -/
@[simp]
theorem center_diagVonNeumannAlgebra :
    diagVonNeumannAlgebra.center = diagVonNeumannAlgebra := by
  rw [center_def, commutant_diagVonNeumannAlgebra, inf_idem]

/-- `diagVonNeumannAlgebra` is commutative: any two diagonal operators on
`EuclideanSpace ℂ (Fin 2)` commute. -/
theorem mul_comm_of_mem_diagVonNeumannAlgebra
    {x y : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hx : x ∈ diagVonNeumannAlgebra) (hy : y ∈ diagVonNeumannAlgebra) :
    x * y = y * x := by
  refine (mem_commutant_iff.mp ?_ y hy).symm; rwa [commutant_diagVonNeumannAlgebra]

/-- On `EuclideanSpace ℂ (Fin 2)`, the diagonal von Neumann algebra is not a factor. -/
theorem not_isFactor_diagVonNeumannAlgebra : ¬ diagVonNeumannAlgebra.IsFactor := by
  rw [isFactor_iff, center_diagVonNeumannAlgebra]; intro hbot
  have hmem : diagTwoStarAlgHom ![1, 0] ∈
      (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) := by
    rw [← hbot]; exact ⟨![1, 0], rfl⟩
  rw [mem_bot] at hmem; obtain ⟨c, hc⟩ := hmem
  have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0)
    (DFunLike.congr_fun hc (PiLp.single 2 0 (1 : ℂ)))
  have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1)
    (DFunLike.congr_fun hc (PiLp.single 2 1 (1 : ℂ)))
  simp only [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, PiLp.smul_apply,
    PiLp.single_eq_same, smul_eq_mul, mul_one, diagTwoStarAlgHom_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  exact one_ne_zero (h0.symm.trans h1)

/-- On `EuclideanSpace ℂ (Fin 2)`, the vector `(1, 1)` is both cyclic and separating for
`diagVonNeumannAlgebra`. -/
theorem isCyclicVector_and_isSeparatingVector_diagVonNeumannAlgebra_ones :
    diagVonNeumannAlgebra.IsCyclicVector (WithLp.toLp 2 ![1, 1]) ∧
      diagVonNeumannAlgebra.IsSeparatingVector (WithLp.toLp 2 ![1, 1]) := by
  have hcyc : diagVonNeumannAlgebra.IsCyclicVector (WithLp.toLp 2 ![1, 1]) := by
    rw [isCyclicVector_iff, eq_top_iff]; intro v _
    have hv : diagTwoStarAlgHom (fun i ↦ v i) (WithLp.toLp 2 ![1, 1]) = v := by
      ext i; fin_cases i <;> simp
    rw [← hv]; exact diagVonNeumannAlgebra.apply_mem_cyclicSubspace ⟨fun i ↦ v i, rfl⟩ _
  refine ⟨hcyc, ?_⟩
  rwa [isSeparatingVector_iff_isCyclicVector_commutant, commutant_diagVonNeumannAlgebra]

/-- On `EuclideanSpace ℂ (Fin 2)`, the first standard basis vector `e₀` is neither cyclic nor
separating for `diagVonNeumannAlgebra`. -/
theorem not_isCyclicVector_and_not_isSeparatingVector_diagVonNeumannAlgebra_single :
    ¬ diagVonNeumannAlgebra.IsCyclicVector (PiLp.single 2 (0 : Fin 2) (1 : ℂ)) ∧
      ¬ diagVonNeumannAlgebra.IsSeparatingVector (PiLp.single 2 (0 : Fin 2) (1 : ℂ)) := by
  have hnsep : ¬ diagVonNeumannAlgebra.IsSeparatingVector (PiLp.single 2 (0 : Fin 2) (1 : ℂ)) := by
    rw [isSeparatingVector_iff]; intro hsep
    have hzero : diagTwoStarAlgHom ![0, 1] (PiLp.single 2 (0 : Fin 2) (1 : ℂ)) = 0 := by
      ext i; fin_cases i <;> simp
    have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1)
      (DFunLike.congr_fun (hsep ⟨![0, 1], rfl⟩ hzero) (PiLp.single 2 (1 : Fin 2) (1 : ℂ)))
    simp at h1
  refine ⟨?_, hnsep⟩
  rwa [isCyclicVector_iff_isSeparatingVector_commutant, commutant_diagVonNeumannAlgebra]

end ConcreteTwoDim

end VonNeumannAlgebra
