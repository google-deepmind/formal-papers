module

public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann
public import PaperLib.Analysis.OperatorAlgebraClassification.StandardHypertrace
public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import PaperLib.Analysis.VonNeumannAlgebra.EffrosMarechal

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant
import TauCeti.Analysis.VonNeumannAlgebra.Density

/-!
# Tracial Cyclic Vectors, Conditional Expectations, and Subgroup von Neumann Algebras

This module develops the Hilbert-algebra structure, normal trace-preserving conditional
expectations, Effros–Maréchal expectation continuity, and subgroup von Neumann algebras for
concrete von Neumann algebras equipped with a tracial cyclic unit vector $(M, \Omega)$ under
standard Lean axioms:

1. **Tracial cyclic vectors and Tomita involution** (`IsTracialCyclicVector`, `vectorTrace`,
   `tracialTomitaJ`, `tracialRightMul`): separating property, faithfulness of $\tau_\Omega$,
   the antiunitary involution $J(x\Omega) = x^*\Omega$, right multiplication operators
   $R_x = J x^* J \in M'$, and canonical realizations on $L(G)$ and GNS representations
   $L^2(M, \tau)$.
2. **Cyclic subspace operators and normal conditional expectation** (`cyclicLeftMul`,
   `cyclicRightMul`, `cyclicCompression`, `exists_lift_of_comm_cyclicRightMul`,
   `tracialCondExp`): commutant lifting from $L^2(N, \Omega)$ with operator-norm preservation
   $\|b\| \le \|S\|$, and the unique normal $\tau_\Omega$-preserving conditional expectation
   $\mathbb{E}_N : M \to N$ onto any von Neumann subalgebra $N \le M$.
3. **Haagerup–Winsløw conditional expectation continuity**
   (`tendsto_sotStar_tracialCondExp_of_tendsto`): on a separable Hilbert space, convergence
   $N_n \to N_0$ in the Effros–Maréchal topology among von Neumann subalgebras of $M$ implies
   strong-$*$ convergence $\mathbb{E}_{N_n}(x) \to \mathbb{E}_{N_0}(x)$ for every $x \in M$.
4. **Subgroup von Neumann algebras** (`subgroupVonNeumannAlgebra`): lattice bounds, boundary
   evaluations at $\bot$ and $\top$, Fourier-coefficient characterization inside $L(G)$,
   normal-subgroup invariance, and spatial conjugation equivariance.

## Main declarations

* `VonNeumannAlgebra.IsTracialCyclicVector`, `VonNeumannAlgebra.vectorTrace`,
  `VonNeumannAlgebra.tracialTomitaJ`, `VonNeumannAlgebra.tracialRightMul`,
  `VonNeumannAlgebra.isCyclicVector_groupDelta_one`,
  `VonNeumannAlgebra.vectorTrace_groupDelta_one`,
  `VonNeumannAlgebra.isTracialCyclicVector_groupDelta_one`,
  `VonNeumannAlgebra.isTracialCyclicVector_gnsVector`.
* `VonNeumannAlgebra.tracialCyclicVec`, `VonNeumannAlgebra.tracialCyclicVec_coe`,
  `VonNeumannAlgebra.cyclicLeftMul`,
  `VonNeumannAlgebra.cyclicRightMul`, `VonNeumannAlgebra.cyclicCompression`,
  `VonNeumannAlgebra.exists_lift_of_comm_cyclicRightMul`,
  `VonNeumannAlgebra.tracialCondExp`,
  `VonNeumannAlgebra.tracialCondExp_apply_cyclicSubspace`,
  `VonNeumannAlgebra.tracialCondExp_apply_vec`, `VonNeumannAlgebra.tracialCondExp_one`,
  `VonNeumannAlgebra.tracialCondExp_mul_left`, `VonNeumannAlgebra.tracialCondExp_mul_right`,
  `VonNeumannAlgebra.vectorTrace_tracialCondExp`, `VonNeumannAlgebra.tracialCondExp_self`,
  `VonNeumannAlgebra.tracialCondExp_star`, `VonNeumannAlgebra.norm_tracialCondExp_le`.
* `VonNeumannAlgebra.tendsto_sotStar_tracialCondExp_of_tendsto`.
* `VonNeumannAlgebra.subgroupVonNeumannAlgebra`,
  `VonNeumannAlgebra.subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra`,
  `VonNeumannAlgebra.subgroupVonNeumannAlgebra_mono`,
  `VonNeumannAlgebra.subgroupVonNeumannAlgebra_bot`,
  `VonNeumannAlgebra.subgroupVonNeumannAlgebra_top`,
  `VonNeumannAlgebra.groupTrace_mul_star_leftRegularElem`,
  `VonNeumannAlgebra.mem_subgroupVonNeumannAlgebra_iff_fourier`,
  `VonNeumannAlgebra.subgroupVonNeumannAlgebra_normal_invariant`,
  `VonNeumannAlgebra.subgroupVonNeumannAlgebra_conj`.

## References

* Tattwamasi Amrutam, Yair Hartman, Hanna Oppelmayer, *On the amenable subalgebras of group von
  Neumann algebras*, arXiv:2309.10494 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped InnerProductSpace ComplexOrder ENNReal lp
open TauCeti

namespace VonNeumannAlgebra

open ContinuousLinearMap (toPointwiseConvergenceCLM)
open ContinuousLinearMapWOT (ofCLM)

/-! ### Section 1: Tracial Cyclic Vectors, Tomita Involution, and Standard Realizations -/

section TracialCyclicVector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_sq_coe_eq_inner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (v : K) : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by
  rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl

private lemma inner_star_mul_apply (A B : H →L[ℂ] H) (ξ η : H) :
    ⟪ξ, (star A * B) η⟫_ℂ = ⟪A ξ, B η⟫_ℂ := by
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

private lemma exists_sqrt_of_nonneg {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {A : K →L[ℂ] K} (hA : 0 ≤ A) :
    ∃ B : K →L[ℂ] K, star B = B ∧ B * B = A ∧ ∀ S, A * S = S * A → B * S = S * B := by
  refine ⟨cfc (Real.sqrt : ℝ → ℝ) A,
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).isSelfAdjoint, ?_,
    fun S hAS ↦ Commute.cfc_real hAS Real.sqrt⟩
  rw [← cfc_mul (f := Real.sqrt) (g := Real.sqrt) (a := A),
    cfc_congr (fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA hx)), cfc_id' ℝ A]

private lemma starProjection_comm_of_inv {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {A : H →L[ℂ] H} (h1 : ∀ ξ ∈ K, A ξ ∈ K) (h2 : ∀ ξ ∈ K, (star A) ξ ∈ K) :
    K.starProjection * A = A * K.starProjection :=
  (Submodule.isReducing_coe_iff_commute_starProjection.mp
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
      ⟨by rw [Module.End.mem_invtSubmodule]; exact h1,
       by rw [Module.End.mem_invtSubmodule]; intro ξ hξ
          rw [← ContinuousLinearMap.star_eq_adjoint]; exact h2 ξ hξ⟩)).eq

/-- If $\Omega \in H$ is cyclic for $M$, then the orbit map $x \mapsto x\Omega$ ($x \in M$) has
dense range in $H$. -/
theorem IsCyclicVector.denseRange_orbit {M : VonNeumannAlgebra H} {Ω : H}
    (hcyc : M.IsCyclicVector Ω) : DenseRange (fun x : M ↦ x.val Ω) := fun v ↦ by
  have hv : v ∈ closure ((fun x : H →L[ℂ] H ↦ x Ω) '' (M : Set (H →L[ℂ] H))) := by
    rw [← coe_cyclicSubspace, hcyc]; trivial
  rwa [show Set.range (fun x : M ↦ x.val Ω) = (fun x : H →L[ℂ] H ↦ x Ω) '' (M : Set (H →L[ℂ] H))
    by ext w; simp]

/-- A unit vector $\Omega \in H$ is a **tracial cyclic vector** for $M \subseteq \mathcal{B}(H)$
if $\|\Omega\| = 1$, $[M\Omega] = H$, and $\langle \Omega, xy\Omega \rangle =
\langle \Omega, yx\Omega \rangle$ for all $x, y \in M$. -/
structure IsTracialCyclicVector (M : VonNeumannAlgebra H) (Ω : H) : Prop where
  /-- Normalization $\|\Omega\| = 1$. -/
  norm_eq_one : ‖Ω‖ = 1
  /-- Cyclicity $[M\Omega] = H$. -/
  isCyclic : M.IsCyclicVector Ω
  /-- Traciality $\langle \Omega, x y \Omega \rangle = \langle \Omega, y x \Omega \rangle$. -/
  tracial : ∀ x y : M, ⟪Ω, (x.val * y.val) Ω⟫_ℂ = ⟪Ω, (y.val * x.val) Ω⟫_ℂ

/-- The vector functional `x ↦ ⟪Ω, x.1 Ω⟫_ℂ` on a concrete von Neumann algebra `M`. -/
noncomputable def vectorTrace (M : VonNeumannAlgebra H) (Ω : H) : M →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun x ↦ ⟪Ω, x.val Ω⟫_ℂ
      map_add' := fun x y ↦ by change ⟪Ω, (x.val + y.val) Ω⟫_ℂ = _; rw [add_apply, inner_add_right]
      map_smul' := fun c x ↦ by
        change ⟪Ω, (c • x.val) Ω⟫_ℂ = c * _; rw [smul_apply, inner_smul_right] }
    fun _ hx ↦ (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (Subtype.coe_le_coe.mpr hx)).inner_nonneg_right Ω

/-- Evaluation formula for `vectorTrace`. -/
@[simp, grind =] theorem vectorTrace_apply (M : VonNeumannAlgebra H) (Ω : H) (x : M) :
    vectorTrace M Ω x = ⟪Ω, x.val Ω⟫_ℂ := by rfl

namespace IsTracialCyclicVector

variable {M : VonNeumannAlgebra H} {Ω : H}

/-- For a tracial cyclic vector, `vectorTrace M Ω` is a tracial state on `M`. -/
theorem isTracialState_vectorTrace (hΩ : IsTracialCyclicVector M Ω) :
    (vectorTrace M Ω).IsTracialState :=
  ⟨by change ⟪Ω, Ω⟫_ℂ = 1; rw [inner_self_eq_norm_sq_to_K, hΩ.norm_eq_one]; norm_num, hΩ.tracial⟩

/-- Involution preserves norm on the dense orbit $M\Omega$: `‖(star x.1) Ω‖ = ‖x.1 Ω‖`. -/
theorem norm_star_apply (hΩ : IsTracialCyclicVector M Ω) (x : M) :
    ‖(star x.val) Ω‖ = ‖x.val Ω‖ := by
  have hreal : ‖(star x.val) Ω‖ ^ 2 = ‖x.val Ω‖ ^ 2 := Complex.ofReal_injective <| by
    rw [norm_sq_coe_eq_inner, norm_sq_coe_eq_inner,
      ← inner_star_mul_apply (star x.val)
          (star x.val), star_star, ← inner_star_mul_apply x.val x.val]
    exact hΩ.tracial x (star x)
  nlinarith [norm_nonneg ((star x.val) Ω), norm_nonneg (x.val Ω)]

/-- **Tracial + cyclic implies separating:** every tracial cyclic vector $\Omega$ is separating
for $M$. -/
theorem isSeparatingVector (hΩ : IsTracialCyclicVector M Ω) : M.IsSeparatingVector Ω := by
  intro x hx hx0
  have hon (y : M) : x (y.val Ω) = 0 := norm_eq_zero.mp <| by
    have hreal : ‖x (y.val Ω)‖ ^ 2 = 0 := Complex.ofReal_injective <| by
      have h1 : ((‖x (y.val Ω)‖ ^ 2 : ℝ) : ℂ) =
          ⟪Ω, ((star y * star ⟨x, hx⟩ * ⟨x, hx⟩).val * y.val) Ω⟫_ℂ := by
        rw [norm_sq_coe_eq_inner]
        change ⟪(x * y.val) Ω, (x * y.val) Ω⟫_ℂ = ⟪Ω, ((star y.val * star x * x) * y.val) Ω⟫_ℂ
        rw [← inner_star_mul_apply (x * y.val) (x * y.val), star_mul]; simp only [mul_assoc]
      rw [h1, hΩ.tracial (star y * star ⟨x, hx⟩ * ⟨x, hx⟩) y]
      change ⟪Ω, (y.val * (star y.val * star x * x)) Ω⟫_ℂ = 0
      simp only [mul_apply_eq_comp, hx0, map_zero, inner_zero_right]
    nlinarith [norm_nonneg (x (y.val Ω))]
  ext1 v
  have hv : v ∈ closure ((fun y : H →L[ℂ] H ↦ y Ω) '' (M : Set (H →L[ℂ] H))) := by
    rw [← coe_cyclicSubspace, hΩ.isCyclic]; trivial
  exact closure_minimal (by rintro _ ⟨y, hy, rfl⟩; exact hon ⟨y, hy⟩)
    (isClosed_eq x.continuous continuous_const) hv

/-- For a tracial cyclic vector, `vectorTrace M Ω` is faithful on `M`. -/
theorem isFaithful_vectorTrace (hΩ : IsTracialCyclicVector M Ω) :
    (vectorTrace M Ω).IsFaithful := fun x hx ↦ by
  rw [vectorTrace_apply] at hx
  change ⟪Ω, (star x.val * x.val) Ω⟫_ℂ = 0 at hx
  rw [inner_star_mul_apply] at hx
  exact Subtype.ext (hΩ.isSeparatingVector x.property (inner_self_eq_zero.mp hx))

/-- A tracial cyclic vector for `M` is cyclic for the commutant `M'`. -/
theorem isCyclic_commutant (hΩ : IsTracialCyclicVector M Ω) : M.commutant.IsCyclicVector Ω :=
  isSeparatingVector_iff_isCyclicVector_commutant.mp hΩ.isSeparatingVector

end IsTracialCyclicVector

section TomitaInvolution

variable {M : VonNeumannAlgebra H} {Ω : H}

private noncomputable def tracialTomitaJ0 (M : VonNeumannAlgebra H) (Ω : H) : H →L[ℝ] H :=
  LinearMap.extendOfNorm
    { toFun := fun x : M ↦ (star x.val) Ω
      map_add' := fun x y ↦ by change (star (x.val + y.val)) Ω = _; rw [star_add, add_apply]
      map_smul' := fun (c : ℝ) (x : M) ↦ by
        change (star ((c : ℂ) • x.val)) Ω = c • (star x.val) Ω
        rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_apply, Complex.coe_smul] }
    { toFun := fun x : M ↦ x.val Ω
      map_add' := fun x y ↦ add_apply x.val y.val Ω
      map_smul' := fun (c : ℝ) (x : M) ↦ by
        change ((c : ℂ) • x.val) Ω = c • x.val Ω; rw [smul_apply, Complex.coe_smul] }

private lemma tracialTomitaJ0_orbit (hΩ : IsTracialCyclicVector M Ω) (x : M) :
    tracialTomitaJ0 M Ω (x.val Ω) = (star x.val) Ω :=
  LinearMap.extendOfNorm_eq hΩ.isCyclic.denseRange_orbit
    ⟨1, fun y ↦ by rw [one_mul]; exact (hΩ.norm_star_apply y).le⟩ x

private lemma tracialTomitaJ0_invol (hΩ : IsTracialCyclicVector M Ω) (v : H) :
    tracialTomitaJ0 M Ω (tracialTomitaJ0 M Ω v) = v :=
  closure_minimal (by
    rintro _ ⟨x, rfl⟩; change tracialTomitaJ0 M Ω (tracialTomitaJ0 M Ω (x.val Ω)) = x.val Ω
    rw [tracialTomitaJ0_orbit hΩ x, ← show (star x).val = star x.val from rfl,
      tracialTomitaJ0_orbit hΩ (star x)]
    exact congrArg (· Ω) (star_star x.val))
    (isClosed_eq ((tracialTomitaJ0 M Ω).continuous.comp (tracialTomitaJ0 M Ω).continuous)
      continuous_id) (hΩ.isCyclic.denseRange_orbit v)

/-- The antiunitary Tomita involution $J$ associated with $(M, \Omega)$, extending
$x \Omega \mapsto x^* \Omega$ from the dense orbit $M\Omega$ to all of $H$. -/
noncomputable def tracialTomitaJ (hΩ : IsTracialCyclicVector M Ω) : H ≃ₗᵢ⋆[ℂ] H where
  toFun := tracialTomitaJ0 M Ω
  invFun := tracialTomitaJ0 M Ω
  left_inv := tracialTomitaJ0_invol hΩ
  right_inv := tracialTomitaJ0_invol hΩ
  map_add' u v := (tracialTomitaJ0 M Ω).map_add u v
  map_smul' c v := closure_minimal (by
    rintro _ ⟨x, rfl⟩
    change tracialTomitaJ0 M Ω ((c • x).val Ω) = (starRingEnd ℂ c) • tracialTomitaJ0 M Ω (x.val Ω)
    rw [tracialTomitaJ0_orbit hΩ (c • x), tracialTomitaJ0_orbit hΩ x]
    change (star (c • x.val)) Ω = _; rw [star_smul, smul_apply, Complex.star_def])
    (isClosed_eq ((tracialTomitaJ0 M Ω).continuous.comp (continuous_const_smul c))
      ((continuous_const_smul (starRingEnd ℂ c)).comp (tracialTomitaJ0 M Ω).continuous))
    (hΩ.isCyclic.denseRange_orbit v)
  norm_map' v := closure_minimal (by
    rintro _ ⟨x, rfl⟩; change ‖tracialTomitaJ0 M Ω (x.val Ω)‖ = ‖x.val Ω‖
    rw [tracialTomitaJ0_orbit hΩ x]; exact hΩ.norm_star_apply x)
    (isClosed_eq (tracialTomitaJ0 M Ω).continuous.norm continuous_norm)
    (hΩ.isCyclic.denseRange_orbit v)

/-- Action of `tracialTomitaJ` on the dense orbit $M\Omega$: $J(x\Omega) = x^*\Omega$. -/
@[simp] theorem tracialTomitaJ_apply_orbit (hΩ : IsTracialCyclicVector M Ω) (x : M) :
    tracialTomitaJ hΩ (x.val Ω) = (star x.val) Ω := tracialTomitaJ0_orbit hΩ x

/-- `tracialTomitaJ` fixes the cyclic vector $\Omega$. -/
@[simp] theorem tracialTomitaJ_self (hΩ : IsTracialCyclicVector M Ω) :
    tracialTomitaJ hΩ Ω = Ω := by simpa using tracialTomitaJ_apply_orbit hΩ (1 : M)

/-- `tracialTomitaJ` is an involution: $J(J \xi) = \xi$. -/
@[simp] theorem tracialTomitaJ_invol (hΩ : IsTracialCyclicVector M Ω) (ξ : H) :
    tracialTomitaJ hΩ (tracialTomitaJ hΩ ξ) = ξ := (tracialTomitaJ hΩ).left_inv ξ

/-- Antiunitarity of `tracialTomitaJ`: $\langle J\xi, J\eta \rangle = \langle \eta, \xi \rangle$. -/
theorem inner_tracialTomitaJ (hΩ : IsTracialCyclicVector M Ω) (ξ η : H) :
    ⟪tracialTomitaJ hΩ ξ, tracialTomitaJ hΩ η⟫_ℂ = ⟪η, ξ⟫_ℂ := by
  have hd := hΩ.isCyclic.denseRange_orbit
  have h1 (x : M) : ⟪tracialTomitaJ hΩ (x.val Ω), tracialTomitaJ hΩ η⟫_ℂ = ⟪η, x.val Ω⟫_ℂ :=
    closure_minimal (by
      rintro _ ⟨y, rfl⟩
      change ⟪tracialTomitaJ hΩ (x.val Ω), tracialTomitaJ hΩ (y.val Ω)⟫_ℂ = ⟪y.val Ω, x.val Ω⟫_ℂ
      rw [tracialTomitaJ_apply_orbit, tracialTomitaJ_apply_orbit,
        ← inner_star_mul_apply (star x.val) (star y.val), star_star,
        ← show (star y).val = star y.val from rfl, hΩ.tracial x (star y),
        show (star y).val = star y.val from rfl, inner_star_mul_apply y.val x.val])
      (isClosed_eq (continuous_const.inner (tracialTomitaJ hΩ).continuous)
        (continuous_id.inner continuous_const)) (hd η)
  exact closure_minimal (by rintro _ ⟨x, rfl⟩; exact h1 x)
    (isClosed_eq ((tracialTomitaJ hΩ).continuous.inner continuous_const)
      (continuous_const.inner continuous_id)) (hd ξ)

/-- Right multiplication operator $R_x = J x^* J$ associated with $x \in M$ and $(M, \Omega)$. -/
noncomputable def tracialRightMul (hΩ : IsTracialCyclicVector M Ω) (x : M) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ tracialTomitaJ hΩ ((star x.val) (tracialTomitaJ hΩ ξ))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, map_smulₛₗ, starRingEnd_self_apply] }
    ‖x.val‖ fun ξ ↦ by
      change ‖tracialTomitaJ hΩ ((star x.val) (tracialTomitaJ hΩ ξ))‖ ≤ ‖x.val‖ * ‖ξ‖
      rw [(tracialTomitaJ hΩ).norm_map]
      exact (ContinuousLinearMap.le_opNorm (star x.val) (tracialTomitaJ hΩ ξ)).trans
        (by rw [norm_star, (tracialTomitaJ hΩ).norm_map])

/-- Evaluation formula for `tracialRightMul`. -/
@[simp, grind =] theorem tracialRightMul_apply (hΩ : IsTracialCyclicVector M Ω) (x : M) (ξ : H) :
    tracialRightMul hΩ x ξ = tracialTomitaJ hΩ ((star x.val) (tracialTomitaJ hΩ ξ)) := by rfl

/-- On the dense orbit $M\Omega$, $R_x(y\Omega) = (y x)\Omega$. -/
theorem tracialRightMul_apply_orbit (hΩ : IsTracialCyclicVector M Ω) (x y : M) :
    tracialRightMul hΩ x (y.val Ω) = (y.val * x.val) Ω := by
  have hm : star x.val * star y.val = star (y * x).val := by
    change star x.val * star y.val = star (y.val * x.val); rw [star_mul]
  rw [tracialRightMul_apply, tracialTomitaJ_apply_orbit, ← mul_apply_eq_comp, hm,
    ← tracialTomitaJ_apply_orbit hΩ (y * x), tracialTomitaJ_invol]; rfl

/-- Adjoint of $R_x$: $(R_x)^* = R_{x^*}$. -/
@[simp] theorem tracialRightMul_star (hΩ : IsTracialCyclicVector M Ω) (x : M) :
    star (tracialRightMul hΩ x) = tracialRightMul hΩ (star x) := by
  ext1 ξ; apply ext_inner_left ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    tracialRightMul_apply, tracialRightMul_apply]
  have h1 : ⟪tracialTomitaJ hΩ ((star x.val) (tracialTomitaJ hΩ η)), ξ⟫_ℂ =
      ⟪tracialTomitaJ hΩ ξ, (star x.val) (tracialTomitaJ hΩ η)⟫_ℂ := by
    simpa only [tracialTomitaJ_invol] using
      inner_tracialTomitaJ hΩ ((star x.val) (tracialTomitaJ hΩ η)) (tracialTomitaJ hΩ ξ)
  have h2 : ⟪η, tracialTomitaJ hΩ ((star (star x).val) (tracialTomitaJ hΩ ξ))⟫_ℂ =
      ⟪(star (star x).val) (tracialTomitaJ hΩ ξ), tracialTomitaJ hΩ η⟫_ℂ := by
    simpa only [tracialTomitaJ_invol] using
      inner_tracialTomitaJ hΩ (tracialTomitaJ hΩ η) ((star (star x).val) (tracialTomitaJ hΩ ξ))
  rw [h1, h2, show star (star x).val =
      x.val from star_star x.val, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- Every right multiplication operator $R_x = J x^* J$ belongs to the commutant $M'$. -/
theorem tracialRightMul_mem_commutant (hΩ : IsTracialCyclicVector M Ω) (x : M) :
    tracialRightMul hΩ x ∈ M.commutant := by
  rw [mem_commutant_iff]; intro a ha; ext1 ξ
  exact closure_minimal (by
    rintro _ ⟨y, rfl⟩
    change a (tracialRightMul hΩ x (y.val Ω)) = tracialRightMul hΩ x (a (y.val Ω))
    rw [tracialRightMul_apply_orbit hΩ x y, ← mul_apply_eq_comp, ← mul_apply_eq_comp a y.val,
      show (a * y.val) Ω = (⟨a, ha⟩ * y).val Ω from rfl,
      tracialRightMul_apply_orbit hΩ x (⟨a, ha⟩ * y)]
    change (a * (y.val * x.val)) Ω = ((a * y.val) * x.val) Ω; rw [mul_assoc])
    (isClosed_eq (a * tracialRightMul hΩ x).continuous (tracialRightMul hΩ x * a).continuous)
    (hΩ.isCyclic.denseRange_orbit ξ)

end TomitaInvolution

section StandardRealizations

/-- The standard basis vector $\delta_1 \in \ell^2(G)$ is cyclic for $L(G)$. -/
theorem isCyclicVector_groupDelta_one (G : Type*) [Group G] :
    (groupVonNeumannAlgebra G).IsCyclicVector (groupDelta (1 : G)) := by
  rw [isCyclicVector_iff, ← Submodule.orthogonal_orthogonal
    (K := (groupVonNeumannAlgebra G).cyclicSubspace (groupDelta (1 : G))), eq_top_iff]
  intro _ _ u hu
  have hu0 : u = 0 := by
    ext g
    have hmem : groupDelta g ∈ (groupVonNeumannAlgebra G).cyclicSubspace (groupDelta (1 : G)) := by
      simpa [leftRegularCLM_groupDelta] using
        apply_mem_cyclicSubspace (leftRegularCLM_mem_groupVonNeumannAlgebra g) (groupDelta (1 : G))
    simpa [inner_groupDelta_left] using hu (groupDelta g) hmem
  rw [hu0, inner_zero_left]

/-- `vectorTrace (groupVonNeumannAlgebra G) (groupDelta 1)` coincides with `groupTrace G`. -/
theorem vectorTrace_groupDelta_one (G : Type*) [Group G] :
    vectorTrace (groupVonNeumannAlgebra G) (groupDelta (1 : G)) = groupTrace G := by
  ext x; rw [vectorTrace_apply, groupTrace_apply]

/-- The standard vector $\delta_1$ is a tracial cyclic vector for $L(G)$. -/
theorem isTracialCyclicVector_groupDelta_one (G : Type*) [Group G] :
    IsTracialCyclicVector (groupVonNeumannAlgebra G) (groupDelta (1 : G)) where
  norm_eq_one := by classical rw [groupDelta_eq_single, lp.norm_single (by simp)]; simp
  isCyclic := isCyclicVector_groupDelta_one G
  tracial := fun x y ↦ (isTracialState_groupTrace G).map_mul_comm x y

/-- The canonical GNS vector `τ.gnsVector` is a tracial cyclic vector for
`gnsVonNeumannAlgebra hfaith happrox` on `τ.GNS`. -/
theorem isTracialCyclicVector_gnsVector {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : M, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) :
    IsTracialCyclicVector (gnsVonNeumannAlgebra hfaith happrox) τ.gnsVector where
  norm_eq_one := τ.norm_gnsVector hτ.map_one
  isCyclic := by
    rw [isCyclicVector_iff, eq_top_iff]; intro v _
    rw [← SetLike.mem_coe, coe_cyclicSubspace]
    refine closure_mono ?_ (τ.denseRange_gnsStarAlgHom_gnsVector v)
    rintro _ ⟨a, rfl⟩
    let e := gnsStarAlgEquiv hfaith happrox
    exact ⟨(e a : τ.GNS →L[ℂ] τ.GNS), (e a).property,
      congrArg (· τ.gnsVector) (gnsStarAlgEquiv_apply hfaith happrox a)⟩
  tracial := fun x y ↦ by
    let e := gnsStarAlgEquiv hfaith happrox
    let a : M := e.symm x
    let b : M := e.symm y
    have ha : x.val = τ.gnsStarAlgHom a :=
      (congrArg Subtype.val (e.apply_symm_apply x)).symm.trans
        (gnsStarAlgEquiv_apply hfaith happrox a)
    have hb : y.val = τ.gnsStarAlgHom b :=
      (congrArg Subtype.val (e.apply_symm_apply y)).symm.trans
        (gnsStarAlgEquiv_apply hfaith happrox b)
    have hval (c : M) : ⟪τ.gnsVector, τ.gnsStarAlgHom c τ.gnsVector⟫_ℂ = τ c := by
      rw [gnsStarAlgHom_apply_gnsVector, PositiveLinearMap.toGNS_apply, τ.inner_gnsVector_coe]
    calc ⟪τ.gnsVector, (x.val * y.val) τ.gnsVector⟫_ℂ
        = ⟪τ.gnsVector, (τ.gnsStarAlgHom a * τ.gnsStarAlgHom b) τ.gnsVector⟫_ℂ :=
            congrArg (fun T : τ.GNS →L[ℂ] τ.GNS ↦ ⟪τ.gnsVector, T τ.gnsVector⟫_ℂ)
              (congrArg₂ (· * ·) ha hb)
      _ = ⟪τ.gnsVector, τ.gnsStarAlgHom (a * b) τ.gnsVector⟫_ℂ :=
            congrArg (fun T : τ.GNS →L[ℂ] τ.GNS ↦ ⟪τ.gnsVector, T τ.gnsVector⟫_ℂ)
              (τ.gnsStarAlgHom.map_mul a b).symm
      _ = τ (a * b) := hval (a * b)
      _ = τ (b * a) := hτ.map_mul_comm a b
      _ = ⟪τ.gnsVector, τ.gnsStarAlgHom (b * a) τ.gnsVector⟫_ℂ := (hval (b * a)).symm
      _ = ⟪τ.gnsVector, (τ.gnsStarAlgHom b * τ.gnsStarAlgHom a) τ.gnsVector⟫_ℂ :=
            congrArg (fun T : τ.GNS →L[ℂ] τ.GNS ↦ ⟪τ.gnsVector, T τ.gnsVector⟫_ℂ)
              (τ.gnsStarAlgHom.map_mul b a)
      _ = ⟪τ.gnsVector, (y.val * x.val) τ.gnsVector⟫_ℂ :=
            congrArg (fun T : τ.GNS →L[ℂ] τ.GNS ↦ ⟪τ.gnsVector, T τ.gnsVector⟫_ℂ)
              (congrArg₂ (· * ·) hb ha).symm

end StandardRealizations

end TracialCyclicVector

/-! ### Section 2: Cyclic Subspace Operators, Commutant Lifting, and `tracialCondExp` -/

section CyclicSubspaceAndCondExp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M N : VonNeumannAlgebra H} {Ω : H}

/-- Complete-space instance on the closed cyclic subspace `N.cyclicSubspace Ω`. -/
instance instCompleteSpaceCyclicSubspace (N : VonNeumannAlgebra H) (Ω : H) :
    CompleteSpace (N.cyclicSubspace Ω) := (isClosed_cyclicSubspace N Ω).completeSpace_coe

private lemma apply_mem_cyc {a : H →L[ℂ] H} (ha : a ∈ N) {ξ : H}
    (hξ : ξ ∈ N.cyclicSubspace Ω) : a ξ ∈ N.cyclicSubspace Ω := by
  refine closure_minimal (s := (fun b : H →L[ℂ] H ↦ b Ω) '' (N : Set (H →L[ℂ] H))) ?_
    ((isClosed_cyclicSubspace N Ω).preimage a.continuous) (coe_cyclicSubspace N Ω ▸ hξ)
  rintro _ ⟨b, hb, rfl⟩; change a (b Ω) ∈ N.cyclicSubspace Ω
  rw [← mul_apply_eq_comp]; exact apply_mem_cyclicSubspace (mul_mem ha hb) Ω

private lemma tomitaJ_mem_cyc (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) {ξ : H}
    (hξ : ξ ∈ N.cyclicSubspace Ω) : tracialTomitaJ hΩ ξ ∈ N.cyclicSubspace Ω := by
  refine closure_minimal (s := (fun a : H →L[ℂ] H ↦ a Ω) '' (N : Set (H →L[ℂ] H))) ?_
    ((isClosed_cyclicSubspace N Ω).preimage (tracialTomitaJ hΩ).continuous)
    (coe_cyclicSubspace N Ω ▸ hξ)
  rintro _ ⟨a, ha, rfl⟩; change tracialTomitaJ hΩ (a Ω) ∈ N.cyclicSubspace Ω
  rw [tracialTomitaJ_apply_orbit hΩ ⟨a, hNM ha⟩]; exact apply_mem_cyclicSubspace (star_mem ha) Ω

private lemma rightMul_mem_cyc (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) {a : N}
    {ξ : H} (hξ : ξ ∈ N.cyclicSubspace Ω) :
    tracialRightMul hΩ ⟨a.val, hNM a.property⟩ ξ ∈ N.cyclicSubspace Ω :=
  tomitaJ_mem_cyc hΩ hNM (apply_mem_cyc (star_mem a.property) (tomitaJ_mem_cyc hΩ hNM hξ))

/-- The generating vector $\Omega$ viewed inside the cyclic subspace $L^2(N, \Omega)$. -/
noncomputable def tracialCyclicVec (N : VonNeumannAlgebra H) (Ω : H) : N.cyclicSubspace Ω :=
  ⟨Ω, self_mem_cyclicSubspace N Ω⟩

/-- Coercion of `tracialCyclicVec N Ω` to `H` recovers `Ω`. -/
@[simp, grind =] theorem tracialCyclicVec_coe (N : VonNeumannAlgebra H) (Ω : H) :
    (tracialCyclicVec N Ω : H) = Ω := by rfl

/-- Left multiplication operator $L_a \coloneqq a|_{L^2(N, \Omega)}$ on the cyclic subspace
`N.cyclicSubspace Ω`. -/
noncomputable def cyclicLeftMul (Ω : H) (a : N) : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω :=
  (a.val.comp (N.cyclicSubspace Ω).subtypeL).codRestrict (N.cyclicSubspace Ω) fun ξ ↦
    apply_mem_cyc a.property ξ.property

/-- Underlying action of `cyclicLeftMul` on vectors in `N.cyclicSubspace Ω`. -/
@[simp, grind =] theorem cyclicLeftMul_apply_coe (Ω : H) (a : N) (ξ : N.cyclicSubspace Ω) :
    (cyclicLeftMul Ω a ξ : H) = a.val ξ.val := by rfl

/-- Right multiplication operator $R_a|_{L^2(N, \Omega)}$ on `N.cyclicSubspace Ω` for a subalgebra
$N \le M$ relative to a tracial cyclic vector $(M, \Omega)$. -/
noncomputable def cyclicRightMul (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) (a : N) :
    N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω :=
  ((tracialRightMul hΩ ⟨a.val, hNM a.property⟩).comp (N.cyclicSubspace Ω).subtypeL).codRestrict
    (N.cyclicSubspace Ω) fun ξ ↦ rightMul_mem_cyc hΩ hNM ξ.property

/-- Underlying action of `cyclicRightMul` on vectors in `N.cyclicSubspace Ω`. -/
@[simp, grind =] theorem cyclicRightMul_apply_coe (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    (a : N) (ξ : N.cyclicSubspace Ω) :
    (cyclicRightMul hΩ hNM a ξ : H) = tracialRightMul hΩ ⟨a.val, hNM a.property⟩ ξ.val := by rfl

/-- Compression $e_N T|_{L^2(N, \Omega)}$ of an operator $T \in \mathcal{B}(H)$ to the cyclic
subspace `N.cyclicSubspace Ω`. -/
noncomputable def cyclicCompression (N : VonNeumannAlgebra H) (Ω : H) (T : H →L[ℂ] H) :
    N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω :=
  (N.cyclicSubspace Ω).orthogonalProjectionOnto.comp (T.comp (N.cyclicSubspace Ω).subtypeL)

/-- Underlying action of `cyclicCompression` via `(N.cyclicSubspace Ω).starProjection`. -/
@[simp, grind =] theorem cyclicCompression_apply_coe (N : VonNeumannAlgebra H) (Ω : H)
    (T : H →L[ℂ] H) (ξ : N.cyclicSubspace Ω) :
    (cyclicCompression N Ω T ξ : H) = (N.cyclicSubspace Ω).starProjection (T ξ.val) := by rfl

private noncomputable def cycJ (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) :
    N.cyclicSubspace Ω ≃ₗᵢ⋆[ℂ] N.cyclicSubspace Ω where
  toFun ξ := ⟨tracialTomitaJ hΩ ξ.val, tomitaJ_mem_cyc hΩ hNM ξ.property⟩
  invFun ξ := ⟨tracialTomitaJ hΩ ξ.val, tomitaJ_mem_cyc hΩ hNM ξ.property⟩
  left_inv ξ := Subtype.ext (tracialTomitaJ_invol hΩ ξ.val)
  right_inv ξ := Subtype.ext (tracialTomitaJ_invol hΩ ξ.val)
  map_add' ξ η := Subtype.ext (map_add (tracialTomitaJ hΩ) ξ.val η.val)
  map_smul' c ξ := Subtype.ext (map_smulₛₗ (tracialTomitaJ hΩ) c ξ.val)
  norm_map' ξ := (tracialTomitaJ hΩ).norm_map ξ.val

/-- The orbit `a ↦ cyclicLeftMul Ω a (tracialCyclicVec N Ω)` is dense in `N.cyclicSubspace Ω`. -/
theorem denseRange_cyclicLeftMul_orbit (N : VonNeumannAlgebra H) (Ω : H) :
    DenseRange (fun a : N ↦ cyclicLeftMul Ω a (tracialCyclicVec N Ω)) := fun v ↦ by
  have hv : v.val ∈ closure ((fun a : H →L[ℂ] H ↦ a Ω) '' (N : Set (H →L[ℂ] H))) :=
    coe_cyclicSubspace N Ω ▸ v.property
  rw [Metric.mem_closure_iff] at hv ⊢; intro ε hε
  obtain ⟨_, ⟨a, ha, rfl⟩, hw⟩ := hv ε hε
  exact ⟨cyclicLeftMul Ω ⟨a, ha⟩ (tracialCyclicVec N Ω), ⟨⟨a, ha⟩, rfl⟩, hw⟩

/-- Two vectors in `N.cyclicSubspace Ω` agree if they have identical inner products against every
orbit vector `cyclicLeftMul Ω a (tracialCyclicVec N Ω)`. -/
theorem eq_of_inner_cyclicSubspace_orbit {ξ η : N.cyclicSubspace Ω}
    (h : ∀ a : N, ⟪cyclicLeftMul Ω a (tracialCyclicVec N Ω), ξ⟫_ℂ =
      ⟪cyclicLeftMul Ω a (tracialCyclicVec N Ω), η⟫_ℂ) : ξ = η :=
  ext_inner_left ℂ fun v ↦ closure_minimal (by rintro _ ⟨a, rfl⟩; exact h a)
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
    (denseRange_cyclicLeftMul_orbit N Ω v)

/-- Two bounded operators on `N.cyclicSubspace Ω` agree if they coincide on the dense orbit
`cyclicLeftMul Ω a (tracialCyclicVec N Ω)`. -/
theorem clm_eq_of_cyclicSubspace_orbit {S T : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω}
    (h : ∀ a : N, S (cyclicLeftMul Ω a (tracialCyclicVec N Ω)) =
      T (cyclicLeftMul Ω a (tracialCyclicVec N Ω))) : S = T :=
  ContinuousLinearMap.ext fun v ↦ closure_minimal (by rintro _ ⟨a, rfl⟩; exact h a)
    (isClosed_eq S.continuous T.continuous) (denseRange_cyclicLeftMul_orbit N Ω v)

/-- `cyclicLeftMul` sends `1` to `1`. -/
@[simp] theorem cyclicLeftMul_one (N : VonNeumannAlgebra H) (Ω : H) :
    cyclicLeftMul Ω (1 : N) = 1 :=
  ContinuousLinearMap.ext fun _ ↦ Subtype.ext rfl

/-- `cyclicLeftMul` preserves multiplication. -/
theorem cyclicLeftMul_mul (Ω : H) (a b : N) :
    cyclicLeftMul Ω (a * b) = cyclicLeftMul Ω a * cyclicLeftMul Ω b :=
  ContinuousLinearMap.ext fun _ ↦ Subtype.ext rfl

/-- `cyclicLeftMul` commutes with the operator adjoint: $(L_a)^* = L_{a^*}$. -/
@[simp] theorem cyclicLeftMul_star (Ω : H) (a : N) :
    star (cyclicLeftMul Ω a) = cyclicLeftMul Ω (star a) := by
  ext1 ξ; apply ext_inner_left ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  change ⟪a.val η.val, ξ.val⟫_ℂ = ⟪η.val, (star a.val) ξ.val⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- Action of `cyclicRightMul` on the dense orbit `cyclicLeftMul Ω b (tracialCyclicVec N Ω)`. -/
theorem cyclicRightMul_apply_orbit (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) (a b : N) :
    cyclicRightMul hΩ hNM a (cyclicLeftMul Ω b (tracialCyclicVec N Ω)) =
      cyclicLeftMul Ω (b * a) (tracialCyclicVec N Ω) :=
  Subtype.ext (tracialRightMul_apply_orbit hΩ ⟨a.val, hNM a.property⟩ ⟨b.val, hNM b.property⟩)

/-- `cyclicRightMul` commutes with the operator adjoint: $(R_a|_{L^2(N)})^* = R_{a^*}|_{L^2(N)}$. -/
@[simp] theorem cyclicRightMul_star (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) (a : N) :
    star (cyclicRightMul hΩ hNM a) = cyclicRightMul hΩ hNM (star a) := by
  ext1 ξ; apply ext_inner_left ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  change ⟪tracialRightMul hΩ ⟨a.val, hNM a.property⟩ η.val, ξ.val⟫_ℂ =
    ⟪η.val, tracialRightMul hΩ ⟨star a.val, hNM (star_mem a.property)⟩ ξ.val⟫_ℂ
  rw [show tracialRightMul hΩ ⟨star a.val, hNM (star_mem a.property)⟩ =
    star (tracialRightMul hΩ ⟨a.val, hNM a.property⟩) from
        (tracialRightMul_star hΩ ⟨a.val, hNM a.property⟩).symm,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- Positivity preservation of `cyclicCompression`. -/
theorem cyclicCompression_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) : 0 ≤ cyclicCompression N Ω T := by
  have heq : cyclicCompression N Ω T = (N.cyclicSubspace Ω).subtypeL.adjoint ∘L T ∘L
      (N.cyclicSubspace Ω).subtypeL := by
    rw [Submodule.adjoint_subtypeL]; rfl
  rw [heq, ContinuousLinearMap.nonneg_iff_isPositive]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).adjoint_conj
    (N.cyclicSubspace Ω).subtypeL

/-- Unitality of `cyclicCompression`. -/
@[simp] theorem cyclicCompression_one (N : VonNeumannAlgebra H) (Ω : H) :
    cyclicCompression N Ω 1 = 1 :=
  ContinuousLinearMap.ext fun ξ ↦ Subtype.ext (Submodule.starProjection_eq_self_iff.mpr ξ.property)

/-- Additivity of `cyclicCompression`. -/
theorem cyclicCompression_add (N : VonNeumannAlgebra H) (Ω : H) (T₁ T₂ : H →L[ℂ] H) :
    cyclicCompression N Ω (T₁ + T₂) = cyclicCompression N Ω T₁ + cyclicCompression N Ω T₂ :=
  ContinuousLinearMap.ext fun ξ ↦ Subtype.ext <| by
    change (N.cyclicSubspace Ω).starProjection ((T₁ + T₂) ξ.val) = _
    rw [add_apply, map_add]; rfl

/-- Scalar homogeneity of `cyclicCompression`. -/
theorem cyclicCompression_smul (N : VonNeumannAlgebra H) (Ω : H) (c : ℂ) (T : H →L[ℂ] H) :
    cyclicCompression N Ω (c • T) = c • cyclicCompression N Ω T :=
  ContinuousLinearMap.ext fun ξ ↦ Subtype.ext <| by
    change (N.cyclicSubspace Ω).starProjection ((c • T) ξ.val) = _
    rw [smul_apply, map_smul]; rfl

/-- Left $N$-bimodule equivariance of `cyclicCompression`. -/
theorem cyclicCompression_mul_left (N : VonNeumannAlgebra H) (Ω : H) (a : N) (T : H →L[ℂ] H) :
    cyclicCompression N Ω (a.val * T) = cyclicLeftMul Ω a * cyclicCompression N Ω T :=
  ContinuousLinearMap.ext fun ξ ↦ Subtype.ext <| by
    change (N.cyclicSubspace Ω).starProjection (a.val (T ξ.val)) =
      a.val ((N.cyclicSubspace Ω).starProjection (T ξ.val))
    have hc := DFunLike.congr_fun
      (mem_commutant_iff.mp (starProjection_cyclicSubspace_mem_commutant N Ω) a.val a.property)
          (T ξ.val)
    simpa only [mul_apply_eq_comp] using hc.symm

/-- Right $N$-bimodule equivariance of `cyclicCompression`. -/
theorem cyclicCompression_mul_right (N : VonNeumannAlgebra H) (Ω : H) (T : H →L[ℂ] H) (a : N) :
    cyclicCompression N Ω (T * a.val) = cyclicCompression N Ω T * cyclicLeftMul Ω a :=
  ContinuousLinearMap.ext fun _ ↦ Subtype.ext rfl

/-- Operator-norm contractivity of `cyclicCompression`: `‖cyclicCompression N Ω T‖ ≤ ‖T‖`. -/
theorem norm_cyclicCompression_le (N : VonNeumannAlgebra H) (Ω : H) (T : H →L[ℂ] H) :
    ‖cyclicCompression N Ω T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun ξ ↦ ?_
  change ‖(N.cyclicSubspace Ω).starProjection (T ξ.val)‖ ≤ ‖T‖ * ‖ξ‖
  have hproj (v : H) : ‖(N.cyclicSubspace Ω).starProjection v‖ ≤ ‖v‖ := by
    let p := (N.cyclicSubspace Ω).starProjection v
    have hidem : (N.cyclicSubspace Ω).starProjection p = p :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ v)
    have hinner : ⟪p, p⟫_ℂ = ⟪p, v⟫_ℂ := by
      have h := Submodule.inner_starProjection_left_eq_right (N.cyclicSubspace Ω) p v
      change ⟪(N.cyclicSubspace Ω).starProjection p, v⟫_ℂ = ⟪p, p⟫_ℂ at h
      rw [hidem] at h; exact h.symm
    have hsq : ‖p‖ ^ 2 ≤ ‖p‖ * ‖v‖ := by
      have hre : ‖p‖ ^ 2 = (⟪p, v⟫_ℂ).re := by
        have h1 := congrArg Complex.re (norm_sq_coe_eq_inner p)
        rw [Complex.ofReal_re, hinner] at h1; exact h1
      rw [hre]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm p v)
    by_cases hp : ‖p‖ = 0
    · rw [hp]; exact norm_nonneg v
    · exact le_of_mul_le_mul_left (by simpa [sq] using hsq)
        (lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp))
  exact (hproj (T ξ.val)).trans (T.le_opNorm ξ.val)

private lemma commute_of_comm_cyclicLeft_cyclicRight (hΩ : IsTracialCyclicVector M Ω)
    (hNM : N ≤ M) {A S : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω}
    (hA : ∀ a : N, A * cyclicLeftMul Ω a = cyclicLeftMul Ω a * A)
    (hS : ∀ a : N, S * cyclicRightMul hΩ hNM a = cyclicRightMul hΩ hNM a * S) :
    A * S = S * A := by
  have hJ_invol (ξ : N.cyclicSubspace Ω) : cycJ hΩ hNM (cycJ hΩ hNM ξ) = ξ :=
    Subtype.ext (tracialTomitaJ_invol hΩ ξ.val)
  have hJ_inner (u v : N.cyclicSubspace Ω) : ⟪u, cycJ hΩ hNM v⟫_ℂ = ⟪v, cycJ hΩ hNM u⟫_ℂ := by
    change ⟪u.val, tracialTomitaJ hΩ v.val⟫_ℂ = ⟪v.val, tracialTomitaJ hΩ u.val⟫_ℂ
    conv_lhs => rw [← tracialTomitaJ_invol hΩ u.val]
    exact inner_tracialTomitaJ hΩ _ _
  have hJ_comm (B : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω)
      (hB : ∀ a : N, B * cyclicLeftMul Ω a = cyclicLeftMul Ω a * B) :
      cycJ hΩ hNM (B (tracialCyclicVec N Ω)) = (star B) (tracialCyclicVec N Ω) :=
    eq_of_inner_cyclicSubspace_orbit fun a ↦ by
      have hja : cycJ hΩ hNM (cyclicLeftMul Ω a (tracialCyclicVec N Ω)) =
          cyclicLeftMul Ω (star a) (tracialCyclicVec N Ω) :=
        Subtype.ext (tracialTomitaJ_apply_orbit hΩ ⟨a.val, hNM a.property⟩)
      have hBa := congrArg (fun X : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω ↦
        X (tracialCyclicVec N Ω)) (hB a)
      simp only [mul_apply_eq_comp] at hBa
      rw [hJ_inner, hja, ← cyclicLeftMul_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, ← hBa, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
  have hdelta (B T : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω)
      (hB : ∀ a : N, B * cyclicLeftMul Ω a = cyclicLeftMul Ω a * B)
      (hT : ∀ a : N, T * cyclicRightMul hΩ hNM a = cyclicRightMul hΩ hNM a * T) :
      B (T (tracialCyclicVec N Ω)) = T (B (tracialCyclicVec N Ω)) := by
    let C : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω := LinearMap.mkContinuous
      { toFun := fun ξ ↦ cycJ hΩ hNM (T (cycJ hΩ hNM ξ))
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, map_smulₛₗ, starRingEnd_self_apply] }
      ‖T‖ fun ξ ↦ by
        change ‖cycJ hΩ hNM (T (cycJ hΩ hNM ξ))‖ ≤ ‖T‖ * ‖ξ‖
        rw [(cycJ hΩ hNM).norm_map]; exact (T.le_opNorm _).trans (by rw [(cycJ hΩ hNM).norm_map])
    have hC (a : N) : C * cyclicLeftMul Ω a = cyclicLeftMul Ω a * C :=
      ContinuousLinearMap.ext fun ξ ↦ by
        have ht := congrArg (fun X : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω ↦
          X (cycJ hΩ hNM ξ)) (hT (star a))
        simp only [mul_apply_eq_comp] at ht
        change cycJ hΩ hNM (T (cycJ hΩ hNM (cyclicLeftMul Ω a ξ))) =
          cyclicLeftMul Ω a (cycJ hΩ hNM (T (cycJ hΩ hNM ξ)))
        have h1 : cycJ hΩ hNM (cyclicLeftMul Ω a ξ) =
            cyclicRightMul hΩ hNM (star a) (cycJ hΩ hNM ξ) :=
          Subtype.ext <| by
            change tracialTomitaJ hΩ (a.val ξ.val) =
              tracialTomitaJ hΩ ((star (star a.val)) (tracialTomitaJ hΩ (tracialTomitaJ hΩ ξ.val)))
            rw [star_star, tracialTomitaJ_invol]
        rw [h1, ht]; apply Subtype.ext
        change tracialTomitaJ hΩ (tracialTomitaJ hΩ ((star (star a.val))
          (tracialTomitaJ hΩ (T (cycJ hΩ hNM ξ)).val))) =
            a.val (tracialTomitaJ hΩ (T (cycJ hΩ hNM ξ)).val)
        rw [tracialTomitaJ_invol, star_star]
    have hCstar (a : N) : star C * cyclicLeftMul Ω a = cyclicLeftMul Ω a * star C := by
      simpa [star_mul, cyclicLeftMul_star] using (congrArg star (hC (star a))).symm
    have hBstar (a : N) : star B * cyclicLeftMul Ω a = cyclicLeftMul Ω a * star B := by
      simpa [star_mul, cyclicLeftMul_star] using (congrArg star (hB (star a))).symm
    have hT_eq : T (tracialCyclicVec N Ω) = (star C) (tracialCyclicVec N Ω) := by
      have h := hJ_comm C hC
      have hCv : C (tracialCyclicVec N Ω) = cycJ hΩ hNM (T (tracialCyclicVec N Ω)) := by
        change cycJ hΩ hNM (T (cycJ hΩ hNM (tracialCyclicVec N Ω))) = _
        rw [show cycJ hΩ hNM (tracialCyclicVec N Ω) = tracialCyclicVec N Ω from
          Subtype.ext (tracialTomitaJ_self hΩ)]
      rwa [hCv, hJ_invol] at h
    have hTB :
        T (B (tracialCyclicVec N Ω)) =
          cycJ hΩ hNM (C ((star B) (tracialCyclicVec N Ω))) := by
      rw [← hJ_comm B hB]
      change T (B (tracialCyclicVec N Ω)) =
        cycJ hΩ hNM
          (cycJ hΩ hNM (T (cycJ hΩ hNM (cycJ hΩ hNM (B (tracialCyclicVec N Ω))))))
      rw [hJ_invol, hJ_invol]
    rw [hT_eq, hTB]; refine eq_of_inner_cyclicSubspace_orbit fun a ↦ ?_
    have hja : cycJ hΩ hNM (cyclicLeftMul Ω a (tracialCyclicVec N Ω)) =
        cyclicLeftMul Ω (star a) (tracialCyclicVec N Ω) :=
      Subtype.ext (tracialTomitaJ_apply_orbit hΩ ⟨a.val, hNM a.property⟩)
    have hc := congrArg (fun X : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω ↦
      X (tracialCyclicVec N Ω)) (hCstar (star a))
    have hb := congrArg (fun X : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω ↦
      X (tracialCyclicVec N Ω)) (hBstar a)
    simp only [mul_apply_eq_comp] at hc hb
    calc ⟪cyclicLeftMul Ω a (tracialCyclicVec N Ω),
            B ((star C) (tracialCyclicVec N Ω))⟫_ℂ
        = ⟪(star B) (cyclicLeftMul Ω a (tracialCyclicVec N Ω)),
            (star C) (tracialCyclicVec N Ω)⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left B _ _).symm
      _ = ⟪cyclicLeftMul Ω a ((star B) (tracialCyclicVec N Ω)),
            (star C) (tracialCyclicVec N Ω)⟫_ℂ := by rw [hb]
      _ = ⟪(star B) (tracialCyclicVec N Ω),
            cyclicLeftMul Ω (star a) ((star C) (tracialCyclicVec N Ω))⟫_ℂ := by
            rw [← cyclicLeftMul_star]
            exact (ContinuousLinearMap.adjoint_inner_right (cyclicLeftMul Ω a) _ _).symm
      _ = ⟪(star B) (tracialCyclicVec N Ω),
            (star C) (cyclicLeftMul Ω (star a) (tracialCyclicVec N Ω))⟫_ℂ := by
            rw [← hc]
      _ = ⟪C ((star B) (tracialCyclicVec N Ω)),
            cyclicLeftMul Ω (star a) (tracialCyclicVec N Ω)⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_right C _ _
      _ = ⟪cyclicLeftMul Ω a (tracialCyclicVec N Ω),
            cycJ hΩ hNM (C ((star B) (tracialCyclicVec N Ω)))⟫_ℂ := by
            rw [← hja]; exact (hJ_inner _ _).symm
  refine clm_eq_of_cyclicSubspace_orbit fun a ↦ ?_
  have hLR (b : N) :
      cyclicLeftMul Ω a * cyclicRightMul hΩ hNM b = cyclicRightMul hΩ hNM b * cyclicLeftMul Ω a :=
    ContinuousLinearMap.ext fun ξ ↦ Subtype.ext <| by
      change a.val (tracialRightMul hΩ ⟨b.val, hNM b.property⟩ ξ.val) =
        tracialRightMul hΩ ⟨b.val, hNM b.property⟩ (a.val ξ.val)
      have h := DFunLike.congr_fun
        (mem_commutant_iff.mp (tracialRightMul_mem_commutant hΩ ⟨b.val, hNM b.property⟩) a.val
            (hNM a.property)) ξ.val
      simpa only [mul_apply_eq_comp] using h
  have hd := hdelta A (S * cyclicLeftMul Ω a) hA fun b ↦ by
    rw [mul_assoc, hLR b, ← mul_assoc, hS b, mul_assoc]
  have hAa := congrArg (fun X : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω ↦
    X (tracialCyclicVec N Ω)) (hA a)
  simp only [mul_apply_eq_comp] at hd hAa ⊢; rw [hd, hAa]

/-- **Right-commutant lifting theorem:** every bounded operator $S$ on $L^2(N, \Omega)$ commuting
with all right multiplication operators $R_a|_{L^2(N, \Omega)}$ ($a \in N$) lifts to an element
$b \in N$ satisfying $\|b\| \le \|S\|$, $b|_{L^2(N, \Omega)} = S$, and $0 \le S \implies 0 \le b$.
-/
theorem exists_lift_of_comm_cyclicRightMul (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    (S : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω)
    (hS : ∀ a : N, S * cyclicRightMul hΩ hNM a = cyclicRightMul hΩ hNM a * S) :
    ∃ b : N, ‖b.val‖ ≤ ‖S‖ ∧ (∀ ξ : N.cyclicSubspace Ω, b.val ξ.val = (S ξ).val) ∧ (0 ≤ S →
        0 ≤ b.val) := by
  have hsqrt (T : H →L[ℂ] H) (hT : T ∈ N.commutant) :
      ∃ B : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω,
        B * S = S * B ∧ ∀ u v : N.cyclicSubspace Ω, ⟪T u.val, T v.val⟫_ℂ = ⟪B u, B v⟫_ℂ := by
    let A := cyclicCompression N Ω (star T * T)
    obtain ⟨B, hB_sa, hB_sq, hB_comm⟩ := exists_sqrt_of_nonneg
      (cyclicCompression_nonneg (N := N) (Ω := Ω) (star_mul_self_nonneg T))
    have hA_commL (a : N) : A * cyclicLeftMul Ω a = cyclicLeftMul Ω a * A :=
      ContinuousLinearMap.ext fun ξ ↦ Subtype.ext <| by
        change (N.cyclicSubspace Ω).starProjection ((star T * T) (a.val ξ.val)) =
          a.val ((N.cyclicSubspace Ω).starProjection ((star T * T) ξ.val))
        have h1 := DFunLike.congr_fun
          (mem_commutant_iff.mp (starProjection_cyclicSubspace_mem_commutant N Ω) a.val a.property)
          ((star T * T) ξ.val)
        have h2 := DFunLike.congr_fun (mem_commutant_iff.mp (mul_mem
            (star_mem hT) hT) a.val a.property) ξ.val
        simp only [mul_apply_eq_comp] at h1 h2 ⊢; rw [← h2, ← h1]
    refine ⟨B, hB_comm S (commute_of_comm_cyclicLeft_cyclicRight hΩ hNM hA_commL hS), fun u v ↦ ?_⟩
    calc ⟪T u.val, T v.val⟫_ℂ = ⟪u, A v⟫_ℂ := by
            change ⟪T u.val, T v.val⟫_ℂ =
              ⟪u.val, (N.cyclicSubspace Ω).starProjection ((star T * T) v.val)⟫_ℂ
            rw [← Submodule.inner_starProjection_left_eq_right,
              Submodule.starProjection_eq_self_iff.mpr u.property, inner_star_mul_apply]
      _ = ⟪u, (B * B) v⟫_ℂ := by rw [hB_sq]
      _ = ⟪B u, B v⟫_ℂ := by
            rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.star_eq_adjoint, hB_sa]
  have hbound : ∀ T ∈ N.commutant, ‖T (S (tracialCyclicVec N Ω)).val‖ ≤ ‖S‖ * ‖T Ω‖ := fun T hT ↦ by
    obtain ⟨B, hBS, hinner⟩ := hsqrt T hT
    have hBSv := congrArg (fun X : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω ↦
      X (tracialCyclicVec N Ω)) hBS
    simp only [mul_apply_eq_comp] at hBSv
    have hn1 : ‖T (S (tracialCyclicVec N Ω)).val‖ = ‖S (B (tracialCyclicVec N Ω))‖ := by
      have h1 : ‖T (S (tracialCyclicVec N Ω)).val‖ ^ 2 = ‖S (B (tracialCyclicVec N Ω))‖ ^ 2 :=
        Complex.ofReal_injective (by rw [norm_sq_coe_eq_inner, norm_sq_coe_eq_inner, hinner, hBSv])
      nlinarith [norm_nonneg (T (S (tracialCyclicVec N Ω)).val),
        norm_nonneg (S (B (tracialCyclicVec N Ω)))]
    have hn2 : ‖T Ω‖ = ‖B (tracialCyclicVec N Ω)‖ := by
      have h2 : ‖T Ω‖ ^ 2 = ‖B (tracialCyclicVec N Ω)‖ ^ 2 :=
        Complex.ofReal_injective (by
          rw [norm_sq_coe_eq_inner, norm_sq_coe_eq_inner]
          exact hinner (tracialCyclicVec N Ω) (tracialCyclicVec N Ω))
      nlinarith [norm_nonneg (T Ω), norm_nonneg (B (tracialCyclicVec N Ω))]
    rw [hn1, hn2]; exact S.le_opNorm _
  let e_map : N.commutant →ₗ[ℂ] H :=
    { toFun := fun T ↦ T.val Ω, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  let f_map : N.commutant →ₗ[ℂ] H :=
    { toFun := fun T ↦ T.val (S (tracialCyclicVec N Ω)).val,
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  have hdense : DenseRange e_map := fun x ↦ by
    have hsub : (M.commutant.cyclicSubspace Ω : Set H) ⊆ closure (Set.range e_map) := by
      rw [coe_cyclicSubspace]
      exact closure_mono fun v ⟨T, hT, hv⟩ ↦ ⟨⟨T, commutant_le_commutant hNM hT⟩, hv⟩
    exact hsub (by rw [hΩ.isCyclic_commutant]; trivial)
  let b_op : H →L[ℂ] H := f_map.extendOfNorm e_map
  have hb_norm : ‖b_op‖ ≤ ‖S‖ :=
    f_map.opNorm_extendOfNorm_le hdense (norm_nonneg S) fun R ↦ hbound R.val R.property
  have hb_T : ∀ T ∈ N.commutant, b_op (T Ω) = T (S (tracialCyclicVec N Ω)).val := fun T hT ↦
    LinearMap.extendOfNorm_eq hdense ⟨‖S‖, fun R ↦ hbound R.val R.property⟩ ⟨T, hT⟩
  have hb_mem : b_op ∈ N := by
    rw [← commutant_commutant N, mem_commutant_iff]; intro T hT; ext1 v
    exact closure_minimal (by
      rintro _ ⟨⟨R, hR⟩, rfl⟩; change T (b_op (R Ω)) = b_op (T (R Ω))
      rw [hb_T R hR, ← mul_apply_eq_comp, ← hb_T (T * R) (mul_mem hT hR), mul_apply_eq_comp])
      (isClosed_eq (T * b_op).continuous (b_op * T).continuous) (hdense v)
  have hb_sub : ∀ ξ : N.cyclicSubspace Ω, b_op ξ.val = (S ξ).val := by
    have heq : cyclicLeftMul Ω ⟨b_op, hb_mem⟩ = S :=
      clm_eq_of_cyclicSubspace_orbit fun a ↦ Subtype.ext <| by
        have h1 :
            (cyclicLeftMul Ω a (tracialCyclicVec N Ω)).val =
              tracialRightMul hΩ ⟨a.val, hNM a.property⟩ Ω := by
          change a.val Ω = tracialRightMul hΩ ⟨a.val, hNM a.property⟩ Ω
          simpa using (tracialRightMul_apply_orbit hΩ ⟨a.val, hNM a.property⟩ (1 : M)).symm
        have hRa : tracialRightMul hΩ ⟨a.val, hNM a.property⟩ ∈ N.commutant :=
          commutant_le_commutant hNM (tracialRightMul_mem_commutant hΩ ⟨a.val, hNM a.property⟩)
        change b_op (cyclicLeftMul Ω a (tracialCyclicVec N Ω)).val =
          (S (cyclicLeftMul Ω a (tracialCyclicVec N Ω))).val
        rw [h1, hb_T _ hRa,
          show cyclicLeftMul Ω a (tracialCyclicVec N Ω) =
              cyclicRightMul hΩ hNM a (tracialCyclicVec N Ω) from
            Subtype.ext h1]
        have hSa := congrArg (fun X : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω ↦
          X (tracialCyclicVec N Ω)) (hS a)
        change (cyclicRightMul hΩ hNM a (S (tracialCyclicVec N Ω))).val =
          (S (cyclicRightMul hΩ hNM a (tracialCyclicVec N Ω))).val
        simpa only [mul_apply_eq_comp] using congrArg Subtype.val hSa.symm
    intro ξ; exact congrArg Subtype.val (DFunLike.congr_fun heq ξ)
  refine ⟨⟨b_op, hb_mem⟩, hb_norm, hb_sub, fun hSpos ↦ ?_⟩
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  have hb_sa : star b_op = b_op := by
    have hst : cyclicLeftMul Ω (star (⟨b_op, hb_mem⟩ : N)) = S := by
      rw [← cyclicLeftMul_star,
        show cyclicLeftMul Ω ⟨b_op, hb_mem⟩ = S by ext1 η; exact Subtype.ext (hb_sub η)]
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hSpos).isSelfAdjoint
    have hdiff : (star b_op - b_op) Ω = 0 := by
      have hv : (star b_op) Ω = (S (tracialCyclicVec N Ω)).val :=
        congrArg Subtype.val (DFunLike.congr_fun hst (tracialCyclicVec N Ω))
      rw [sub_apply, hv]; change (S (tracialCyclicVec N Ω)).val -
          b_op (tracialCyclicVec N Ω).val = 0
      rw [hb_sub (tracialCyclicVec N Ω), sub_self]
    exact sub_eq_zero.mp (hΩ.isSeparatingVector (hNM (sub_mem (star_mem hb_mem) hb_mem)) hdiff)
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hb_sa, fun v ↦ ?_⟩
  have hcl : IsClosed {w : H | 0 ≤ ⟪b_op w, w⟫_ℂ} :=
    isClosed_le continuous_const (b_op.continuous.inner continuous_id)
  refine closure_minimal (t := {w : H | 0 ≤ ⟪b_op w, w⟫_ℂ}) ?_ hcl (hdense v)
  rintro _ ⟨⟨T, hT⟩, rfl⟩; change 0 ≤ ⟪b_op (T Ω), T Ω⟫_ℂ; rw [hb_T T hT]
  obtain ⟨B, hBS, hinner⟩ := hsqrt T hT
  have hBSv := congrArg (fun X : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω ↦
    X (tracialCyclicVec N Ω)) hBS
  simp only [mul_apply_eq_comp] at hBSv
  rw [show ⟪T (S (tracialCyclicVec N Ω)).val, T Ω⟫_ℂ =
        ⟪B (S (tracialCyclicVec N Ω)), B (tracialCyclicVec N Ω)⟫_ℂ from
      hinner (S (tracialCyclicVec N Ω)) (tracialCyclicVec N Ω), hBSv]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hSpos).inner_nonneg_left _

private lemma cyclicCompression_comm_cyclicRightMul (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    (x : M) (a : N) :
    cyclicCompression N Ω x.val * cyclicRightMul hΩ hNM a =
      cyclicRightMul hΩ hNM a * cyclicCompression N Ω x.val := by
  have hProj : (N.cyclicSubspace Ω).starProjection * tracialRightMul hΩ ⟨a.val, hNM a.property⟩ =
      tracialRightMul hΩ ⟨a.val, hNM a.property⟩ * (N.cyclicSubspace Ω).starProjection :=
    starProjection_comm_of_inv (fun _ hξ ↦ rightMul_mem_cyc hΩ hNM hξ)
      (fun _ hξ ↦ by rw [tracialRightMul_star]; exact rightMul_mem_cyc hΩ hNM (a := star a) hξ)
  ext1 ξ; apply Subtype.ext
  have h1 := DFunLike.congr_fun
    (mem_commutant_iff.mp
        (tracialRightMul_mem_commutant hΩ ⟨a.val, hNM a.property⟩) x.val x.property) ξ.val
  have h2 := DFunLike.congr_fun hProj (x.val ξ.val)
  change (N.cyclicSubspace Ω).starProjection (x.val
      (tracialRightMul hΩ ⟨a.val, hNM a.property⟩ ξ.val)) =
    tracialRightMul hΩ ⟨a.val, hNM a.property⟩ ((N.cyclicSubspace Ω).starProjection (x.val ξ.val))
  simp only [mul_apply_eq_comp] at h1 h2; rw [h1, h2]

/-- The unique normal trace-preserving conditional expectation $\mathbb{E}_N : M \to N$ onto
any von Neumann subalgebra $N \le M$ for a tracial cyclic vector $(M, \Omega)$. -/
noncomputable def tracialCondExp (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) : M →ₚ[ℂ] N :=
  let liftVal (x : M) : N :=
    (exists_lift_of_comm_cyclicRightMul hΩ hNM (cyclicCompression N Ω x.val)
      (cyclicCompression_comm_cyclicRightMul hΩ hNM x)).choose
  have hspec (x : M) :=
    (exists_lift_of_comm_cyclicRightMul hΩ hNM (cyclicCompression N Ω x.val)
      (cyclicCompression_comm_cyclicRightMul hΩ hNM x)).choose_spec
  have huniq {b c : N} (hbc : b.val Ω = c.val Ω) : b = c := Subtype.ext <|
    sub_eq_zero.mp (hΩ.isSeparatingVector (hNM (sub_mem b.property c.property))
      (by rw [sub_apply, hbc, sub_self]))
  have hvec (x : M) : (liftVal x).val Ω = (N.cyclicSubspace Ω).starProjection (x.val Ω) :=
    (hspec x).2.1 (tracialCyclicVec N Ω)
  PositiveLinearMap.mk₀
    { toFun := liftVal
      map_add' := fun x y ↦ huniq (by
        rw [hvec (x + y), show (liftVal x + liftVal y).val =
            (liftVal x).val + (liftVal y).val from rfl,
          add_apply, hvec x, hvec y, show (x + y).val = x.val + y.val from rfl, add_apply, map_add])
      map_smul' := fun c x ↦ huniq (by
        rw [hvec (c • x), RingHom.id_apply, show (c • liftVal x).val = c • (liftVal x).val from rfl,
          smul_apply, hvec x, show (c • x).val = c • x.val from rfl, smul_apply, map_smul]) }
    (fun x hx ↦ (hspec x).2.2 (cyclicCompression_nonneg hx))

/-- Action of `tracialCondExp` on all of $L^2(N, \Omega)$. -/
theorem tracialCondExp_apply_cyclicSubspace (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) (x : M)
    {ξ : H} (hξ : ξ ∈ N.cyclicSubspace Ω) :
    (tracialCondExp hΩ hNM x).val ξ = (N.cyclicSubspace Ω).starProjection (x.val ξ) :=
  (exists_lift_of_comm_cyclicRightMul hΩ hNM (cyclicCompression N Ω x.val)
    (cyclicCompression_comm_cyclicRightMul hΩ hNM x)).choose_spec.2.1 ⟨ξ, hξ⟩

/-- Action of `tracialCondExp` on the cyclic vector $\Omega$. -/
theorem tracialCondExp_apply_vec (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) (x : M) :
    (tracialCondExp hΩ hNM x).val Ω = (N.cyclicSubspace Ω).starProjection (x.val Ω) :=
  tracialCondExp_apply_cyclicSubspace hΩ hNM x (self_mem_cyclicSubspace N Ω)

/-- Operator-norm contractivity of `tracialCondExp`: `‖(tracialCondExp hΩ hNM x).1‖ ≤ ‖x.1‖`. -/
theorem norm_tracialCondExp_le (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) (x : M) :
    ‖(tracialCondExp hΩ hNM x).val‖ ≤ ‖x.val‖ :=
  ((exists_lift_of_comm_cyclicRightMul hΩ hNM (cyclicCompression N Ω x.val)
    (cyclicCompression_comm_cyclicRightMul hΩ hNM x)).choose_spec.1).trans
      (norm_cyclicCompression_le N Ω x.val)

/-- Unitality of `tracialCondExp`. -/
@[simp] theorem tracialCondExp_one (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) :
    tracialCondExp hΩ hNM 1 = 1 :=
  Subtype.ext <| sub_eq_zero.mp <| hΩ.isSeparatingVector
    (hNM (sub_mem (tracialCondExp hΩ hNM 1).property (one_mem N))) <| by
    rw [sub_apply, tracialCondExp_apply_vec]
    exact sub_eq_zero.mpr (Submodule.starProjection_eq_self_iff.mpr (self_mem_cyclicSubspace N Ω))

/-- Left $N$-bimodule property of `tracialCondExp`. -/
theorem tracialCondExp_mul_left (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) (a : N) (x : M) :
    tracialCondExp hΩ hNM (inclusion hNM a * x) = a * tracialCondExp hΩ hNM x :=
  Subtype.ext <| sub_eq_zero.mp <| hΩ.isSeparatingVector
    (hNM (sub_mem (tracialCondExp hΩ hNM _).property (mul_mem a.property
        (tracialCondExp hΩ hNM x).property))) <| by
    rw [sub_apply, tracialCondExp_apply_vec]
    change (N.cyclicSubspace Ω).starProjection ((a.val * x.val) Ω) -
      (a.val * (tracialCondExp hΩ hNM x).val) Ω = 0
    rw [mul_apply_eq_comp, mul_apply_eq_comp, tracialCondExp_apply_vec]
    have hc := DFunLike.congr_fun
      (mem_commutant_iff.mp (starProjection_cyclicSubspace_mem_commutant N Ω) a.val a.property)
          (x.val Ω)
    simp only [mul_apply_eq_comp] at hc; rw [← hc, sub_self]

/-- Right $N$-bimodule property of `tracialCondExp`. -/
theorem tracialCondExp_mul_right (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) (x : M) (a : N) :
    tracialCondExp hΩ hNM (x * inclusion hNM a) = tracialCondExp hΩ hNM x * a :=
  Subtype.ext <| sub_eq_zero.mp <| hΩ.isSeparatingVector
    (hNM (sub_mem (tracialCondExp hΩ hNM _).property (mul_mem
        (tracialCondExp hΩ hNM x).property a.property))) <| by
    rw [sub_apply, tracialCondExp_apply_vec]
    change (N.cyclicSubspace Ω).starProjection ((x.val * a.val) Ω) -
      ((tracialCondExp hΩ hNM x).val * a.val) Ω = 0
    rw [mul_apply_eq_comp, mul_apply_eq_comp,
      tracialCondExp_apply_cyclicSubspace hΩ hNM x
          (apply_mem_cyclicSubspace a.property Ω), sub_self]

/-- Trace preservation of `tracialCondExp`: `vectorTrace M Ω (E_N x) = vectorTrace M Ω x`. -/
theorem vectorTrace_tracialCondExp (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) (x : M) :
    vectorTrace M Ω (inclusion hNM (tracialCondExp hΩ hNM x)) = vectorTrace M Ω x := by
  rw [vectorTrace_apply, vectorTrace_apply]
  change ⟪Ω, (tracialCondExp hΩ hNM x).val Ω⟫_ℂ = ⟪Ω, x.val Ω⟫_ℂ
  rw [tracialCondExp_apply_vec, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (self_mem_cyclicSubspace N Ω)]

/-- `tracialCondExp` restricts to the identity on `N`. -/
@[simp] theorem tracialCondExp_self (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) (a : N) :
    tracialCondExp hΩ hNM (inclusion hNM a) = a := by
  simpa using tracialCondExp_mul_left hΩ hNM a 1

/-- `tracialCondExp` is star-preserving: $\mathbb{E}_N(x^*) = \mathbb{E}_N(x)^*$. -/
@[simp] theorem tracialCondExp_star (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) (x : M) :
    tracialCondExp hΩ hNM (star x) = star (tracialCondExp hΩ hNM x) := by
  refine Subtype.ext <| sub_eq_zero.mp <| hΩ.isSeparatingVector
    (hNM (sub_mem (tracialCondExp hΩ hNM (star x)).property (star_mem
        (tracialCondExp hΩ hNM x).property))) ?_
  rw [sub_apply, tracialCondExp_apply_vec]
  change (N.cyclicSubspace Ω).starProjection ((star x.val) Ω) -
    (star (tracialCondExp hΩ hNM x).val) Ω = 0
  let u := (N.cyclicSubspace Ω).starProjection (x.val Ω)
  have hu_mem : u ∈ N.cyclicSubspace Ω :=
    Submodule.starProjection_apply_mem (N.cyclicSubspace Ω) (x.val Ω)
  have hstar_E : (star (tracialCondExp hΩ hNM x).val) Ω = tracialTomitaJ hΩ u := by
    rw [← tracialTomitaJ_apply_orbit hΩ ⟨(tracialCondExp hΩ hNM x).val,
      hNM (tracialCondExp hΩ hNM x).property⟩, tracialCondExp_apply_vec]
  rw [hstar_E, ← tracialTomitaJ_apply_orbit hΩ x]
  let ξ := (N.cyclicSubspace Ω).starProjection (tracialTomitaJ hΩ (x.val Ω)) - tracialTomitaJ hΩ u
  have hξ_mem : ξ ∈ N.cyclicSubspace Ω :=
    sub_mem (Submodule.starProjection_apply_mem _ _) (tomitaJ_mem_cyc hΩ hNM hu_mem)
  have hJξ_mem : tracialTomitaJ hΩ ξ ∈ N.cyclicSubspace Ω := tomitaJ_mem_cyc hΩ hNM hξ_mem
  refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
  change ⟪ξ, (N.cyclicSubspace Ω).starProjection (tracialTomitaJ hΩ (x.val Ω)) -
    tracialTomitaJ hΩ u⟫_ℂ = 0
  rw [inner_sub_right, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hξ_mem]
  have h1 : ⟪ξ, tracialTomitaJ hΩ (x.val Ω)⟫_ℂ = ⟪x.val Ω, tracialTomitaJ hΩ ξ⟫_ℂ := by
    conv_lhs => rw [← tracialTomitaJ_invol hΩ ξ]
    exact inner_tracialTomitaJ hΩ (tracialTomitaJ hΩ ξ) (x.val Ω)
  have h2 : ⟪ξ, tracialTomitaJ hΩ u⟫_ℂ = ⟪u, tracialTomitaJ hΩ ξ⟫_ℂ := by
    conv_lhs => rw [← tracialTomitaJ_invol hΩ ξ]
    exact inner_tracialTomitaJ hΩ (tracialTomitaJ hΩ ξ) u
  rw [h1, h2]
  change ⟪x.val Ω, tracialTomitaJ hΩ ξ⟫_ℂ -
    ⟪(N.cyclicSubspace Ω).starProjection (x.val Ω), tracialTomitaJ hΩ ξ⟫_ℂ = 0
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hJξ_mem, sub_self]

end CyclicSubspaceAndCondExp

/-! ### Section 3: Haagerup–Winsløw Conditional Expectation Continuity -/

section CondExpContinuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma tendsto_sot_of_norm_bdd_of_tendsto_orbit {M : VonNeumannAlgebra H} {Ω : H}
    (hΩ : IsTracialCyclicVector M Ω) {b : ℕ → M} {y : M} {C : ℝ}
    (hb_norm : ∀ n, ‖(b n).val‖ ≤ C)
    (hb_orb : Tendsto (fun n ↦ (b n).val Ω) atTop (𝓝 (y.val Ω))) :
    Tendsto (fun n ↦ toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (b n).val) atTop
      (𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H y.val)) := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr fun ξ ↦ ?_
  change Tendsto (fun n ↦ (b n).val ξ) atTop (𝓝 (y.val ξ))
  have hcomm_orb (T : M.commutant) :
      Tendsto (fun n ↦ (b n).val (T.val Ω)) atTop (𝓝 (y.val (T.val Ω))) := by
    have hbn : (fun n ↦ (b n).val (T.val Ω)) = (fun n ↦ T.val ((b n).val Ω)) := funext fun n ↦ by
      have h := DFunLike.congr_fun (mem_commutant_iff.mp T.property (b n).val (b n).property) Ω
      simpa only [mul_apply_eq_comp] using h
    have hy : y.val (T.val Ω) = T.val (y.val Ω) := by
      have h := DFunLike.congr_fun (mem_commutant_iff.mp T.property y.val y.property) Ω
      simpa only [mul_apply_eq_comp] using h
    rw [hbn, hy]
    exact (T.val.continuous.tendsto (y.val Ω)).comp hb_orb
  let R : ℝ := max C ‖y.val‖ + 1
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg y.val) (by linarith [le_max_right C ‖y.val‖])
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, hT_ball, T, rfl⟩ := hΩ.isCyclic_commutant.denseRange_orbit.inter_open_nonempty
    (Metric.ball ξ (ε / (3 * R))) Metric.isOpen_ball ⟨ξ, Metric.mem_ball_self (by positivity)⟩
  have hT_dist : ‖T.val Ω - ξ‖ < ε / (3 * R) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hT_ball
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hcomm_orb T) (ε / 3) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hdecomp : (b n).val ξ - y.val ξ =
      (b n).val (ξ - T.val Ω) + ((b n).val (T.val Ω) - y.val (T.val Ω)) + y.val (T.val Ω - ξ) := by
    simp only [map_sub]; abel
  have hbR : ‖(b n).val‖ ≤ R := (hb_norm n).trans (by linarith [le_max_left C ‖y.val‖])
  have hyR : ‖y.val‖ ≤ R := by linarith [le_max_right C ‖y.val‖]
  have h1 : ‖(b n).val (ξ - T.val Ω)‖ < ε / 3 := by
    calc ‖(b n).val (ξ - T.val Ω)‖ ≤ R * ‖ξ - T.val Ω‖ := (b n).val.le_of_opNorm_le hbR _
      _ = R * ‖T.val Ω - ξ‖ := by rw [norm_sub_rev]
      _ < R * (ε / (3 * R)) := mul_lt_mul_of_pos_left hT_dist hR_pos
      _ = ε / 3 := by field_simp
  have h2 : ‖(b n).val (T.val Ω) - y.val (T.val Ω)‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN₀ n hn
  have h3 : ‖y.val (T.val Ω - ξ)‖ < ε / 3 := by
    calc ‖y.val (T.val Ω - ξ)‖ ≤ R * ‖T.val Ω - ξ‖ := y.val.le_of_opNorm_le hyR _
      _ < R * (ε / (3 * R)) := mul_lt_mul_of_pos_left hT_dist hR_pos
      _ = ε / 3 := by field_simp
  rw [hdecomp]
  linarith [norm_add_le ((b n).val (ξ - T.val Ω) + ((b n).val (T.val Ω) - y.val (T.val Ω)))
    (y.val (T.val Ω - ξ)), norm_add_le ((b n).val (ξ - T.val Ω)) ((b n).val (T.val Ω) -
        y.val (T.val Ω))]

private lemma exists_wot_subseq_of_norm_le [TopologicalSpace.SeparableSpace H]
    {A : ℕ → H →L[ℂ] H} {R : ℝ} (hA : ∀ k, ‖A k‖ ≤ R) :
    ∃ (z : H →L[ℂ] H) (ψ : ℕ → ℕ), ‖z‖ ≤ R ∧ StrictMono ψ ∧
      Tendsto (fun k ↦ ofCLM (A (ψ k))) atTop (𝓝 (ofCLM z)) := by
  let S : Set (H →WOT[ℂ] H) := ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) R
  have hS_comp : IsCompact S := ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall 0 R
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  obtain ⟨ξ, hξ⟩ := TopologicalSpace.exists_dense_seq H
  let φ : S → (ℕ × ℕ → ℂ) := fun B p ↦ ⟪ξ p.1, B.val (ξ p.2)⟫_ℂ
  have hφ_cont : Continuous φ := continuous_pi fun p ↦
    (ContinuousLinearMapWOT.continuous_inner_apply continuous_id (ξ p.2) (ξ p.1)).comp
      continuous_subtypeVal
  have hφ_inj : Injective φ := fun B₁ B₂ h12 ↦ by
    apply Subtype.ext
    rw [← ContinuousLinearMapWOT.ofCLM_toCLM B₁.val, ← ContinuousLinearMapWOT.ofCLM_toCLM B₂.val]
    congr 1
    have hdense (n : ℕ) (v : H) : ⟪ξ n, B₁.val.toCLM v⟫_ℂ = ⟪ξ n, B₂.val.toCLM v⟫_ℂ :=
      congrFun (hξ.equalizer
        (g := fun w : H ↦ ⟪ξ n, B₁.val.toCLM w⟫_ℂ) (h := fun w : H ↦ ⟪ξ n, B₂.val.toCLM w⟫_ℂ)
        (continuous_const.inner B₁.val.toCLM.continuous)
        (continuous_const.inner B₂.val.toCLM.continuous)
        (funext fun m ↦ congrFun h12 (n, m))) v
    ext1 v
    exact ext_inner_left ℂ fun u ↦ congrFun (hξ.equalizer
      (g := fun w : H ↦ ⟪w, B₁.val.toCLM v⟫_ℂ) (h := fun w : H ↦ ⟪w, B₂.val.toCLM v⟫_ℂ)
      (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
      (funext fun n ↦ hdense n v)) u
  have _ : SecondCountableTopology S :=
    (hφ_cont.isClosedEmbedding hφ_inj).isInducing.secondCountableTopology
  have hmem (k : ℕ) : ofCLM (A k) ∈ S :=
    ⟨A k, by simpa [Metric.mem_closedBall, dist_zero_right] using hA k, rfl⟩
  obtain ⟨b, -, ψ, hψ, hlim⟩ :=
    isCompact_univ.isSeqCompact (fun k ↦ mem_univ (⟨ofCLM (A k), hmem k⟩ : S))
  obtain ⟨z, hzR, hz_eq⟩ := b.property
  rw [Metric.mem_closedBall, dist_zero_right] at hzR
  refine ⟨z, ψ, hzR, hψ, ?_⟩
  have hlim' := (continuous_subtypeVal.tendsto b).comp hlim
  rwa [← hz_eq] at hlim'

/-- **Haagerup–Winsløw Conditional Expectation Continuity:** on a separable complex Hilbert space
`H`, if $(M, \Omega)$ has a tracial cyclic vector and $N_n \to N_0$ in `EffrosMarechal H` with
$N_n \le M$ and $N_0 \le M$, then $\mathbb{E}_{N_n}(x) \to \mathbb{E}_{N_0}(x)$ in the strong-$*$
topology for every $x \in M$. -/
theorem tendsto_sotStar_tracialCondExp_of_tendsto [TopologicalSpace.SeparableSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} (hΩ : IsTracialCyclicVector M Ω)
    {N : ℕ → VonNeumannAlgebra H} (hN : ∀ n, N n ≤ M)
    {N₀ : VonNeumannAlgebra H} (hN₀ : N₀ ≤ M)
    (hlim : Tendsto (fun n ↦ EffrosMarechal.ofVNA (N n)) atTop (𝓝 (EffrosMarechal.ofVNA N₀)))
    (x : M) :
    Tendsto (fun n ↦ sotStarMap (tracialCondExp hΩ (hN n) x).val) atTop
      (𝓝 (sotStarMap (tracialCondExp hΩ hN₀ x).val)) := by
  have horb_conv (u : M) :
      Tendsto (fun n ↦ (tracialCondExp hΩ (hN n) u).val Ω) atTop
        (𝓝 ((tracialCondExp hΩ hN₀ u).val Ω)) := by
    let e : ℕ → H →L[ℂ] H := fun n ↦ (tracialCondExp hΩ (hN n) u).val
    let e₀ : H →L[ℂ] H := (tracialCondExp hΩ hN₀ u).val
    change Tendsto (fun n ↦ e n Ω) atTop (𝓝 (e₀ Ω))
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq_raw⟩ := hnot
    have hfreq : ∃ᶠ n in atTop, ε ≤ ‖e n Ω - e₀ Ω‖ :=
      Filter.frequently_atTop.mpr fun N₁ ↦ by
        obtain ⟨n, hn, hdist⟩ := hfreq_raw N₁
        exact ⟨n, hn, by simpa [dist_eq_norm] using hdist⟩
    obtain ⟨φ, hφ, hφ_ge⟩ := Filter.extraction_of_frequently_atTop hfreq
    obtain ⟨z, ψ, -, hψ, hz_wot⟩ :=
      exists_wot_subseq_of_norm_le (A := fun k ↦ e (φ k)) (R := ‖u.val‖)
        (fun k ↦ norm_tracialCondExp_le hΩ (hN (φ k)) u)
    let σ : ℕ → ℕ := φ ∘ ψ
    have hσ : StrictMono σ := hφ.comp hψ
    have hz_mem : z ∈ N₀ := by
      have hz_ls : z ∈ wotLimSup (fun n ↦ (N n : Set (H →L[ℂ] H))) :=
        mem_wotLimSup_of_tendsto_subnet hσ.tendsto_atTop
          (fun k ↦ (tracialCondExp hΩ (hN (σ k)) u).property)
          (fun k ↦ norm_tracialCondExp_le hΩ (hN (σ k)) u) hz_wot
      rw [← SetLike.mem_coe, (EffrosMarechal.tendsto_atTop_iff_isEffrosMarechalLimit.mp hlim).2]
      exact Set.subset_centralizer_centralizer hz_ls
    have hz_eq_e₀ : z Ω = e₀ Ω := by
      have hsub : (⟨z Ω, apply_mem_cyclicSubspace hz_mem Ω⟩ : N₀.cyclicSubspace Ω) =
          ⟨e₀ Ω, apply_mem_cyclicSubspace (tracialCondExp hΩ hN₀ u).property Ω⟩ :=
        eq_of_inner_cyclicSubspace_orbit fun w ↦ by
          change ⟪w.val Ω, z Ω⟫_ℂ = ⟪w.val Ω, e₀ Ω⟫_ℂ
          obtain ⟨w_seq, hw_mem, hw_lim⟩ :=
            EffrosMarechal.exists_norm_le_tendsto_sotStar_of_tendsto hlim w.property
          rw [tendsto_sotStarMap_iff] at hw_lim
          have hw_orb : Tendsto (fun k ↦ w_seq (σ k) Ω) atTop (𝓝 (w.val Ω)) :=
            (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hw_lim.1 Ω).comp
              hσ.tendsto_atTop
          have hlhs : Tendsto (fun k ↦ ⟪w_seq (σ k) Ω, e (σ k) Ω⟫_ℂ) atTop
              (𝓝 ⟪w.val Ω, z Ω⟫_ℂ) := by
            have hdiff : Tendsto (fun k ↦ ⟪w_seq (σ k) Ω - w.val Ω, e (σ k) Ω⟫_ℂ) atTop (𝓝 0) :=
              squeeze_zero_norm (fun k ↦ by
                calc ‖⟪w_seq (σ k) Ω - w.val Ω, e (σ k) Ω⟫_ℂ‖
                    ≤ ‖w_seq (σ k) Ω - w.val Ω‖ * ‖e (σ k) Ω‖ := norm_inner_le_norm _ _
                  _ ≤ ‖w_seq (σ k) Ω - w.val Ω‖ * ‖u.val‖ := by
                      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                      calc ‖e (σ k) Ω‖ ≤ ‖e (σ k)‖ * ‖Ω‖ := (e (σ k)).le_opNorm Ω
                        _ ≤ ‖u.val‖ * 1 := mul_le_mul (norm_tracialCondExp_le hΩ (hN (σ k)) u)
                            hΩ.norm_eq_one.le (norm_nonneg _) (norm_nonneg _)
                        _ = ‖u.val‖ := mul_one _)
                (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hw_orb).mul_const ‖u.val‖)
            have hwot_w : Tendsto (fun k ↦ ⟪w.val Ω, e (σ k) Ω⟫_ℂ) atTop (𝓝 ⟪w.val Ω, z Ω⟫_ℂ) :=
              ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hz_wot Ω (w.val Ω)
            simpa only [inner_sub_left, sub_add_cancel, zero_add] using hdiff.add hwot_w
          have hrhs : Tendsto (fun k ↦ ⟪w_seq (σ k) Ω, e (σ k) Ω⟫_ℂ) atTop
              (𝓝 ⟪w.val Ω, e₀ Ω⟫_ℂ) := by
            have hid : (fun k ↦ ⟪w_seq (σ k) Ω, e (σ k) Ω⟫_ℂ) =
                (fun k ↦ ⟪w_seq (σ k) Ω, u.val Ω⟫_ℂ) := funext fun k ↦ by
              change ⟪w_seq (σ k) Ω, (tracialCondExp hΩ (hN (σ k)) u).val Ω⟫_ℂ = _
              rw [tracialCondExp_apply_vec, ← Submodule.inner_starProjection_left_eq_right,
                Submodule.starProjection_eq_self_iff.mpr
                  (apply_mem_cyclicSubspace (hw_mem (σ k)).1 Ω)]
            have hid0 : ⟪w.val Ω, u.val Ω⟫_ℂ = ⟪w.val Ω, e₀ Ω⟫_ℂ := by
              change ⟪w.val Ω, u.val Ω⟫_ℂ = ⟪w.val Ω, (tracialCondExp hΩ hN₀ u).val Ω⟫_ℂ
              rw [tracialCondExp_apply_vec, ← Submodule.inner_starProjection_left_eq_right,
                Submodule.starProjection_eq_self_iff.mpr (apply_mem_cyclicSubspace w.property Ω)]
            rw [hid, ← hid0]
            exact hw_orb.inner (tendsto_const_nhds (x := u.val Ω))
          exact tendsto_nhds_unique hlhs hrhs
      exact congrArg Subtype.val hsub
    have hproj_sq {Q : VonNeumannAlgebra H} (hQM : Q ≤ M) :
        ‖(tracialCondExp hΩ hQM u).val Ω‖ ^ 2 =
          (⟪u.val Ω, (tracialCondExp hΩ hQM u).val Ω⟫_ℂ).re := by
      have hid : ⟪(tracialCondExp hΩ hQM u).val Ω, (tracialCondExp hΩ hQM u).val Ω⟫_ℂ =
          ⟪u.val Ω, (tracialCondExp hΩ hQM u).val Ω⟫_ℂ := by
        rw [tracialCondExp_apply_vec, Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr
            (Submodule.starProjection_apply_mem (Q.cyclicSubspace Ω) (u.val Ω))]
      have hre := congrArg Complex.re (norm_sq_coe_eq_inner ((tracialCondExp hΩ hQM u).val Ω))
      rw [Complex.ofReal_re, hid] at hre; exact hre
    have hnorm_sub_sq (v w : H) :
        ‖v - w‖ ^ 2 = ‖v‖ ^ 2 - 2 * (⟪w, v⟫_ℂ).re + ‖w‖ ^ 2 := by
      have hre := congrArg Complex.re (norm_sq_coe_eq_inner (v - w))
      have hvw : (⟪v, w⟫_ℂ).re = (⟪w, v⟫_ℂ).re := by
        rw [← inner_conj_symm w v, Complex.conj_re]
      have hvv := congrArg Complex.re (norm_sq_coe_eq_inner v)
      have hww := congrArg Complex.re (norm_sq_coe_eq_inner w)
      rw [Complex.ofReal_re] at hre hvv hww
      rw [hre, inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [Complex.sub_re, hvw, ← hvv, ← hww]; ring
    have ht1 : Tendsto (fun k ↦ ‖e (σ k) Ω‖ ^ 2) atTop (𝓝 (‖e₀ Ω‖ ^ 2)) := by
      have hwot_u : Tendsto (fun k ↦ ⟪u.val Ω, e (σ k) Ω⟫_ℂ) atTop (𝓝 ⟪u.val Ω, z Ω⟫_ℂ) :=
        ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hz_wot Ω (u.val Ω)
      rw [hz_eq_e₀] at hwot_u
      have hre := Complex.continuous_re.continuousAt.tendsto.comp hwot_u
      have ht1' :
          Tendsto (fun k ↦ (⟪u.val Ω, e (σ k) Ω⟫_ℂ).re) atTop (𝓝 (⟪u.val Ω, e₀ Ω⟫_ℂ).re) := hre
      have hl : (fun k ↦ ‖e (σ k) Ω‖ ^ 2) = (fun k ↦ (⟪u.val Ω, e (σ k) Ω⟫_ℂ).re) :=
        funext fun k ↦ hproj_sq (hN (σ k))
      have hr : ‖e₀ Ω‖ ^ 2 = (⟪u.val Ω, e₀ Ω⟫_ℂ).re := hproj_sq hN₀
      rw [hl, hr]; exact ht1'
    have ht2 : Tendsto (fun k ↦ (⟪e₀ Ω, e (σ k) Ω⟫_ℂ).re) atTop (𝓝 (‖e₀ Ω‖ ^ 2)) := by
      have hwot_e : Tendsto (fun k ↦ ⟪e₀ Ω, e (σ k) Ω⟫_ℂ) atTop (𝓝 ⟪e₀ Ω, z Ω⟫_ℂ) :=
        ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hz_wot Ω (e₀ Ω)
      rw [hz_eq_e₀, ← norm_sq_coe_eq_inner (e₀ Ω)] at hwot_e
      simpa only [Function.comp_def, Complex.ofReal_re] using
        Complex.continuous_re.continuousAt.tendsto.comp hwot_e
    have ht_diff : Tendsto (fun k ↦ ‖e (σ k) Ω - e₀ Ω‖ ^ 2) atTop (𝓝 0) := by
      have hlin := (ht1.sub (ht2.const_mul 2)).add (tendsto_const_nhds (x := ‖e₀ Ω‖ ^ 2))
      have hzero : ‖e₀ Ω‖ ^ 2 - 2 * ‖e₀ Ω‖ ^ 2 + ‖e₀ Ω‖ ^ 2 = 0 := by ring
      rw [hzero] at hlin
      simpa only [hnorm_sub_sq] using hlin
    obtain ⟨k, hk_lt⟩ := (ht_diff.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
    have hk_ge : ε ≤ ‖e (σ k) Ω - e₀ Ω‖ := hφ_ge (ψ k)
    nlinarith [norm_nonneg (e (σ k) Ω - e₀ Ω)]
  rw [tendsto_sotStarMap_iff]
  refine ⟨tendsto_sot_of_norm_bdd_of_tendsto_orbit hΩ
      (b := fun n ↦ inclusion (hN n) (tracialCondExp hΩ (hN n) x))
      (y := inclusion hN₀ (tracialCondExp hΩ hN₀ x))
      (fun n ↦ norm_tracialCondExp_le hΩ (hN n) x) (horb_conv x), ?_⟩
  have hstar_n : (fun n ↦ (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H)
      (star (tracialCondExp hΩ (hN n) x).val)) =
      (fun n ↦ (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H)
        (inclusion (hN n) (tracialCondExp hΩ (hN n) (star x))).val) := funext fun n ↦ by
    congr 1; rw [coe_inclusion, tracialCondExp_star]; rfl
  have hstar_0 : star (tracialCondExp hΩ hN₀ x).val =
      (inclusion hN₀ (tracialCondExp hΩ hN₀ (star x))).val := by
    rw [coe_inclusion, tracialCondExp_star]; rfl
  rw [hstar_n, hstar_0]
  exact tendsto_sot_of_norm_bdd_of_tendsto_orbit hΩ
    (b := fun n ↦ inclusion (hN n) (tracialCondExp hΩ (hN n) (star x)))
    (y := inclusion hN₀ (tracialCondExp hΩ hN₀ (star x)))
    (fun n ↦ norm_tracialCondExp_le hΩ (hN n) (star x)) (horb_conv (star x))

end CondExpContinuity

/-! ### Section 4: Subgroup von Neumann Algebras $L(H) \le L(G)$ -/

section SubgroupVonNeumannAlgebra

/-- The **subgroup von Neumann algebra** $L(H) \coloneqq \{\lambda_h : h \in H\}'' \le L(G)$
generated by the left regular unitaries indexed by a subgroup $H \le G$. -/
noncomputable def subgroupVonNeumannAlgebra (G : Type*) [Group G] (H : Subgroup G) :
    VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2) :=
  adjoin (leftRegularCLM G '' (H : Set G))

/-- Definitional unfolding of `subgroupVonNeumannAlgebra`. -/
theorem subgroupVonNeumannAlgebra_def (G : Type*) [Group G] (H : Subgroup G) :
    subgroupVonNeumannAlgebra G H = adjoin (leftRegularCLM G '' (H : Set G)) := by rfl

variable {G : Type*} [Group G]

/-- Every left regular unitary $\lambda_h$ ($h \in H$) lies in $L(H)$. -/
theorem leftRegularCLM_mem_subgroupVonNeumannAlgebra {H : Subgroup G} {h : G} (hh : h ∈ H) :
    leftRegularCLM G h ∈ subgroupVonNeumannAlgebra G H := subset_adjoin _ ⟨h, hh, rfl⟩

/-- Inclusion $L(H) \le L(G)$ for any subgroup $H \le G$. -/
theorem subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra (H : Subgroup G) :
    subgroupVonNeumannAlgebra G H ≤ groupVonNeumannAlgebra G :=
  adjoin_le_iff.mpr (by rintro _ ⟨h, _, rfl⟩; exact leftRegularCLM_mem_groupVonNeumannAlgebra h)

/-- Monotonicity $H_1 \le H_2 \implies L(H_1) \le L(H_2)$. -/
theorem subgroupVonNeumannAlgebra_mono {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) :
    subgroupVonNeumannAlgebra G H₁ ≤ subgroupVonNeumannAlgebra G H₂ :=
  adjoin_le_iff.mpr (by
    rintro _ ⟨g, hg, rfl⟩; exact leftRegularCLM_mem_subgroupVonNeumannAlgebra (h hg))

/-- The trivial subgroup generates the scalar von Neumann algebra: $L(\{1\}) = \bot$. -/
@[simp] theorem subgroupVonNeumannAlgebra_bot :
    subgroupVonNeumannAlgebra G (⊥ : Subgroup G) = ⊥ :=
  le_antisymm (adjoin_le_iff.mpr (by
    rintro _ ⟨h, hh, rfl⟩
    rw [Subgroup.mem_bot.mp hh, leftRegularCLM_one]; exact one_mem ⊥)) bot_le

/-- The full subgroup generates the group von Neumann algebra: $L(G) = L(\top)$. -/
@[simp] theorem subgroupVonNeumannAlgebra_top :
    subgroupVonNeumannAlgebra G (⊤ : Subgroup G) = groupVonNeumannAlgebra G := by
  rw [subgroupVonNeumannAlgebra_def, Subgroup.coe_top, Set.image_univ, groupVonNeumannAlgebra_def]

/-- Fourier coefficient formula: $\tau_G(x \lambda_g^*) = (x \delta_1)(g)$ for $x \in L(G)$ and
$g \in G$. -/
theorem groupTrace_mul_star_leftRegularElem (x : groupVonNeumannAlgebra G) (g : G) :
    groupTrace G (x * star (leftRegularElem G g)) = (x.val (groupDelta (1 : G))) g := by
  rw [(isTracialState_groupTrace G).map_mul_comm, groupTrace_apply]
  change ⟪groupDelta (1 : G), (star (leftRegularCLM G g) * x.val) (groupDelta (1 : G))⟫_ℂ = _
  rw [inner_star_mul_apply, leftRegularCLM_groupDelta, mul_one, inner_groupDelta_left]

private lemma mem_subL2_subgroupVN_iff (H : Subgroup G) (ξ : lp (fun _ : G ↦ ℂ) 2) :
    ξ ∈ (subgroupVonNeumannAlgebra G H).cyclicSubspace (groupDelta (1 : G)) ↔
      ∀ g : G, g ∉ H → ξ g = 0 := by
  let S_sub : Submodule ℂ (lp (fun _ : G ↦ ℂ) 2) :=
    { carrier := {η | ∀ g : G, g ∉ H → η g = 0}
      add_mem' := fun ha hb g hg ↦ by simp [ha g hg, hb g hg]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun _ _ hη g hg ↦ by simp [hη g hg] }
  have hS_closed : IsClosed (S_sub : Set (lp (fun _ : G ↦ ℂ) 2)) := by
    rw [show (S_sub : Set (lp (fun _ : G ↦ ℂ) 2)) =
        ⋂ g : G, ⋂ (_ : g ∉ H), {η : lp (fun _ : G ↦ ℂ) 2 | ⟪groupDelta g, η⟫_ℂ = 0} by
      ext η; simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq, inner_groupDelta_left]
      rfl]
    exact isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
  let _ : CompleteSpace S_sub := hS_closed.completeSpace_coe
  have hProj_comm : S_sub.starProjection ∈ (subgroupVonNeumannAlgebra G H).commutant := by
    rw [subgroupVonNeumannAlgebra_def, ← SetLike.mem_coe, coe_commutant_adjoin]
    have hgen (h : G) (hh : h ∈ H) : leftRegularCLM G h * S_sub.starProjection =
        S_sub.starProjection * leftRegularCLM G h :=
      (starProjection_comm_of_inv
        (fun η hη k hk ↦ by
          rw [leftRegularCLM_apply]
          exact hη (h⁻¹ * k) (fun hm ↦ hk (by simpa using H.mul_mem hh hm)))
        (fun η hη k hk ↦ by
          rw [star_leftRegularCLM, leftRegularCLM_apply, inv_inv]
          exact hη (h * k) (fun hm ↦ hk (by simpa using H.mul_mem (H.inv_mem hh) hm)))).symm
    rintro T (⟨h, hh, rfl⟩ | hT)
    · exact hgen h hh
    · obtain ⟨h, hh, hEq⟩ := Set.mem_star.mp hT
      rw [show T = leftRegularCLM G h⁻¹ by rw [← star_leftRegularCLM, hEq, star_star]]
      exact hgen h⁻¹ (H.inv_mem hh)
  constructor
  · intro hξ
    have hδ1 : groupDelta (1 : G) ∈ S_sub := fun k hk ↦ by
      classical rw [groupDelta_eq_single, lp.single_apply_ne]; exact fun heq ↦ hk (heq ▸ H.one_mem)
    have hclos : ((subgroupVonNeumannAlgebra G H).cyclicSubspace (groupDelta (1 : G)) :
        Set (lp (fun _ : G ↦ ℂ) 2)) ⊆ (S_sub : Set (lp (fun _ : G ↦ ℂ) 2)) := by
      rw [coe_cyclicSubspace]; refine closure_minimal ?_ hS_closed
      rintro _ ⟨T, hT, rfl⟩
      have hc := DFunLike.congr_fun (mem_commutant_iff.mp hProj_comm T hT) (groupDelta (1 : G))
      change T (S_sub.starProjection (groupDelta (1 : G))) =
        S_sub.starProjection (T (groupDelta (1 : G))) at hc
      rw [Submodule.starProjection_eq_self_iff.mpr hδ1] at hc
      change T (groupDelta (1 : G)) ∈ S_sub; rw [hc]
      exact Submodule.starProjection_apply_mem S_sub _
    exact hclos hξ
  · intro hξ
    rw [← Submodule.orthogonal_orthogonal
      (K := (subgroupVonNeumannAlgebra G H).cyclicSubspace (groupDelta (1 : G)))]
    intro η hη; rw [lp.inner_eq_tsum]
    have hterm (g : G) : ⟪η g, ξ g⟫_ℂ = 0 := by
      by_cases hg : g ∈ H
      · have hmem : groupDelta g ∈
            (subgroupVonNeumannAlgebra G H).cyclicSubspace (groupDelta (1 : G)) := by
          simpa [leftRegularCLM_groupDelta] using
            apply_mem_cyclicSubspace (leftRegularCLM_mem_subgroupVonNeumannAlgebra hg)
              (groupDelta (1 : G))
        rw [show η g = 0 by simpa [inner_groupDelta_left] using hη (groupDelta g) hmem,
          inner_zero_left]
      · rw [hξ g hg, inner_zero_right]
    simp_rw [hterm]; exact tsum_zero

/-- **Fourier coefficient criterion for subgroup von Neumann algebras:** an operator
$x \in \mathcal{B}(\ell^2(G))$ belongs to $L(H)$ if and only if $x \in L(G)$ and
$\tau_G(x \lambda_g^*) = 0$ for every $g \notin H$. -/
theorem mem_subgroupVonNeumannAlgebra_iff_fourier (H : Subgroup G)
    {x : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2} :
    x ∈ subgroupVonNeumannAlgebra G H ↔
      ∃ hx : x ∈ groupVonNeumannAlgebra G,
        ∀ g : G, g ∉ H → groupTrace G (⟨x, hx⟩ * star (leftRegularElem G g)) = 0 := by
  constructor
  · intro hxH
    refine ⟨subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra H hxH, fun g hg ↦ ?_⟩
    rw [groupTrace_mul_star_leftRegularElem]
    exact (mem_subL2_subgroupVN_iff H (x (groupDelta (1 : G)))).mp
      (apply_mem_cyclicSubspace hxH (groupDelta (1 : G))) g hg
  · rintro ⟨hxG, hf⟩
    have hmem : x (groupDelta (1 : G)) ∈
        (subgroupVonNeumannAlgebra G H).cyclicSubspace (groupDelta (1 : G)) :=
      (mem_subL2_subgroupVN_iff H (x (groupDelta (1 : G)))).mpr fun g hg ↦ by
        rw [← groupTrace_mul_star_leftRegularElem ⟨x, hxG⟩ g]; exact hf g hg
    have hΩ := isTracialCyclicVector_groupDelta_one G
    let y := tracialCondExp hΩ (subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra H) ⟨x, hxG⟩
    have hdiff : (y.val - x) (groupDelta (1 : G)) = 0 := by
      rw [sub_apply, tracialCondExp_apply_vec,
        Submodule.starProjection_eq_self_iff.mpr hmem, sub_self]
    have heq : y.val = x := sub_eq_zero.mp <| hΩ.isSeparatingVector
      (sub_mem (subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra H y.property) hxG) hdiff
    exact heq ▸ y.property

/-- If $H \trianglelefteq G$ is a normal subgroup, then $L(H)$ is invariant under conjugation by
every left regular unitary $\lambda_g$ ($g \in G$). -/
theorem subgroupVonNeumannAlgebra_normal_invariant {H : Subgroup G} [hH : H.Normal]
    (g : G) {x : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2}
    (hx : x ∈ subgroupVonNeumannAlgebra G H) :
    leftRegularCLM G g * x * star (leftRegularCLM G g) ∈ subgroupVonNeumannAlgebra G H :=
  conj_mem_adjoin (leftRegularCLM_mem_unitary g) (by
    rintro _ ⟨h, hh, rfl⟩
    refine ⟨g * h * g⁻¹, hH.conj_mem h hh g, ?_⟩
    simp only [star_leftRegularCLM, leftRegularCLM_mul]) hx

/-- Spatial conjugation of $L(H)$ by $\lambda_g$ equals $L(g H g^{-1})$. -/
theorem subgroupVonNeumannAlgebra_conj (g : G) (H : Subgroup G) :
    (subgroupVonNeumannAlgebra G H).mapLinearIsometryEquiv (lpReindexEquiv (Equiv.mulLeft g⁻¹)) =
      subgroupVonNeumannAlgebra G (Subgroup.map (MulAut.conj g).toMonoidHom H) := by
  rw [subgroupVonNeumannAlgebra_def, mapLinearIsometryEquiv_adjoin, subgroupVonNeumannAlgebra_def]
  congr 1
  have hconj (h : G) :
      (lpReindexEquiv (Equiv.mulLeft g⁻¹)).conjStarAlgEquiv (leftRegularCLM G h) =
        leftRegularCLM G (MulAut.conj g h) := by
    ext ξ x
    have hsymm : (lpReindexEquiv (Equiv.mulLeft g⁻¹)).symm ξ = leftRegularCLM G g⁻¹ ξ := by
      have hinv : (lpReindexEquiv (Equiv.mulLeft g⁻¹)).symm =
          lpReindexEquiv (Equiv.mulLeft g⁻¹).symm := by ext η z; rfl
      rw [hinv]; ext y; simp [leftRegularCLM_apply]
    simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, leftRegularCLM_apply, hsymm,
      MulAut.conj_apply, mul_assoc]
  ext T
  simp only [Set.mem_image, Subgroup.coe_map]
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨MulAut.conj g h, ⟨h, hh, rfl⟩, (hconj h).symm⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨leftRegularCLM G h, ⟨h, hh, rfl⟩, hconj h⟩

end SubgroupVonNeumannAlgebra

end VonNeumannAlgebra
