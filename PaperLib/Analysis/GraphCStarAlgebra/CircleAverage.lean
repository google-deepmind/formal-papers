module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.CStarAlgebra.Action.ContinuousMap
public import TauCeti.Analysis.CStarAlgebra.Action.Equivariant

import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Fixed-Point Subalgebras and Bochner Circle Averaging for $C^*$-Actions

For a point-norm continuous group action $\alpha : G \curvearrowright A$ on a possibly non-unital
complex $C^*$-algebra $A$, this module constructs the norm-closed fixed-point $*$-subalgebra
$A^\alpha = \{a \in A : \forall g \in G,\, \alpha_g(a) = a\}$. Specializing to the circle group
$G = \mathbb{T}$ (`Circle`), we construct the normalized Bochner circle-averaging operator
\[
  \Phi_\alpha(a) = \frac{1}{2\pi} \int_0^{2\pi} \alpha_{e^{i\theta}}(a)\,d\theta
\]
as a contractive $\mathbb{C}$-linear idempotent $*$-preserving projection onto $A^\alpha$, prove
its homogeneous $\mathbb{Z}$-eigenmode vanishing formula, equivariant intertwining under
$*$-homomorphisms, and faithfulness ($\Phi_\alpha(a^* a) = 0 \iff a = 0$), and instantiate the
$n$-winding circle action on $C(\mathbb{T}, \mathbb{C})$ as a concrete benchmark witness.

## Main declarations

- `TauCeti.CStarAction.fixedSubalgebra`, `TauCeti.CStarAction.fixedSubalgebra_def`,
  `TauCeti.CStarAction.mem_fixedSubalgebra_iff`, `TauCeti.CStarAction.isClosed_fixedSubalgebra`:
  norm-closed fixed-point non-unital $*$-subalgebra $A^\alpha$ of a continuous $C^*$-action.
- `TauCeti.CStarAction.circleAverage`, `TauCeti.CStarAction.circleAverage_apply`,
  `TauCeti.CStarAction.norm_circleAverage_le`, `TauCeti.CStarAction.opNorm_circleAverage_le`,
  `TauCeti.CStarAction.circleAverage_star`, `TauCeti.CStarAction.action_circleAverage`,
  `TauCeti.CStarAction.circleAverage_mem_fixedSubalgebra`,
  `TauCeti.CStarAction.circleAverage_eq_self_of_mem_fixedSubalgebra`,
  `TauCeti.CStarAction.circleAverage_eq_self_iff`, `TauCeti.CStarAction.circleAverage_idem`,
  `TauCeti.CStarAction.range_circleAverage`,
  `TauCeti.CStarAction.circleAverage_mul_of_mem_fixedSubalgebra_left`,
  `TauCeti.CStarAction.circleAverage_mul_of_mem_fixedSubalgebra_right`: normalized Bochner circle
  average $\Phi_\alpha : A \toL[\mathbb{C}] A$ and its contractive conditional-expectation
  identities onto $A^\alpha$.
- `TauCeti.CStarAction.circleAverage_of_zpow_smul`,
  `TauCeti.CStarAction.map_circleAverage_of_isEquivariant`,
  `TauCeti.CStarAction.circleAverage_star_mul_self_eq_zero_iff`,
  `TauCeti.CStarAction.circleAverage_mul_star_self_eq_zero_iff`: homogeneous $\mathbb{Z}$-eigenmode
  formula, equivariant intertwining, and faithfulness of $\Phi_\alpha$.
- `Circle.zpowContinuousMonoidHom`, `TauCeti.CStarAction.circleWinding`,
  `TauCeti.CStarAction.circleAverage_circleWinding_zero`,
  `TauCeti.CStarAction.circleAverage_circleWinding_coordinate`,
  `TauCeti.CStarAction.eq_trivial_of_complex`: $n$-winding circle action on
  $C(\mathbb{T}, \mathbb{C})$ witnessing eigenmode vanishing for $n \ne 0$ and identity averaging
  for $n = 0$, alongside automatic triviality of $C^*$-actions on $\mathbb{C}$.

## References

* Kevin Aguyar Brix, Pete Gautam, *On strong shift equivalence for row-finite graphs and
  C*-algebras*, arXiv:2212.05481 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped CStarAlgebra

/-! ### 1. Fixed-Point $C^*$-Subalgebra of a Continuous Group Action -/

namespace TauCeti.CStarAction

section FixedSubalgebra

variable {G A : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]

/-- The fixed-point non-unital $*$-subalgebra $A^\alpha = \{a \in A : \forall g \in G,\,
\alpha_g(a) = a\}$ of a continuous action $\alpha : G \curvearrowright A$ on a possibly non-unital
complex $C^*$-algebra. -/
def fixedSubalgebra (α : CStarAction G A) : NonUnitalStarSubalgebra ℂ A where
  carrier := {a : A | ∀ g : G, α g a = a}
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero (α g)
  mul_mem' ha hb g := by rw [map_mul, ha g, hb g]
  smul_mem' c _ ha g := by rw [map_smul, ha g]
  star_mem' ha g := by rw [map_star, ha g]

/-- Carrier description of `TauCeti.CStarAction.fixedSubalgebra`. -/
theorem fixedSubalgebra_def (α : CStarAction G A) :
    (α.fixedSubalgebra : Set A) = {a : A | ∀ g : G, α g a = a} := by rfl

/-- Membership in `α.fixedSubalgebra` holds if and only if every group element fixes `a`. -/
@[simp, grind =]
theorem mem_fixedSubalgebra_iff {α : CStarAction G A} {a : A} :
    a ∈ α.fixedSubalgebra ↔ ∀ g : G, α g a = a := by rfl

/-- The fixed-point $*$-subalgebra `α.fixedSubalgebra` is norm-closed in `A`, and therefore
inherits a canonical `NonUnitalCStarAlgebra` structure. -/
instance isClosed_fixedSubalgebra (α : CStarAction G A) : IsClosed (α.fixedSubalgebra : Set A) := by
  have h : (α.fixedSubalgebra : Set A) = ⋂ g : G, {a : A | α g a = a} := by
    ext a
    simp [fixedSubalgebra_def]
  rw [h]
  exact isClosed_iInter fun g ↦ isClosed_eq (StarAlgEquiv.isometry (α g)).continuous continuous_id

/-- The fixed-point subalgebra `α.fixedSubalgebra` is invariant under `α`. -/
theorem isInvariant_fixedSubalgebra (α : CStarAction G A) :
    _root_.IsInvariant (fun g a ↦ α g a) (α.fixedSubalgebra : Set A) := by
  intro g a ha
  rw [SetLike.mem_coe] at ha ⊢
  dsimp only
  rwa [mem_fixedSubalgebra_iff.mp ha g]

/-- The fixed-point subalgebra of the trivial action is the whole algebra `⊤`. -/
@[simp, grind =]
theorem fixedSubalgebra_trivial : (trivial (G := G) (A := A)).fixedSubalgebra = ⊤ := by
  ext a
  simp

end FixedSubalgebra

/-! ### 2. Normalized Bochner Circle Average $\Phi_\alpha$ -/

section CircleAverage

variable {A : Type*} [NonUnitalCStarAlgebra A]

private theorem continuous_orbit_exp (α : CStarAction Circle A) (a : A) :
    Continuous fun θ : ℝ ↦ α (Circle.exp θ) a :=
  (α.continuous_orbit a).comp Circle.exp.continuous

private theorem intervalIntegrable_orbit_exp (α : CStarAction Circle A) (a : A) (s t : ℝ) :
    IntervalIntegrable (fun θ ↦ α (Circle.exp θ) a) MeasureTheory.volume s t :=
  (continuous_orbit_exp α a).intervalIntegrable s t

private noncomputable def circleAverageLinearMap (α : CStarAction Circle A) : A →ₗ[ℂ] A where
  toFun a := (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), α (Circle.exp θ) a
  map_add' a b := by
    simp only [map_add]
    rw [intervalIntegral.integral_add (intervalIntegrable_orbit_exp α a _ _)
      (intervalIntegrable_orbit_exp α b _ _), smul_add]
  map_smul' c a := by
    simp only [map_smul, RingHom.id_apply]
    rw [intervalIntegral.integral_smul, smul_comm]

private theorem norm_circleAverageLinearMap_le (α : CStarAction Circle A) (a : A) :
    ‖circleAverageLinearMap α a‖ ≤ ‖a‖ := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hnorm : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), α (Circle.exp θ) a‖ ≤ ‖a‖ * (2 * Real.pi) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖a‖) fun θ _ ↦ ?_).trans_eq ?_
    · exact (StarAlgEquiv.norm_map (α (Circle.exp θ)) a).le
    · rw [sub_zero, abs_of_pos hpi]
  calc ‖(2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), α (Circle.exp θ) a‖
      = (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), α (Circle.exp θ) a‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpi.le)]
    _ ≤ (2 * Real.pi)⁻¹ * (‖a‖ * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hpi.le)
    _ = ‖a‖ := by field_simp [hpi.ne']

/-- The normalized Bochner circle-averaging operator $\Phi_\alpha : A \toL[\mathbb{C}] A$ of a
continuous circle action $\alpha : \mathbb{T} \curvearrowright A$, defined by
$\Phi_\alpha(a) = (2\pi)^{-1} \int_0^{2\pi} \alpha_{e^{i\theta}}(a)\,d\theta$. -/
noncomputable def circleAverage (α : CStarAction Circle A) : A →L[ℂ] A :=
  (circleAverageLinearMap α).mkContinuous 1 fun a ↦ by
    simpa only [one_mul] using norm_circleAverageLinearMap_le α a

/-- Pointwise Bochner-integral formula for `TauCeti.CStarAction.circleAverage`. -/
theorem circleAverage_apply (α : CStarAction Circle A) (a : A) :
    α.circleAverage a = (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), α (Circle.exp θ) a := by
  rfl

/-- The circle average $\Phi_\alpha$ is contractive: $\|\Phi_\alpha(a)\| \le \|a\|$ for all
$a \in A$. -/
theorem norm_circleAverage_le (α : CStarAction Circle A) (a : A) :
    ‖α.circleAverage a‖ ≤ ‖a‖ :=
  norm_circleAverageLinearMap_le α a

/-- The operator norm of `α.circleAverage` is at most `1`. -/
theorem opNorm_circleAverage_le (α : CStarAction Circle A) :
    ‖α.circleAverage‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
    simpa only [one_mul] using norm_circleAverage_le α a

/-- The circle average commutes with the $*$-involution:
$\Phi_\alpha(a^*) = \Phi_\alpha(a)^*$. -/
@[simp, grind =]
theorem circleAverage_star (α : CStarAction Circle A) (a : A) :
    α.circleAverage (star a) = star (α.circleAverage a) := by
  have hsmul (r : ℝ) (x : A) : star (r • x) = r • star x := by
    rw [← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal, Complex.coe_smul]
  let starLI : A →ₗᵢ[ℝ] A :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun r x ↦ by simp only [RingHom.id_apply, hsmul]
      norm_map' := norm_star }
  rw [circleAverage_apply, circleAverage_apply, hsmul]
  simp_rw [map_star]
  change (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), starLI (α (Circle.exp θ) a) =
    (2 * Real.pi)⁻¹ • starLI (∫ θ in (0 : ℝ)..(2 * Real.pi), α (Circle.exp θ) a)
  rw [starLI.intervalIntegral_comp_comm]

/-- Every element of `Circle` fixes the circle average:
$\alpha_z(\Phi_\alpha(a)) = \Phi_\alpha(a)$. -/
@[simp, grind =]
theorem action_circleAverage (α : CStarAction Circle A) (z : Circle) (a : A) :
    α z (α.circleAverage a) = α.circleAverage a := by
  let t : ℝ := Complex.arg z
  have hz : Circle.exp t = z := Circle.exp_arg z
  let L : A →ₗᵢ[ℝ] A :=
    { toFun := α (Circle.exp t)
      map_add' := map_add (α (Circle.exp t))
      map_smul' := fun r x ↦ by simp only [RingHom.id_apply, ← Complex.coe_smul, map_smul]
      norm_map' := StarAlgEquiv.norm_map (α (Circle.exp t)) }
  rw [← hz, circleAverage_apply]
  change L ((2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), α (Circle.exp θ) a) =
    (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), α (Circle.exp θ) a
  rw [L.map_smul, ← L.intervalIntegral_comp_comm]
  congr 1
  have hcomp : (fun θ : ℝ ↦ L (α (Circle.exp θ) a)) =
      fun θ : ℝ ↦ α (Circle.exp (θ + t)) a := by
    ext θ
    change α (Circle.exp t) (α (Circle.exp θ) a) = α (Circle.exp (θ + t)) a
    rw [← α.mul_apply, ← Circle.exp_add, add_comm]
  have hp : Function.Periodic (fun θ : ℝ ↦ α (Circle.exp θ) a) (2 * Real.pi) :=
    fun θ ↦ by simp only [Circle.periodic_exp θ]
  rw [hcomp, intervalIntegral.integral_comp_add_right (fun θ ↦ α (Circle.exp θ) a) t, zero_add,
    add_comm (2 * Real.pi) t, hp.intervalIntegral_add_eq t 0, zero_add]

/-- For every `a : A`, `α.circleAverage a` belongs to the fixed-point subalgebra
`α.fixedSubalgebra`. -/
theorem circleAverage_mem_fixedSubalgebra (α : CStarAction Circle A) (a : A) :
    α.circleAverage a ∈ α.fixedSubalgebra :=
  mem_fixedSubalgebra_iff.mpr fun z ↦ action_circleAverage α z a

/-- Every element of `α.fixedSubalgebra` is fixed by `α.circleAverage`. -/
theorem circleAverage_eq_self_of_mem_fixedSubalgebra {α : CStarAction Circle A} {a : A}
    (ha : a ∈ α.fixedSubalgebra) : α.circleAverage a = a := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  rw [circleAverage_apply]
  have hconst : (fun θ : ℝ ↦ α (Circle.exp θ) a) = fun _ : ℝ ↦ a :=
    funext fun θ ↦ mem_fixedSubalgebra_iff.mp ha (Circle.exp θ)
  rw [hconst, intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hpi, one_smul]

/-- An element `a : A` satisfies `α.circleAverage a = a` if and only if
`a ∈ α.fixedSubalgebra`. -/
theorem circleAverage_eq_self_iff {α : CStarAction Circle A} {a : A} :
    α.circleAverage a = a ↔ a ∈ α.fixedSubalgebra :=
  ⟨fun h ↦ h ▸ circleAverage_mem_fixedSubalgebra α a, circleAverage_eq_self_of_mem_fixedSubalgebra⟩

/-- The circle average is idempotent: $\Phi_\alpha(\Phi_\alpha(a)) = \Phi_\alpha(a)$. -/
@[simp, grind =]
theorem circleAverage_idem (α : CStarAction Circle A) (a : A) :
    α.circleAverage (α.circleAverage a) = α.circleAverage a :=
  circleAverage_eq_self_of_mem_fixedSubalgebra (circleAverage_mem_fixedSubalgebra α a)

/-- The range of `α.circleAverage` coincides with the carrier of `α.fixedSubalgebra`. -/
theorem range_circleAverage (α : CStarAction Circle A) :
    Set.range α.circleAverage = (α.fixedSubalgebra : Set A) := by
  ext a
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ circleAverage_mem_fixedSubalgebra α x,
    fun ha ↦ ⟨a, circleAverage_eq_self_of_mem_fixedSubalgebra ha⟩⟩

/-- Left $A^\alpha$-module property of the circle average: if $a \in A^\alpha$, then
$\Phi_\alpha(a x) = a\,\Phi_\alpha(x)$. -/
theorem circleAverage_mul_of_mem_fixedSubalgebra_left {α : CStarAction Circle A} {a : A}
    (ha : a ∈ α.fixedSubalgebra) (x : A) :
    α.circleAverage (a * x) = a * α.circleAverage x := by
  let L : A →L[ℂ] A := ContinuousLinearMap.mul ℂ A a
  have hInt := L.intervalIntegral_comp_comm (intervalIntegrable_orbit_exp α x 0 (2 * Real.pi))
  have hmul : (fun θ : ℝ ↦ α (Circle.exp θ) (a * x)) =
      fun θ : ℝ ↦ L (α (Circle.exp θ) x) := by
    ext θ
    simp only [L, ContinuousLinearMap.mul_apply', map_mul,
      mem_fixedSubalgebra_iff.mp ha (Circle.exp θ)]
  rw [circleAverage_apply, hmul, hInt, circleAverage_apply]
  simp only [L, ContinuousLinearMap.mul_apply', ← Complex.coe_smul, mul_smul_comm]

/-- Right $A^\alpha$-module property of the circle average: if $b \in A^\alpha$, then
$\Phi_\alpha(x b) = \Phi_\alpha(x)\,b$. -/
theorem circleAverage_mul_of_mem_fixedSubalgebra_right {α : CStarAction Circle A} (x : A) {b : A}
    (hb : b ∈ α.fixedSubalgebra) :
    α.circleAverage (x * b) = α.circleAverage x * b := by
  let R : A →L[ℂ] A := (ContinuousLinearMap.mul ℂ A).flip b
  have hInt := R.intervalIntegral_comp_comm (intervalIntegrable_orbit_exp α x 0 (2 * Real.pi))
  have hmul : (fun θ : ℝ ↦ α (Circle.exp θ) (x * b)) =
      fun θ : ℝ ↦ R (α (Circle.exp θ) x) := by
    ext θ
    simp only [R, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', map_mul,
      mem_fixedSubalgebra_iff.mp hb (Circle.exp θ)]
  rw [circleAverage_apply, hmul, hInt, circleAverage_apply]
  simp only [R, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
    ← Complex.coe_smul, smul_mul_assoc]

/-- The circle average of the trivial circle action is the identity continuous linear map. -/
@[simp, grind =]
theorem circleAverage_trivial :
    (trivial (G := Circle) (A := A)).circleAverage = ContinuousLinearMap.id ℂ A := by
  ext a
  exact circleAverage_eq_self_of_mem_fixedSubalgebra (by simp)

/-- Homogeneous $\mathbb{Z}$-eigenmode formula for `circleAverage`: if $\alpha_z(a) = z^n \cdot a$
for every $z \in \mathbb{T}$, then $\Phi_\alpha(a) = a$ when $n = 0$ and $\Phi_\alpha(a) = 0$ when
$n \ne 0$. -/
theorem circleAverage_of_zpow_smul {α : CStarAction Circle A} {n : ℤ} {a : A}
    (h : ∀ z : Circle, α z a = (z ^ n) • a) :
    α.circleAverage a = if n = 0 then a else 0 := by
  split_ifs with hn
  · subst hn
    exact circleAverage_eq_self_of_mem_fixedSubalgebra <|
      mem_fixedSubalgebra_iff.mpr fun z ↦ by rw [h z, zpow_zero, one_smul]
  · rw [circleAverage_apply]
    let c : ℂ := (n : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
    have horbit : (fun θ : ℝ ↦ α (Circle.exp θ) a) =
        fun θ : ℝ ↦ Complex.exp (c * (θ : ℂ)) • a := by
      ext θ
      rw [h (Circle.exp θ), Circle.smul_def, ← Circle.exp_intCast_mul, Circle.coe_exp]
      congr 2
      simp only [c, Complex.ofReal_mul, Complex.ofReal_intCast]
      ring
    have hexp2pi : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : c * ((2 * Real.pi : ℝ) : ℂ) = ↑((n : ℝ) * (2 * Real.pi)) * Complex.I := by
        simp only [c, Complex.ofReal_mul, Complex.ofReal_intCast]
        ring
      rw [harg, ← Circle.coe_exp, Circle.exp_int_mul_two_pi, Circle.coe_one]
    rw [horbit, intervalIntegral.integral_smul_const, integral_exp_mul_complex hc, hexp2pi,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div, zero_smul, smul_zero]

/-- Equivariant $*$-homomorphisms intertwine `circleAverage`: if $\pi : A \to B$ intertwines
continuous circle actions $\alpha$ and $\beta$, then $\pi(\Phi_\alpha(a)) = \Phi_\beta(\pi(a))$ for
all $a \in A$. -/
theorem map_circleAverage_of_isEquivariant {B : Type*} [NonUnitalCStarAlgebra B]
    {α : CStarAction Circle A} {β : CStarAction Circle B} {π : A →⋆ₙₐ[ℂ] B}
    (hπ : α.IsEquivariant β π) (a : A) :
    π (α.circleAverage a) = β.circleAverage (π a) := by
  let πCLM : A →L[ℂ] B :=
    { toFun := π
      map_add' := map_add π
      map_smul' := map_smul π
      cont := map_continuous π }
  have hπCLM (x : A) : πCLM x = π x := rfl
  have hInt := πCLM.intervalIntegral_comp_comm (intervalIntegrable_orbit_exp α a 0 (2 * Real.pi))
  have hsmul (r : ℝ) (x : A) : π (r • x) = r • π x := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  rw [circleAverage_apply, hsmul, ← hπCLM, ← hInt, circleAverage_apply]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ hπ.apply (Circle.exp θ) a

open scoped ComplexOrder in
/-- Faithfulness of the Bochner circle average: for every $a \in A$,
$\Phi_\alpha(a^* a) = 0$ if and only if $a = 0$. -/
@[simp, grind =]
theorem circleAverage_star_mul_self_eq_zero_iff (α : CStarAction Circle A) (a : A) :
    α.circleAverage (star a * a) = 0 ↔ a = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ha ↦ by rw [ha, mul_zero, map_zero]⟩
  by_contra ha
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  obtain ⟨φ, hφ, hφa⟩ := TauCeti.exists_mem_stateSpace_star_mul_self ha
  let L : A →L[ℝ] ℝ := Complex.reCLM.comp ((WeakDual.toStrongDual φ).restrictScalars ℝ)
  have hL_apply (x : A) : L x = (φ x).re := rfl
  let g : ℝ → ℝ := fun θ ↦ L (α (Circle.exp θ) (star a * a))
  have hg_nonneg (θ : ℝ) : 0 ≤ g θ := by
    dsimp [g]
    rw [hL_apply, map_mul, map_star]
    exact (Complex.nonneg_iff.mp
      (TauCeti.map_nonneg_of_mem_stateSpace hφ (star_mul_self_nonneg _))).1
  have hg0_pos : 0 < g 0 := by
    dsimp [g]
    rw [Circle.exp_zero, α.one_apply, hL_apply, hφa, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hg_cont : Continuous g :=
    L.continuous.comp (continuous_orbit_exp α (star a * a))
  have hL_avg : L (α.circleAverage (star a * a)) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    rw [circleAverage_apply, L.map_smul, smul_eq_mul,
      ← L.intervalIntegral_comp_comm (intervalIntegrable_orbit_exp α (star a * a) 0 (2 * Real.pi))]
  have hint_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ ↦ (0 : ℝ)) (g := g) Real.two_pi_pos continuousOn_const hg_cont.continuousOn
      (fun θ _ ↦ hg_nonneg θ) ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, hg0_pos⟩
    rwa [intervalIntegral.integral_zero] at hlt
  have hpos : 0 < L (α.circleAverage (star a * a)) := by
    rw [hL_avg]
    exact mul_pos (inv_pos.mpr Real.two_pi_pos) hint_pos
  rw [h0, map_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Symmetrized faithfulness of `circleAverage`: $\Phi_\alpha(a a^*) = 0$ if and only if $a = 0$. -/
theorem circleAverage_mul_star_self_eq_zero_iff (α : CStarAction Circle A) (a : A) :
    α.circleAverage (a * star a) = 0 ↔ a = 0 := by
  have h := circleAverage_star_mul_self_eq_zero_iff α (star a)
  simpa only [star_star, star_eq_zero] using h

end CircleAverage

end TauCeti.CStarAction

/-! ### 3. Concrete Benchmark Witness: $n$-Winding Circle Action on $C(\mathbb{T}, \mathbb{C})$ -/

namespace Circle

private noncomputable def zpowContinuousMonoidHom (n : ℤ) : ContinuousMonoidHom Circle Circle where
  toFun z := z ^ n
  map_one' := one_zpow n
  map_mul' x y := mul_zpow x y n
  continuous_toFun := continuous_zpow n

private theorem zpowContinuousMonoidHom_apply (n : ℤ) (z : Circle) :
    zpowContinuousMonoidHom n z = z ^ n := by rfl

end Circle

namespace TauCeti.CStarAction

/-- Every continuous group action on $\mathbb{C}$ by $\mathbb{C}$-linear $*$-automorphisms is
trivial, since $\mathrm{Aut}_{*,\mathbb{C}}(\mathbb{C}) = \{\mathrm{id}\}$. -/
theorem eq_trivial_of_complex {G : Type*} [Group G] [TopologicalSpace G] (α : CStarAction G ℂ) :
    α = trivial := by
  ext g w
  have h1_idem : α g 1 * α g 1 = α g 1 := by rw [← map_mul, one_mul]
  have h1_ne : α g 1 ≠ 0 := fun h0 ↦ one_ne_zero ((α g).injective (h0.trans (map_zero (α g)).symm))
  have h1 : α g 1 = 1 := mul_left_cancel₀ h1_ne (h1_idem.trans (mul_one (α g 1)).symm)
  calc α g w = α g (w • (1 : ℂ)) := by rw [smul_eq_mul, mul_one]
    _ = w • α g 1 := (α g).map_smul' w 1
    _ = w := by rw [h1, smul_eq_mul, mul_one]
    _ = trivial g w := (trivial_apply g w).symm

/-- The $n$-winding circle action on $C(\mathbb{T}, \mathbb{C})$, sending $z \in \mathbb{T}$ and
$f \in C(\mathbb{T}, \mathbb{C})$ to $w \mapsto f(z^n w)$. For the single-loop directed graph, this
realizes the weighted gauge action of weight $n \in \mathbb{Z}$. -/
noncomputable def circleWinding (n : ℤ) : CStarAction Circle C(Circle, ℂ) :=
  (ofMulAction Circle Circle).comp (Circle.zpowContinuousMonoidHom (-n))

/-- Pointwise evaluation of `TauCeti.CStarAction.circleWinding`. -/
@[simp, grind =]
theorem circleWinding_apply_apply (n : ℤ) (z : Circle) (f : C(Circle, ℂ)) (w : Circle) :
    circleWinding n z f w = f (z ^ n * w) := by
  rw [circleWinding, comp_apply, Circle.zpowContinuousMonoidHom_apply, ofMulAction_apply_apply,
    zpow_neg, inv_inv]
  rfl

/-- At winding number `n = 0`, `circleWinding 0` is the trivial circle action on
`C(Circle, ℂ)`. -/
@[simp, grind =]
theorem circleWinding_zero : circleWinding 0 = trivial := by
  ext z f w
  simp

/-- At winding number `n = 0`, the Bochner circle average `(circleWinding 0).circleAverage` is the
identity continuous linear map on `C(Circle, ℂ)`. -/
@[grind =]
theorem circleAverage_circleWinding_zero :
    (circleWinding 0).circleAverage = ContinuousLinearMap.id ℂ C(Circle, ℂ) := by
  rw [circleWinding_zero, circleAverage_trivial]

/-- Under `circleWinding n`, the unitary coordinate generator `Circle.coordinate` transforms as a
homogeneous degree-$n$ eigenmode: $\alpha_z(u) = z^n \cdot u$. -/
@[simp, grind =]
theorem circleWinding_coordinate (n : ℤ) (z : Circle) :
    circleWinding n z Circle.coordinate = (z ^ n) • Circle.coordinate := by
  ext w
  simp [Circle.smul_def]

/-- Benchmark evaluation of `(circleWinding n).circleAverage` on `Circle.coordinate`: it equals
`Circle.coordinate` when `n = 0` and vanishes for every nonzero winding number `n ≠ 0`, while
`Circle.coordinate ≠ 0` and `(circleWinding n).circleAverage (star Circle.coordinate *
Circle.coordinate) = 1`. -/
theorem circleAverage_circleWinding_coordinate (n : ℤ) :
    (circleWinding n).circleAverage Circle.coordinate =
      if n = 0 then Circle.coordinate else 0 :=
  circleAverage_of_zpow_smul (circleWinding_coordinate n)

/-- For every nonzero integer `n ≠ 0`, `(circleWinding n).circleAverage` annihilates the nonzero
unitary generator `Circle.coordinate`, whereas
`(circleWinding n).circleAverage (star Circle.coordinate * Circle.coordinate) = 1 ≠ 0`. -/
theorem circleAverage_circleWinding_coordinate_eq_zero_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    (circleWinding n).circleAverage Circle.coordinate = 0 ∧
      Circle.coordinate ≠ 0 ∧
      (circleWinding n).circleAverage (star Circle.coordinate * Circle.coordinate) = 1 := by
  refine ⟨by simp [circleAverage_circleWinding_coordinate, hn], ?_, ?_⟩
  · intro h0
    have h1 : (1 : ℂ) = 0 := by simpa using congr($h0 1)
    exact one_ne_zero h1
  · rw [Circle.star_coordinate_mul]
    exact circleAverage_eq_self_of_mem_fixedSubalgebra (mem_fixedSubalgebra_iff.mpr fun z ↦ by
      ext w; simp)

end TauCeti.CStarAction
