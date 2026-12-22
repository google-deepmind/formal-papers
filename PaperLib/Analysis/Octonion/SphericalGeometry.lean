module

public import PaperLib.Analysis.Octonion.Automorphism
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Algebra.CayleyDickson.Artin
import TauCeti.Algebra.Ring.Associator

/-!
# Spherical Geometry of Imaginary Octonions

This module develops the spherical geometry of triples of imaginary real octonions in
`TauCeti.CayleyDickson.imaginary ℝ` ($\mathrm{Im}\,\mathbb{O} \cong \mathbb{R}^7$):

1. **Alternating associator and quaternion-subalgebra vanishing**:
   Multilinearity and cyclic symmetry of `associatorImag`, together with vanishing of the
   associator on the quaternion subalgebra spanned by $\{1, a, b, a \times b\}$
   (`associator_eq_zero_of_mem_span_quat`) and on `quatSubalgebraImag a b`
   (`associatorImag_eq_zero_of_mem_quatSubalgebraImag`), and orthonormal Gram--Schmidt reduction
   of pairs with nonvanishing cross product (`exists_orthonormal_pair_of_imaginaryCross_ne_zero`).
2. **Order-gate identity**:
   The continuous linear operator `orderGateOp a b : imaginary ℝ →L[ℝ] imaginary ℝ` sending
   $x \mapsto [a, b, x]$, its skew-adjointness `inner_orderGateOp_skew`, the order-gate square
   identity `orderGateOp_comp_orderGateOp` proved via $G_2$-transitivity and the standard Cayley
   table, and the orthogonal norm identity `norm_associatorImag_of_mem_orthogonal`.
3. **Escaping volume formula**:
   For all $a, b, c \in \mathrm{Im}\,\mathbb{O}$,
   $\|[a, b, c]\| = 2 \|a \times b\| \, \mathrm{dist}(c, \mathrm{quatSubalgebraImag}(a, b))$
   (`norm_associatorImag_eq_two_mul_norm_cross_mul_infDist`), and the vanishing criterion
   $[a, b, c] = 0 \iff c \in \mathrm{quatSubalgebraImag}(a, b)$ when $a \times b \ne 0$.
4. **Triple invariants and the octonionic Pythagorean identity**:
   The scalar triple invariant `scalarThreeForm` ($I_4 = \langle a \times b, c \rangle$),
   associator norm `assocNorm` ($I_5 = \|[a, b, c]\|$), and Gram determinant `gramDet₃`,
    their $G_2$-invariance (`map_scalarThreeForm`, `map_assocNorm`, `map_gramDet₃`), and the
    identity $I_4^2 + \frac{1}{4} I_5^2 = \mathrm{gramDet}_3(a, b, c)$ for all imaginary triples
    (`octPythagorean_general`) and on $(S^6)^3$ (`octPythagorean_unit`).

## Main declarations

- `Octonion.SphericalGeometry.associator_eq_zero_of_mem_span_quat`,
  `Octonion.SphericalGeometry.associatorImag_eq_zero_of_mem_quatSubalgebraImag`,
  `Octonion.SphericalGeometry.exists_orthonormal_pair_of_imaginaryCross_ne_zero`
- `Octonion.SphericalGeometry.orderGateOp`,
  `Octonion.SphericalGeometry.orderGateOp_comp_orderGateOp`,
  `Octonion.SphericalGeometry.norm_associatorImag_of_mem_orthogonal`
- `Octonion.SphericalGeometry.norm_associatorImag_eq_two_mul_norm_cross_mul_infDist`,
  `Octonion.SphericalGeometry.associatorImag_eq_zero_iff_mem_quatSubalgebraImag`
- `Octonion.SphericalGeometry.scalarThreeForm`, `Octonion.SphericalGeometry.assocNorm`,
  `Octonion.SphericalGeometry.gramDet₃`, `Octonion.SphericalGeometry.octPythagorean_general`,
  `Octonion.SphericalGeometry.gramDet₃_eq_of_unit`,
  `Octonion.SphericalGeometry.octPythagorean_unit`,
  `Octonion.SphericalGeometry.gramDet₃_nonneg`

## References

* Michael Bickford, *$\varrho$: The Self-Referential Fixed Point of the Complex Exponential*,
  arXiv:2606.01668 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Octonion.SphericalGeometry

open Module TauCeti TauCeti.CayleyDickson TauCeti.DivisionOctonionReal
open scoped Quaternion InnerProductSpace

/-! ### 1. Alternating associator and quaternion-subalgebra vanishing -/

section AlternatingVanishing

section Ring

variable {R : Type*} [CommRing R]

@[simp] theorem associatorImag_zero_left (b c : imaginary R) : associatorImag 0 b c = 0 :=
  Subtype.ext (associator_zero_left b.val c.val)

@[simp] theorem associatorImag_zero_middle (a c : imaginary R) : associatorImag a 0 c = 0 :=
  Subtype.ext (associator_zero_middle a.val c.val)

@[simp] theorem associatorImag_zero_right (a b : imaginary R) : associatorImag a b 0 = 0 :=
  Subtype.ext (associator_zero_right a.val b.val)

@[simp] theorem associatorImag_neg_left (a b c : imaginary R) :
    associatorImag (-a) b c = -associatorImag a b c :=
  Subtype.ext (by simp [associator_apply]; abel)

@[simp] theorem associatorImag_neg_middle (a b c : imaginary R) :
    associatorImag a (-b) c = -associatorImag a b c :=
  Subtype.ext (by simp [associator_apply]; abel)

@[simp] theorem associatorImag_neg_right (a b c : imaginary R) :
    associatorImag a b (-c) = -associatorImag a b c :=
  Subtype.ext (by simp [associator_apply]; abel)

/-- Left additivity of `associatorImag`. -/
theorem associatorImag_add_left (a₁ a₂ b c : imaginary R) :
    associatorImag (a₁ + a₂) b c = associatorImag a₁ b c + associatorImag a₂ b c :=
  Subtype.ext (associator_add_left a₁.val a₂.val b.val c.val)

/-- Middle additivity of `associatorImag`. -/
theorem associatorImag_add_middle (a b₁ b₂ c : imaginary R) :
    associatorImag a (b₁ + b₂) c = associatorImag a b₁ c + associatorImag a b₂ c :=
  Subtype.ext (associator_add_middle a.val b₁.val b₂.val c.val)

/-- Right additivity of `associatorImag`. -/
theorem associatorImag_add_right (a b c₁ c₂ : imaginary R) :
    associatorImag a b (c₁ + c₂) = associatorImag a b c₁ + associatorImag a b c₂ :=
  Subtype.ext (associator_add_right a.val b.val c₁.val c₂.val)

/-- Left scalar compatibility of `associatorImag`. -/
theorem associatorImag_smul_left (r : R) (a b c : imaginary R) :
    associatorImag (r • a) b c = r • associatorImag a b c :=
  Subtype.ext (associator_smul_left r a.val b.val c.val)

/-- Middle scalar compatibility of `associatorImag`. -/
theorem associatorImag_smul_middle (r : R) (a b c : imaginary R) :
    associatorImag a (r • b) c = r • associatorImag a b c :=
  Subtype.ext (associator_smul_middle r a.val b.val c.val)

/-- Right scalar compatibility of `associatorImag`. -/
theorem associatorImag_smul_right (r : R) (a b c : imaginary R) :
    associatorImag a b (r • c) = r • associatorImag a b c :=
  Subtype.ext (associator_smul_right r a.val b.val c.val)

/-- Cyclic symmetry of `associatorImag`: $[b, c, a] = [a, b, c]$. -/
theorem associatorImag_rotate (a b c : imaginary R) :
    associatorImag b c a = associatorImag a b c := by
  rw [associatorImag_swap_right, associatorImag_swap_left, neg_neg]

end Ring

section QuatVanishing

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

private lemma span_quat_eq_adjoin (a b : imaginary R) :
    Submodule.span R ({1, a.val, b.val, cross a.val b.val} : Set (CayleyDickson ℍ[R])) =
      (NonUnitalAlgebra.adjoin R ({1, a.val, b.val} : Set (CayleyDickson ℍ[R]))).toSubmodule := by
  rw [adjoin_toSubmodule_eq_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · rw [cross_eq_mul_add_smul_one a.property b.property]
      exact add_mem (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · have hmul : a.val * b.val =
        cross a.val b.val - imaginaryForm a.val b.val • (1 : CayleyDickson ℍ[R]) :=
        eq_sub_of_add_eq (cross_eq_mul_add_smul_one a.property b.property).symm
      rw [hmul]
      exact sub_mem (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- **Quaternion-subalgebra associator vanishing**: any three elements of the quaternionic
subalgebra $\mathrm{span}_R\{1, a, b, a \times b\}$ associate trivially: $[x, y, z] = 0$. -/
theorem associator_eq_zero_of_mem_span_quat {a b : imaginary R} {x y z : CayleyDickson ℍ[R]}
    (hx : x ∈ Submodule.span R ({1, a.val, b.val, cross a.val b.val} : Set (CayleyDickson ℍ[R])))
    (hy : y ∈ Submodule.span R ({1, a.val, b.val, cross a.val b.val} : Set (CayleyDickson ℍ[R])))
    (hz : z ∈ Submodule.span R ({1, a.val, b.val, cross a.val b.val} : Set (CayleyDickson ℍ[R]))) :
    associator x y z = 0 := by
  rw [span_quat_eq_adjoin, NonUnitalSubalgebra.mem_toSubmodule] at hx hy hz
  exact sub_eq_zero.mpr (mul_assoc_of_mem_adjoin hx hy hz)

end QuatVanishing

private lemma mem_span_quat_of_mem_quatSubalgebraImag {a b z : imaginary ℝ}
    (hz : z ∈ quatSubalgebraImag a b) :
    z.val ∈ Submodule.span ℝ ({1, a.val, b.val, cross a.val b.val} : Set DivisionOctonionReal) := by
  rw [quatSubalgebraImag_def] at hz
  induction hz using Submodule.span_induction with
  | mem w hw =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx => exact Submodule.smul_mem _ _ hx

/-- Any three elements of `quatSubalgebraImag a b` have vanishing associator. -/
theorem associatorImag_eq_zero_of_mem_quatSubalgebraImag_all {a b x y z : imaginary ℝ}
    (hx : x ∈ quatSubalgebraImag a b) (hy : y ∈ quatSubalgebraImag a b)
    (hz : z ∈ quatSubalgebraImag a b) :
    associatorImag x y z = 0 :=
  Subtype.ext <| associator_eq_zero_of_mem_span_quat
    (mem_span_quat_of_mem_quatSubalgebraImag hx)
    (mem_span_quat_of_mem_quatSubalgebraImag hy)
    (mem_span_quat_of_mem_quatSubalgebraImag hz)

/-- **Quaternion-subalgebra vanishing**: if $c \in \mathrm{quatSubalgebraImag}\,a\,b$, then
$[a, b, c] = 0$. -/
theorem associatorImag_eq_zero_of_mem_quatSubalgebraImag {a b c : imaginary ℝ}
    (hc : c ∈ quatSubalgebraImag a b) :
    associatorImag a b c = 0 :=
  associatorImag_eq_zero_of_mem_quatSubalgebraImag_all
    (left_mem_quatSubalgebraImag a b) (right_mem_quatSubalgebraImag a b) hc

/-- Collinear characterization: when $a \ne 0$ and $a \times b = 0$, $b$ is the orthogonal
projection of $b$ onto $a$. -/
theorem eq_proj_smul_of_imaginaryCross_eq_zero {a b : imaginary ℝ}
    (ha : a ≠ 0) (hab : imaginaryCross a b = 0) :
    b = (⟪a, b⟫_ℝ / ‖a‖ ^ 2) • a := by
  let r : ℝ := ⟪a, b⟫_ℝ / ‖a‖ ^ 2
  let w : imaginary ℝ := b - r • a
  have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have haw : ⟪a, w⟫_ℝ = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, r]
    field_simp [ha2]
    ring
  have hcross_w : imaginaryCross a w = 0 := by
    simp only [w, imaginaryCross_add_right, sub_eq_add_neg, imaginaryCross_neg_right,
      imaginaryCross_smul_right, imaginaryCross_self, smul_zero, neg_zero, add_zero, hab]
  have hnorm_w : ‖a‖ ^ 2 * ‖w‖ ^ 2 = 0 := by
    have hsq := norm_imaginaryCross_sq a w
    rw [hcross_w, norm_zero, zero_pow two_ne_zero, haw, zero_pow two_ne_zero, sub_zero] at hsq
    exact hsq.symm
  have hw0 : w = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hnorm_w).resolve_left ha2))
  exact sub_eq_zero.mp hw0

/-- Vanishing of the associator when the first two imaginary arguments have zero cross product. -/
theorem associatorImag_eq_zero_of_imaginaryCross_eq_zero {a b c : imaginary ℝ}
    (hab : imaginaryCross a b = 0) :
    associatorImag a b c = 0 := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [eq_proj_smul_of_imaginaryCross_eq_zero ha hab, associatorImag_smul_middle,
      associatorImag_self_left, smul_zero]

/-- Gram--Schmidt orthonormal reduction of an imaginary pair $(a, b)$ with $a \times b \ne 0$,
preserving the quaternionic subspace `quatSubalgebraImag a b`. -/
theorem exists_orthonormal_pair_of_imaginaryCross_ne_zero {a b : imaginary ℝ}
    (hab : imaginaryCross a b ≠ 0) :
    ∃ u v : imaginary ℝ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      a = ‖a‖ • u ∧
      b = ⟪b, u⟫_ℝ • u + (‖a‖⁻¹ * ‖imaginaryCross a b‖) • v ∧
      imaginaryCross a b = ‖imaginaryCross a b‖ • imaginaryCross u v ∧
      quatSubalgebraImag a b = quatSubalgebraImag u v := by
  have ha0 : a ≠ 0 := by
    intro h0
    apply hab
    rw [h0, imaginaryCross_zero_left]
  let u : imaginary ℝ := ‖a‖⁻¹ • a
  have hu : ‖u‖ = 1 := norm_smul_inv_norm ha0
  have ha_eq : a = ‖a‖ • u := (smul_inv_smul₀ (norm_ne_zero_iff.mpr ha0) a).symm
  let r : ℝ := ⟪b, u⟫_ℝ
  let w : imaginary ℝ := b - r • u
  have huw : ⟪u, w⟫_ℝ = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one, real_inner_comm b u, r, sub_self]
  have hcross_ab : imaginaryCross a b = ‖a‖ • imaginaryCross u w := by
    have hb_eq : b = r • u + w := (add_sub_cancel _ _).symm
    conv_lhs => rw [ha_eq, hb_eq]
    rw [imaginaryCross_smul_left, imaginaryCross_add_right, imaginaryCross_smul_right,
      imaginaryCross_self, smul_zero, zero_add]
  have hw0 : w ≠ 0 := by
    intro hw
    apply hab
    rw [hcross_ab, hw, imaginaryCross_zero_right, smul_zero]
  let v : imaginary ℝ := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hw0
  have huv : ⟪u, v⟫_ℝ = 0 := by simp [v, inner_smul_right, huw]
  have hw_eq : w = ‖w‖ • v := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hw0) w).symm
  have hcross_uv_norm : ‖imaginaryCross u v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_imaginaryCross_sq, hu, hv, huv]
    norm_num
  have hcross_eq : imaginaryCross a b = (‖a‖ * ‖w‖) • imaginaryCross u v := by
    rw [hcross_ab]
    nth_rw 1 [hw_eq]
    rw [imaginaryCross_smul_right, smul_smul]
  have hcross_norm : ‖imaginaryCross a b‖ = ‖a‖ * ‖w‖ := by
    nth_rw 1 [hcross_eq]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      hcross_uv_norm, mul_one]
  have hs : ‖w‖ = ‖a‖⁻¹ * ‖imaginaryCross a b‖ := by
    rw [hcross_norm, _root_.inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr ha0)]
  have hb_eq : b = r • u + (‖a‖⁻¹ * ‖imaginaryCross a b‖) • v := by
    rw [← hs, ← hw_eq]
    exact (add_sub_cancel _ _).symm
  have hcross_eq' : imaginaryCross a b = ‖imaginaryCross a b‖ • imaginaryCross u v := by
    have h := hcross_eq
    rw [← hcross_norm] at h
    exact h
  have hspan : quatSubalgebraImag a b = quatSubalgebraImag u v := by
    rw [quatSubalgebraImag_def, quatSubalgebraImag_def]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · rw [ha_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · rw [hb_eq]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · rw [hcross_eq']
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · refine Submodule.smul_mem _ _ (sub_mem (Submodule.subset_span (by simp)) ?_)
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · have hne : ‖imaginaryCross a b‖ ≠ 0 := norm_ne_zero_iff.mpr hab
        have heq : imaginaryCross u v = ‖imaginaryCross a b‖⁻¹ • imaginaryCross a b := by
          nth_rw 2 [hcross_eq']
          rw [inv_smul_smul₀ hne]
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  exact ⟨u, v, hu, hv, huv, ha_eq, hb_eq, hcross_eq', hspan⟩

end AlternatingVanishing

/-! ### 2. Order-gate identity -/

section OrderGate

/-- Self-orthogonality of the associator in its third slot: $\langle [a, b, c], c \rangle = 0$. -/
theorem inner_associatorImag_self_right (a b c : imaginary ℝ) :
    ⟪associatorImag a b c, c⟫_ℝ = 0 := by
  rw [inner_eq_imaginaryForm, coe_associatorImag, imaginaryForm_apply, associator_apply, sub_mul,
    sub_fst, Quaternion.re_sub, re_mul_mul (a.val * b.val) c.val c.val, re_mul_mul a.val b.val
        (c.val * c.val),
    ← right_alternative b.val c.val, ← re_mul_mul a.val (b.val * c.val) c.val, sub_self, neg_zero]

/-- Skew-adjointness of `associatorImag a b` with respect to the inner product on `imaginary ℝ`. -/
theorem inner_associatorImag_skew (a b x y : imaginary ℝ) :
    ⟪associatorImag a b x, y⟫_ℝ = -⟪x, associatorImag a b y⟫_ℝ := by
  have hsum := inner_associatorImag_self_right a b (x + y)
  rw [associatorImag_add_right, inner_add_left, inner_add_right, inner_add_right,
    inner_associatorImag_self_right a b x, inner_associatorImag_self_right a b y,
    zero_add, add_zero] at hsum
  have hcomm : ⟪associatorImag a b y, x⟫_ℝ = ⟪x, associatorImag a b y⟫_ℝ := real_inner_comm _ _
  linarith

/-- The **order-gate operator** $G_{a, b}(x) = [a, b, x]$ as a continuous $\mathbb{R}$-linear
endomorphism of `imaginary ℝ`. -/
noncomputable def orderGateOp (a b : imaginary ℝ) : imaginary ℝ →L[ℝ] imaginary ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ associatorImag a b x
      map_add' := fun x y ↦ associatorImag_add_right a b x y
      map_smul' := fun r x ↦ associatorImag_smul_right r a b x }

/-- Definitional unfolding of `Octonion.SphericalGeometry.orderGateOp`. -/
theorem orderGateOp_def (a b : imaginary ℝ) :
    ⇑(orderGateOp a b) = associatorImag a b := by
  rfl

/-- Evaluation of `Octonion.SphericalGeometry.orderGateOp`. -/
@[simp, grind =]
theorem orderGateOp_apply (a b x : imaginary ℝ) :
    orderGateOp a b x = associatorImag a b x := by
  rfl

/-- Left additivity of `orderGateOp`. -/
theorem orderGateOp_add_left (a₁ a₂ b : imaginary ℝ) :
    orderGateOp (a₁ + a₂) b = orderGateOp a₁ b + orderGateOp a₂ b := by
  ext1 x; simp [associatorImag_add_left]

/-- Right additivity of `orderGateOp`. -/
theorem orderGateOp_add_right (a b₁ b₂ : imaginary ℝ) :
    orderGateOp a (b₁ + b₂) = orderGateOp a b₁ + orderGateOp a b₂ := by
  ext1 x; simp [associatorImag_add_middle]

/-- Left scalar compatibility of `orderGateOp`. -/
theorem orderGateOp_smul_left (r : ℝ) (a b : imaginary ℝ) :
    orderGateOp (r • a) b = r • orderGateOp a b := by
  ext1 x; simp [associatorImag_smul_left]

/-- Right scalar compatibility of `orderGateOp`. -/
theorem orderGateOp_smul_right (r : ℝ) (a b : imaginary ℝ) :
    orderGateOp a (r • b) = r • orderGateOp a b := by
  ext1 x; simp [associatorImag_smul_middle]

/-- Antisymmetry of `orderGateOp` in its two generating arguments. -/
theorem orderGateOp_swap (a b : imaginary ℝ) :
    orderGateOp b a = -orderGateOp a b := by
  ext1 x
  simp only [orderGateOp_apply, neg_apply]
  exact associatorImag_swap_left a b x

@[simp]
theorem orderGateOp_self (a : imaginary ℝ) : orderGateOp a a = 0 := by
  ext1 x; simp

/-- `orderGateOp a b` vanishes on `quatSubalgebraImag a b`. -/
theorem orderGateOp_eq_zero_of_mem_quatSubalgebraImag {a b c : imaginary ℝ}
    (hc : c ∈ quatSubalgebraImag a b) :
    orderGateOp a b c = 0 :=
  associatorImag_eq_zero_of_mem_quatSubalgebraImag hc

/-- Skew-adjointness of `orderGateOp a b`:
$\langle G_{a,b} x, y \rangle = -\langle x, G_{a,b} y \rangle$. -/
theorem inner_orderGateOp_skew (a b x y : imaginary ℝ) :
    ⟪orderGateOp a b x, y⟫_ℝ = -⟪x, orderGateOp a b y⟫_ℝ :=
  inner_associatorImag_skew a b x y

private def stdE₁ : imaginary ℝ := ⟨⟨⟨0, 1, 0, 0⟩, 0⟩, mem_imaginary_iff_re.mpr rfl⟩

private def stdE₂ : imaginary ℝ := ⟨⟨⟨0, 0, 1, 0⟩, 0⟩, mem_imaginary_iff_re.mpr rfl⟩

private def stdE₃ : imaginary ℝ := ⟨⟨0, 1⟩, mem_imaginary_iff_re.mpr rfl⟩

private def stdE₄ : imaginary ℝ := ⟨⟨⟨0, 0, 0, 1⟩, 0⟩, mem_imaginary_iff_re.mpr rfl⟩

private def stdE₅ : imaginary ℝ := ⟨⟨0, ⟨0, 1, 0, 0⟩⟩, mem_imaginary_iff_re.mpr rfl⟩

private def stdE₆ : imaginary ℝ := ⟨⟨0, ⟨0, 0, 1, 0⟩⟩, mem_imaginary_iff_re.mpr rfl⟩

private def stdE₇ : imaginary ℝ := ⟨⟨0, ⟨0, 0, 0, 1⟩⟩, mem_imaginary_iff_re.mpr rfl⟩

private lemma norm_stdE₁ : ‖stdE₁‖ = 1 := by
  rw [← Submodule.norm_coe stdE₁, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    DivisionOctonionReal.norm_sq_eq_sum]
  norm_num [stdE₁]

private lemma norm_stdE₂ : ‖stdE₂‖ = 1 := by
  rw [← Submodule.norm_coe stdE₂, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    DivisionOctonionReal.norm_sq_eq_sum]
  norm_num [stdE₂]

private lemma inner_stdE₁_stdE₂ : ⟪stdE₁, stdE₂⟫_ℝ = 0 := by
  rw [Submodule.coe_inner, inner_def, Quaternion.inner_def, Quaternion.inner_def]
  norm_num [stdE₁, stdE₂]

private lemma stdE₄_eq_cross : imaginaryCross stdE₁ stdE₂ = stdE₄ := by
  ext1
  rw [coe_imaginaryCross, cross_apply, invOf_eq_inv]
  ext <;> simp [stdE₁, stdE₂, stdE₄]; norm_num

private lemma orderGateOp_std_on_basis :
    orderGateOp stdE₁ stdE₂ stdE₃ = (2 : ℝ) • stdE₇ ∧
    orderGateOp stdE₁ stdE₂ stdE₇ = (-2 : ℝ) • stdE₃ ∧
    orderGateOp stdE₁ stdE₂ stdE₅ = (-2 : ℝ) • stdE₆ ∧
    orderGateOp stdE₁ stdE₂ stdE₆ = (2 : ℝ) • stdE₅ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext1; rw [orderGateOp_apply, coe_associatorImag, associator_apply]
    ext <;> simp [stdE₁, stdE₂, stdE₃, stdE₇]; norm_num
  · ext1; rw [orderGateOp_apply, coe_associatorImag, associator_apply]
    ext <;> simp [stdE₁, stdE₂, stdE₃, stdE₇]; norm_num
  · ext1; rw [orderGateOp_apply, coe_associatorImag, associator_apply]
    ext <;> simp [stdE₁, stdE₂, stdE₅, stdE₆]; norm_num
  · ext1; rw [orderGateOp_apply, coe_associatorImag, associator_apply]
    ext <;> simp [stdE₁, stdE₂, stdE₅, stdE₆]; norm_num

private lemma orderGateOp_comp_orderGateOp_std :
    (orderGateOp stdE₁ stdE₂).comp (orderGateOp stdE₁ stdE₂) =
      (-4 : ℝ) • (quatSubalgebraImag stdE₁ stdE₂)ᗮ.starProjection := by
  have horth_basis :
      stdE₃ ∈ (quatSubalgebraImag stdE₁ stdE₂)ᗮ ∧
      stdE₅ ∈ (quatSubalgebraImag stdE₁ stdE₂)ᗮ ∧
      stdE₆ ∈ (quatSubalgebraImag stdE₁ stdE₂)ᗮ ∧
      stdE₇ ∈ (quatSubalgebraImag stdE₁ stdE₂)ᗮ := by
    simp only [mem_orthogonal_quatSubalgebraImag_iff, stdE₄_eq_cross, Submodule.coe_inner,
      inner_def, Quaternion.inner_def, Quaternion.inner_def]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
      norm_num [stdE₁, stdE₂, stdE₃, stdE₄, stdE₅, stdE₆, stdE₇]
  ext1 x
  let xq : imaginary ℝ := x.val.fst.imI • stdE₁ + x.val.fst.imJ • stdE₂ + x.val.fst.imK • stdE₄
  let xo : imaginary ℝ :=
    x.val.snd.re • stdE₃ + x.val.snd.imI • stdE₅ + x.val.snd.imJ • stdE₆ + x.val.snd.imK • stdE₇
  have hxq : xq ∈ quatSubalgebraImag stdE₁ stdE₂ :=
    add_mem (add_mem (Submodule.smul_mem _ _ (left_mem_quatSubalgebraImag _ _))
      (Submodule.smul_mem _ _ (right_mem_quatSubalgebraImag _ _)))
      (by rw [← stdE₄_eq_cross]
          exact Submodule.smul_mem _ _ (imaginaryCross_mem_quatSubalgebraImag _ _))
  have hxo : xo ∈ (quatSubalgebraImag stdE₁ stdE₂)ᗮ :=
    add_mem (add_mem (add_mem (Submodule.smul_mem _ _ horth_basis.1)
      (Submodule.smul_mem _ _ horth_basis.2.1)) (Submodule.smul_mem _ _ horth_basis.2.2.1))
      (Submodule.smul_mem _ _ horth_basis.2.2.2)
  have hx_split : x = xq + xo := by
    ext1
    have hre : x.val.fst.re = 0 := mem_imaginary_iff_re.mp x.property
    ext <;> simp [xq, xo, stdE₁, stdE₂, stdE₃, stdE₄, stdE₅, stdE₆, stdE₇, hre]
  have hproj : (quatSubalgebraImag stdE₁ stdE₂)ᗮ.starProjection x = xo :=
    Submodule.eq_starProjection_of_mem_orthogonal' hxo
      (Submodule.le_orthogonal_orthogonal _ hxq) (by rw [hx_split, add_comm])
  have hgate_xq : orderGateOp stdE₁ stdE₂ xq = 0 :=
    orderGateOp_eq_zero_of_mem_quatSubalgebraImag hxq
  have hgate_xo : orderGateOp stdE₁ stdE₂ (orderGateOp stdE₁ stdE₂ xo) = (-4 : ℝ) • xo := by
    obtain ⟨h3, h7, h5, h6⟩ := orderGateOp_std_on_basis
    simp only [xo, map_add, map_smul, h3, h5, h6, h7, smul_smul]
    module
  simp only [ContinuousLinearMap.comp_apply, smul_apply, hproj]
  conv_lhs => rw [hx_split, map_add, hgate_xq, zero_add, hgate_xo]

end OrderGate

section AlgAutOrderGate

/-- Every automorphism commutes with `associatorImag`. -/
@[simp]
theorem map_associatorImag (f : AlgAut) (a b c : imaginary ℝ) :
    f.restrictImag (associatorImag a b c) =
      associatorImag (f.restrictImag a) (f.restrictImag b) (f.restrictImag c) := by
  ext1
  exact f.map_associator a.val b.val c.val

/-- Every automorphism intertwines `orderGateOp`. -/
theorem restrictImag_orderGateOp (f : AlgAut) (a b x : imaginary ℝ) :
    f.restrictImag (orderGateOp a b x) =
      orderGateOp (f.restrictImag a) (f.restrictImag b) (f.restrictImag x) :=
  map_associatorImag f a b x

/-- Every automorphism intertwines orthogonal projection onto `(quatSubalgebraImag a b)ᗮ`. -/
theorem restrictImag_orthogonal_starProjection (f : AlgAut) (a b x : imaginary ℝ) :
    f.restrictImag ((quatSubalgebraImag a b)ᗮ.starProjection x) =
      (quatSubalgebraImag (f.restrictImag a) (f.restrictImag b))ᗮ.starProjection
        (f.restrictImag x) := by
  let K := quatSubalgebraImag a b
  let K' := quatSubalgebraImag (f.restrictImag a) (f.restrictImag b)
  refine (Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_).symm
  · intro y hy
    have hy_map : y ∈ K.map (f.restrictImag : imaginary ℝ →ₗ[ℝ] imaginary ℝ) := by
      rw [f.map_quatSubalgebraImag a b]
      exact hy
    rcases hy_map with ⟨z, hz, rfl⟩
    change ⟪f.restrictImag z, f.restrictImag (Kᗮ.starProjection x)⟫_ℝ = 0
    rw [f.restrictImag.inner_map_map]
    exact Submodule.inner_right_of_mem_orthogonal hz (Submodule.starProjection_apply_mem Kᗮ x)
  · have hsub : f.restrictImag x - f.restrictImag (Kᗮ.starProjection x) =
        f.restrictImag (K.starProjection x) := by
      rw [← _root_.map_sub]
      congr 1
      have hsum := K.starProjection_add_starProjection_orthogonal x
      exact sub_eq_of_eq_add hsum.symm
    rw [hsub]
    have hmem : f.restrictImag (K.starProjection x) ∈ K' := by
      change f.restrictImag (K.starProjection x) ∈
        quatSubalgebraImag (f.restrictImag a) (f.restrictImag b)
      rw [← f.map_quatSubalgebraImag a b]
      exact Submodule.mem_map_of_mem (Submodule.starProjection_apply_mem K x)
    exact Submodule.le_orthogonal_orthogonal K' hmem

end AlgAutOrderGate

section OrderGateMain

/-- **Order-gate identity**: for all $a, b \in \mathrm{Im}\,\mathbb{O}$, the square of the
order-gate operator $G_{a, b}(x) = [a, b, x]$ is a nonpositive scalar multiple of the orthogonal
projection onto $\mathrm{quatSubalgebraImag}(a, b)^\perp$:
$G_{a, b}^2 = -4 \|a \times b\|^2 \, P_{\mathrm{quatSubalgebraImag}(a, b)^\perp}$. -/
theorem orderGateOp_comp_orderGateOp (a b : imaginary ℝ) :
    (orderGateOp a b).comp (orderGateOp a b) =
      -(4 * ‖imaginaryCross a b‖ ^ 2) • (quatSubalgebraImag a b)ᗮ.starProjection := by
  by_cases hab : imaginaryCross a b = 0
  · ext1 x
    simp only [ContinuousLinearMap.comp_apply, hab, norm_zero, zero_pow two_ne_zero, mul_zero,
      neg_zero, zero_smul]
    exact associatorImag_eq_zero_of_imaginaryCross_eq_zero hab
  · obtain ⟨u, v, hu, hv, huv, ha_eq, hb_eq, _, hspan⟩ :=
      exists_orthonormal_pair_of_imaginaryCross_ne_zero hab
    obtain ⟨f, hfu, hfv⟩ := AlgAut.exists_map_pair_eq
      (a := stdE₁) (b := stdE₂) (a' := u) (b' := v)
      (by rw [norm_stdE₁, hu]) (by rw [norm_stdE₂, hv]) (by rw [inner_stdE₁_stdE₂, huv])
    have huv_gate : (orderGateOp u v).comp (orderGateOp u v) =
        (-4 : ℝ) • (quatSubalgebraImag u v)ᗮ.starProjection := by
      ext1 x
      let y := f.restrictImag.symm x
      have hxy : f.restrictImag y = x := f.restrictImag.apply_symm_apply x
      have hstd := congrArg (fun op : imaginary ℝ →L[ℝ] imaginary ℝ ↦ f.restrictImag (op y))
        orderGateOp_comp_orderGateOp_std
      simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul] at hstd
      rw [restrictImag_orderGateOp f, restrictImag_orderGateOp f,
        restrictImag_orthogonal_starProjection f, hfu, hfv, hxy] at hstd
      exact hstd
    have hgate_ab :
        orderGateOp a b = (‖a‖ * (‖a‖⁻¹ * ‖imaginaryCross a b‖)) • orderGateOp u v := by
      ext1 x
      conv_lhs => rw [ha_eq, hb_eq]
      simp only [orderGateOp_apply, associatorImag_smul_left, associatorImag_add_middle,
        associatorImag_smul_middle, associatorImag_self_left, smul_zero, zero_add,
        smul_apply, smul_smul]
      rw [mul_comm (‖a‖⁻¹ * ‖imaginaryCross a b‖) ‖a‖]
    have ha0 : ‖a‖ ≠ 0 := by
      intro ha_norm
      apply hab
      rw [norm_eq_zero.mp ha_norm, imaginaryCross_zero_left]
    have hcoeff : ‖a‖ * (‖a‖⁻¹ * ‖imaginaryCross a b‖) = ‖imaginaryCross a b‖ :=
      _root_.mul_inv_cancel_left₀ ha0 _
    rw [hgate_ab, hcoeff]
    ext1 x
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul]
    have hcomp := congrArg (fun op : imaginary ℝ →L[ℝ] imaginary ℝ ↦ op x) huv_gate
    simp only [ContinuousLinearMap.comp_apply, smul_apply] at hcomp
    rw [hcomp, hspan, smul_smul, smul_smul]
    congr 1
    ring

/-- Squared norm of `associatorImag a b c` in terms of the orthogonal projection onto
`(quatSubalgebraImag a b)ᗮ`. -/
theorem norm_sq_associatorImag (a b c : imaginary ℝ) :
    ‖associatorImag a b c‖ ^ 2 =
      4 * ‖imaginaryCross a b‖ ^ 2 * ‖(quatSubalgebraImag a b)ᗮ.starProjection c‖ ^ 2 := by
  have h1 : ‖associatorImag a b c‖ ^ 2 = -⟪c, (orderGateOp a b).comp (orderGateOp a b) c⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← orderGateOp_apply a b c, inner_orderGateOp_skew]
    rfl
  rw [h1, orderGateOp_comp_orderGateOp]
  simp only [smul_apply, inner_smul_right, neg_mul, neg_neg]
  congr 1
  let K := quatSubalgebraImag a b
  have hp : ⟪Kᗮ.starProjection c, c⟫_ℝ = ‖Kᗮ.starProjection c‖ ^ 2 := by
    have hsplit := (K.starProjection_add_starProjection_orthogonal c).symm
    have horth : ⟪Kᗮ.starProjection c, K.starProjection c⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (K.starProjection_apply_mem c)
        (Kᗮ.starProjection_apply_mem c)
    nth_rw 2 [hsplit]
    rw [inner_add_right, horth, zero_add, real_inner_self_eq_norm_sq]
  rw [real_inner_comm, hp]

/-- For every $x \in \mathrm{quatSubalgebraImag}(a, b)^\perp$,
$\|[a, b, x]\| = 2 \|a \times b\| \, \|x\|$. -/
theorem norm_associatorImag_of_mem_orthogonal {a b x : imaginary ℝ}
    (hx : x ∈ (quatSubalgebraImag a b)ᗮ) :
    ‖associatorImag a b x‖ = 2 * ‖imaginaryCross a b‖ * ‖x‖ := by
  have hsq : ‖associatorImag a b x‖ ^ 2 = (2 * ‖imaginaryCross a b‖ * ‖x‖) ^ 2 := by
    rw [norm_sq_associatorImag, (quatSubalgebraImag a b)ᗮ.starProjection_eq_self_iff.mpr hx]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end OrderGateMain

/-! ### 3. Escaping volume formula -/

section EscapingVolume

/-- **Escaping volume identity**: for all $a, b, c \in \mathrm{Im}\,\mathbb{O}$,
$\|[a, b, c]\| = 2 \|a \times b\| \, \mathrm{dist}(c, \mathrm{quatSubalgebraImag}(a, b))$. -/
theorem norm_associatorImag_eq_two_mul_norm_cross_mul_infDist (a b c : imaginary ℝ) :
    ‖associatorImag a b c‖ = 2 * ‖imaginaryCross a b‖ *
      Metric.infDist c (quatSubalgebraImag a b : Set (imaginary ℝ)) := by
  let K := quatSubalgebraImag a b
  have hsplit : c = K.starProjection c + Kᗮ.starProjection c :=
    (K.starProjection_add_starProjection_orthogonal c).symm
  have hvan : associatorImag a b (K.starProjection c) = 0 :=
    associatorImag_eq_zero_of_mem_quatSubalgebraImag (K.starProjection_apply_mem c)
  have heq : associatorImag a b c = associatorImag a b (Kᗮ.starProjection c) := by
    conv_lhs => rw [hsplit, associatorImag_add_right, hvan, zero_add]
  rw [heq, norm_associatorImag_of_mem_orthogonal (Kᗮ.starProjection_apply_mem c),
    Kᗮ.norm_starProjection_eq_infDist c, K.orthogonal_orthogonal]

/-- When $a \times b \ne 0$, the associator $[a, b, c]$ vanishes if and only if
$c \in \mathrm{quatSubalgebraImag}(a, b)$. -/
theorem associatorImag_eq_zero_iff_mem_quatSubalgebraImag {a b c : imaginary ℝ}
    (hab : imaginaryCross a b ≠ 0) :
    associatorImag a b c = 0 ↔ c ∈ quatSubalgebraImag a b := by
  have hclosed : IsClosed (quatSubalgebraImag a b : Set (imaginary ℝ)) :=
    (quatSubalgebraImag a b).isClosed_of_finiteDimensional
  have hne : (quatSubalgebraImag a b : Set (imaginary ℝ)).Nonempty :=
    ⟨0, (quatSubalgebraImag a b).zero_mem⟩
  have h2cross : 2 * ‖imaginaryCross a b‖ ≠ 0 :=
    mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr hab)
  rw [← norm_eq_zero, norm_associatorImag_eq_two_mul_norm_cross_mul_infDist, mul_eq_zero,
    or_iff_right h2cross, ← hclosed.mem_iff_infDist_zero hne]
  rfl

end EscapingVolume

/-! ### 4. Triple invariants and the octonionic Pythagorean identity -/

section OctPythagorean

/-- The scalar triple invariant (associative $3$-form)
$I_4(a, b, c) = \langle a \times b, c \rangle$. -/
noncomputable def scalarThreeForm (a b c : imaginary ℝ) : ℝ :=
  ⟪imaginaryCross a b, c⟫_ℝ

/-- Definitional unfolding of `Octonion.SphericalGeometry.scalarThreeForm`. -/
theorem scalarThreeForm_def (a b c : imaginary ℝ) :
    scalarThreeForm a b c = ⟪imaginaryCross a b, c⟫_ℝ := by
  rfl

/-- Identification of `scalarThreeForm` with `associativeForm` on `DivisionOctonionReal`. -/
theorem scalarThreeForm_eq_associativeForm (a b c : imaginary ℝ) :
    scalarThreeForm a b c = associativeForm a.val b.val c.val := by
  rw [scalarThreeForm_def, inner_eq_imaginaryForm, coe_imaginaryCross, associativeForm_apply]

/-- Swapping the first two arguments negates `scalarThreeForm`. -/
theorem scalarThreeForm_swap_left (a b c : imaginary ℝ) :
    scalarThreeForm b a c = -scalarThreeForm a b c := by
  rw [scalarThreeForm_def, scalarThreeForm_def, imaginaryCross_swap, inner_neg_left]

/-- Cyclic invariance of `scalarThreeForm`. -/
theorem scalarThreeForm_rotate (a b c : imaginary ℝ) :
    scalarThreeForm b c a = scalarThreeForm a b c :=
  inner_imaginaryCross_rotate a b c

/-- Swapping the last two arguments negates `scalarThreeForm`. -/
theorem scalarThreeForm_swap_right (a b c : imaginary ℝ) :
    scalarThreeForm a c b = -scalarThreeForm a b c := by
  rw [← scalarThreeForm_rotate a c b, scalarThreeForm_swap_left, scalarThreeForm_rotate]

@[simp]
theorem scalarThreeForm_self_left (a c : imaginary ℝ) : scalarThreeForm a a c = 0 := by
  simp [scalarThreeForm_def]

@[simp]
theorem scalarThreeForm_self_right (a b : imaginary ℝ) : scalarThreeForm a b b = 0 := by
  rw [← scalarThreeForm_rotate, scalarThreeForm_self_left]

@[simp]
theorem scalarThreeForm_self_outer (a b : imaginary ℝ) : scalarThreeForm a b a = 0 := by
  rw [scalarThreeForm_rotate, scalarThreeForm_self_left]

/-- First-argument additivity of `scalarThreeForm`. -/
theorem scalarThreeForm_add_left (a₁ a₂ b c : imaginary ℝ) :
    scalarThreeForm (a₁ + a₂) b c = scalarThreeForm a₁ b c + scalarThreeForm a₂ b c := by
  simp only [scalarThreeForm_def, imaginaryCross_add_left, inner_add_left]

/-- Second-argument additivity of `scalarThreeForm`. -/
theorem scalarThreeForm_add_middle (a b₁ b₂ c : imaginary ℝ) :
    scalarThreeForm a (b₁ + b₂) c = scalarThreeForm a b₁ c + scalarThreeForm a b₂ c := by
  simp only [scalarThreeForm_def, imaginaryCross_add_right, inner_add_left]

/-- Third-argument additivity of `scalarThreeForm`. -/
theorem scalarThreeForm_add_right (a b c₁ c₂ : imaginary ℝ) :
    scalarThreeForm a b (c₁ + c₂) = scalarThreeForm a b c₁ + scalarThreeForm a b c₂ := by
  simp only [scalarThreeForm_def, inner_add_right]

/-- First-argument scalar homogeneity of `scalarThreeForm`. -/
theorem scalarThreeForm_smul_left (r : ℝ) (a b c : imaginary ℝ) :
    scalarThreeForm (r • a) b c = r * scalarThreeForm a b c := by
  simp only [scalarThreeForm_def, imaginaryCross_smul_left, real_inner_smul_left]

/-- Second-argument scalar homogeneity of `scalarThreeForm`. -/
theorem scalarThreeForm_smul_middle (r : ℝ) (a b c : imaginary ℝ) :
    scalarThreeForm a (r • b) c = r * scalarThreeForm a b c := by
  simp only [scalarThreeForm_def, imaginaryCross_smul_right, real_inner_smul_left]

/-- Third-argument scalar homogeneity of `scalarThreeForm`. -/
theorem scalarThreeForm_smul_right (r : ℝ) (a b c : imaginary ℝ) :
    scalarThreeForm a b (r • c) = r * scalarThreeForm a b c := by
  simp only [scalarThreeForm_def, real_inner_smul_right]

/-- The associator norm invariant $I_5(a, b, c) = \|[a, b, c]\|$. -/
noncomputable def assocNorm (a b c : imaginary ℝ) : ℝ :=
  ‖associatorImag a b c‖

/-- Definitional unfolding of `Octonion.SphericalGeometry.assocNorm`. -/
theorem assocNorm_def (a b c : imaginary ℝ) :
    assocNorm a b c = ‖associatorImag a b c‖ := by
  rfl

/-- Nonnegativity of `assocNorm`. -/
theorem assocNorm_nonneg (a b c : imaginary ℝ) : 0 ≤ assocNorm a b c :=
  norm_nonneg _

@[simp]
theorem assocNorm_eq_zero_iff (a b c : imaginary ℝ) :
    assocNorm a b c = 0 ↔ associatorImag a b c = 0 :=
  norm_eq_zero

/-- The $3 \times 3$ Gram determinant
$\mathrm{gramDet}_3(a, b, c) = \det(\mathrm{Gram}(a, b, c))$. -/
noncomputable def gramDet₃ (a b c : imaginary ℝ) : ℝ :=
  (Matrix.gram ℝ ![a, b, c]).det

/-- Definitional unfolding of `Octonion.SphericalGeometry.gramDet₃`. -/
theorem gramDet₃_def (a b c : imaginary ℝ) :
    gramDet₃ a b c = (Matrix.gram ℝ ![a, b, c]).det := by
  rfl

/-- Explicit polynomial expansion of the $3 \times 3$ Gram determinant in terms of squared norms
and pairwise inner products. -/
theorem gramDet₃_eq (a b c : imaginary ℝ) :
    gramDet₃ a b c =
      ‖a‖ ^ 2 * ‖b‖ ^ 2 * ‖c‖ ^ 2
        - ‖a‖ ^ 2 * ⟪b, c⟫_ℝ ^ 2 - ‖b‖ ^ 2 * ⟪a, c⟫_ℝ ^ 2 - ‖c‖ ^ 2 * ⟪a, b⟫_ℝ ^ 2
        + 2 * ⟪b, c⟫_ℝ * ⟪a, c⟫_ℝ * ⟪a, b⟫_ℝ := by
  rw [gramDet₃_def, Matrix.det_fin_three]
  simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    real_inner_self_eq_norm_sq, real_inner_comm b a, real_inner_comm c a, real_inner_comm c b]
  ring

/-- On the unit $6$-sphere ($‖a‖ = ‖b‖ = ‖c‖ = 1$), the Gram determinant simplifies to
$1 - \langle b, c \rangle^2 - \langle a, c \rangle^2 - \langle a, b \rangle^2
+ 2 \langle b, c \rangle \langle a, c \rangle \langle a, b \rangle$. -/
theorem gramDet₃_eq_of_unit {a b c : imaginary ℝ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    gramDet₃ a b c =
      1 - ⟪b, c⟫_ℝ ^ 2 - ⟪a, c⟫_ℝ ^ 2 - ⟪a, b⟫_ℝ ^ 2 + 2 * ⟪b, c⟫_ℝ * ⟪a, c⟫_ℝ * ⟪a, b⟫_ℝ := by
  rw [gramDet₃_eq, ha, hb, hc]
  ring

private lemma gramDet₃_orth_identity (na r s cu cv ce cp : ℝ) :
    (na * s) ^ 2 * ce ^ 2 + (na * s) ^ 2 * cp ^ 2 =
      na ^ 2 * (r ^ 2 + s ^ 2) * (cu ^ 2 + cv ^ 2 + ce ^ 2 + cp ^ 2)
        - na ^ 2 * (r * cu + s * cv) ^ 2 - (r ^ 2 + s ^ 2) * (na * cu) ^ 2
        - (cu ^ 2 + cv ^ 2 + ce ^ 2 + cp ^ 2) * (na * r) ^ 2
        + 2 * (r * cu + s * cv) * (na * cu) * (na * r) := by
  ring

private lemma octPythagorean_orthonormal_aux {u v a b c : imaginary ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (hspan : quatSubalgebraImag a b = quatSubalgebraImag u v)
    (na r s : ℝ) (ha_eq : a = na • u) (hb_eq : b = r • u + s • v)
    (hcross_eq : imaginaryCross a b = (na * s) • imaginaryCross u v)
    (hcross_norm : ‖imaginaryCross a b‖ = na * s) :
    scalarThreeForm a b c ^ 2 + (1 / 4 : ℝ) * assocNorm a b c ^ 2 = gramDet₃ a b c := by
  let e₃ := imaginaryCross u v
  let K := quatSubalgebraImag a b
  let c_perp := Kᗮ.starProjection c
  let cu : ℝ := ⟪u, c⟫_ℝ
  let cv : ℝ := ⟪v, c⟫_ℝ
  let ce : ℝ := ⟪e₃, c⟫_ℝ
  have he₃_norm : ‖e₃‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_imaginaryCross_sq, hu, hv, huv]; norm_num
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact huv
  have hue₃ : ⟪u, e₃⟫_ℝ = 0 := inner_self_imaginaryCross_left u v
  have hve₃ : ⟪v, e₃⟫_ℝ = 0 := inner_self_imaginaryCross_right u v
  have he₃_u : ⟪e₃, u⟫_ℝ = 0 := inner_imaginaryCross_self_left u v
  have he₃_v : ⟪e₃, v⟫_ℝ = 0 := inner_imaginaryCross_self_right u v
  have hK_perp : c - (cu • u + cv • v + ce • e₃) ∈ Kᗮ := by
    rw [show K = quatSubalgebraImag u v from hspan, mem_orthogonal_quatSubalgebraImag_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one, hvu, he₃_u, mul_zero, add_zero]
      dsimp only [cu]; rw [real_inner_comm, sub_self]
    · simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv, one_pow, mul_one, huv, he₃_v, mul_zero, zero_add,
        add_zero]
      dsimp only [cv]; rw [real_inner_comm, sub_self]
    · simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
      rw [real_inner_self_eq_norm_sq, he₃_norm, one_pow, mul_one, hue₃, hve₃, mul_zero,
        mul_zero, zero_add, zero_add]
      dsimp only [ce]; rw [real_inner_comm, sub_self]
  have hc_perp_eq : c_perp = c - (cu • u + cv • v + ce • e₃) := by
    refine Submodule.eq_starProjection_of_mem_orthogonal (K := Kᗮ) hK_perp ?_
    rw [sub_sub_cancel]
    have hK_mem : cu • u + cv • v + ce • e₃ ∈ K := by
      rw [show K = quatSubalgebraImag u v from hspan]
      exact add_mem (add_mem (Submodule.smul_mem _ _ (left_mem_quatSubalgebraImag _ _))
        (Submodule.smul_mem _ _ (right_mem_quatSubalgebraImag _ _)))
        (Submodule.smul_mem _ _ (imaginaryCross_mem_quatSubalgebraImag _ _))
    exact Submodule.le_orthogonal_orthogonal K hK_mem
  have hc_eq : c = cu • u + cv • v + ce • e₃ + c_perp := by rw [hc_perp_eq]; abel
  have hcp_u : ⟪c_perp, u⟫_ℝ = 0 :=
    (mem_orthogonal_quatSubalgebraImag_iff u v c_perp).mp
      (by rw [← hspan]; exact Submodule.coe_mem _) |>.1
  have hcp_v : ⟪c_perp, v⟫_ℝ = 0 :=
    (mem_orthogonal_quatSubalgebraImag_iff u v c_perp).mp
      (by rw [← hspan]; exact Submodule.coe_mem _) |>.2.1
  have hcp_e₃ : ⟪c_perp, e₃⟫_ℝ = 0 :=
    (mem_orthogonal_quatSubalgebraImag_iff u v c_perp).mp
      (by rw [← hspan]; exact Submodule.coe_mem _) |>.2.2
  have hucp : ⟪u, c_perp⟫_ℝ = 0 := by rw [real_inner_comm]; exact hcp_u
  have hvcp : ⟪v, c_perp⟫_ℝ = 0 := by rw [real_inner_comm]; exact hcp_v
  have hecp : ⟪e₃, c_perp⟫_ℝ = 0 := by rw [real_inner_comm]; exact hcp_e₃
  have hnorm_a : ‖a‖ ^ 2 = na ^ 2 := by
    rw [ha_eq, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  have hnorm_b : ‖b‖ ^ 2 = r ^ 2 + s ^ 2 := by
    rw [hb_eq, norm_add_sq_real, norm_smul, norm_smul, hu, hv, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, huv, mul_zero, mul_zero, mul_zero, add_zero]
  have hnorm_c : ‖c‖ ^ 2 = cu ^ 2 + cv ^ 2 + ce ^ 2 + ‖c_perp‖ ^ 2 := by
    have hinner : ⟪c, c⟫_ℝ = cu ^ 2 + cv ^ 2 + ce ^ 2 + ‖c_perp‖ ^ 2 := by
      conv_lhs => rw [hc_eq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq u, hu, real_inner_self_eq_norm_sq v, hv,
        real_inner_self_eq_norm_sq e₃, he₃_norm, real_inner_self_eq_norm_sq c_perp,
        huv, hvu, hue₃, hve₃, he₃_u, he₃_v, hcp_u, hcp_v, hcp_e₃, hucp, hvcp, hecp]
      ring
    rwa [← real_inner_self_eq_norm_sq]
  have hab_inn : ⟪a, b⟫_ℝ = na * r := by
    rw [ha_eq, hb_eq, real_inner_smul_left, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu, huv]; ring
  have hac_inn : ⟪a, c⟫_ℝ = na * cu := by
    rw [ha_eq, hc_eq, real_inner_smul_left, inner_add_right, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, huv, hue₃, hucp]; ring
  have hbc_inn : ⟪b, c⟫_ℝ = r * cu + s * cv := by
    rw [hb_eq, hc_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [inner_add_right, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq u, hu, real_inner_self_eq_norm_sq v, hv,
      huv, hvu, hue₃, hve₃, hucp, hvcp]; ring
  have hI4 : scalarThreeForm a b c = (na * s) * ce := by
    rw [scalarThreeForm_def, hcross_eq, real_inner_smul_left]
  have hI5 : (1 / 4 : ℝ) * assocNorm a b c ^ 2 = (na * s) ^ 2 * ‖c_perp‖ ^ 2 := by
    rw [assocNorm_def, norm_sq_associatorImag, hcross_norm]; ring
  rw [hI4, mul_pow, hI5, gramDet₃_eq, hnorm_a, hnorm_b, hnorm_c, hab_inn, hac_inn, hbc_inn]
  exact gramDet₃_orth_identity na r s cu cv ce ‖c_perp‖

/-- **General octonionic Pythagorean identity**: for all $a, b, c \in \mathrm{Im}\,\mathbb{O}$,
$I_4(a, b, c)^2 + \frac{1}{4} I_5(a, b, c)^2 = \mathrm{gramDet}_3(a, b, c)$. -/
theorem octPythagorean_general (a b c : imaginary ℝ) :
    scalarThreeForm a b c ^ 2 + (1 / 4 : ℝ) * assocNorm a b c ^ 2 = gramDet₃ a b c := by
  by_cases hab : imaginaryCross a b = 0
  · have h3 : scalarThreeForm a b c = 0 := by simp [scalarThreeForm_def, hab]
    have h5 : assocNorm a b c = 0 := by
      rw [assocNorm_def, associatorImag_eq_zero_of_imaginaryCross_eq_zero hab, norm_zero]
    have hg : gramDet₃ a b c = 0 := by
      by_cases ha0 : a = 0
      · subst ha0; simp [gramDet₃_eq]
      · have hb : b = (⟪a, b⟫_ℝ / ‖a‖ ^ 2) • a := eq_proj_smul_of_imaginaryCross_eq_zero ha0 hab
        have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha0)
        rw [gramDet₃_eq]; conv_lhs => rw [hb]
        simp only [norm_smul, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, mul_pow, sq_abs]
        field_simp [ha2]; ring
    rw [h3, h5, hg]; norm_num
  · obtain ⟨u, v, hu, hv, huv, ha_eq, hb_eq, hcross_eq, hspan⟩ :=
      exists_orthonormal_pair_of_imaginaryCross_ne_zero hab
    have ha0 : ‖a‖ ≠ 0 := fun ha_norm ↦ by
      apply hab; rw [norm_eq_zero.mp ha_norm, imaginaryCross_zero_left]
    have hprod : ‖a‖ * (‖a‖⁻¹ * ‖imaginaryCross a b‖) = ‖imaginaryCross a b‖ :=
      _root_.mul_inv_cancel_left₀ ha0 _
    refine octPythagorean_orthonormal_aux hu hv huv hspan ‖a‖ ⟪b, u⟫_ℝ
      (‖a‖⁻¹ * ‖imaginaryCross a b‖) ha_eq hb_eq ?_ hprod.symm
    rw [hprod]; exact hcross_eq

/-- The $3 \times 3$ Gram determinant of any imaginary octonion triple is nonnegative. -/
theorem gramDet₃_nonneg (a b c : imaginary ℝ) : 0 ≤ gramDet₃ a b c := by
  rw [← octPythagorean_general a b c]
  positivity

/-- **Unit octonionic Pythagorean identity**: for unit imaginary octonions $a, b, c \in S^6$,
$I_4(a, b, c)^2 + \frac{1}{4} I_5(a, b, c)^2 = 1 - \langle b, c \rangle^2 - \langle a, c \rangle^2
- \langle a, b \rangle^2 + 2 \langle b, c \rangle \langle a, c \rangle \langle a, b \rangle$. -/
theorem octPythagorean_unit {a b c : imaginary ℝ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    scalarThreeForm a b c ^ 2 + (1 / 4 : ℝ) * assocNorm a b c ^ 2 =
      1 - ⟪b, c⟫_ℝ ^ 2 - ⟪a, c⟫_ℝ ^ 2 - ⟪a, b⟫_ℝ ^ 2 + 2 * ⟪b, c⟫_ℝ * ⟪a, c⟫_ℝ * ⟪a, b⟫_ℝ := by
  rw [octPythagorean_general, gramDet₃_eq_of_unit ha hb hc]

end OctPythagorean

section AlgAutInvariants

/-- Every automorphism preserves `scalarThreeForm`. -/
@[simp]
theorem map_scalarThreeForm (f : AlgAut) (a b c : imaginary ℝ) :
    scalarThreeForm (f.restrictImag a) (f.restrictImag b) (f.restrictImag c) =
      scalarThreeForm a b c := by
  simp only [scalarThreeForm_def, ← f.map_imaginaryCross, f.restrictImag.inner_map_map]

/-- Every automorphism preserves `assocNorm`. -/
@[simp]
theorem map_assocNorm (f : AlgAut) (a b c : imaginary ℝ) :
    assocNorm (f.restrictImag a) (f.restrictImag b) (f.restrictImag c) = assocNorm a b c := by
  simp only [assocNorm_def, ← map_associatorImag f, f.restrictImag.norm_map]

/-- Every automorphism preserves `gramDet₃`. -/
@[simp]
theorem map_gramDet₃ (f : AlgAut) (a b c : imaginary ℝ) :
    gramDet₃ (f.restrictImag a) (f.restrictImag b) (f.restrictImag c) = gramDet₃ a b c := by
  simp only [gramDet₃_eq, f.restrictImag.norm_map, f.restrictImag.inner_map_map]

end AlgAutInvariants

end Octonion.SphericalGeometry
