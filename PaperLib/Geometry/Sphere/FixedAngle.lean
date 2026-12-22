module

public import PaperLib.Geometry.Sphere.LinearIsometry
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Geometry.Sphere.Cap
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Fixed-Angle Preservers on the Euclidean Two-Sphere

On `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, a spherical angle corresponds to an inner
product `c ∈ (-1, 1)`. This module defines spherical circles `Metric.sphericalCircle` and two-sided
inner-product preservers `Metric.PreservesInnerOnSphere`, proves the two-circle intersection
trichotomy on `S²`, establishes orthogonality rigidity at `c = 0` via affine coordinates and
`Real.RingHom.unique`, establishes full `O(3)` rigidity for every bijection preserving a
non-orthogonal inner product `c ∈ (-1, 1) \ {0}`, and provides antipodal-flip and reflection
witnesses separating `c = 0` from `c ≠ 0`.

## Main declarations

* `Metric.sphericalCircle`, `Metric.sphericalCircle_def`, `Metric.mem_sphericalCircle`,
  `Metric.sphericalCircle_neg`, `LinearIsometryEquiv.map_mem_sphericalCircle`,
  `Metric.PreservesInnerOnSphere`, `Metric.preservesInnerOnSphere_def`,
  `Metric.preservesInnerOnSphere_iff`, `Metric.PreservesInnerOnSphere.symm_of_equiv`,
  `LinearIsometryEquiv.preservesInnerOnSphere_sphereEquiv`,
  `LinearIsometryEquiv.preservesInnerOnSphere_neg_sphereEquiv`
* `Metric.sphericalCircle_inter_nonempty_iff`, `Metric.sphericalCircle_inter_unique_iff`,
  `Metric.not_unique_sphericalCircle_zero_inter_neg`,
  `Metric.sphericalCircle_inter_unique_iff_of_neg_one_lt`, `Metric.sphericalCircle_zero_eq_iff`,
  `Metric.exists_sphericalCircle_inter_eq_pair`
* `Metric.preservesInnerOnSphere_zero_iff`, `Metric.preservesInnerOnSphere_iff_of_ne_zero`
* `Metric.neg_sphereEquiv_preservesInnerOnSphere_zero_and_not_half`,
  `Metric.reflection_preservesInnerOnSphere_half`

## References

* György Pál Gehér, Michiya Mori, *The structure of maps on the space of all quantum pure states
  that preserve a fixed quantum angle*, arXiv:2102.05780 (2021) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix RealInnerProductSpace

/-! ### Spherical Angle Circles and Two-Sided Angle Preservers -/

namespace Metric

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The spherical `c`-circle on `sphere (0 : V) 1` centered at `x`, consisting of all unit
vectors `z` with `⟪(x : V), (z : V)⟫ = c`. -/
def sphericalCircle (c : ℝ) (x : sphere (0 : V) 1) : Set (sphere (0 : V) 1) :=
  {z | ⟪(x : V), (z : V)⟫ = c}

/-- Definitional characterization of `Metric.sphericalCircle`. -/
theorem sphericalCircle_def (c : ℝ) (x : sphere (0 : V) 1) :
    sphericalCircle c x = {z : sphere (0 : V) 1 | ⟪(x : V), (z : V)⟫ = c} := (rfl)

/-- Membership in `Metric.sphericalCircle c x` is `⟪(x : V), (z : V)⟫ = c`. -/
@[simp, grind =]
theorem mem_sphericalCircle {c : ℝ} {x z : sphere (0 : V) 1} :
    z ∈ sphericalCircle c x ↔ ⟪(x : V), (z : V)⟫ = c := Iff.rfl

/-- Negating the center of `Metric.sphericalCircle` negates the inner-product threshold `c`. -/
theorem sphericalCircle_neg (c : ℝ) (x : sphere (0 : V) 1) :
    sphericalCircle c (-x) = sphericalCircle (-c) x := by
  ext z; simp only [mem_sphericalCircle, coe_neg_sphere, inner_neg_left, neg_eq_iff_eq_neg]

/-- A map `f : sphere (0 : V) 1 → sphere (0 : V) 1` preserves inner product `c` in both
directions if `⟪(f x : V), (f y : V)⟫ = c ↔ ⟪(x : V), (y : V)⟫ = c` for all `x, y`. -/
def PreservesInnerOnSphere (c : ℝ) (f : sphere (0 : V) 1 → sphere (0 : V) 1) : Prop :=
  ∀ x y, ⟪(f x : V), (f y : V)⟫ = c ↔ ⟪(x : V), (y : V)⟫ = c

/-- Definitional unfolding of `Metric.PreservesInnerOnSphere`. -/
theorem preservesInnerOnSphere_def (c : ℝ) (f : sphere (0 : V) 1 → sphere (0 : V) 1) :
    PreservesInnerOnSphere c f ↔
      ∀ x y, ⟪(f x : V), (f y : V)⟫ = c ↔ ⟪(x : V), (y : V)⟫ = c := Iff.rfl

/-- Characterization of `Metric.PreservesInnerOnSphere`. -/
theorem preservesInnerOnSphere_iff {c : ℝ} {f : sphere (0 : V) 1 → sphere (0 : V) 1} :
    PreservesInnerOnSphere c f ↔
      ∀ x y, ⟪(f x : V), (f y : V)⟫ = c ↔ ⟪(x : V), (y : V)⟫ = c := Iff.rfl

/-- The inverse of an equivalence preserving inner product `c` also preserves inner product `c`. -/
theorem PreservesInnerOnSphere.symm_of_equiv {c : ℝ} {e : sphere (0 : V) 1 ≃ sphere (0 : V) 1}
    (he : PreservesInnerOnSphere c e) : PreservesInnerOnSphere c e.symm := fun x y ↦ by
  simpa only [Equiv.apply_symm_apply] using (he (e.symm x) (e.symm y)).symm

/-- Two orthogonal circles `sphericalCircle 0 x` and `sphericalCircle 0 y` on the unit sphere of a
real inner product space coincide if and only if `y = x` or `y = -x`. -/
theorem sphericalCircle_zero_eq_iff (x y : sphere (0 : V) 1) :
    sphericalCircle 0 x = sphericalCircle 0 y ↔ y = x ∨ y = -x := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> [rfl; rw [sphericalCircle_neg, neg_zero]]⟩
  by_contra hne; push Not at hne; set s := ⟪x.val, y.val⟫
  have habs : |s| ≤ 1 := by
    simpa only [norm_eq_of_mem_sphere, mul_one] using abs_real_inner_le_norm x.val y.val
  have h1 : s ≠ 1 := fun heq ↦ hne.1 <| Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
    (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y)).1 heq).symm
  have hm1 : s ≠ -1 := fun heq ↦ hne.2 <| Subtype.ext (by
    rw [coe_neg_sphere, (inner_eq_neg_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x)
      (norm_eq_of_mem_sphere y)).1 heq, neg_neg])
  have hlt : s ^ 2 < 1 := by
    nlinarith [lt_of_le_of_ne (abs_le.1 habs).1 hm1.symm, lt_of_le_of_ne (abs_le.1 habs).2 h1]
  have hs1 : ∀ u : sphere (0 : V) 1, ⟪u.val, u.val⟫ = 1 := fun u ↦ by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  set w : V := y.val - s • x.val
  have hww : ⟪w, w⟫ = 1 - s ^ 2 := by
    simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hs1, real_inner_comm x.val y.val]; ring
  have hwnorm : 0 < ‖w‖ := by
    nlinarith [norm_nonneg w, show ‖w‖ ^ 2 = 1 - s ^ 2 by rw [← real_inner_self_eq_norm_sq, hww]]
  let z : sphere (0 : V) 1 := ⟨‖w‖⁻¹ • w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwnorm.ne']⟩
  have hyz : ⟪y.val, z.val⟫ = 0 := mem_sphericalCircle.1 (h ▸ show z ∈ sphericalCircle 0 x by
    simp only [mem_sphericalCircle, z, w, real_inner_smul_right, inner_sub_right, hs1]; ring)
  have hyz' : ⟪y.val, z.val⟫ = ‖w‖⁻¹ * (1 - s ^ 2) := by
    simp only [z, w, real_inner_smul_right, inner_sub_right, hs1, real_inner_comm x.val y.val]; ring
  linarith [mul_pos (inv_pos.2 hwnorm) (show 0 < 1 - s ^ 2 by linarith)]

end InnerProductSpace

end Metric

namespace LinearIsometryEquiv

section InnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Linear isometric equivalences preserve membership in `Metric.sphericalCircle`. -/
theorem map_mem_sphericalCircle (T : V ≃ₗᵢ[ℝ] W) (c : ℝ) (x z : Metric.sphere (0 : V) 1) :
    T.sphereEquiv 1 z ∈ Metric.sphericalCircle c (T.sphereEquiv 1 x) ↔
      z ∈ Metric.sphericalCircle c x := by
  simp only [Metric.mem_sphericalCircle, coe_sphereEquiv_apply, inner_map_map]

/-- Every linear isometric self-equivalence preserves every inner product `c` on the unit sphere. -/
theorem preservesInnerOnSphere_sphereEquiv (T : V ≃ₗᵢ[ℝ] V) (c : ℝ) :
    Metric.PreservesInnerOnSphere c (T.sphereEquiv 1) := fun x y ↦ by
  simp only [coe_sphereEquiv_apply, inner_map_map]

/-- Negating the restriction of a linear isometric self-equivalence to the unit sphere preserves
every inner product `c`. -/
theorem preservesInnerOnSphere_neg_sphereEquiv (T : V ≃ₗᵢ[ℝ] V) (c : ℝ) :
    Metric.PreservesInnerOnSphere c (fun x ↦ -(T.sphereEquiv 1 x)) := fun x y ↦ by
  simp only [coe_neg_sphere, coe_sphereEquiv_apply, inner_neg_left, inner_neg_right,
    neg_neg, inner_map_map]

end InnerProductSpace

end LinearIsometryEquiv

/-! ### Two-Circle Intersection Trichotomy on `S²` -/

namespace Metric

section TwoSphereHelpers

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev S2 := sphere (0 : E3) 1

private lemma inner_e3_eq_dot (u v : E3) : ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, dotProduct, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma norm_sq_e3 (u : E3) : ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_e3_eq_dot, dotProduct, Fin.sum_univ_three]; ring
private lemma sphere_inner_self (x : S2) : ⟪x.val, x.val⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
private lemma sphere_inner_mem_Icc (x y : S2) : ⟪x.val, y.val⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le]
  simpa only [norm_eq_of_mem_sphere, mul_one] using abs_real_inner_le_norm x.val y.val
private lemma sphere_inner_eq_one_iff (x y : S2) : ⟪x.val, y.val⟫ = 1 ↔ x = y := by
  rw [inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y),
    Subtype.ext_iff]
private lemma sphere_inner_eq_neg_one_iff (x y : S2) : ⟪x.val, y.val⟫ = -1 ↔ y = -x := by
  rw [inner_eq_neg_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y),
    Subtype.ext_iff, coe_neg_sphere]
  exact ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩
private lemma sphere_ne_neg_self (x : S2) : x ≠ -x := fun h ↦ by
  have hv := congrArg Subtype.val h; rw [coe_neg_sphere] at hv
  have h1 := norm_eq_of_mem_sphere x
  rw [(smul_eq_zero.1 (show (2 : ℝ) • x.val = 0 by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 hv)).resolve_left two_ne_zero, norm_zero] at h1
  exact zero_ne_one h1
private lemma sphere_eq_or_neg_of_smul {x y : S2} {r : ℝ} (h : x.val = r • y.val) :
    x = y ∨ x = -y := by
  have hr : |r| = 1 := by
    have hn := congrArg norm h
    rw [norm_eq_of_mem_sphere, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one] at hn
    exact hn.symm
  rcases eq_or_eq_neg_of_abs_eq hr with h1 | hm1 <;>
    [exact Or.inl (Subtype.ext (by simpa [h1] using h));
     exact Or.inr (Subtype.ext (by simpa [hm1, coe_neg_sphere] using h))]
private lemma norm_eq_one_of_inner_self {u : E3} (hu : ⟪u, u⟫ = 1) : ‖u‖ = 1 := by
  nlinarith [norm_nonneg u, show ‖u‖ ^ 2 = 1 by rw [← real_inner_self_eq_norm_sq, hu]]
private noncomputable def normalizeE3 {w : E3} (hw : 0 < ‖w‖) : S2 :=
  ⟨‖w‖⁻¹ • w, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ hw.ne']⟩
private noncomputable def stdSphere (i : Fin 3) : S2 := ⟨EuclideanSpace.single i 1, by simp⟩
private lemma inner_stdSphere (x : E3) (i : Fin 3) : ⟪x, (stdSphere i).val⟫ = x.ofLp i := by
  simpa [stdSphere] using EuclideanSpace.inner_basisFun_real (ι := Fin 3) x i
private noncomputable def orthoCombo {x u : S2} (hu : ⟪x.val, u.val⟫ = 0) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) : S2 :=
  ⟨a • x.val + b • u.val, by
    rw [mem_sphere_zero_iff_norm]; refine norm_eq_one_of_inner_self ?_
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      sphere_inner_self, real_inner_comm x.val u.val, hu]; linarith⟩
private lemma inner_orthoCombo_left {x u : S2} (hu : ⟪x.val, u.val⟫ = 0) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) : ⟪x.val, (orthoCombo hu hab).val⟫ = a := by
  simp only [orthoCombo, inner_add_right, real_inner_smul_right, sphere_inner_self, hu]; ring
private lemma inner_orthoCombo_right {x u : S2} (hu : ⟪x.val, u.val⟫ = 0) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) : ⟪u.val, (orthoCombo hu hab).val⟫ = b := by
  simp only [orthoCombo, inner_add_right, real_inner_smul_right, real_inner_comm x.val u.val, hu,
    sphere_inner_self]; ring
private lemma inner_cross_left (u v : E3) : ⟪u, (WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) : E3)⟫ = 0 := by
  rw [inner_e3_eq_dot]; exact dot_self_cross _ _
private lemma inner_cross_right (u v : E3) : ⟪v, (WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) : E3)⟫ = 0 := by
  rw [inner_e3_eq_dot]; exact dot_cross_self _ _
private lemma inner_cross_self_eq (u v : E3) :
    ⟪(WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) : E3), (WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) : E3)⟫ =
      ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 := by
  rw [inner_e3_eq_dot, cross_dot_cross, ← inner_e3_eq_dot, ← inner_e3_eq_dot, ← inner_e3_eq_dot,
    ← inner_e3_eq_dot, real_inner_comm u v]; ring
private lemma exists_unit_ortho (x : S2) : ∃ u : S2, ⟪x.val, u.val⟫ = 0 := by
  have hx := norm_sq_e3 x.val; rw [norm_eq_of_mem_sphere, one_pow] at hx
  by_cases h0 : x.val.ofLp 0 ^ 2 < 1
  · set w : E3 := WithLp.toLp 2 (x.val.ofLp ⨯₃ (stdSphere 0).val.ofLp)
    have hww : ⟪w, w⟫ = 1 - x.val.ofLp 0 ^ 2 := by
      rw [inner_cross_self_eq, sphere_inner_self, sphere_inner_self, inner_stdSphere]; ring
    have hw_pos : 0 < ‖w‖ := by
      nlinarith [norm_nonneg w, show ‖w‖ ^ 2 = 1 - x.val.ofLp 0 ^ 2 by
        rw [← real_inner_self_eq_norm_sq, hww]]
    exact ⟨normalizeE3 hw_pos, by
      rw [normalizeE3, real_inner_smul_right, show ⟪x.val, w⟫ = 0 from inner_cross_left _ _,
        mul_zero]⟩
  · exact ⟨stdSphere 1, by
      rw [inner_stdSphere]; nlinarith [sq_nonneg (x.val.ofLp 1), sq_nonneg (x.val.ofLp 2)]⟩
private lemma exists_unit_ortho_two (x y : S2) :
    ∃ u : S2, ⟪x.val, u.val⟫ = 0 ∧ ⟪y.val, u.val⟫ = 0 := by
  set w : E3 := WithLp.toLp 2 (x.val.ofLp ⨯₃ y.val.ofLp)
  by_cases hw : w = 0
  · have hsq : ⟪x.val, y.val⟫ ^ 2 = 1 := by
      have h0 : ⟪w, w⟫ = 0 := by simp [hw]
      rw [inner_cross_self_eq, sphere_inner_self, sphere_inner_self] at h0; linarith
    obtain ⟨u, hu⟩ := exists_unit_ortho x; refine ⟨u, hu, ?_⟩
    rcases sq_eq_one_iff.1 hsq with h1 | hm1
    · rwa [← (sphere_inner_eq_one_iff x y).1 h1]
    · rw [(sphere_inner_eq_neg_one_iff x y).1 hm1, coe_neg_sphere, inner_neg_left, hu, neg_zero]
  · exact ⟨normalizeE3 (norm_pos_iff.2 hw),
      by rw [normalizeE3, real_inner_smul_right, show ⟪x.val, w⟫ = 0 from inner_cross_left _ _,
          mul_zero],
      by rw [normalizeE3, real_inner_smul_right, show ⟪y.val, w⟫ = 0 from inner_cross_right _ _,
          mul_zero]⟩
private noncomputable def orthonormalBasisOfOrthonormal (v : Fin 3 → E3) (hv : Orthonormal ℝ v) :
    OrthonormalBasis (Fin 3) ℝ E3 :=
  OrthonormalBasis.mk hv (hv.linearIndependent.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])).ge
private noncomputable def lieOfOrthonormal (v : Fin 3 → E3) (hv : Orthonormal ℝ v) : E3 ≃ₗᵢ[ℝ] E3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).equiv (orthonormalBasisOfOrthonormal v hv) (Equiv.refl _)
private lemma lieOfOrthonormal_single (v : Fin 3 → E3) (hv : Orthonormal ℝ v) (i : Fin 3) :
    lieOfOrthonormal v hv (EuclideanSpace.single i 1) = v i := by
  simpa [lieOfOrthonormal, orthonormalBasisOfOrthonormal] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).equiv_apply_basis
      (orthonormalBasisOfOrthonormal v hv) (Equiv.refl _) i
private lemma sphere_eq_of_basis_inner_eq (b : OrthonormalBasis (Fin 3) ℝ E3) {z w : S2}
    (h0 : ⟪b 0, z.val⟫ = ⟪b 0, w.val⟫) (h1 : ⟪b 1, z.val⟫ = ⟪b 1, w.val⟫)
    (h2 : ⟪b 2, z.val⟫ = ⟪b 2, w.val⟫) : z = w := by
  apply Subtype.ext; apply b.repr.injective; ext i
  simp only [OrthonormalBasis.repr_apply_apply]; fin_cases i <;> assumption
private lemma exists_bisector_basis {x y : S2} (hlo : -1 < ⟪x.val, y.val⟫)
    (hhi : ⟪x.val, y.val⟫ < 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E3,
      x.val = Real.sqrt ((1 + ⟪x.val, y.val⟫) / 2) • b 0 +
          Real.sqrt ((1 - ⟪x.val, y.val⟫) / 2) • b 1 ∧
      y.val = Real.sqrt ((1 + ⟪x.val, y.val⟫) / 2) • b 0 -
          Real.sqrt ((1 - ⟪x.val, y.val⟫) / 2) • b 1 := by
  set s := ⟪x.val, y.val⟫; set u₀ : E3 := (Real.sqrt (2 * (1 + s)))⁻¹ • (x.val + y.val)
  set u₁ : E3 := (Real.sqrt (2 * (1 - s)))⁻¹ • (x.val - y.val)
  set u₂ : E3 := WithLp.toLp 2 (u₀.ofLp ⨯₃ u₁.ofLp)
  have hnorm : ∀ {t : ℝ} {v : E3}, 0 < t → ⟪v, v⟫ = t →
      ⟪(Real.sqrt t)⁻¹ • v, (Real.sqrt t)⁻¹ • v⟫ = 1 := fun ht hv ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, hv, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt ht.le, inv_mul_cancel₀ ht.ne']
  have hu₀ : ⟪u₀, u₀⟫ = 1 := hnorm (by linarith) (by
    simp only [inner_add_left, inner_add_right, sphere_inner_self, real_inner_comm x.val y.val]
    ring)
  have hu₁ : ⟪u₁, u₁⟫ = 1 := hnorm (by linarith) (by
    simp only [inner_sub_left, inner_sub_right, sphere_inner_self, real_inner_comm x.val y.val]
    ring)
  have hu₀₁ : ⟪u₀, u₁⟫ = 0 := by
    simp only [u₀, u₁, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      sphere_inner_self, real_inner_comm x.val y.val]; ring
  have hu₀₂ : ⟪u₀, u₂⟫ = 0 := inner_cross_left u₀ u₁
  have hu₁₂ : ⟪u₁, u₂⟫ = 0 := inner_cross_right u₀ u₁
  have hu₂ : ⟪u₂, u₂⟫ = 1 := by rw [inner_cross_self_eq, hu₀, hu₁, hu₀₁]; ring
  let v : Fin 3 → E3 := ![u₀, u₁, u₂]
  have hv : Orthonormal ℝ v := ⟨fun i ↦ norm_eq_one_of_inner_self (by fin_cases i <;> assumption),
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [v] <;>
        (first
          | exact absurd rfl hij | exact hu₀₁ | exact hu₀₂ | exact hu₁₂
          | exact (real_inner_comm _ _).trans hu₀₁ | exact (real_inner_comm _ _).trans hu₀₂
          | exact (real_inner_comm _ _).trans hu₁₂)⟩
  have hhalf : ∀ {t : ℝ}, 0 < t → Real.sqrt (t / 2) * (Real.sqrt (2 * t))⁻¹ = 1 / 2 := fun ht ↦ by
    rw [eq_div_iff two_ne_zero, mul_comm, ← mul_assoc,
      mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.2 (by linarith)).ne', one_mul,
      ← sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by linarith)]; ring
  refine ⟨orthonormalBasisOfOrthonormal v hv, ?_, ?_⟩ <;>
  · simp only [orthonormalBasisOfOrthonormal, OrthonormalBasis.coe_mk, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, u₀, u₁, smul_smul, hhalf (show 0 < 1 + s by linarith),
      hhalf (show 0 < 1 - s by linarith), smul_add, smul_sub]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
private lemma sphere_mem_inter_iff_bisector {c : ℝ} {x y : S2}
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hlo : -1 < ⟪x.val, y.val⟫) (hhi : ⟪x.val, y.val⟫ < 1)
    (hx : x.val = Real.sqrt ((1 + ⟪x.val, y.val⟫) / 2) • b 0 +
        Real.sqrt ((1 - ⟪x.val, y.val⟫) / 2) • b 1)
    (hy : y.val = Real.sqrt ((1 + ⟪x.val, y.val⟫) / 2) • b 0 -
        Real.sqrt ((1 - ⟪x.val, y.val⟫) / 2) • b 1)
    (z : S2) :
    z ∈ sphericalCircle c x ∩ sphericalCircle c y ↔
      ⟪b 0, z.val⟫ = c / Real.sqrt ((1 + ⟪x.val, y.val⟫) / 2) ∧ ⟪b 1, z.val⟫ = 0 ∧
      ⟪b 2, z.val⟫ ^ 2 = (⟪x.val, y.val⟫ - (2 * c ^ 2 - 1)) / (1 + ⟪x.val, y.val⟫) := by
  set s := ⟪x.val, y.val⟫; set p := Real.sqrt ((1 + s) / 2); set q := Real.sqrt ((1 - s) / 2)
  have hp : 0 < p := Real.sqrt_pos.2 (by linarith); have hq : 0 < q := Real.sqrt_pos.2 (by linarith)
  have hsum : ⟪b 0, z.val⟫ ^ 2 + ⟪b 1, z.val⟫ ^ 2 + ⟪b 2, z.val⟫ ^ 2 = 1 := by
    have hsq := norm_sq_e3 (b.repr z.val)
    rw [b.repr.norm_map, norm_eq_of_mem_sphere, one_pow] at hsq
    simpa only [OrthonormalBasis.repr_apply_apply] using hsq.symm
  simp only [Set.mem_inter_iff, mem_sphericalCircle, hx, hy, inner_add_left, inner_sub_left,
    real_inner_smul_left]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨ha0, ha1, _⟩ ↦ by
    rw [ha0, ha1, mul_zero, add_zero, sub_zero, mul_div_cancel₀ _ hp.ne']; exact ⟨rfl, rfl⟩⟩
  have ha1 : ⟪b 1, z.val⟫ = 0 := by nlinarith
  have ha0 : ⟪b 0, z.val⟫ = c / p := by rw [eq_div_iff hp.ne']; nlinarith
  refine ⟨ha0, ha1, ?_⟩
  rw [ha0, ha1, zero_pow two_ne_zero, add_zero, div_pow, Real.sq_sqrt (by linarith)] at hsum
  have : 1 + s ≠ 0 := ne_of_gt (by linarith); field_simp at hsum ⊢; linarith
private lemma exists_sphere_coords (b : OrthonormalBasis (Fin 3) ℝ E3) (a₀ a₁ a₂ : ℝ)
    (h : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = 1) :
    ∃ z : S2, ⟪b 0, z.val⟫ = a₀ ∧ ⟪b 1, z.val⟫ = a₁ ∧ ⟪b 2, z.val⟫ = a₂ := by
  let v : E3 := b.repr.symm (WithLp.toLp 2 ![a₀, a₁, a₂])
  refine ⟨⟨v, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![a₀, a₁, a₂] : E3),
      show ‖(WithLp.toLp 2 ![a₀, a₁, a₂] : E3)‖ ^ 2 = 1 by rw [norm_sq_e3]; simpa using h]⟩,
    ?_, ?_, ?_⟩ <;> simp [v, ← OrthonormalBasis.repr_apply_apply]
private lemma bisector_inter_eq_pair {c : ℝ} {x y : S2} (hlo : -1 < ⟪x.val, y.val⟫)
    (hhi : ⟪x.val, y.val⟫ < 1) (hle : 2 * c ^ 2 - 1 ≤ ⟪x.val, y.val⟫) :
    ∃ z₁ z₂ : S2, sphericalCircle c x ∩ sphericalCircle c y = {z₁, z₂} ∧
      (z₁ = z₂ ↔ ⟪x.val, y.val⟫ = 2 * c ^ 2 - 1) ∧
      ⟪z₁.val, z₂.val⟫ = 4 * c ^ 2 / (1 + ⟪x.val, y.val⟫) - 1 := by
  have h1p : 0 < 1 + ⟪x.val, y.val⟫ := by linarith
  obtain ⟨b, hx, hy⟩ := exists_bisector_basis hlo hhi
  set a₀ := c / Real.sqrt ((1 + ⟪x.val, y.val⟫) / 2)
  set a₂ := Real.sqrt ((⟪x.val, y.val⟫ - (2 * c ^ 2 - 1)) / (1 + ⟪x.val, y.val⟫))
  have ha₂_sq : a₂ ^ 2 = (⟪x.val, y.val⟫ - (2 * c ^ 2 - 1)) / (1 + ⟪x.val, y.val⟫) :=
    Real.sq_sqrt (div_nonneg (by linarith) h1p.le)
  have ha₀_sq : a₀ ^ 2 = 2 * c ^ 2 / (1 + ⟪x.val, y.val⟫) := by
    simp only [a₀, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ (1 + ⟪x.val, y.val⟫) / 2 by linarith)]
    field_simp
  have hsum : a₀ ^ 2 + 0 ^ 2 + a₂ ^ 2 = 1 := by rw [ha₀_sq, ha₂_sq]; field_simp; ring
  obtain ⟨z₁, h10, h11, h12⟩ := exists_sphere_coords b a₀ 0 a₂ hsum
  obtain ⟨z₂, h20, h21, h22⟩ := exists_sphere_coords b a₀ 0 (-a₂) (by simpa using hsum)
  refine ⟨z₁, z₂, ?_, ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩, ?_⟩
  · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      sphere_mem_inter_iff_bisector hlo hhi hx hy]
    refine ⟨fun ⟨hz0, hz1, hz2⟩ ↦ ?_, by rintro (rfl | rfl) <;>
      [exact ⟨h10, h11, by rw [h12, ha₂_sq]⟩; exact ⟨h20, h21, by rw [h22, neg_sq, ha₂_sq]⟩]⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hz2.trans ha₂_sq.symm) with hpos | hneg <;>
      [left; right] <;> exact sphere_eq_of_basis_inner_eq b
        (by linarith) (by linarith) (by linarith)
  · have ha₂0 : a₂ = 0 := by rw [heq] at h12; linarith
    rw [ha₂0, zero_pow two_ne_zero] at ha₂_sq
    linarith [(div_eq_zero_iff.1 ha₂_sq.symm).resolve_right h1p.ne']
  · have ha₂0 : a₂ = 0 := by rw [heq, sub_self, zero_div] at ha₂_sq; exact sq_eq_zero_iff.1 ha₂_sq
    exact sphere_eq_of_basis_inner_eq b (by linarith) (by linarith) (by linarith)
  · rw [← b.repr.inner_map_map z₁.val z₂.val, inner_e3_eq_dot, dotProduct, Fin.sum_univ_three]
    simp only [OrthonormalBasis.repr_apply_apply, h10, h11, h12, h20, h21, h22]
    rw [show a₀ * a₀ + 0 * 0 + a₂ * -a₂ = a₀ ^ 2 - a₂ ^ 2 by ring, ha₀_sq, ha₂_sq]; field_simp; ring

end TwoSphereHelpers

section TwoCircleTrichotomy

/-- Two-circle intersection nonemptiness on `S²`: for any `c : ℝ` and `x, y ∈ S²`, the
intersection `sphericalCircle c x ∩ sphericalCircle c y` is nonempty if and only if
`2 * c ^ 2 - 1 ≤ ⟪x, y⟫`. -/
theorem sphericalCircle_inter_nonempty_iff (c : ℝ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (sphericalCircle c x ∩ sphericalCircle c y).Nonempty ↔
      2 * c ^ 2 - 1 ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫ := by
  have hsIcc := sphere_inner_mem_Icc x y
  rcases lt_or_ge 1 |c| with hc_gt | hc_le
  · have hc2 : 1 < c ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg c]
    exact ⟨fun ⟨z, hz, _⟩ ↦ by linarith [abs_le.2 (mem_sphericalCircle.1 hz ▸
      sphere_inner_mem_Icc x z)], fun _ ↦ by linarith [hsIcc.2]⟩
  · have hc2_le : c ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg c]
    rcases eq_or_lt_of_le hsIcc.2 with h1 | hhi
    · obtain rfl : x = y := (sphere_inner_eq_one_iff x y).1 h1; rw [Set.inter_self]
      refine ⟨fun _ ↦ by linarith [sphere_inner_self x], fun _ ↦ ?_⟩
      obtain ⟨u, hu⟩ := exists_unit_ortho x
      have hsq : c ^ 2 + Real.sqrt (1 - c ^ 2) ^ 2 = 1 := by rw [Real.sq_sqrt (by linarith)]; ring
      exact ⟨orthoCombo hu hsq, inner_orthoCombo_left hu hsq⟩
    · rcases eq_or_lt_of_le hsIcc.1 with hm1 | hlo
      · obtain rfl : y = -x := (sphere_inner_eq_neg_one_iff x y).1 hm1.symm
        refine ⟨fun ⟨z, hzx, hzy⟩ ↦ ?_, fun hle ↦ ?_⟩
        · rw [mem_sphericalCircle] at hzx hzy; rw [coe_neg_sphere, inner_neg_left] at hzy
          rw [show c = 0 by linarith, ← hm1]; norm_num
        · obtain rfl : c = 0 := by nlinarith
          obtain ⟨u, hu⟩ := exists_unit_ortho x; exact ⟨u, hu, by simp [coe_neg_sphere, hu]⟩
      · refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun hle ↦
            let ⟨z₁, _, hpair, _, _⟩ := bisector_inter_eq_pair hlo hhi hle
            ⟨z₁, by rw [hpair]; simp⟩⟩
        obtain ⟨b, hx, hy⟩ := exists_bisector_basis hlo hhi
        have hnn : 0 ≤ (⟪x.val, y.val⟫ - (2 * c ^ 2 - 1)) / (1 + ⟪x.val, y.val⟫) :=
          (sphere_mem_inter_iff_bisector hlo hhi hx hy z).1 hz |>.2.2 ▸ sq_nonneg _
        linarith [(div_nonneg_iff.1 hnn).elim (fun h ↦ h.1) (fun h ↦ by linarith)]

/-- When `2 * c ^ 2 - 1 < ⟪x, y⟫` and `x ≠ y` on `S²`, the intersection
`sphericalCircle c x ∩ sphericalCircle c y` consists of two distinct points `z₁, z₂` with
`⟪z₁, z₂⟫ = 4 * c ^ 2 / (1 + ⟪x, y⟫) - 1`. -/
theorem exists_sphericalCircle_inter_eq_pair {c : ℝ}
    {x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hlo : 2 * c ^ 2 - 1 < ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫)
    (hxy : x ≠ y) :
    ∃ z₁ z₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      z₁ ≠ z₂ ∧
      sphericalCircle c x ∩ sphericalCircle c y = {z₁, z₂} ∧
      ⟪(z₁ : EuclideanSpace ℝ (Fin 3)), (z₂ : EuclideanSpace ℝ (Fin 3))⟫ =
        4 * c ^ 2 / (1 + ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫) - 1 := by
  have hs_hi : ⟪x.val, y.val⟫ < 1 := lt_of_le_of_ne (sphere_inner_mem_Icc x y).2
    (fun h ↦ hxy ((sphere_inner_eq_one_iff x y).1 h))
  obtain ⟨z₁, z₂, hpair, hiff, hdot⟩ :=
    bisector_inter_eq_pair (by nlinarith [sq_nonneg c]) hs_hi hlo.le
  exact ⟨z₁, z₂, fun h ↦ by linarith [hiff.1 h], hpair, hdot⟩

/-- At `c = 0`, the orthogonal circles around antipodal points `x` and `-x` coincide with the
equator `sphericalCircle 0 x` and therefore do not intersect in a unique point. -/
theorem not_unique_sphericalCircle_zero_inter_neg
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ ∃! z, z ∈ sphericalCircle 0 x ∩ sphericalCircle 0 (-x) := by
  rintro ⟨z, _, hz⟩; obtain ⟨u, hu⟩ := exists_unit_ortho x
  exact sphere_ne_neg_self u ((hz u ⟨hu, by simp [coe_neg_sphere, hu]⟩).trans
    (hz (-u) ⟨by simp [coe_neg_sphere, hu], by simp [coe_neg_sphere, hu]⟩).symm)

/-- For `c ≠ 0` and any `x, y ∈ S²`, the intersection `sphericalCircle c x ∩ sphericalCircle c y`
is a singleton if and only if `⟪x, y⟫ = 2 * c ^ 2 - 1`. -/
theorem sphericalCircle_inter_unique_iff {c : ℝ} (hc : c ≠ 0)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (∃! z, z ∈ sphericalCircle c x ∩ sphericalCircle c y) ↔
      ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫ = 2 * c ^ 2 - 1 := by
  have hsIcc := sphere_inner_mem_Icc x y
  rcases lt_or_ge 1 |c| with hc_gt | hc_le
  · have hc2 : 1 < c ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg c]
    exact ⟨fun ⟨z, hz, _⟩ ↦ by linarith [(sphericalCircle_inter_nonempty_iff c x y).1 ⟨z, hz⟩,
      hsIcc.2], fun _ ↦ by linarith [hsIcc.2]⟩
  · have hc2_le : c ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg c]
    rcases eq_or_lt_of_le hsIcc.2 with h1 | hhi
    · obtain rfl : x = y := (sphere_inner_eq_one_iff x y).1 h1; rw [Set.inter_self]
      rcases eq_or_lt_of_le hc2_le with hc1 | hclt
      · refine ⟨fun _ ↦ by linarith [sphere_inner_self x], fun _ ↦ ?_⟩
        rcases sq_eq_one_iff.1 hc1 with rfl | rfl
        · exact ⟨x, sphere_inner_self x, fun z hz ↦ ((sphere_inner_eq_one_iff x z).1 hz).symm⟩
        · exact ⟨-x, by simp [coe_neg_sphere], fun z hz ↦ (sphere_inner_eq_neg_one_iff x z).1 hz⟩
      · refine ⟨fun ⟨z, _, hz⟩ ↦ ?_, fun _ ↦ by linarith [sphere_inner_self x]⟩
        obtain ⟨u, hu⟩ := exists_unit_ortho x
        have hsq : c ^ 2 + Real.sqrt (1 - c ^ 2) ^ 2 = 1 := by rw [Real.sq_sqrt (by linarith)]; ring
        have hsq' : c ^ 2 + (-Real.sqrt (1 - c ^ 2)) ^ 2 = 1 := by simpa using hsq
        have heq := congrArg (fun z : S2 ↦ ⟪u.val, z.val⟫) <|
          (hz (orthoCombo hu hsq) (inner_orthoCombo_left hu hsq)).trans
            (hz (orthoCombo hu hsq') (inner_orthoCombo_left hu hsq')).symm
        rw [inner_orthoCombo_right hu hsq, inner_orthoCombo_right hu hsq'] at heq
        linarith [Real.sqrt_pos.2 (show 0 < 1 - c ^ 2 by linarith)]
    · rcases eq_or_lt_of_le hsIcc.1 with hm1 | hlo
      · exact ⟨fun ⟨z, hz, _⟩ ↦ by
          nlinarith [(sphericalCircle_inter_nonempty_iff c x y).1 ⟨z, hz⟩, sq_pos_of_ne_zero hc],
          fun _ ↦ by nlinarith [sq_pos_of_ne_zero hc]⟩
      · refine ⟨fun ⟨z, hz, huniq⟩ ↦ ?_, fun heq ↦ ?_⟩
        · obtain ⟨z₁, z₂, hpair, hiff, _⟩ :=
            bisector_inter_eq_pair hlo hhi ((sphericalCircle_inter_nonempty_iff c x y).1 ⟨z, hz⟩)
          exact hiff.1 ((huniq z₁ (by rw [hpair]; simp)).trans
            (huniq z₂ (by rw [hpair]; simp)).symm)
        · obtain ⟨z₁, z₂, hpair, hiff, _⟩ := bisector_inter_eq_pair hlo hhi heq.ge
          obtain rfl : z₁ = z₂ := hiff.2 heq
          exact ⟨z₁, by rw [hpair]; simp, fun z hz ↦ by rw [hpair] at hz; simpa using hz⟩

/-- For any `c : ℝ` and non-antipodal `x, y ∈ S²` (`-1 < ⟪x, y⟫`), the intersection
`sphericalCircle c x ∩ sphericalCircle c y` is a singleton if and only if
`⟪x, y⟫ = 2 * c ^ 2 - 1`. -/
theorem sphericalCircle_inter_unique_iff_of_neg_one_lt (c : ℝ)
    {x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hxy : -1 < ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫) :
    (∃! z, z ∈ sphericalCircle c x ∩ sphericalCircle c y) ↔
      ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫ = 2 * c ^ 2 - 1 := by
  by_cases hc : c = 0
  · subst hc; refine ⟨fun ⟨z, hz, huniq⟩ ↦ ?_, fun _ ↦ by linarith⟩
    exact absurd (huniq (-z) ⟨by simp [coe_neg_sphere, mem_sphericalCircle.1 hz.1],
      by simp [coe_neg_sphere, mem_sphericalCircle.1 hz.2]⟩).symm (sphere_ne_neg_self z)
  · exact sphericalCircle_inter_unique_iff hc x y

end TwoCircleTrichotomy

/-! ### Spherical Orthogonality Rigidity (`c = 0`) -/

section OrthogonalityRigidity

open LinearIsometryEquiv (coe_sphereEquiv_apply sphereEquiv_neg sphereEquiv_trans)

private lemma e3_ext {u v : E3} (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1)
    (h2 : u.ofLp 2 = v.ofLp 2) : u = v := by ext i; fin_cases i <;> assumption
private noncomputable def diagSignLIE (s₀ s₁ s₂ : ℝ) (h0 : s₀ ^ 2 = 1) (h1 : s₁ ^ 2 = 1)
    (h2 : s₂ ^ 2 = 1) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun x := WithLp.toLp 2 ![s₀ * x.ofLp 0, s₁ * x.ofLp 1, s₂ * x.ofLp 2]
  invFun x := WithLp.toLp 2 ![s₀ * x.ofLp 0, s₁ * x.ofLp 1, s₂ * x.ofLp 2]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' r x := by ext i; fin_cases i <;> simp [mul_left_comm]
  left_inv x := by ext i; fin_cases i <;> simp [← mul_assoc, ← sq, h0, h1, h2]
  right_inv x := by ext i; fin_cases i <;> simp [← mul_assoc, ← sq, h0, h1, h2]
  norm_map' x := by
    set y : E3 := WithLp.toLp 2 ![s₀ * x.ofLp 0, s₁ * x.ofLp 1, s₂ * x.ofLp 2]; change ‖y‖ = ‖x‖
    nlinarith [norm_nonneg x, norm_nonneg y, show ‖y‖ ^ 2 = ‖x‖ ^ 2 by
      rw [norm_sq_e3, norm_sq_e3]; simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      nlinarith [mul_pow s₀ (x.ofLp 0) 2, mul_pow s₁ (x.ofLp 1) 2, mul_pow s₂ (x.ofLp 2) 2]]
private lemma diagSignLIE_0 (s₀ s₁ s₂ : ℝ) (h0 h1 h2) (x : E3) :
    (diagSignLIE s₀ s₁ s₂ h0 h1 h2 x).ofLp 0 = s₀ * x.ofLp 0 := rfl
private lemma diagSignLIE_1 (s₀ s₁ s₂ : ℝ) (h0 h1 h2) (x : E3) :
    (diagSignLIE s₀ s₁ s₂ h0 h1 h2 x).ofLp 1 = s₁ * x.ofLp 1 := rfl
private lemma diagSignLIE_2 (s₀ s₁ s₂ : ℝ) (h0 h1 h2) (x : E3) :
    (diagSignLIE s₀ s₁ s₂ h0 h1 h2 x).ofLp 2 = s₂ * x.ofLp 2 := rfl
private lemma chartVec_norm_pos (t u : ℝ) : 0 < ‖(WithLp.toLp 2 ![1, t, u] : E3)‖ := by
  nlinarith [norm_nonneg (WithLp.toLp 2 ![1, t, u] : E3), sq_nonneg t, sq_nonneg u,
    show ‖(WithLp.toLp 2 ![1, t, u] : E3)‖ ^ 2 = 1 ^ 2 + t ^ 2 + u ^ 2 by rw [norm_sq_e3]; rfl]
private noncomputable def chartPt (t u : ℝ) : S2 := normalizeE3 (chartVec_norm_pos t u)
private lemma chartPt_ofLp_0 (t u : ℝ) :
    (chartPt t u).val.ofLp 0 = ‖(WithLp.toLp 2 ![1, t, u] : E3)‖⁻¹ := by simp [chartPt, normalizeE3]
private lemma chartPt_ofLp_1 (t u : ℝ) :
    (chartPt t u).val.ofLp 1 = t * (chartPt t u).val.ofLp 0 := by
  rw [chartPt_ofLp_0]; simp [chartPt, normalizeE3, mul_comm]
private lemma chartPt_ofLp_2 (t u : ℝ) :
    (chartPt t u).val.ofLp 2 = u * (chartPt t u).val.ofLp 0 := by
  rw [chartPt_ofLp_0]; simp [chartPt, normalizeE3, mul_comm]
private lemma chartPt_ofLp_0_pos (t u : ℝ) : 0 < (chartPt t u).val.ofLp 0 :=
  chartPt_ofLp_0 t u ▸ inv_pos.2 (chartVec_norm_pos t u)
private lemma chartPt_inner_eq_zero_iff (t₁ u₁ t₂ u₂ : ℝ) :
    ⟪(chartPt t₁ u₁).val, (chartPt t₂ u₂).val⟫ = 0 ↔ 1 + t₁ * t₂ + u₁ * u₂ = 0 := by
  rw [inner_e3_eq_dot, dotProduct, Fin.sum_univ_three, chartPt_ofLp_1, chartPt_ofLp_2,
    chartPt_ofLp_1, chartPt_ofLp_2]
  set c₁ := (chartPt t₁ u₁).val.ofLp 0; set c₂ := (chartPt t₂ u₂).val.ofLp 0
  have hfac : c₁ * c₂ ≠ 0 :=
    mul_ne_zero (chartPt_ofLp_0_pos t₁ u₁).ne' (chartPt_ofLp_0_pos t₂ u₂).ne'
  rw [show c₁ * c₂ + t₁ * c₁ * (t₂ * c₂) + u₁ * c₁ * (u₂ * c₂) =
      c₁ * c₂ * (1 + t₁ * t₂ + u₁ * u₂) by ring, mul_eq_zero]; simp [hfac]
private lemma ringHom_id_of_ortho_law {σ τ : ℝ → ℝ} (hσ0 : σ 0 = 0) (hτ0 : τ 0 = 0)
    (hσ_ne : ∀ t, σ t = 0 → t = 0) (hτ_ne : ∀ u, τ u = 0 → u = 0)
    (h : ∀ t₁ t₂ u₁ u₂, 1 + t₁ * t₂ + u₁ * u₂ = 0 ↔ 1 + σ t₁ * σ t₂ + τ u₁ * τ u₂ = 0) :
    σ 1 ^ 2 = 1 ∧ τ 1 ^ 2 = 1 ∧ (∀ t, σ t = σ 1 * t) ∧ ∀ u, τ u = τ 1 * u := by
  have haxis : ∀ {κ η : ℝ → ℝ}, κ 0 = 0 → η 0 = 0 → (∀ t, κ t = 0 → t = 0) →
      (∀ t₁ t₂ u₁ u₂, 1 + t₁ * t₂ + u₁ * u₂ = 0 ↔ 1 + κ t₁ * κ t₂ + η u₁ * η u₂ = 0) →
      κ 1 ≠ 0 ∧ κ 1 ^ 2 = 1 ∧ (∀ x y, κ (x * y) / κ 1 = (κ x / κ 1) * (κ y / κ 1)) ∧
        (∀ x, κ (-x) / κ 1 = -(κ x / κ 1)) := by
    intro κ η hκ0 hη0 hκ_ne hlaw; have ha : κ 1 ≠ 0 := fun h1 ↦ one_ne_zero (hκ_ne 1 h1)
    have hinj : Function.Injective κ := fun x y hxy ↦ by
      by_cases hx : x = 0
      · rw [hx, hκ0] at hxy; exact hx.trans (hκ_ne y hxy.symm).symm
      · have h1 := (hlaw x (-1 / x) 0 0).1 (by field_simp; ring); rw [hxy] at h1
        have h2 := (hlaw y (-1 / x) 0 0).2 h1; field_simp at h2; linarith
    have hmul : ∀ x y, κ (x * y) / κ 1 = (κ x / κ 1) * (κ y / κ 1) := fun x y ↦ by
      rw [div_mul_div_comm, ← show κ (x * y) * κ 1 = κ x * κ y by
        linarith [(hlaw (x * y) 1 (-(1 + x * y)) 1).1 (by ring),
          (hlaw x y (-(1 + x * y)) 1).1 (by ring)], mul_div_mul_right _ _ ha]
    have hm1 : κ (-1) / κ 1 = -1 := (sq_eq_one_iff.1 (by
      rw [sq, ← hmul]; norm_num [div_self ha])).resolve_left fun h1 ↦ by
      linarith [hinj ((div_eq_one_iff_eq ha).1 h1)]
    have hsq : κ 1 ^ 2 = 1 := by
      have h1 := (hlaw 1 (-1) 0 0).1 (by ring)
      rw [show κ (-1) = -κ 1 from ((div_eq_iff ha).1 hm1).trans (by ring), hη0] at h1; nlinarith
    exact ⟨ha, hsq, hmul, fun x ↦ by rw [show -x = (-1) * x by ring, hmul, hm1]; ring⟩
  set φ : ℝ → ℝ := fun x ↦ σ x / σ 1; set ψ : ℝ → ℝ := fun y ↦ τ y / τ 1
  obtain ⟨ha, hσ1_sq, hφ_mul, hφ_neg⟩ := haxis hσ0 hτ0 hσ_ne h
  obtain ⟨hb, hτ1_sq, hψ_mul, hψ_neg⟩ := haxis hτ0 hσ0 hτ_ne fun t₁ t₂ u₁ u₂ ↦ by
    have := h u₁ u₂ t₁ t₂
    exact ⟨fun _ ↦ by linarith [this.1 (by linarith)], fun _ ↦ by linarith [this.2 (by linarith)]⟩
  change ∀ x y, φ (x * y) = φ x * φ y at hφ_mul; change ∀ x, φ (-x) = -φ x at hφ_neg
  change ∀ x y, ψ (x * y) = ψ x * ψ y at hψ_mul; change ∀ y, ψ (-y) = -ψ y at hψ_neg
  have hφ1 : φ 1 = 1 := div_self ha; have hψ1 : ψ 1 = 1 := div_self hb
  have hφ0 : φ 0 = 0 := by simp [φ, hσ0]
  have hσ_eq : ∀ x, σ x = σ 1 * φ x := fun x ↦ by simp only [φ]; field_simp
  have hτ_eq : ∀ y, τ y = τ 1 * ψ y := fun y ↦ by simp only [ψ]; field_simp
  have hφψ : ∀ t₁ t₂ u₁ u₂, 1 + t₁ * t₂ + u₁ * u₂ = 0 → 1 + φ t₁ * φ t₂ + ψ u₁ * ψ u₂ = 0 := by
    intro t₁ t₂ u₁ u₂ h0; have h1 := (h t₁ t₂ u₁ u₂).1 h0
    rw [hσ_eq t₁, hσ_eq t₂, hτ_eq u₁, hτ_eq u₂] at h1
    linear_combination h1 - φ t₁ * φ t₂ * hσ1_sq - ψ u₁ * ψ u₂ * hτ1_sq
  have hψ_add1 : ∀ x, ψ (1 + x) = 1 + φ x := fun x ↦ by
    have h1 := hφψ x 1 (-(1 + x)) 1 (by ring); rw [hφ1, hψ1, hψ_neg] at h1; linarith
  have hφ_add1 : ∀ y, φ (1 + y) = 1 + ψ y := fun y ↦ by
    have h1 := hφψ (-(1 + y)) 1 y 1 (by ring); rw [hφ1, hψ1, hφ_neg] at h1; linarith
  have hψ_sub1 : ∀ x, ψ (x - 1) = φ x - 1 := fun x ↦ by
    have h1 := hφψ (-x) 1 (x - 1) 1 (by ring); rw [hφ1, hψ1, hφ_neg] at h1; linarith
  have hψ2 : ψ 2 = 2 := by have := hψ_add1 1; rw [hφ1] at this; norm_num at this; exact this
  have hψ_eq_φ : ∀ x, ψ x = φ x := fun x ↦ by
    have h2 : ψ (2 * x) = 1 + φ (2 * x - 1) := by rw [← hψ_add1 (2 * x - 1)]; ring_nf
    have h3 : φ (2 * x - 1) = 1 + ψ (2 * (x - 1)) := by rw [← hφ_add1 (2 * (x - 1))]; ring_nf
    linarith [show 2 * ψ x = ψ (2 * x) by rw [hψ_mul, hψ2],
      show ψ (2 * (x - 1)) = 2 * (φ x - 1) by rw [hψ_mul, hψ2, hψ_sub1]]
  have hφ_add : ∀ x y, φ (x + y) = φ x + φ y := fun x y ↦ by
    by_cases hx : x = 0
    · simp [hx, hφ0]
    · rw [show x + y = x * (1 + y / x) by field_simp, hφ_mul, hφ_add1, hψ_eq_φ, mul_add,
        mul_one, ← hφ_mul, mul_div_cancel₀ _ hx]
  have hφ_id : ∀ x, φ x = x := Real.ringHom_apply (⟨⟨⟨φ, hφ1⟩, hφ_mul⟩, hφ0, hφ_add⟩ : ℝ →+* ℝ)
  exact ⟨hσ1_sq, hτ1_sq, fun t ↦ by rw [hσ_eq, hφ_id], fun u ↦ by rw [hτ_eq, hψ_eq_φ, hφ_id]⟩
private lemma equator_sign_of_chart {g : S2 → S2} (hg0 : PreservesInnerOnSphere 0 g)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (hchart : ∀ t u, let D := diagSignLIE 1 s₁ s₂ (by ring) hs₁ hs₂
      g (chartPt t u) = D.sphereEquiv 1 (chartPt t u) ∨
        g (chartPt t u) = -(D.sphereEquiv 1 (chartPt t u)))
    {x : S2} (hx0 : x.val.ofLp 0 = 0) (hgx0 : (g x).val.ofLp 0 = 0) :
    let D := diagSignLIE 1 s₁ s₂ (by ring) hs₁ hs₂
    g x = D.sphereEquiv 1 x ∨ g x = -(D.sphereEquiv 1 x) := by
  intro D; set y₁ := x.val.ofLp 1; set y₂ := x.val.ofLp 2; set w := chartPt (-y₂) y₁
  have hgxDw : ⟪(g x).val, D w.val⟫ = 0 := by
    have hgxw : ⟪(g x).val, (g w).val⟫ = 0 := (hg0 x w).2 (by
      rw [inner_e3_eq_dot, dotProduct, Fin.sum_univ_three, hx0, chartPt_ofLp_1, chartPt_ofLp_2]
      ring)
    rcases hchart (-y₂) y₁ with hw | hw
    · rwa [show g w = D.sphereEquiv 1 w from hw, coe_sphereEquiv_apply] at hgxw
    · rwa [show g w = -(D.sphereEquiv 1 w) from hw, coe_neg_sphere, inner_neg_right,
        coe_sphereEquiv_apply, neg_eq_zero] at hgxw
  have hcross : s₁ * (g x).val.ofLp 1 * y₂ = s₂ * (g x).val.ofLp 2 * y₁ := by
    rw [inner_e3_eq_dot, dotProduct, Fin.sum_univ_three, hgx0, diagSignLIE_1, diagSignLIE_2,
      show w.val.ofLp 1 = -y₂ * w.val.ofLp 0 from chartPt_ofLp_1 (-y₂) y₁,
      show w.val.ofLp 2 = y₁ * w.val.ofLp 0 from chartPt_ofLp_2 (-y₂) y₁] at hgxDw
    linarith [(mul_eq_zero.1 (show w.val.ofLp 0 *
      (-(s₁ * (g x).val.ofLp 1 * y₂) + s₂ * (g x).val.ofLp 2 * y₁) = 0 by linarith)).resolve_left
      (chartPt_ofLp_0_pos (-y₂) y₁).ne']
  set p := s₁ * (g x).val.ofLp 1; set q := s₂ * (g x).val.ofLp 2; set ε := p * y₁ + q * y₂
  have hy_sq : y₁ ^ 2 + y₂ ^ 2 = 1 := by
    have hn := norm_sq_e3 x.val; rw [norm_eq_of_mem_sphere, one_pow, hx0] at hn; linarith
  have hp_eq : p = ε * y₁ := by
    rw [show p = p * (y₁ ^ 2 + y₂ ^ 2) by rw [hy_sq, mul_one],
      show p * (y₁ ^ 2 + y₂ ^ 2) = p * y₁ ^ 2 + (p * y₂) * y₂ by ring, hcross]; simp only [ε]; ring
  have hq_eq : q = ε * y₂ := by
    rw [show q = q * (y₁ ^ 2 + y₂ ^ 2) by rw [hy_sq, mul_one],
      show q * (y₁ ^ 2 + y₂ ^ 2) = (q * y₁) * y₁ + q * y₂ ^ 2 by ring, ← hcross]; simp only [ε]
    ring
  refine sphere_eq_or_neg_of_smul (r := ε) (e3_ext (by simp [D, diagSignLIE_0, hx0, hgx0]) ?_ ?_)
  · rw [PiLp.smul_apply, smul_eq_mul, coe_sphereEquiv_apply, diagSignLIE_1,
      show (g x).val.ofLp 1 = s₁ * p by dsimp only [p]; rw [← mul_assoc, ← sq, hs₁, one_mul], hp_eq]
    ring
  · rw [PiLp.smul_apply, smul_eq_mul, coe_sphereEquiv_apply, diagSignLIE_2,
      show (g x).val.ofLp 2 = s₂ * q by dsimp only [q]; rw [← mul_assoc, ← sq, hs₂, one_mul], hq_eq]
    ring
private lemma preservesInnerOnSphere_zero_of_fix_std {g : S2 → S2} (hg_bij : Function.Bijective g)
    (hg0 : PreservesInnerOnSphere 0 g) (hg_fix : ∀ i : Fin 3, g (stdSphere i) = stdSphere i) :
    ∃ D : E3 ≃ₗᵢ[ℝ] E3, ∀ x, g x = D.sphereEquiv 1 x ∨ g x = -(D.sphereEquiv 1 x) := by
  have hg_neg : ∀ z, g (-z) = -g z := fun z ↦
    ((sphericalCircle_zero_eq_iff (g z) (g (-z))).1 (by
      ext w; obtain ⟨u, rfl⟩ := hg_bij.2 w
      rw [mem_sphericalCircle, mem_sphericalCircle, hg0, hg0, coe_neg_sphere, inner_neg_left,
        neg_eq_zero])).resolve_left fun h ↦ (sphere_ne_neg_self z).symm (hg_bij.1 h)
  have hg_zero : ∀ x i, (g x).val.ofLp i = 0 ↔ x.val.ofLp i = 0 := fun x i ↦ by
    rw [← inner_stdSphere (g x).val i, ← hg_fix i, hg0, inner_stdSphere]
  have hc0_ne : ∀ t u, (g (chartPt t u)).val.ofLp 0 ≠ 0 := fun t u h ↦
    (chartPt_ofLp_0_pos t u).ne' ((hg_zero (chartPt t u) 0).1 h)
  set A : ℝ → ℝ → ℝ := fun t u ↦ (g (chartPt t u)).val.ofLp 1 / (g (chartPt t u)).val.ofLp 0
  set B : ℝ → ℝ → ℝ := fun t u ↦ (g (chartPt t u)).val.ofLp 2 / (g (chartPt t u)).val.ofLp 0
  have hAB : ∀ t₁ u₁ t₂ u₂,
      1 + t₁ * t₂ + u₁ * u₂ = 0 ↔ 1 + A t₁ u₁ * A t₂ u₂ + B t₁ u₁ * B t₂ u₂ = 0 := by
    intro t₁ u₁ t₂ u₂
    rw [← chartPt_inner_eq_zero_iff, ← hg0, inner_e3_eq_dot, dotProduct, Fin.sum_univ_three]
    set g₁ := (g (chartPt t₁ u₁)).val; set g₂ := (g (chartPt t₂ u₂)).val
    have hfac : g₁.ofLp 0 * g₂.ofLp 0 ≠ 0 := mul_ne_zero (hc0_ne t₁ u₁) (hc0_ne t₂ u₂)
    rw [show g₁.ofLp 0 * g₂.ofLp 0 + g₁.ofLp 1 * g₂.ofLp 1 + g₁.ofLp 2 * g₂.ofLp 2 =
        g₁.ofLp 0 * g₂.ofLp 0 * (1 + A t₁ u₁ * A t₂ u₂ + B t₁ u₁ * B t₂ u₂) by
      simp only [A, B, g₁, g₂]; field_simp [hc0_ne t₁ u₁, hc0_ne t₂ u₂], mul_eq_zero]; simp [hfac]
  set σ : ℝ → ℝ := fun t ↦ A t 0; set τ : ℝ → ℝ := fun u ↦ B 0 u
  have hB0 : ∀ t, B t 0 = 0 := fun t ↦ by
    simp [B, (hg_zero (chartPt t 0) 2).2 (by rw [chartPt_ofLp_2, zero_mul])]
  have hA0 : ∀ u, A 0 u = 0 := fun u ↦ by
    simp [A, (hg_zero (chartPt 0 u) 1).2 (by rw [chartPt_ofLp_1, zero_mul])]
  have hσ_ne : ∀ t, σ t = 0 → t = 0 := fun t ht ↦ (mul_eq_zero.1 <| chartPt_ofLp_1 t 0 ▸
    (hg_zero (chartPt t 0) 1).1 ((div_eq_zero_iff.1 ht).resolve_right (hc0_ne t 0))).resolve_right
      (chartPt_ofLp_0_pos t 0).ne'
  have hτ_ne : ∀ u, τ u = 0 → u = 0 := fun u hu ↦ (mul_eq_zero.1 <| chartPt_ofLp_2 0 u ▸
    (hg_zero (chartPt 0 u) 2).1 ((div_eq_zero_iff.1 hu).resolve_right (hc0_ne 0 u))).resolve_right
      (chartPt_ofLp_0_pos 0 u).ne'
  have hA_eq : ∀ t u, A t u = σ t := fun t u ↦
    if ht : t = 0 then by rw [ht, hA0]; exact (hA0 0).symm
    else by
      have h1 := (hAB t u (-1 / t) 0).1 (by field_simp; ring)
      have h2 := (hAB t 0 (-1 / t) 0).1 (by field_simp; ring)
      rw [hB0 (-1 / t), mul_zero, add_zero] at h1 h2
      linarith [(mul_eq_zero.1 (show (A t u - σ t) * σ (-1 / t) = 0 by linarith)).resolve_right
        fun h0 ↦ div_ne_zero (by norm_num) ht (hσ_ne (-1 / t) h0)]
  have hB_eq : ∀ t u, B t u = τ u := fun t u ↦
    if hu : u = 0 then by rw [hu, hB0]; exact (hB0 0).symm
    else by
      have h1 := (hAB t u 0 (-1 / u)).1 (by field_simp; ring)
      have h2 := (hAB 0 u 0 (-1 / u)).1 (by field_simp; ring)
      rw [hA0 (-1 / u), mul_zero, add_zero] at h1 h2
      linarith [(mul_eq_zero.1 (show (B t u - τ u) * τ (-1 / u) = 0 by linarith)).resolve_right
        fun h0 ↦ div_ne_zero (by norm_num) hu (hτ_ne (-1 / u) h0)]
  obtain ⟨hs₁, hs₂, hσ_lin, hτ_lin⟩ := ringHom_id_of_ortho_law (show σ 0 = 0 from hA0 0)
    (show τ 0 = 0 from hB0 0) hσ_ne hτ_ne (fun t₁ t₂ u₁ u₂ ↦ by
      simpa only [hA_eq, hB_eq] using hAB t₁ u₁ t₂ u₂)
  let D := diagSignLIE 1 (σ 1) (τ 1) (by ring) hs₁ hs₂
  have hchart : ∀ t u, g (chartPt t u) = D.sphereEquiv 1 (chartPt t u) ∨
      g (chartPt t u) = -(D.sphereEquiv 1 (chartPt t u)) := fun t u ↦ by
    set z := chartPt t u
    have h1 : (g z).val.ofLp 1 = σ 1 * t * (g z).val.ofLp 0 :=
      (div_eq_iff (hc0_ne t u)).1 ((hA_eq t u).trans (hσ_lin t))
    have h2 : (g z).val.ofLp 2 = τ 1 * u * (g z).val.ofLp 0 :=
      (div_eq_iff (hc0_ne t u)).1 ((hB_eq t u).trans (hτ_lin u))
    refine sphere_eq_or_neg_of_smul (r := (g z).val.ofLp 0 / z.val.ofLp 0) (e3_ext ?_ ?_ ?_)
    · simp only [PiLp.smul_apply, smul_eq_mul, coe_sphereEquiv_apply, D, diagSignLIE_0, z]
      field_simp [(chartPt_ofLp_0_pos t u).ne']
    · simp only [PiLp.smul_apply, smul_eq_mul, coe_sphereEquiv_apply, D, diagSignLIE_1, z,
        chartPt_ofLp_1, h1]; field_simp [(chartPt_ofLp_0_pos t u).ne']
    · simp only [PiLp.smul_apply, smul_eq_mul, coe_sphereEquiv_apply, D, diagSignLIE_2, z,
        chartPt_ofLp_2, h2]; field_simp [(chartPt_ofLp_0_pos t u).ne']
  refine ⟨D, fun x ↦ ?_⟩
  by_cases hx0 : x.val.ofLp 0 = 0
  · exact equator_sign_of_chart hg0 hs₁ hs₂ hchart hx0 ((hg_zero x 0).2 hx0)
  · set t := x.val.ofLp 1 / x.val.ofLp 0; set u := x.val.ofLp 2 / x.val.ofLp 0; set z := chartPt t u
    have hxz : x = z ∨ x = -z := sphere_eq_or_neg_of_smul (r := x.val.ofLp 0 / z.val.ofLp 0) (e3_ext
      (by simp only [PiLp.smul_apply, smul_eq_mul, z]; field_simp [(chartPt_ofLp_0_pos _ _).ne'])
      (by simp only [PiLp.smul_apply, smul_eq_mul, z, chartPt_ofLp_1, t]
          field_simp [(chartPt_ofLp_0_pos _ _).ne', hx0])
      (by simp only [PiLp.smul_apply, smul_eq_mul, z, chartPt_ofLp_2, u]
          field_simp [(chartPt_ofLp_0_pos _ _).ne', hx0]))
    rcases hxz with hxz | hxz
    · rw [hxz]; exact hchart t u
    · rw [hxz, hg_neg, sphereEquiv_neg]
      rcases hchart t u with h | h <;> [exact Or.inl (by rw [h]); exact Or.inr (by rw [h, neg_neg])]

/-- Spherical orthogonality rigidity on `S²`: a bijection `f : S² → S²` preserves orthogonality in
both directions if and only if there exists a linear isometric equivalence `T : E ≃ₗᵢ[ℝ] E` such
that `f x = T.sphereEquiv 1 x` or `f x = -(T.sphereEquiv 1 x)` for every `x ∈ S²`. -/
theorem preservesInnerOnSphere_zero_iff
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hf : Function.Bijective f) :
    PreservesInnerOnSphere 0 f ↔
      ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        ∀ x, f x = T.sphereEquiv 1 x ∨ f x = -(T.sphereEquiv 1 x) := by
  refine ⟨fun hf0 ↦ ?_, fun ⟨T, hT⟩ x y ↦ by
    rcases hT x with hx | hx <;> rcases hT y with hy | hy <;>
      simp [hx, hy, coe_neg_sphere, inner_neg_left, inner_neg_right]⟩
  let v : Fin 3 → E3 := fun i ↦ (f (stdSphere i)).val
  have hv : Orthonormal ℝ v := ⟨fun i ↦ norm_eq_of_mem_sphere _, fun i j hij ↦ by
    change ⟪(f (stdSphere i)).val, (f (stdSphere j)).val⟫ = 0
    rw [hf0, inner_stdSphere]; fin_cases i <;> fin_cases j <;> simp [stdSphere] at hij ⊢⟩
  let T₀ := lieOfOrthonormal v hv; let g : S2 → S2 := fun x ↦ T₀.symm.sphereEquiv 1 (f x)
  obtain ⟨D, hD⟩ := preservesInnerOnSphere_zero_of_fix_std (g := g)
    ((T₀.symm.sphereEquiv 1).bijective.comp hf)
    (fun x y ↦ by
      simp only [g, coe_sphereEquiv_apply, LinearIsometryEquiv.inner_map_map]; exact hf0 x y)
    (fun i ↦ Subtype.ext <| by
      rw [coe_sphereEquiv_apply]; change T₀.symm (v i) = _
      rw [← lieOfOrthonormal_single v hv i]; exact T₀.symm_apply_apply _)
  refine ⟨D.trans T₀, fun x ↦ ?_⟩
  have hfx : f x = T₀.sphereEquiv 1 (g x) := Subtype.ext (by simp [g])
  rcases hD x with h | h
  · exact Or.inl (by rw [hfx, h, sphereEquiv_trans, Equiv.trans_apply])
  · exact Or.inr (by rw [hfx, h, sphereEquiv_neg, sphereEquiv_trans, Equiv.trans_apply])

end OrthogonalityRigidity

/-! ### Fixed-Angle Rigidity on `S²` (`c ∈ (-1, 1) \ {0}`) -/

section FixedAngleRigidity

open scoped Topology
open InnerProductGeometry (angle angle_comm angle_nonneg angle_le_pi angle_le_angle_add_angle)

private lemma angle_sphere_eq_arccos (x y : S2) :
    angle x.val y.val = Real.arccos ⟪x.val, y.val⟫ := by
  simp [angle, norm_eq_of_mem_sphere]
private lemma angle_self_sphere (x : S2) : angle x.val x.val = 0 := by
  rw [angle_sphere_eq_arccos, sphere_inner_self, Real.arccos_one]
private lemma cos_angle_sphere (x y : S2) : Real.cos (angle x.val y.val) = ⟪x.val, y.val⟫ := by
  rw [angle_sphere_eq_arccos, Real.cos_arccos (sphere_inner_mem_Icc x y).1
    (sphere_inner_mem_Icc x y).2]
private lemma angle_neg_left_sphere (x y : S2) :
    angle (-x).val y.val = Real.pi - angle x.val y.val := by
  rw [angle_sphere_eq_arccos, angle_sphere_eq_arccos, coe_neg_sphere, inner_neg_left,
    Real.arccos_neg]
private lemma angle_neg_neg_sphere (x y : S2) : angle (-x).val (-y).val = angle x.val y.val := by
  simp [angle_sphere_eq_arccos, coe_neg_sphere]
private lemma mem_closedSphericalCap_cos_iff {r : ℝ} (hr0 : 0 ≤ r) (hrp : r ≤ Real.pi) (x y : S2) :
    y ∈ closedSphericalCap x.val (Real.cos r) ↔ angle x.val y.val ≤ r := by
  rw [mem_closedSphericalCap, real_inner_comm x.val y.val, ← cos_angle_sphere]
  exact Real.strictAntiOn_cos.le_iff_ge ⟨hr0, hrp⟩ ⟨angle_nonneg _ _, angle_le_pi _ _⟩
private lemma mem_openSphericalCap_cos_iff {r : ℝ} (hr0 : 0 ≤ r) (hrp : r ≤ Real.pi) (x y : S2) :
    y ∈ openSphericalCap x.val (Real.cos r) ↔ angle x.val y.val < r := by
  rw [mem_openSphericalCap, real_inner_comm x.val y.val, ← cos_angle_sphere]
  exact Real.strictAntiOn_cos.lt_iff_gt ⟨hr0, hrp⟩ ⟨angle_nonneg _ _, angle_le_pi _ _⟩
private lemma continuous_greatCircle {x u : S2} (hu : ⟪x.val, u.val⟫ = 0) :
    Continuous (TauCeti.greatCircle x u hu) :=
  continuous_induced_rng.2 <| by
    rw [show Subtype.val ∘ TauCeti.greatCircle x u hu =
        fun t ↦ Real.cos t • x.val + Real.sin t • u.val
      from funext (TauCeti.coe_greatCircle_apply x u hu)]
    exact (Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const)
private lemma exists_greatCircle_eq (x y : S2) :
    ∃ (u : S2) (hu : ⟪x.val, u.val⟫ = 0), TauCeti.greatCircle x u hu (angle x.val y.val) = y := by
  have hsIcc := sphere_inner_mem_Icc x y
  rcases eq_or_lt_of_le hsIcc.2 with h1 | hhi
  · obtain rfl : x = y := (sphere_inner_eq_one_iff x y).1 h1; obtain ⟨u, hu⟩ := exists_unit_ortho x
    exact ⟨u, hu, by rw [angle_self_sphere, TauCeti.greatCircle_zero]⟩
  · rcases eq_or_lt_of_le hsIcc.1 with hm1 | hlo
    · obtain rfl : y = -x := (sphere_inner_eq_neg_one_iff x y).1 hm1.symm
      obtain ⟨u, hu⟩ := exists_unit_ortho x; refine ⟨u, hu, Subtype.ext ?_⟩
      rw [show angle x.val (-x).val = Real.pi by
        rw [angle_sphere_eq_arccos, coe_neg_sphere, inner_neg_right, sphere_inner_self,
          Real.arccos_neg_one], TauCeti.coe_greatCircle_apply, Real.cos_pi, Real.sin_pi]
      simp [coe_neg_sphere]
    · set α := angle x.val y.val; have hcos : Real.cos α = ⟪x.val, y.val⟫ := cos_angle_sphere x y
      have hsin_sq : Real.sin α ^ 2 = 1 - ⟪x.val, y.val⟫ ^ 2 := by rw [Real.sin_sq, hcos]
      have hsin_pos : 0 < Real.sin α := by
        nlinarith [hsin_sq, Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg x.val y.val)
          (angle_le_pi x.val y.val)]
      set w : E3 := y.val - ⟪x.val, y.val⟫ • x.val
      let u : S2 := ⟨(Real.sin α)⁻¹ • w, by
        rw [mem_sphere_zero_iff_norm]; refine norm_eq_one_of_inner_self ?_
        rw [real_inner_smul_left, real_inner_smul_right, show ⟪w, w⟫ = Real.sin α ^ 2 by
          simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left,
            real_inner_smul_right, sphere_inner_self, real_inner_comm x.val y.val, hsin_sq]; ring]
        field_simp⟩
      refine ⟨u, (by
        simp only [u, w, real_inner_smul_right, inner_sub_right, sphere_inner_self]; ring),
        Subtype.ext ?_⟩
      rw [TauCeti.coe_greatCircle_apply, hcos, show u.val = (Real.sin α)⁻¹ • w from rfl,
        smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul]; simp [w]
private lemma exists_separator_inner {m : ℝ} (hm_lo : -1 < m) (hm_hi : m < 1) {p q : S2}
    (hpq : p ≠ q) : ∃ x : S2, ⟪x.val, p.val⟫ < m ∧ m < ⟪x.val, q.val⟫ := by
  set s := ⟪p.val, q.val⟫
  have hs_hi : s < 1 := lt_of_le_of_ne (sphere_inner_mem_Icc p q).2
    (fun h ↦ hpq ((sphere_inner_eq_one_iff p q).1 h))
  by_cases h1 : s < m
  · exact ⟨q, by rwa [real_inner_comm p.val q.val], by rwa [sphere_inner_self]⟩
  · by_cases h2 : m < -s
    · exact ⟨-p, by rw [coe_neg_sphere, inner_neg_left, sphere_inner_self]; exact hm_lo,
        by rw [coe_neg_sphere, inner_neg_left]; exact h2⟩
    · obtain ⟨b, hp, hq⟩ := exists_bisector_basis (by linarith : -1 < s) hs_hi
      set r₀ := Real.sqrt ((1 + s) / 2); set r₁ := Real.sqrt ((1 - s) / 2); set α := m / r₀
      have hr₀ : 0 < r₀ := Real.sqrt_pos.2 (by linarith)
      have hr₁ : 0 < r₁ := Real.sqrt_pos.2 (by linarith)
      have hα_lt : α ^ 2 < 1 := by
        rw [show α = m / r₀ from rfl, div_pow, Real.sq_sqrt (by linarith), div_lt_one (by linarith)]
        nlinarith [show m ^ 2 ≤ s ^ 2 by nlinarith]
      set β := Real.sqrt (1 - α ^ 2); have hβ : 0 < β := Real.sqrt_pos.2 (by linarith)
      obtain ⟨x, hx0, hx1, _⟩ := exists_sphere_coords b α (-β) 0
        (by rw [neg_sq, Real.sq_sqrt (by linarith)]; ring)
      exact ⟨x,
        by rw [real_inner_comm p.val x.val, hp, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, hx0, hx1, mul_div_cancel₀ _ hr₀.ne']; nlinarith,
        by rw [real_inner_comm q.val x.val, hq, inner_sub_left, real_inner_smul_left,
          real_inner_smul_left, hx0, hx1, mul_div_cancel₀ _ hr₀.ne']; nlinarith⟩
private lemma continuous_of_preserves_gt {m : ℝ} (hm_lo : -1 < m) (hm_hi : m < 1)
    (e : S2 ≃ S2) (hgt : ∀ x y, m < ⟪(e x).val, (e y).val⟫ ↔ m < ⟪x.val, y.val⟫) :
    Continuous e := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  rw [continuous_iff_continuousAt]; intro p; rw [ContinuousAt, _root_.tendsto_nhds]
  intro U hU hpU; by_contra hmem
  have : (Filter.map e (𝓝 p) ⊓ Filter.principal Uᶜ).NeBot := by
    rw [Filter.neBot_iff, ne_eq, Filter.inf_principal_eq_bot]
    exact fun hUc ↦ hmem (Filter.mem_map.1 (by simpa only [compl_compl] using hUc))
  obtain ⟨y, hyU, hcl⟩ := hU.isClosed_compl.isCompact.exists_clusterPt
    (f := Filter.map e (𝓝 p) ⊓ Filter.principal Uᶜ) inf_le_right
  obtain ⟨x', hx'y, hx'p⟩ := exists_separator_inner hm_lo hm_hi (fun (h : y = e p) ↦ hyU (h ▸ hpU))
  set x := e.symm x'; have hex : e x = x' := e.apply_symm_apply x'
  have hV : openSphericalCap x.val m ∈ 𝓝 p := (isOpen_openSphericalCap x.val m).mem_nhds
    (by rw [mem_openSphericalCap, real_inner_comm x.val p.val]; exact (hgt x p).1 (by rwa [hex]))
  have hW : openSphericalCap (-x'.val) (-m) ∈ 𝓝 y :=
    (isOpen_openSphericalCap (-x'.val) (-m)).mem_nhds
    (by rw [mem_openSphericalCap, inner_neg_right, real_inner_comm x'.val y.val]; linarith)
  obtain ⟨w, hwW, z, hzV, rfl⟩ := (hcl.mono inf_le_left).neBot.nonempty_of_mem
    (Filter.inter_mem_inf hW (Filter.image_mem_map hV))
  have hexz : m < ⟪x'.val, (e z).val⟫ := hex ▸ (hgt x z).2
    (by rwa [mem_openSphericalCap, real_inner_comm x.val z.val] at hzV)
  rw [mem_openSphericalCap, inner_neg_right, real_inner_comm x'.val (e z).val] at hwW; linarith
private lemma isClosed_preservesInner_set (hF : S2 ≃ₜ S2) :
    IsClosed {s ∈ Set.Icc (-1 : ℝ) 1 | PreservesInnerOnSphere s hF} := by
  set P : Set ℝ := {s ∈ Set.Icc (-1 : ℝ) 1 | PreservesInnerOnSphere s hF}
  have hstep : ∀ (g : S2 → S2), Continuous g → (∀ t ∈ P, PreservesInnerOnSphere t g) →
      ∀ s ∈ closure P, ∀ x y, ⟪x.val, y.val⟫ = s → ⟪(g x).val, (g y).val⟫ = s := by
    intro g hg hPg s hs x y hxy; obtain ⟨u, hu, hy⟩ := exists_greatCircle_eq x y
    let γ : ℝ → S2 := fun t ↦ TauCeti.greatCircle x u hu (Real.arccos t)
    have hφ : Continuous (fun t ↦ ⟪(g x).val, (g (γ t)).val⟫) := continuous_const.inner
      (continuous_subtypeVal.comp (hg.comp ((continuous_greatCircle hu).comp
        Real.continuous_arccos)))
    have hsub : P ⊆ {t : ℝ | ⟪(g x).val, (g (γ t)).val⟫ = t} :=
      fun t ht ↦ (hPg t ht x (γ t)).2 <| by
      rw [real_inner_comm (γ t).val x.val, TauCeti.inner_greatCircle_left,
        Real.cos_arccos ht.1.1 ht.1.2]
    have hγs : γ s = y := by rw [← hxy]; simpa [γ, angle_sphere_eq_arccos] using hy
    simpa [hγs] using (isClosed_eq hφ continuous_id).closure_subset_iff.2 hsub hs
  rw [← closure_subset_iff_isClosed]; intro s hs
  refine ⟨isClosed_Icc.closure_subset_iff.2 (fun _ (ht : _ ∈ P) ↦ ht.1) hs, fun x y ↦
    ⟨fun h ↦ ?_, fun h ↦ hstep hF hF.continuous (fun _ ht ↦ ht.2) s hs x y h⟩⟩
  simpa only [Homeomorph.symm_apply_apply] using hstep hF.symm hF.symm.continuous
    (fun t ht ↦ ht.2.symm_of_equiv (e := hF.toEquiv)) s hs (hF x) (hF y) h
private lemma isConnected_openSphericalCap {s : ℝ} (hs_hi : s < 1) (x : S2) :
    IsConnected (openSphericalCap x.val s) := by
  refine IsPathConnected.isConnected ⟨x,
    by rw [mem_openSphericalCap, sphere_inner_self]; exact hs_hi, fun z hz ↦ ?_⟩
  obtain ⟨u, hu, hzu⟩ := exists_greatCircle_eq x z; set α := angle x.val z.val
  refine ⟨⟨⟨fun t ↦ TauCeti.greatCircle x u hu ((t : ℝ) * α),
      (continuous_greatCircle hu).comp (continuous_subtypeVal.mul continuous_const)⟩,
    by simp [TauCeti.greatCircle_zero], by simpa using hzu⟩, fun t ↦ ?_⟩
  rw [mem_openSphericalCap]; change s < ⟪(TauCeti.greatCircle x u hu ((t : ℝ) * α)).val, x.val⟫
  rw [TauCeti.inner_greatCircle_left]
  have hα_nn := angle_nonneg x.val z.val; have hα_le := angle_le_pi x.val z.val
  have hcos := Real.strictAntiOn_cos.antitoneOn
    ⟨mul_nonneg t.property.1 hα_nn, (mul_le_of_le_one_left hα_nn t.property.2).trans hα_le⟩
    ⟨hα_nn, hα_le⟩ (mul_le_of_le_one_left hα_nn t.property.2)
  rw [cos_angle_sphere] at hcos
  rw [mem_openSphericalCap, real_inner_comm x.val z.val] at hz; linarith
private lemma closure_openSphericalCap_eq {r : ℝ} (hr0 : 0 < r) (hrp : r < Real.pi) (x : S2) :
    closure (openSphericalCap x.val (Real.cos r)) = closedSphericalCap x.val (Real.cos r) := by
  refine Set.Subset.antisymm ((isClosed_closedSphericalCap x.val (Real.cos r)).closure_subset_iff.2
    (openSphericalCap_subset_closedSphericalCap x.val (Real.cos r))) (fun z hz ↦ ?_)
  obtain ⟨u, hu, hzu⟩ := exists_greatCircle_eq x z
  rcases lt_or_eq_of_le ((mem_closedSphericalCap_cos_iff hr0.le hrp.le x z).1 hz) with hlt | heq
  · exact subset_closure ((mem_openSphericalCap_cos_iff hr0.le hrp.le x z).2 hlt)
  · have hsub : Filter.Tendsto (fun t : ℝ ↦ r - t) (𝓝 0) (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).sub (Filter.tendsto_id (x := 𝓝 (0 : ℝ)))
    have hzr : TauCeti.greatCircle x u hu r = z := heq ▸ hzu
    refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
      (hzr ▸ (continuous_greatCircle hu).continuousAt.tendsto.comp
        (hsub.mono_left nhdsWithin_le_nhds))
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr0) fun t ht ↦ by
        rw [mem_openSphericalCap, Function.comp_apply, TauCeti.inner_greatCircle_left]
        exact Real.strictAntiOn_cos ⟨by linarith [ht.2], by linarith [ht.1]⟩
          ⟨hr0.le, hrp.le⟩ (by linarith [ht.1]))
private lemma frontier_closedSphericalCap_eq {r : ℝ} (hr0 : 0 < r) (hrp : r < Real.pi) (x : S2) :
    frontier (closedSphericalCap x.val (Real.cos r)) = sphericalCircle (Real.cos r) x := by
  rw [frontier_eq_closure_inter_closure,
    (isClosed_closedSphericalCap x.val (Real.cos r)).closure_eq,
    compl_closedSphericalCap, ← Real.cos_pi_sub, ← coe_neg_sphere,
    closure_openSphericalCap_eq (by linarith) (by linarith) (-x)]
  ext z; simp only [Set.mem_inter_iff, mem_closedSphericalCap, coe_neg_sphere, inner_neg_right,
    Real.cos_pi_sub, neg_le_neg_iff, mem_sphericalCircle, real_inner_comm x.val z.val,
    ← le_antisymm_iff, eq_comm]
private lemma closedSphericalCap_subset_iff_angle_le {r₁ r₂ : ℝ} (hr₂0 : 0 < r₂)
    (hr₂1 : r₂ < r₁) (hr₁p : r₁ < Real.pi) (x y : S2) :
    closedSphericalCap y.val (Real.cos r₂) ⊆ closedSphericalCap x.val (Real.cos r₁) ↔
      angle x.val y.val ≤ r₁ - r₂ := by
  refine ⟨fun hsub ↦ ?_, fun hle z hz ↦ ?_⟩
  · by_contra hgt; push Not at hgt; obtain ⟨u, hu, hyu⟩ := exists_greatCircle_eq x y
    set α := angle x.val y.val; set β := min (α + r₂) Real.pi
    have hα_nn := angle_nonneg x.val y.val; have hα_le := angle_le_pi x.val y.val
    have hzx := hsub (show TauCeti.greatCircle x u hu β ∈ closedSphericalCap y.val (Real.cos r₂) by
      rw [mem_closedSphericalCap, ← hyu, TauCeti.inner_greatCircle]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [le_min (by linarith : α ≤ α + r₂) hα_le],
          by linarith [min_le_left (α + r₂) Real.pi]⟩ ⟨hr₂0.le, by linarith⟩
        (by linarith [min_le_left (α + r₂) Real.pi]))
    rw [mem_closedSphericalCap, TauCeti.inner_greatCircle_left] at hzx
    linarith [(Real.strictAntiOn_cos.le_iff_ge ⟨by linarith, hr₁p.le⟩
      ⟨le_min (by linarith) Real.pi_pos.le, min_le_right _ _⟩).1 hzx,
      lt_min (by linarith : r₁ < α + r₂) hr₁p]
  · rw [mem_closedSphericalCap_cos_iff (by linarith) hr₁p.le]
    rw [mem_closedSphericalCap_cos_iff hr₂0.le (by linarith)] at hz
    linarith [angle_le_angle_add_angle x.val y.val z.val]
private lemma closedSphericalCap_inter_nonempty_iff_angle_le {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁)
    (hr₂0 : 0 < r₂) (hsum : r₁ + r₂ < Real.pi) (x y : S2) :
    (closedSphericalCap x.val (Real.cos r₁) ∩ closedSphericalCap y.val (Real.cos r₂)).Nonempty ↔
      angle x.val y.val ≤ r₁ + r₂ := by
  refine ⟨fun ⟨z, hzx, hzy⟩ ↦ ?_, fun hle ↦ ?_⟩
  · rw [mem_closedSphericalCap_cos_iff hr₁0.le (by linarith)] at hzx
    rw [mem_closedSphericalCap_cos_iff hr₂0.le (by linarith), angle_comm] at hzy
    linarith [angle_le_angle_add_angle x.val z.val y.val]
  · set α := angle x.val y.val
    by_cases hα : α ≤ r₁
    · exact ⟨y, (mem_closedSphericalCap_cos_iff hr₁0.le (by linarith) x y).2 hα,
        (mem_closedSphericalCap_cos_iff hr₂0.le (by linarith) y y).2
          (by rw [angle_self_sphere]; exact hr₂0.le)⟩
    · obtain ⟨u, hu, hyu⟩ := exists_greatCircle_eq x y
      change TauCeti.greatCircle x u hu α = y at hyu
      refine ⟨TauCeti.greatCircle x u hu r₁,
        by rw [mem_closedSphericalCap, TauCeti.inner_greatCircle_left], ?_⟩
      rw [mem_closedSphericalCap, ← hyu, TauCeti.inner_greatCircle,
        show Real.cos (r₁ - α) = Real.cos (α - r₁) by rw [← Real.cos_neg, neg_sub]]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
        ⟨hr₂0.le, by linarith⟩ (by linarith)
private lemma closedSphericalCap_union_ne_univ_iff_angle_lt {r₁ r₂ : ℝ} (hr₁p : r₁ < Real.pi)
    (hr₂p : r₂ < Real.pi) (hsum : Real.pi < r₁ + r₂) (x y : S2) :
    closedSphericalCap x.val (Real.cos r₁) ∪ closedSphericalCap y.val (Real.cos r₂) ≠ Set.univ ↔
      angle x.val y.val < 2 * Real.pi - (r₁ + r₂) := by
  set s₁ := Real.pi - r₁ with hs₁_eq; set s₂ := Real.pi - r₂ with hs₂_eq
  have hs₁ : 0 < s₁ := sub_pos.2 hr₁p; have hs₂ : 0 < s₂ := sub_pos.2 hr₂p
  have hiff : closedSphericalCap x.val (Real.cos r₁) ∪ closedSphericalCap y.val (Real.cos r₂) ≠
      Set.univ ↔ ∃ z : S2, angle (-x).val z.val < s₁ ∧ angle (-y).val z.val < s₂ := by
    rw [ne_eq, Set.eq_univ_iff_forall]; push Not; refine exists_congr fun z ↦ ?_
    rw [Set.mem_union, not_or, mem_closedSphericalCap_cos_iff (by linarith) hr₁p.le,
      mem_closedSphericalCap_cos_iff (by linarith) hr₂p.le, not_le, not_le,
      angle_neg_left_sphere, angle_neg_left_sphere]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hiff]; refine ⟨fun ⟨z, hz₁, hz₂⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · rw [← angle_neg_neg_sphere x y]; rw [angle_comm (-y).val z.val] at hz₂
    linarith [angle_le_angle_add_angle (-x).val z.val (-y).val]
  · rw [← angle_neg_neg_sphere] at hlt; set α := angle (-x).val (-y).val
    by_cases h1 : α < s₁
    · exact ⟨-y, h1, by rw [angle_self_sphere]; exact hs₂⟩
    · by_cases h2 : α < s₂
      · exact ⟨-x, by rw [angle_self_sphere]; exact hs₁, by rwa [angle_comm]⟩
      · push Not at h1 h2; obtain ⟨u, hu, hyu⟩ := exists_greatCircle_eq (-x) (-y)
        change TauCeti.greatCircle (-x) u hu α = -y at hyu; set t := (α + s₁ - s₂) / 2 with ht
        refine ⟨TauCeti.greatCircle (-x) u hu t, ?_, ?_⟩
        · rw [← mem_openSphericalCap_cos_iff hs₁.le (by linarith), mem_openSphericalCap,
            TauCeti.inner_greatCircle_left]
          exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨hs₁.le, by linarith⟩ (by linarith)
        · rw [← mem_openSphericalCap_cos_iff hs₂.le (by linarith), mem_openSphericalCap, ← hyu,
            TauCeti.inner_greatCircle,
            show Real.cos (t - α) = Real.cos (α - t) by rw [← Real.cos_neg, neg_sub]]
          exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨hs₂.le, by linarith⟩ (by linarith)
private lemma preserves_half_of_preserves_neg_half {f : S2 → S2}
    (hf : PreservesInnerOnSphere (-1 / 2) f) : PreservesInnerOnSphere (1 / 2) f := by
  have hzero : ∀ u v w : S2, u.val + v.val + w.val = 0 ↔
      ⟪u.val, v.val⟫ = -1 / 2 ∧ ⟪v.val, w.val⟫ = -1 / 2 ∧ ⟪w.val, u.val⟫ = -1 / 2 := fun u v w ↦ by
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ inner_self_eq_zero (𝕜 := ℝ).1 <| by
      simp only [inner_add_left, inner_add_right, sphere_inner_self, h1, h2, h3,
        real_inner_comm u.val v.val, real_inner_comm v.val w.val,
        real_inner_comm w.val u.val]; ring⟩
    have hp : ∀ a b c : S2, a.val + b.val + c.val = 0 → ⟪a.val, b.val⟫ = -1 / 2 :=
      fun a b c hab ↦ by
      have h1 : ⟪a.val + b.val, a.val + b.val⟫ = 1 := by
        rw [eq_neg_of_add_eq_zero_left hab, inner_neg_left, inner_neg_right, neg_neg,
          sphere_inner_self]
      rw [inner_add_left, inner_add_right, inner_add_right, sphere_inner_self, sphere_inner_self,
        real_inner_comm a.val b.val] at h1; linarith
    exact ⟨hp u v w h, hp v w u (by abel_nf at h ⊢; exact h), hp w u v (by abel_nf at h ⊢; exact h)⟩
  have hf_sum : ∀ u v w, u.val + v.val + w.val = 0 → (f u).val + (f v).val + (f w).val = 0 :=
    fun u v w h ↦
    (hzero _ _ _).2 <| let ⟨h1, h2, h3⟩ := (hzero u v w).1 h
      ⟨(hf u v).2 h1, (hf v w).2 h2, (hf w u).2 h3⟩
  have hsum_ortho : ∀ x t : S2, ⟪x.val, t.val⟫ = 0 →
      (f x).val + (f (-x)).val = (f t).val + (f (-t)).val := by
    intro x t hxt; set sV : E3 := WithLp.toLp 2 (x.val.ofLp ⨯₃ t.val.ofLp)
    have hss : ⟪sV, sV⟫ = 1 := by
      rw [inner_cross_self_eq, sphere_inner_self, sphere_inner_self, hxt]; ring
    have hxs : ⟪x.val, sV⟫ = 0 := inner_cross_left x.val t.val
    have hts : ⟪t.val, sV⟫ = 0 := inner_cross_right x.val t.val
    let mk : ∀ s₁ s₂ s₃ : ℝ, s₁ ^ 2 + s₂ ^ 2 + 2 * s₃ ^ 2 = 4 → S2 := fun s₁ s₂ s₃ h ↦
      ⟨(s₁ / 2) • x.val + (s₂ / 2) • t.val + (s₃ / Real.sqrt 2) • sV, by
        rw [mem_sphere_zero_iff_norm]; refine norm_eq_one_of_inner_self ?_
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          sphere_inner_self, hss, real_inner_comm x.val t.val, hxt, real_inner_comm x.val sV, hxs,
          real_inner_comm t.val sV, hts]
        have hsq' : (s₁ / 2) ^ 2 + (s₂ / 2) ^ 2 + (s₃ / Real.sqrt 2) ^ 2 = 1 := by
          rw [div_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num)]; linarith
        exact (show _ = (s₁ / 2) ^ 2 + (s₂ / 2) ^ 2 + (s₃ / Real.sqrt 2) ^ 2 by ring).trans hsq'⟩
    let a₁ := mk (-1) (-1) 1 (by norm_num); let a₂ := mk (-1) 1 (-1) (by norm_num)
    let b₁ := mk 1 (-1) (-1) (by norm_num); let b₂ := mk 1 1 1 (by norm_num)
    have hdiff : ((f x).val + (f (-x)).val) - ((f t).val + (f (-t)).val) =
        ((f x).val + (f a₁).val + (f a₂).val) + ((f (-x)).val + (f b₁).val + (f b₂).val) -
        ((f t).val + (f a₁).val + (f b₁).val) - ((f (-t)).val + (f a₂).val + (f b₂).val) := by abel
    rw [hf_sum x a₁ a₂ (by simp only [a₁, a₂, mk]; module),
      hf_sum (-x) b₁ b₂ (by simp only [b₁, b₂, mk, coe_neg_sphere]; module),
      hf_sum t a₁ b₁ (by simp only [a₁, b₁, mk]; module),
      hf_sum (-t) a₂ b₂ (by simp only [a₂, b₂, mk, coe_neg_sphere]; module)] at hdiff
    exact sub_eq_zero.1 (by simpa using hdiff)
  have hconst : ∀ p q : S2, (f p).val + (f (-p)).val = (f q).val + (f (-q)).val := fun p q ↦ by
    obtain ⟨w, hpw, hqw⟩ := exists_unit_ortho_two p q
    exact (hsum_ortho p w hpw).trans (hsum_ortho q w hqw).symm
  have hneg : ∀ x : S2, f (-x) = -f x := fun x ↦ by
    have h01 : ⟪(stdSphere 0).val, (stdSphere 1).val⟫ = 0 := by
      rw [inner_stdSphere]; simp [stdSphere]
    have hsq : (-1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    let u := stdSphere 0; let v := orthoCombo h01 hsq
    let w := orthoCombo h01 (a := -1 / 2) (b := -Real.sqrt 3 / 2)
      (by linarith [hsq, show (-Real.sqrt 3 / 2) ^ 2 = (Real.sqrt 3 / 2) ^ 2 by ring])
    have huvw : u.val + v.val + w.val = 0 := by simp only [u, v, w, orthoCombo]; module
    have hneg_sum : (-u).val + (-v).val + (-w).val = 0 := by
      simp only [coe_neg_sphere]; rw [← neg_add, ← neg_add, huvw, neg_zero]
    have h3 : (3 : ℝ) • ((f x).val + (f (-x)).val) =
        ((f u).val + (f v).val + (f w).val) + ((f (-u)).val + (f (-v)).val + (f (-w)).val) := by
      rw [show (3 : ℝ) • ((f x).val + (f (-x)).val) = ((f u).val + (f (-u)).val) +
        ((f v).val + (f (-v)).val) + ((f w).val + (f (-w)).val) by
          rw [← hconst x u, ← hconst x v, ← hconst x w]; module]; abel
    rw [hf_sum u v w huvw, hf_sum (-u) (-v) (-w) hneg_sum, add_zero] at h3
    exact Subtype.ext (coe_neg_sphere (f x) ▸
      eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 h3).resolve_left (by norm_num)))
  intro x y; have h := hf x (-y); simp only [hneg, coe_neg_sphere, inner_neg_right] at h
  exact ⟨fun h1 ↦ by linarith [h.1 (by linarith)], fun h1 ↦ by linarith [h.2 (by linarith)]⟩
private lemma exists_lie_of_preserves_zero_and_ne_zero {c : ℝ} (hc_ne : c ≠ 0) (hc2 : 2 * c ^ 2 = 1)
    {f : S2 → S2} (hf_bij : Function.Bijective f) (hcf : PreservesInnerOnSphere c f)
    (hf0 : PreservesInnerOnSphere 0 f) : ∃ T : E3 ≃ₗᵢ[ℝ] E3, ∀ x, f x = T.sphereEquiv 1 x := by
  obtain ⟨T, hT⟩ := (preservesInnerOnSphere_zero_iff hf_bij).1 hf0; classical
  let ε : S2 → ℝ := fun x ↦ if f x = T.sphereEquiv 1 x then 1 else -1
  have hε_eq : ∀ x, (f x).val = ε x • T x.val := fun x ↦ by
    dsimp only [ε]; split_ifs with hx <;> [simp [hx]; simp [(hT x).resolve_left hx, coe_neg_sphere]]
  have hε_sq : ∀ x, ε x ^ 2 = 1 := fun x ↦ by dsimp only [ε]; split_ifs <;> norm_num
  have hε_c : ∀ x y, ⟪x.val, y.val⟫ = c → ε x = ε y := fun x y hxy ↦ by
    have h1 : ⟪(f x).val, (f y).val⟫ = c := (hcf x y).2 hxy
    rw [hε_eq x, hε_eq y, real_inner_smul_left, real_inner_smul_right, T.inner_map_map, hxy] at h1
    nlinarith [hε_sq x, hε_sq y, mul_right_cancel₀ hc_ne (show ε x * ε y * c = 1 * c by linarith)]
  have hε_const : ∀ p q, ε p = ε q := fun p q ↦ by
    have hε_ortho : ∀ u v, ⟪u.val, v.val⟫ = 0 → ε u = ε v := fun u v huv ↦ by
      obtain ⟨z, hzu, hzv⟩ := (sphericalCircle_inter_nonempty_iff c u v).2 (by linarith)
      exact (hε_c u z hzu).trans (hε_c v z hzv).symm
    obtain ⟨w, hpw, hqw⟩ := exists_unit_ortho_two p q
    exact (hε_ortho p w hpw).trans (hε_ortho q w hqw).symm
  rcases sq_eq_one_iff.1 (hε_sq (stdSphere 0)) with h1 | hm1
  · exact ⟨T, fun x ↦ Subtype.ext (by rw [hε_eq x, hε_const x (stdSphere 0), h1, one_smul,
      LinearIsometryEquiv.coe_sphereEquiv_apply])⟩
  · let N := diagSignLIE (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨T.trans N, fun x ↦ Subtype.ext ?_⟩
    rw [hε_eq x, hε_const x (stdSphere 0), hm1, neg_one_smul,
      LinearIsometryEquiv.coe_sphereEquiv_apply, LinearIsometryEquiv.trans_apply]
    refine e3_ext ?_ ?_ ?_ <;> simp [N, diagSignLIE_0, diagSignLIE_1, diagSignLIE_2]
private def capRadii (hF : S2 ≃ₜ S2) : Set ℝ :=
  {r ∈ Set.Ioo 0 Real.pi |
    ∀ x, hF '' closedSphericalCap x.val (Real.cos r) = closedSphericalCap (hF x).val (Real.cos r)}
private lemma arccos_mem_capRadii (hF : S2 ≃ₜ S2) {s : ℝ} (hs_lo : -1 < s) (hs_hi : s < 1)
    (hs : PreservesInnerOnSphere s hF) : Real.arccos s ∈ capRadii hF := by
  refine ⟨⟨Real.arccos_pos.2 hs_hi, Real.arccos_lt_pi.2 hs_lo⟩, fun x ↦ ?_⟩
  rw [Real.cos_arccos hs_lo.le hs_hi.le]
  have hopen_sub : ∀ (g : S2 ≃ₜ S2), PreservesInnerOnSphere s g →
      ∀ a, g '' openSphericalCap a.val s ⊆ openSphericalCap (g a).val s := fun g hgs a ↦
    ((isConnected_openSphericalCap hs_hi a).image g g.continuous.continuousOn).isPreconnected
      |>.subset_left_of_subset_union (isOpen_openSphericalCap (g a).val s)
      (isOpen_openSphericalCap (-(g a).val) (-s))
      (Set.disjoint_left.2 fun z h1 h2 ↦ by
        rw [mem_openSphericalCap] at h1; rw [mem_openSphericalCap, inner_neg_right] at h2; linarith)
      (by rintro _ ⟨z, hz, rfl⟩
          have hne : ⟪(g a).val, (g z).val⟫ ≠ s := fun heq ↦ by
            rw [mem_openSphericalCap, real_inner_comm a.val z.val] at hz; linarith [(hgs a z).1 heq]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr (by rw [mem_openSphericalCap, inner_neg_right,
              real_inner_comm (g a).val (g z).val]; linarith)
          · exact Or.inl (by
              rw [mem_openSphericalCap, real_inner_comm (g a).val (g z).val]; exact hgt))
      ⟨g a, ⟨a, by rw [mem_openSphericalCap, sphere_inner_self]; exact hs_hi, rfl⟩,
        by rw [mem_openSphericalCap, sphere_inner_self]; exact hs_hi⟩
  have hopen_eq : hF '' openSphericalCap x.val s = openSphericalCap (hF x).val s :=
    Set.Subset.antisymm (hopen_sub hF hs x) fun w hw ↦ by
      have hw' := hopen_sub hF.symm (hs.symm_of_equiv (e := hF.toEquiv)) (hF x) ⟨w, hw, rfl⟩
      rw [Homeomorph.symm_apply_apply] at hw'; exact ⟨hF.symm w, hw', hF.apply_symm_apply w⟩
  have hcirc_eq : hF '' sphericalCircle s x = sphericalCircle s (hF x) := by
    ext w; obtain ⟨u, rfl⟩ := hF.surjective w
    simp only [hF.injective.mem_set_image, mem_sphericalCircle]; exact (hs x u).symm
  have hdecomp : ∀ a : S2,
      closedSphericalCap a.val s = openSphericalCap a.val s ∪ sphericalCircle s a := fun a ↦ by
    ext z; simp only [Set.mem_union, mem_closedSphericalCap, mem_openSphericalCap,
      mem_sphericalCircle, real_inner_comm a.val z.val, le_iff_lt_or_eq, eq_comm]
  rw [hdecomp x, Set.image_union, hopen_eq, hcirc_eq, ← hdecomp (hF x)]
private lemma cos_preservesInner_of_mem_closure_capRadii {hF : S2 ≃ₜ S2} {r : ℝ}
    (hr : r ∈ closure (capRadii hF)) : PreservesInnerOnSphere (Real.cos r) hF := by
  have hsub : Real.cos '' capRadii hF ⊆ {s ∈ Set.Icc (-1 : ℝ) 1 | PreservesInnerOnSphere s hF} := by
    rintro _ ⟨t, ht, rfl⟩; refine ⟨⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩, fun x y ↦ ?_⟩
    have hfr : hF '' sphericalCircle (Real.cos t) x = sphericalCircle (Real.cos t) (hF x) := by
      rw [← frontier_closedSphericalCap_eq ht.1.1 ht.1.2 x,
        ← frontier_closedSphericalCap_eq ht.1.1 ht.1.2 (hF x), ← ht.2 x, hF.image_frontier]
    change hF y ∈ sphericalCircle (Real.cos t) (hF x) ↔ y ∈ sphericalCircle (Real.cos t) x
    rw [← hfr, hF.injective.mem_set_image]
  exact ((isClosed_preservesInner_set hF).closure_eq ▸
    closure_mono hsub (image_closure_subset_closure_image Real.continuous_cos ⟨r, hr, rfl⟩)).2
private lemma capRadii_sub {hF : S2 ≃ₜ S2} {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ capRadii hF)
    (hr₂ : r₂ ∈ capRadii hF) (hlt : r₂ < r₁) : r₁ - r₂ ∈ capRadii hF := by
  refine ⟨⟨by linarith, by linarith [hr₁.1.2, hr₂.1.1]⟩, fun x ↦ ?_⟩
  ext w; obtain ⟨y, rfl⟩ := hF.surjective w
  simp only [hF.injective.mem_set_image,
    mem_closedSphericalCap_cos_iff (show 0 ≤ r₁ - r₂ by linarith)
      (show r₁ - r₂ ≤ Real.pi by linarith [hr₁.1.2, hr₂.1.1]),
    ← closedSphericalCap_subset_iff_angle_le hr₂.1.1 hlt hr₁.1.2,
    ← hr₁.2 x, ← hr₂.2 y, Set.image_subset_image_iff hF.injective]
private lemma capRadii_add {hF : S2 ≃ₜ S2} {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ capRadii hF)
    (hr₂ : r₂ ∈ capRadii hF) (hsum : r₁ + r₂ < Real.pi) : r₁ + r₂ ∈ capRadii hF := by
  refine ⟨⟨by linarith [hr₁.1.1, hr₂.1.1], hsum⟩, fun x ↦ ?_⟩
  ext w; obtain ⟨y, rfl⟩ := hF.surjective w
  simp only [hF.injective.mem_set_image,
    mem_closedSphericalCap_cos_iff (show 0 ≤ r₁ + r₂ by linarith [hr₁.1.1, hr₂.1.1]) hsum.le,
    ← closedSphericalCap_inter_nonempty_iff_angle_le hr₁.1.1 hr₂.1.1 hsum,
    ← hr₁.2 x, ← hr₂.2 y, ← Set.image_inter hF.injective, Set.image_nonempty]
private lemma capRadii_refl {hF : S2 ≃ₜ S2} {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ capRadii hF)
    (hr₂ : r₂ ∈ capRadii hF) (hsum : Real.pi < r₁ + r₂) :
    2 * Real.pi - (r₁ + r₂) ∈ capRadii hF := by
  have hs0 : 0 < 2 * Real.pi - (r₁ + r₂) := by linarith [hr₁.1.2, hr₂.1.2]
  have hsp : 2 * Real.pi - (r₁ + r₂) < Real.pi := by linarith
  refine ⟨⟨hs0, hsp⟩, fun x ↦ ?_⟩
  rw [← closure_openSphericalCap_eq hs0 hsp x, ← closure_openSphericalCap_eq hs0 hsp (hF x),
    hF.image_closure]; congr 1; ext w; obtain ⟨y, rfl⟩ := hF.surjective w
  simp only [hF.injective.mem_set_image, mem_openSphericalCap_cos_iff hs0.le hsp.le,
    ← closedSphericalCap_union_ne_univ_iff_angle_lt hr₁.1.2 hr₂.1.2 hsum,
    ← hr₁.2 x, ← hr₂.2 y, ← Set.image_union, ne_eq]
  exact not_congr ⟨fun h ↦ by rw [h, Set.image_univ_of_surjective hF.surjective],
    fun h ↦ Set.eq_univ_of_forall fun z ↦ by
      obtain ⟨u, hu, huf⟩ := Set.eq_univ_iff_forall.1 h (hF z); rwa [hF.injective huf] at hu⟩
private lemma image_sphericalCircle_inter {e : S2 ≃ S2} {c : ℝ}
    (hcf : PreservesInnerOnSphere c e) (x y : S2) :
    e '' (sphericalCircle c x ∩ sphericalCircle c y) =
      sphericalCircle c (e x) ∩ sphericalCircle c (e y) := by
  ext w; obtain ⟨u, rfl⟩ := e.surjective w
  simp only [e.injective.mem_set_image, Set.mem_inter_iff, mem_sphericalCircle]
  exact and_congr (hcf x u).symm (hcf y u).symm
private lemma exists_capRadii_lt_pi_div_two {hF : S2 ≃ₜ S2} {c : ℝ} (hc_lo : -1 < c)
    (hc_hi : c < 1) (hc_ne : c ≠ 0) (hm_ne : 2 * c ^ 2 - 1 ≠ 0)
    (hcf : PreservesInnerOnSphere c hF) (hmf : PreservesInnerOnSphere (2 * c ^ 2 - 1) hF) :
    ∃ r ∈ capRadii hF, r < Real.pi / 2 := by
  set m := 2 * c ^ 2 - 1
  have hm_lo : -1 < m := by nlinarith [sq_pos_of_ne_zero hc_ne]
  have hm_hi : m < 1 := by nlinarith
  by_cases hc_pos : 0 < c
  · exact ⟨Real.arccos c, arccos_mem_capRadii hF hc_lo hc_hi hcf,
      Real.arccos_lt_pi_div_two.2 hc_pos⟩
  · by_cases hm_pos : 0 < m
    · exact ⟨Real.arccos m, arccos_mem_capRadii hF hm_lo hm_hi hmf,
        Real.arccos_lt_pi_div_two.2 hm_pos⟩
    · by_cases hc_half : c = -1 / 2
      · exact ⟨Real.arccos (1 / 2), arccos_mem_capRadii hF (by norm_num) (by norm_num)
          (preserves_half_of_preserves_neg_half (hc_half ▸ hcf)),
          Real.arccos_lt_pi_div_two.2 (by norm_num)⟩
      · set r₀ := Real.arccos m; set r₁ := 2 * Real.pi - (r₀ + r₀)
        have hr₀ : r₀ ∈ capRadii hF := arccos_mem_capRadii hF hm_lo hm_hi hmf
        have hr₀_gt : Real.pi / 2 < r₀ :=
          Real.pi_div_two_lt_arccos.2 (lt_of_le_of_ne (not_lt.1 hm_pos) hm_ne)
        have hr₁ : r₁ ∈ capRadii hF := capRadii_refl hr₀ hr₀ (by linarith)
        have hr₀_ne : r₀ ≠ 2 * Real.pi / 3 := fun heq ↦ by
          have hcos := congrArg Real.cos heq; rw [Real.cos_arccos hm_lo.le hm_hi.le] at hcos
          have h23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
            rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
              Real.cos_pi_div_three]; ring
          exact hc_half (by nlinarith [hcos.trans h23, lt_of_le_of_ne (not_lt.1 hc_pos) hc_ne])
        rcases lt_or_gt_of_ne hr₀_ne with hlt | hgt
        · exact ⟨r₁ - r₀, capRadii_sub hr₁ hr₀ (by linarith), by linarith⟩
        · by_cases hbig : 3 * Real.pi / 4 < r₀
          · exact ⟨r₁, hr₁, by linarith⟩
          · exact ⟨r₀ - r₁, capRadii_sub hr₀ hr₁ (by linarith), by linarith⟩
private lemma involution_bounds {c' : ℝ} (hc'_pos : 0 < c') (hc'_lt : c' < 1) :
    2 * c' ^ 2 - 1 < 4 * c' ^ 2 / (1 + c') - 1 ∧ 4 * c' ^ 2 / (1 + c') - 1 < c' :=
  ⟨by rw [lt_sub_iff_add_lt, lt_div_iff₀ (by linarith : 0 < 1 + c')]
      nlinarith [show 0 < 2 * c' ^ 2 * (1 - c') by positivity],
   by rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith : 0 < 1 + c')]; nlinarith⟩
private lemma preservesInner_involution_of_pos {hF : S2 ≃ₜ S2} {c' : ℝ} (hc'_pos : 0 < c')
    (hc'_lt : c' < 1) (hc'f : PreservesInnerOnSphere c' hF) :
    PreservesInnerOnSphere (4 * c' ^ 2 / (1 + c') - 1) hF := by
  set d₁ := 4 * c' ^ 2 / (1 + c') - 1; obtain ⟨hd₁_gt, hd₁_lt⟩ := involution_bounds hc'_pos hc'_lt
  have hinv : 4 * c' ^ 2 / (1 + d₁) - 1 = c' := by
    have : 1 + c' ≠ 0 := by linarith
    rw [show 1 + d₁ = 4 * c' ^ 2 / (1 + c') by ring]; field_simp [hc'_pos.ne']; ring
  have hchar : ∀ z₁ z₂ : S2, ⟪z₁.val, z₂.val⟫ = d₁ ↔ z₁ ≠ z₂ ∧ ∃ x y, x ≠ y ∧ ⟪x.val, y.val⟫ = c' ∧
      sphericalCircle c' x ∩ sphericalCircle c' y = {z₁, z₂} := fun z₁ z₂ ↦ by
    refine ⟨fun hdot ↦ ?_, fun ⟨hz12, x, y, hxy, hxy_dot, hpair⟩ ↦ ?_⟩
    · have hz12 : z₁ ≠ z₂ := fun h ↦ by rw [h, sphere_inner_self] at hdot; linarith
      obtain ⟨x, y, hxy, hpair, hxy_dot⟩ :=
        exists_sphericalCircle_inter_eq_pair (c := c') (hdot.symm ▸ hd₁_gt) hz12
      rw [hdot, hinv] at hxy_dot; refine ⟨hz12, x, y, hxy, hxy_dot, ?_⟩
      obtain ⟨w₁, w₂, _, hwpair, _⟩ :=
        exists_sphericalCircle_inter_eq_pair (c := c') (hxy_dot.symm ▸ by nlinarith) hxy
      have hxm : x ∈ sphericalCircle c' z₁ ∩ sphericalCircle c' z₂ := hpair ▸ by simp
      have hym : y ∈ sphericalCircle c' z₁ ∩ sphericalCircle c' z₂ := hpair ▸ by simp
      have hmem : ∀ z, x ∈ sphericalCircle c' z → y ∈ sphericalCircle c' z → z = w₁ ∨ z = w₂ :=
        fun z hx hy ↦ by
          have hz : z ∈ ({w₁, w₂} : Set _) := hwpair ▸
            ⟨by simpa [real_inner_comm] using hx, by simpa [real_inner_comm] using hy⟩
          simpa using hz
      rw [hwpair]
      rcases hmem z₁ hxm.1 hym.1 with rfl | rfl <;> rcases hmem z₂ hxm.2 hym.2 with rfl | rfl <;>
        first | exact absurd rfl hz12 | rfl | exact Set.pair_comm z₂ z₁
    · obtain ⟨w₁, w₂, _, hwpair, hw_dot⟩ :=
        exists_sphericalCircle_inter_eq_pair (c := c') (hxy_dot.symm ▸ by nlinarith) hxy
      rw [hxy_dot] at hw_dot; have h12 := hpair.symm.trans hwpair
      have h1m : z₁ = w₁ ∨ z₁ = w₂ := by simpa using (h12 ▸ by simp : z₁ ∈ ({w₁, w₂} : Set _))
      have h2m : z₂ = w₁ ∨ z₂ = w₂ := by simpa using (h12 ▸ by simp : z₂ ∈ ({w₁, w₂} : Set _))
      rcases h1m with rfl | rfl <;> rcases h2m with rfl | rfl <;>
        first | exact absurd rfl hz12 | exact hw_dot | exact (real_inner_comm _ _).trans hw_dot
  have hc'inter : ∀ x y, hF '' (sphericalCircle c' x ∩ sphericalCircle c' y) =
      sphericalCircle c' (hF x) ∩ sphericalCircle c' (hF y) :=
    image_sphericalCircle_inter (e := hF.toEquiv) hc'f
  intro z₁ z₂; rw [hchar (hF z₁) (hF z₂), hchar z₁ z₂]
  refine ⟨fun ⟨hne, x', y', hxy', hdot', hpair'⟩ ↦ ⟨fun h ↦ hne (congrArg hF h),
      hF.symm x', hF.symm y', fun h ↦ hxy' (hF.symm.injective h),
      (hc'f _ _).1 (by simpa using hdot'), hF.injective.image_injective <| by
        rw [hc'inter, hF.apply_symm_apply, hF.apply_symm_apply, hpair', Set.image_pair]⟩,
    fun ⟨hne, x, y, hxy, hdot, hpair⟩ ↦ ⟨fun h ↦ hne (hF.injective h), hF x, hF y,
      fun h ↦ hxy (hF.injective h), (hc'f x y).2 hdot, by rw [← hc'inter, hpair, Set.image_pair]⟩⟩
private lemma sInf_capRadii_eq_zero {hF : S2 ≃ₜ S2} {r_init : ℝ} (hr_init : r_init ∈ capRadii hF)
    (hr_lt : r_init < Real.pi / 2) : sInf (capRadii hF) = 0 := by
  have hR_bdd : BddBelow (capRadii hF) := ⟨0, fun _ hr ↦ hr.1.1.le⟩; set δ := sInf (capRadii hF)
  have hδ_lt : δ < Real.pi / 2 := lt_of_le_of_lt (csInf_le hR_bdd hr_init) hr_lt
  by_contra hδ_ne
  have hδ_pos : 0 < δ := lt_of_le_of_ne (le_csInf ⟨r_init, hr_init⟩ fun _ hr ↦ hr.1.1.le)
    (Ne.symm hδ_ne)
  set c' := Real.cos δ; have hc'_pos : 0 < c' := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ_lt⟩
  have hc'_lt : c' < 1 := Real.cos_zero ▸
    Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hδ_pos.le, by linarith⟩ hδ_pos
  have hc'f : PreservesInnerOnSphere c' hF :=
    cos_preservesInner_of_mem_closure_capRadii (csInf_mem_closure ⟨r_init, hr_init⟩ hR_bdd)
  have hδR : δ ∈ capRadii hF :=
    Real.arccos_cos hδ_pos.le (by linarith) ▸ arccos_mem_capRadii hF (by linarith) hc'_lt hc'f
  set d₁ := 4 * c' ^ 2 / (1 + c') - 1; obtain ⟨hd₁_gt, hd₁_lt⟩ := involution_bounds hc'_pos hc'_lt
  have hβ₁R : Real.arccos d₁ ∈ capRadii hF := arccos_mem_capRadii hF (by nlinarith) (by linarith)
    (preservesInner_involution_of_pos hc'_pos hc'_lt hc'f)
  have hβ₁_gt : δ < Real.arccos d₁ := Real.arccos_cos hδ_pos.le (by linarith) ▸
    Real.strictAntiOn_arccos ⟨by nlinarith, by linarith⟩ ⟨by linarith, hc'_lt.le⟩ hd₁_lt
  have hβ₁_lt : Real.arccos d₁ < 2 * δ := by
    rw [← Real.arccos_cos (by linarith : 0 ≤ 2 * δ) (by linarith : 2 * δ ≤ Real.pi),
      Real.cos_two_mul]
    exact Real.strictAntiOn_arccos ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by linarith⟩ hd₁_gt
  linarith [csInf_le hR_bdd (capRadii_sub hβ₁R hδR hβ₁_gt)]
private lemma exists_lie_of_preservesInner_all {f : S2 → S2}
    (hall : ∀ x y : S2, ⟪(f x).val, (f y).val⟫ = ⟪x.val, y.val⟫) :
    ∃ T : E3 ≃ₗᵢ[ℝ] E3, ∀ x, f x = T.sphereEquiv 1 x := by
  let v : Fin 3 → E3 := fun i ↦ (f (stdSphere i)).val
  have hv : Orthonormal ℝ v := ⟨fun i ↦ norm_eq_of_mem_sphere _, fun i j hij ↦ by
    change ⟪(f (stdSphere i)).val, (f (stdSphere j)).val⟫ = 0
    rw [hall, inner_stdSphere]; fin_cases i <;> fin_cases j <;> simp [stdSphere] at hij ⊢⟩
  let T := lieOfOrthonormal v hv; let b := orthonormalBasisOfOrthonormal v hv
  have hbi : ∀ i x, ⟪b i, (f x).val⟫ = ⟪b i, (T.sphereEquiv 1 x).val⟫ := fun i x ↦ by
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply,
      show b i = v i by simp [b, orthonormalBasisOfOrthonormal]]
    change ⟪(f (stdSphere i)).val, (f x).val⟫ = ⟪v i, T x.val⟫
    rw [hall, ← lieOfOrthonormal_single v hv i, T.inner_map_map]; rfl
  exact ⟨T, fun x ↦ sphere_eq_of_basis_inner_eq b (hbi 0 x) (hbi 1 x) (hbi 2 x)⟩

/-- Spherical fixed-angle rigidity on `S²`: for `c ∈ (-1, 1) \ {0}`, a map `f : S² → S²` is a
bijection preserving inner product `c` in both directions if and only if there exists a unique
linear isometric equivalence `T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)` such
that `f x = T.sphereEquiv 1 x` for all `x ∈ S²`. -/
theorem preservesInnerOnSphere_iff_of_ne_zero {c : ℝ} (hc_lo : -1 < c) (hc_hi : c < 1)
    (hc_ne : c ≠ 0)
    (f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (Function.Bijective f ∧ PreservesInnerOnSphere c f) ↔
      ∃! T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        ∀ x, f x = T.sphereEquiv 1 x := by
  refine ⟨?_, fun ⟨T, hT, _⟩ ↦ (show f = T.sphereEquiv 1 from funext hT) ▸
    ⟨(T.sphereEquiv 1).bijective, T.preservesInnerOnSphere_sphereEquiv c⟩⟩
  rintro ⟨hf_bij, hcf⟩
  suffices hT : ∃ T : E3 ≃ₗᵢ[ℝ] E3, ∀ x, f x = T.sphereEquiv 1 x by
    obtain ⟨T, hT⟩ := hT; exact ⟨T, hT, fun T' hT' ↦ LinearIsometryEquiv.ext fun v ↦
      LinearMap.congr_fun (LinearMap.eq_of_eqOn_sphere
        (f := T'.toLinearEquiv.toLinearMap) (g := T.toLinearEquiv.toLinearMap)
        zero_lt_one fun u hu ↦ by
          change T' u = T u
          simpa only [LinearIsometryEquiv.coe_sphereEquiv_apply] using
            (congrArg Subtype.val (hT' ⟨u, hu⟩)).symm.trans (congrArg Subtype.val (hT ⟨u, hu⟩))) v⟩
  let e := Equiv.ofBijective f hf_bij; set m := 2 * c ^ 2 - 1
  have hm_lo : -1 < m := by nlinarith [sq_pos_of_ne_zero hc_ne]
  have hcircle := image_sphericalCircle_inter (e := e) hcf
  have hm_le : ∀ x y, m ≤ ⟪(e x).val, (e y).val⟫ ↔ m ≤ ⟪x.val, y.val⟫ := fun x y ↦ by
    rw [← sphericalCircle_inter_nonempty_iff c (e x) (e y),
      ← sphericalCircle_inter_nonempty_iff c x y, ← hcircle, Set.image_nonempty]
  have hm_eq : PreservesInnerOnSphere m f := fun x y ↦ by
    change ⟪(e x).val, (e y).val⟫ = m ↔ ⟪x.val, y.val⟫ = m
    rw [← sphericalCircle_inter_unique_iff hc_ne (e x) (e y),
      ← sphericalCircle_inter_unique_iff hc_ne x y, ← hcircle]
    exact ⟨fun ⟨w, hw, hu⟩ ↦ ⟨e.symm w, by obtain ⟨u, hu', rfl⟩ := hw; simpa using hu',
        fun z hz ↦ e.injective (by simpa using hu (e z) ⟨z, hz, rfl⟩)⟩,
      fun ⟨z, hz, hu⟩ ↦ ⟨e z, ⟨z, hz, rfl⟩, fun w ⟨u, hu', hwu⟩ ↦ hwu ▸ congrArg e (hu u hu')⟩⟩
  by_cases hm0 : m = 0
  · exact exists_lie_of_preserves_zero_and_ne_zero hc_ne (by linarith) hf_bij hcf (hm0 ▸ hm_eq)
  · have hm_gt : ∀ x y, m < ⟪(e x).val, (e y).val⟫ ↔ m < ⟪x.val, y.val⟫ := fun x y ↦ by
      rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ne_comm (a := m), ne_comm (a := m)]
      exact and_congr (hm_le x y) (not_congr (hm_eq x y))
    have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
    let hF : S2 ≃ₜ S2 :=
      (continuous_of_preserves_gt hm_lo (by nlinarith) e hm_gt).homeoOfEquivCompactToT2
    obtain ⟨r_init, hr_init, hr_lt⟩ :=
      exists_capRadii_lt_pi_div_two (hF := hF) hc_lo hc_hi hc_ne hm0 hcf hm_eq
    have hδ0 : sInf (capRadii hF) = 0 := sInf_capRadii_eq_zero hr_init hr_lt
    have hR_mul : ∀ r ∈ capRadii hF, ∀ n : ℕ, (n + 1 : ℝ) * r < Real.pi →
        (n + 1 : ℝ) * r ∈ capRadii hF := fun r hr n ↦ by
      induction n with
      | zero => exact fun _ ↦ by simpa using hr
      | succ k ih =>
        intro hlt; push_cast at hlt ⊢
        convert capRadii_add (ih (by linarith [hr.1.1])) hr (by linarith) using 1; ring
    have hR_dense : Set.Ioo 0 Real.pi ⊆ closure (capRadii hF) := fun t ht ↦ by
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨r, hrR, hr_lt'⟩ := exists_lt_of_csInf_lt ⟨r_init, hr_init⟩
        (show sInf (capRadii hF) < min ε (min t (Real.pi - t)) by
          rw [hδ0]; exact lt_min hε (lt_min ht.1 (by linarith [ht.2])))
      set n := ⌊t / r⌋₊
      have hn1 : 1 ≤ n := (Nat.one_le_floor_iff (t / r)).2 ((one_le_div hrR.1.1).2
        (lt_of_lt_of_le hr_lt' ((min_le_right _ _).trans (min_le_left _ _))).le)
      have hnr_le : (n : ℝ) * r ≤ t :=
        (le_div_iff₀ hrR.1.1).1 (Nat.floor_le (div_nonneg ht.1.le hrR.1.1.le))
      have hnr_gt : t - r < (n : ℝ) * r := by
        linarith [(div_lt_iff₀ hrR.1.1).1 (Nat.lt_floor_add_one (t / r))]
      have hcast : ((n - 1 : ℕ) + 1 : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn1
      refine ⟨(n : ℝ) * r,
        hcast ▸ hR_mul r hrR (n - 1) (hcast.symm ▸ lt_of_le_of_lt hnr_le ht.2), by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          linarith [min_le_left ε (min t (Real.pi - t))]⟩
    have hall_P : Set.Icc (-1 : ℝ) 1 ⊆ {s ∈ Set.Icc (-1 : ℝ) 1 | PreservesInnerOnSphere s hF} :=
      (closure_Ioo (show (-1 : ℝ) ≠ 1 by norm_num)).symm.subset.trans <|
        closure_minimal (fun s hs ↦ ⟨⟨hs.1.le, hs.2.le⟩, Real.cos_arccos hs.1.le hs.2.le ▸
          cos_preservesInner_of_mem_closure_capRadii
            (hR_dense ⟨Real.arccos_pos.2 hs.2, Real.arccos_lt_pi.2 hs.1⟩)⟩)
          (isClosed_preservesInner_set hF)
    exact exists_lie_of_preservesInner_all fun x y ↦
      ((hall_P (sphere_inner_mem_Icc x y)).2 x y).2 rfl

end FixedAngleRigidity

/-! ### Concrete Separation Witnesses -/

section SeparationWitnesses

/-- Swapping a single antipodal pair `{e₀, -e₀}` on `S²` while fixing all other points yields a
bijection that preserves orthogonality (`c = 0`) without preserving `c = 1 / 2` and without
extending to a linear isometric equivalence of `EuclideanSpace ℝ (Fin 3)`. -/
theorem neg_sphereEquiv_preservesInnerOnSphere_zero_and_not_half :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Function.Bijective f ∧
      PreservesInnerOnSphere 0 f ∧
      ¬ PreservesInnerOnSphere (1 / 2) f ∧
      ¬ ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
          ∀ x, f x = T.sphereEquiv 1 x := by
  classical
  let e₀ := stdSphere 0; let e₁ := stdSphere 1
  let f : S2 → S2 := fun x ↦ if x = e₀ ∨ x = -e₀ then -x else x
  have hf_inv : Function.Involutive f := fun x ↦
    if hx : x = e₀ ∨ x = -e₀ then by dsimp only [f]; rcases hx with rfl | rfl <;> simp
    else by simp only [f, hx, ↓reduceIte]
  have hf0 : PreservesInnerOnSphere 0 f := (preservesInnerOnSphere_zero_iff hf_inv.bijective).2
    ⟨LinearIsometryEquiv.refl ℝ _, fun x ↦ by dsimp only [f]; split_ifs <;> simp⟩
  have hnot_half : ¬ PreservesInnerOnSphere (1 / 2) f := fun hhalf ↦ by
    have h01 : ⟪e₀.val, e₁.val⟫ = 0 := by rw [inner_stdSphere]; simp [e₀, stdSphere]
    have hsq : (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    set y := orthoCombo h01 hsq
    have hy1 : ⟪e₁.val, y.val⟫ = Real.sqrt 3 / 2 := inner_orthoCombo_right h01 hsq
    have hxy : ⟪e₀.val, y.val⟫ = 1 / 2 := inner_orthoCombo_left h01 hsq
    have hfy : f y = y := by
      have hpos : 0 < Real.sqrt 3 / 2 := by positivity
      dsimp only [f]; split_ifs with h
      · rcases h with h | h <;> rw [h] at hy1 <;>
          simp [coe_neg_sphere, inner_neg_right, real_inner_comm e₀.val e₁.val, h01] at hy1 <;>
          linarith
      · rfl
    have hfxy : ⟪(f e₀).val, (f y).val⟫ = 1 / 2 := (hhalf e₀ y).2 hxy
    rw [show f e₀ = -e₀ by simp [f], hfy, coe_neg_sphere, inner_neg_left, hxy] at hfxy; linarith
  exact ⟨f, hf_inv.bijective, hf0, hnot_half, fun ⟨T, hT⟩ ↦ hnot_half
    ((show f = T.sphereEquiv 1 from funext hT) ▸ T.preservesInnerOnSphere_sphereEquiv (1 / 2))⟩

/-- A coordinate reflection on `EuclideanSpace ℝ (Fin 3)` (negating the first coordinate and fixing
the second) restricts to a bijection on `S²` preserving inner product `1 / 2`. -/
theorem reflection_preservesInnerOnSphere_half :
    ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      T (EuclideanSpace.single 0 1) = -EuclideanSpace.single 0 1 ∧
      T (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 ∧
      Function.Bijective (T.sphereEquiv 1) ∧
      PreservesInnerOnSphere (1 / 2) (T.sphereEquiv 1) := by
  let T := diagSignLIE (-1) 1 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨T, ?_, ?_, (T.sphereEquiv 1).bijective, T.preservesInnerOnSphere_sphereEquiv (1 / 2)⟩ <;>
    (refine e3_ext ?_ ?_ ?_ <;> simp [T, diagSignLIE_0, diagSignLIE_1, diagSignLIE_2])

end SeparationWitnesses

end Metric
