module

public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Geometry.Convex.Cone.Face.Basic

/-!
# Lorentz Second-Order Cones, Rotated Cones, and Closed-Form Projections

This module develops the geometric, spectral, facial, and Hilbert-space duality theory of Lorentz
second-order cones and rotated second-order cones over arbitrary real normed and inner product
spaces:

1. **Second-order cones, Jordan spectral values, and rotated cones**: `ProperCone.secondOrderCone`,
   `ProperCone.socEigenMin`, `ProperCone.socEigenMax`, and `ProperCone.rotatedSecondOrderCone`
   over any real normed space `E`, together with trace, determinant, and membership identities.
2. **Interior, regularity, isometric rotated equivalence, and self-duality**: topological interior
   and regularity of `ProperCone.secondOrderCone` over any real normed space (including `{0}` and
   infinite-dimensional spaces), Hilbert self-duality, the explicit surjective linear isometry
   `ProperCone.rotatedSecondOrderEquiv`, and induced regularity, interior, and self-duality for
   `ProperCone.rotatedSecondOrderCone`.
3. **Closed-form spectral projection**: explicit three-branch Moreau metric projection formula for
   `ProperCone.secondOrderCone` in any complete real Hilbert space.
4. **Boundary extreme rays and planar witnesses**: characterization of extreme rays
   `(ℝ ∙₊ z).IsFaceOf (secondOrderCone E).toPointedCone` in any real inner product space (without
   completeness), both for `[Nontrivial E]` (`‖z.snd‖ = z.fst`) and `[Subsingleton E]`, alongside
   concrete `[Nontrivial]` witnesses in `ℝ × EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `ProperCone.secondOrderCone`, `ProperCone.socEigenMin`, `ProperCone.socEigenMax`,
  `ProperCone.rotatedSecondOrderCone`, `ProperCone.rotatedSecondOrderEquiv`.
- `ProperCone.mem_interior_secondOrderCone_iff`, `ProperCone.isRegular_secondOrderCone`,
  `ProperCone.innerDual_secondOrderCone`, `ProperCone.isSelfDual_secondOrderCone`.
- `ProperCone.rotatedSecondOrderEquiv_mem_secondOrderCone_iff`,
  `ProperCone.secondOrderCone_comap_rotatedSecondOrderEquiv`,
  `ProperCone.mem_interior_rotatedSecondOrderCone_iff`,
  `ProperCone.isRegular_rotatedSecondOrderCone`, `ProperCone.innerDual_rotatedSecondOrderCone`,
  `ProperCone.isSelfDual_rotatedSecondOrderCone`.
- `ProperCone.secondOrderCone_proj_eq`, `ProperCone.secondOrderCone_proj_of_norm_le`,
  `ProperCone.secondOrderCone_proj_of_le_neg_norm`,
  `ProperCone.secondOrderCone_proj_of_abs_lt_norm`.
- `ProperCone.isFaceOf_secondOrderCone_iff`,
  `ProperCone.hull_singleton_eq_secondOrderCone_of_subsingleton`,
  `ProperCone.isFaceOf_secondOrderCone_of_subsingleton`.

## References

* Ali Mohammad-Nezhad, Tamas Terlaky, *On the sensitivity of the optimal partition for
  parametric second-order conic optimization*, arXiv:1910.03684 (2019) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace ProperCone

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

/-! ### Second-order cones, Jordan spectral values, and rotated second-order cones -/

section SpectralValues
variable {E : Type*} [NormedAddCommGroup E]

/-- Lower Jordan spectral value `λ_min(t, x) = t - ‖x‖` of `z = (t, x)` in `WithLp 2 (ℝ × E)`. -/
def socEigenMin (z : WithLp 2 (ℝ × E)) : ℝ := z.fst - ‖z.snd‖

/-- Definitional function equality for `ProperCone.socEigenMin`. -/
lemma socEigenMin_def : socEigenMin (E := E) = fun z ↦ z.fst - ‖z.snd‖ := rfl

/-- Evaluation formula `socEigenMin z = z.fst - ‖z.snd‖`. -/
@[simp, grind =] lemma socEigenMin_apply (z : WithLp 2 (ℝ × E)) :
    socEigenMin z = z.fst - ‖z.snd‖ := rfl

/-- Upper Jordan spectral value `λ_max(t, x) = t + ‖x‖` of `z = (t, x)` in `WithLp 2 (ℝ × E)`. -/
def socEigenMax (z : WithLp 2 (ℝ × E)) : ℝ := z.fst + ‖z.snd‖

/-- Definitional function equality for `ProperCone.socEigenMax`. -/
lemma socEigenMax_def : socEigenMax (E := E) = fun z ↦ z.fst + ‖z.snd‖ := rfl

/-- Evaluation formula `socEigenMax z = z.fst + ‖z.snd‖`. -/
@[simp, grind =] lemma socEigenMax_apply (z : WithLp 2 (ℝ × E)) :
    socEigenMax z = z.fst + ‖z.snd‖ := rfl

/-- The lower Jordan spectral value never exceeds the upper Jordan spectral value. -/
theorem socEigenMin_le_socEigenMax (z : WithLp 2 (ℝ × E)) : socEigenMin z ≤ socEigenMax z := by
  simp only [socEigenMin_apply, socEigenMax_apply]
  linarith [norm_nonneg z.snd]

/-- Jordan half-trace identity: `(socEigenMin z + socEigenMax z) / 2 = z.fst`. -/
theorem socEigenMin_add_socEigenMax_div_two (z : WithLp 2 (ℝ × E)) :
    (socEigenMin z + socEigenMax z) / 2 = z.fst := by
  simp only [socEigenMin_apply, socEigenMax_apply]; ring

/-- Jordan determinant identity: `socEigenMin z * socEigenMax z = z.fst ^ 2 - ‖z.snd‖ ^ 2`. -/
theorem socEigenMin_mul_socEigenMax (z : WithLp 2 (ℝ × E)) :
    socEigenMin z * socEigenMax z = z.fst ^ 2 - ‖z.snd‖ ^ 2 := by
  simp only [socEigenMin_apply, socEigenMax_apply]; ring

/-- Continuity of the lower Jordan spectral value `ProperCone.socEigenMin`. -/
@[fun_prop] theorem continuous_socEigenMin : Continuous (socEigenMin (E := E)) := by
  rw [socEigenMin_def]; fun_prop

/-- Continuity of the upper Jordan spectral value `ProperCone.socEigenMax`. -/
@[fun_prop] theorem continuous_socEigenMax : Continuous (socEigenMax (E := E)) := by
  rw [socEigenMax_def]; fun_prop
end SpectralValues

section NormedCones
/-- The Lorentz *second-order cone* `{z : WithLp 2 (ℝ × E) | ‖z.snd‖ ≤ z.fst}` over a real normed
space `E`. -/
def secondOrderCone (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ProperCone ℝ (WithLp 2 (ℝ × E)) where
  carrier := {z | ‖z.snd‖ ≤ z.fst}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, WithLp.add_snd, WithLp.add_fst] at ha hb ⊢
    exact (norm_add_le a.snd b.snd).trans (add_le_add ha hb)
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change ‖c.val • a.snd‖ ≤ c.val * a.fst
    rw [norm_smul, Real.norm_of_nonneg c.val_nonneg]
    exact mul_le_mul_of_nonneg_left ha c.val_nonneg
  isClosed' := isClosed_le (by fun_prop) (by fun_prop)

/-- Definitional carrier equality for `ProperCone.secondOrderCone E`. -/
lemma secondOrderCone_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (secondOrderCone E : Set (WithLp 2 (ℝ × E))) = {z | ‖z.snd‖ ≤ z.fst} := rfl

/-- The *rotated second-order cone*
`{z | 0 ≤ z.fst.fst ∧ 0 ≤ z.fst.snd ∧ ‖z.snd‖ ^ 2 ≤ 2 * z.fst.fst * z.fst.snd}` inside
`WithLp 2 (WithLp 2 (ℝ × ℝ) × E)` over a real normed space `E`. -/
def rotatedSecondOrderCone (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ProperCone ℝ (WithLp 2 (WithLp 2 (ℝ × ℝ) × E)) where
  carrier := {z | 0 ≤ z.fst.fst ∧ 0 ≤ z.fst.snd ∧ ‖z.snd‖ ^ 2 ≤ 2 * z.fst.fst * z.fst.snd}
  add_mem' {a b} ha hb := by
    rcases ha with ⟨hu₁, hv₁, hx₁⟩
    rcases hb with ⟨hu₂, hv₂, hx₂⟩
    simp only [Set.mem_ofPred_eq, WithLp.add_fst, WithLp.add_snd]
    refine ⟨add_nonneg hu₁ hu₂, add_nonneg hv₁ hv₂, ?_⟩
    have hprod_sq :
        (‖a.snd‖ * ‖b.snd‖) ^ 2 ≤ (a.fst.fst * b.fst.snd + b.fst.fst * a.fst.snd) ^ 2 := by
      have hmul :
          ‖a.snd‖ ^ 2 * ‖b.snd‖ ^ 2 ≤
            (2 * a.fst.fst * a.fst.snd) * (2 * b.fst.fst * b.fst.snd) :=
        mul_le_mul hx₁ hx₂ (sq_nonneg _) (by positivity)
      nlinarith [sq_nonneg (a.fst.fst * b.fst.snd - b.fst.fst * a.fst.snd)]
    have hprod : ‖a.snd‖ * ‖b.snd‖ ≤ a.fst.fst * b.fst.snd + b.fst.fst * a.fst.snd :=
      (sq_le_sq₀ (by positivity) (by positivity)).mp hprod_sq
    have htri : ‖a.snd + b.snd‖ ^ 2 ≤ (‖a.snd‖ + ‖b.snd‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a.snd b.snd) 2
    nlinarith
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    rcases ha with ⟨hu, hv, hx⟩
    simp only [Set.mem_ofPred_eq]
    change 0 ≤ c.val * a.fst.fst ∧ 0 ≤ c.val * a.fst.snd ∧
      ‖c.val • a.snd‖ ^ 2 ≤ 2 * (c.val * a.fst.fst) * (c.val * a.fst.snd)
    refine ⟨mul_nonneg c.val_nonneg hu, mul_nonneg c.val_nonneg hv, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg c.val_nonneg, mul_pow]
    calc
      c.val ^ 2 * ‖a.snd‖ ^ 2 ≤ c.val ^ 2 * (2 * a.fst.fst * a.fst.snd) :=
        mul_le_mul_of_nonneg_left hx (sq_nonneg c.val)
      _ = 2 * (c.val * a.fst.fst) * (c.val * a.fst.snd) := by ring
  isClosed' := by
    rw [show {z : WithLp 2 (WithLp 2 (ℝ × ℝ) × E) |
        0 ≤ z.fst.fst ∧ 0 ≤ z.fst.snd ∧ ‖z.snd‖ ^ 2 ≤ 2 * z.fst.fst * z.fst.snd} =
      ({z | 0 ≤ z.fst.fst} ∩ {z | 0 ≤ z.fst.snd}) ∩
        {z | ‖z.snd‖ ^ 2 ≤ 2 * z.fst.fst * z.fst.snd} by ext z; simp [and_assoc]]
    exact ((isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop))).inter
      (isClosed_le (by fun_prop) (by fun_prop))

/-- Definitional carrier equality for `ProperCone.rotatedSecondOrderCone E`. -/
lemma rotatedSecondOrderCone_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (rotatedSecondOrderCone E : Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × E))) =
      {z | 0 ≤ z.fst.fst ∧ 0 ≤ z.fst.snd ∧ ‖z.snd‖ ^ 2 ≤ 2 * z.fst.fst * z.fst.snd} := rfl

/-- Explicit surjective linear isometric equivalence between `WithLp 2 (WithLp 2 (ℝ × ℝ) × E)` and
`WithLp 2 (ℝ × WithLp 2 (ℝ × E))` sending `((u, v), x)` to
`((u + v) / √2, ((u - v) / √2, x))`, intertwining `ProperCone.rotatedSecondOrderCone E` with
`ProperCone.secondOrderCone (WithLp 2 (ℝ × E))`. -/
noncomputable def rotatedSecondOrderEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WithLp 2 (WithLp 2 (ℝ × ℝ) × E) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × WithLp 2 (ℝ × E)) where
  toFun z := WithLp.toLp 2
    ((z.fst.fst + z.fst.snd) / √2, WithLp.toLp 2 ((z.fst.fst - z.fst.snd) / √2, z.snd))
  invFun w := WithLp.toLp 2
    (WithLp.toLp 2 ((w.fst + w.snd.fst) / √2, (w.fst - w.snd.fst) / √2), w.snd.snd)
  left_inv z := by
    have hsq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
    refine prodLp_ext (prodLp_ext ?_ ?_) rfl
    · simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      rw [← add_div, div_div, hsq]; ring
    · simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      rw [← sub_div, div_div, hsq]; ring
  right_inv w := by
    have hsq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
    refine prodLp_ext ?_ (prodLp_ext ?_ rfl)
    · simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      rw [← add_div, div_div, hsq]; ring
    · simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      rw [← sub_div, div_div, hsq]; ring
  map_add' z₁ z₂ := by
    refine prodLp_ext ?_ (prodLp_ext ?_ rfl)
    · simp only [WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst]; ring
    · simp only [WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.toLp_snd]; ring
  map_smul' c z := by
    refine prodLp_ext ?_ (prodLp_ext ?_ rfl)
    · simp only [WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, RingHom.id_apply, smul_eq_mul]
      ring
    · simp only [WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd,
        RingHom.id_apply, smul_eq_mul]
      ring
  norm_map' z := by
    have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(z.fst.fst + z.fst.snd) / √2‖ ^ 2 +
      (‖(z.fst.fst - z.fst.snd) / √2‖ ^ 2 + ‖z.snd‖ ^ 2) =
      (‖z.fst.fst‖ ^ 2 + ‖z.fst.snd‖ ^ 2) + ‖z.snd‖ ^ 2
    simp only [Real.norm_eq_abs, sq_abs, div_pow, hsq2]
    ring
end NormedCones

section NormedTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership in `ProperCone.secondOrderCone E` means `‖z.snd‖ ≤ z.fst`. -/
@[simp, grind =] lemma mem_secondOrderCone_iff {z : WithLp 2 (ℝ × E)} :
    z ∈ secondOrderCone E ↔ ‖z.snd‖ ≤ z.fst := .rfl

/-- Every vector in `ProperCone.secondOrderCone E` has nonnegative scalar coordinate. -/
theorem fst_nonneg_of_mem_secondOrderCone {z : WithLp 2 (ℝ × E)} (hz : z ∈ secondOrderCone E) :
    0 ≤ z.fst :=
  (norm_nonneg z.snd).trans hz

/-- Every nonzero vector in `ProperCone.secondOrderCone E` has strictly positive scalar
coordinate. -/
theorem fst_pos_of_mem_secondOrderCone {z : WithLp 2 (ℝ × E)} (hz : z ∈ secondOrderCone E)
    (hz0 : z ≠ 0) : 0 < z.fst := by
  refine lt_of_le_of_ne' (fst_nonneg_of_mem_secondOrderCone hz) fun h0 ↦ hz0 ?_
  exact prodLp_ext h0 (norm_le_zero_iff.mp (hz.trans_eq h0))

/-- Spectral characterization of membership in `ProperCone.secondOrderCone E`:
`z ∈ secondOrderCone E ↔ 0 ≤ socEigenMin z`. -/
theorem mem_secondOrderCone_iff_socEigenMin_nonneg {z : WithLp 2 (ℝ × E)} :
    z ∈ secondOrderCone E ↔ 0 ≤ socEigenMin z := by
  rw [mem_secondOrderCone_iff, socEigenMin_apply, sub_nonneg]

/-- Membership in `ProperCone.rotatedSecondOrderCone E` means `0 ≤ z.fst.fst`, `0 ≤ z.fst.snd`,
and `‖z.snd‖ ^ 2 ≤ 2 * z.fst.fst * z.fst.snd`. -/
@[simp, grind =] lemma mem_rotatedSecondOrderCone_iff
    {z : WithLp 2 (WithLp 2 (ℝ × ℝ) × E)} :
    z ∈ rotatedSecondOrderCone E ↔
      0 ≤ z.fst.fst ∧ 0 ≤ z.fst.snd ∧ ‖z.snd‖ ^ 2 ≤ 2 * z.fst.fst * z.fst.snd := .rfl

/-! ### Interior, regularity, isometric rotated equivalence, and self-duality -/

/-- The topological interior of `ProperCone.secondOrderCone E` over any real normed space `E` is
`{z | ‖z.snd‖ < z.fst}`. -/
theorem mem_interior_secondOrderCone_iff {z : WithLp 2 (ℝ × E)} :
    z ∈ interior (secondOrderCone E : Set (WithLp 2 (ℝ × E))) ↔ ‖z.snd‖ < z.fst := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    let δ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (r / 2, 0)
    have hmem : z - δ ∈ secondOrderCone E := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, WithLp.norm_toLp_fst,
        Real.norm_of_nonneg (by positivity)]
      linarith)
    rw [mem_secondOrderCone_iff, WithLp.sub_snd, WithLp.sub_fst] at hmem
    simp only [δ, WithLp.toLp_snd, WithLp.toLp_fst, sub_zero] at hmem
    linarith
  · exact mem_interior.mpr ⟨{w | ‖w.snd‖ < w.fst},
      fun _ hw ↦ le_of_lt (Set.mem_ofPred_eq.mp hw),
      isOpen_lt (by fun_prop) (by fun_prop), hz⟩

/-- Spectral characterization of the interior of `ProperCone.secondOrderCone E`:
`z ∈ interior (secondOrderCone E) ↔ 0 < socEigenMin z`. -/
theorem mem_interior_secondOrderCone_iff_socEigenMin_pos {z : WithLp 2 (ℝ × E)} :
    z ∈ interior (secondOrderCone E : Set (WithLp 2 (ℝ × E))) ↔ 0 < socEigenMin z := by
  rw [mem_interior_secondOrderCone_iff, socEigenMin_apply, sub_pos]

/-- `ProperCone.secondOrderCone E` is salient over every real normed space `E`. -/
theorem isSalient_secondOrderCone : (secondOrderCone E).IsSalient := by
  rw [isSalient_iff]
  intro z hz hnz
  rw [mem_secondOrderCone_iff] at hz hnz
  rw [WithLp.neg_snd, WithLp.neg_fst, norm_neg] at hnz
  have hfst : z.fst = 0 := by linarith [norm_nonneg z.snd]
  exact prodLp_ext hfst (norm_le_zero_iff.mp (hz.trans_eq hfst))

/-- `ProperCone.secondOrderCone E` is solid over every real normed space `E` (including `{0}`). -/
theorem isSolid_secondOrderCone : (secondOrderCone E).IsSolid := by
  rw [isSolid_iff]
  exact ⟨WithLp.toLp 2 (1, 0), mem_interior_secondOrderCone_iff.mpr (by simp)⟩

/-- `ProperCone.secondOrderCone E` is regular (both salient and solid) over every real normed
space `E`. -/
theorem isRegular_secondOrderCone : (secondOrderCone E).IsRegular := by
  rw [isRegular_iff]
  exact ⟨isSalient_secondOrderCone, isSolid_secondOrderCone⟩

/-- Definitional formula for `ProperCone.rotatedSecondOrderEquiv E`. -/
lemma rotatedSecondOrderEquiv_def (z : WithLp 2 (WithLp 2 (ℝ × ℝ) × E)) :
    rotatedSecondOrderEquiv E z = WithLp.toLp 2
      ((z.fst.fst + z.fst.snd) / √2, WithLp.toLp 2 ((z.fst.fst - z.fst.snd) / √2, z.snd)) := rfl

/-- Definitional formula for `(ProperCone.rotatedSecondOrderEquiv E).symm`. -/
lemma rotatedSecondOrderEquiv_symm_def (w : WithLp 2 (ℝ × WithLp 2 (ℝ × E))) :
    (rotatedSecondOrderEquiv E).symm w = WithLp.toLp 2
      (WithLp.toLp 2 ((w.fst + w.snd.fst) / √2, (w.fst - w.snd.fst) / √2), w.snd.snd) := rfl

/-- Explicit formula for `ProperCone.rotatedSecondOrderEquiv E` on `WithLp 2` vectors. -/
theorem rotatedSecondOrderEquiv_apply (z : WithLp 2 (WithLp 2 (ℝ × ℝ) × E)) :
    rotatedSecondOrderEquiv E z = WithLp.toLp 2
      ((z.fst.fst + z.fst.snd) / √2, WithLp.toLp 2 ((z.fst.fst - z.fst.snd) / √2, z.snd)) := rfl

/-- Explicit formula for `(ProperCone.rotatedSecondOrderEquiv E).symm` on `WithLp 2` vectors. -/
theorem rotatedSecondOrderEquiv_symm_apply (w : WithLp 2 (ℝ × WithLp 2 (ℝ × E))) :
    (rotatedSecondOrderEquiv E).symm w = WithLp.toLp 2
      (WithLp.toLp 2 ((w.fst + w.snd.fst) / √2, (w.fst - w.snd.fst) / √2), w.snd.snd) := rfl

/-- Scalar coordinate of `ProperCone.rotatedSecondOrderEquiv E z`. -/
@[simp, grind =] lemma rotatedSecondOrderEquiv_fst (z : WithLp 2 (WithLp 2 (ℝ × ℝ) × E)) :
    (rotatedSecondOrderEquiv E z).fst = (z.fst.fst + z.fst.snd) / √2 := rfl

/-- First spatial coordinate of `ProperCone.rotatedSecondOrderEquiv E z`. -/
@[simp, grind =] lemma rotatedSecondOrderEquiv_snd_fst (z : WithLp 2 (WithLp 2 (ℝ × ℝ) × E)) :
    (rotatedSecondOrderEquiv E z).snd.fst = (z.fst.fst - z.fst.snd) / √2 := rfl

/-- Second spatial component of `ProperCone.rotatedSecondOrderEquiv E z`. -/
@[simp, grind =] lemma rotatedSecondOrderEquiv_snd_snd (z : WithLp 2 (WithLp 2 (ℝ × ℝ) × E)) :
    (rotatedSecondOrderEquiv E z).snd.snd = z.snd := rfl

/-- First scalar coordinate of `(ProperCone.rotatedSecondOrderEquiv E).symm w`. -/
@[simp, grind =] lemma rotatedSecondOrderEquiv_symm_fst_fst
    (w : WithLp 2 (ℝ × WithLp 2 (ℝ × E))) :
    ((rotatedSecondOrderEquiv E).symm w).fst.fst = (w.fst + w.snd.fst) / √2 := rfl

/-- Second scalar coordinate of `(ProperCone.rotatedSecondOrderEquiv E).symm w`. -/
@[simp, grind =] lemma rotatedSecondOrderEquiv_symm_fst_snd
    (w : WithLp 2 (ℝ × WithLp 2 (ℝ × E))) :
    ((rotatedSecondOrderEquiv E).symm w).fst.snd = (w.fst - w.snd.fst) / √2 := rfl

/-- Spatial component of `(ProperCone.rotatedSecondOrderEquiv E).symm w`. -/
@[simp, grind =] lemma rotatedSecondOrderEquiv_symm_snd (w : WithLp 2 (ℝ × WithLp 2 (ℝ × E))) :
    ((rotatedSecondOrderEquiv E).symm w).snd = w.snd.snd := rfl

private lemma rotated_lorentz_quad_eq (z : WithLp 2 (WithLp 2 (ℝ × ℝ) × E)) :
    (rotatedSecondOrderEquiv E z).fst ^ 2 - ‖(rotatedSecondOrderEquiv E z).snd‖ ^ 2 =
      2 * z.fst.fst * z.fst.snd - ‖z.snd‖ ^ 2 := by
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [rotatedSecondOrderEquiv_fst, rotatedSecondOrderEquiv_snd_fst,
    rotatedSecondOrderEquiv_snd_snd, Real.norm_eq_abs, sq_abs, div_pow, hsq2]
  ring

/-- `ProperCone.rotatedSecondOrderEquiv E` maps `z` into `secondOrderCone (WithLp 2 (ℝ × E))` if
and only if `z` belongs to `ProperCone.rotatedSecondOrderCone E`. -/
theorem rotatedSecondOrderEquiv_mem_secondOrderCone_iff
    {z : WithLp 2 (WithLp 2 (ℝ × ℝ) × E)} :
    rotatedSecondOrderEquiv E z ∈ secondOrderCone (WithLp 2 (ℝ × E)) ↔
      z ∈ rotatedSecondOrderCone E := by
  rw [mem_secondOrderCone_iff, mem_rotatedSecondOrderCone_iff]
  have hquad := rotated_lorentz_quad_eq z
  have hrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  refine ⟨fun hw ↦ ?_, fun ⟨hu, hv, hx⟩ ↦ ?_⟩
  · have hfst_le : |(z.fst.fst - z.fst.snd) / √2| ≤ (z.fst.fst + z.fst.snd) / √2 := by
      have hle := (WithLp.norm_fst_le ℝ (rotatedSecondOrderEquiv E z).snd).trans hw
      simpa only [rotatedSecondOrderEquiv_snd_fst, rotatedSecondOrderEquiv_fst,
        Real.norm_eq_abs] using hle
    rw [abs_div, abs_of_pos hrt2, div_le_div_iff_of_pos_right hrt2, abs_le] at hfst_le
    have hsq : ‖(rotatedSecondOrderEquiv E z).snd‖ ^ 2 ≤ (rotatedSecondOrderEquiv E z).fst ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hw 2
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hfst_nonneg : 0 ≤ (rotatedSecondOrderEquiv E z).fst := by
      rw [rotatedSecondOrderEquiv_fst]; positivity
    exact (sq_le_sq₀ (norm_nonneg _) hfst_nonneg).mp (by linarith)

/-- Preimage of `ProperCone.secondOrderCone (WithLp 2 (ℝ × E))` under
`ProperCone.rotatedSecondOrderEquiv E` equals `ProperCone.rotatedSecondOrderCone E`. -/
theorem secondOrderCone_comap_rotatedSecondOrderEquiv :
    (secondOrderCone (WithLp 2 (ℝ × E))).comap
      (rotatedSecondOrderEquiv E).toContinuousLinearEquiv.toContinuousLinearMap =
      rotatedSecondOrderCone E := by
  ext z
  exact rotatedSecondOrderEquiv_mem_secondOrderCone_iff

/-- The topological interior of `ProperCone.rotatedSecondOrderCone E` over any real normed space
`E` consists of `((u, v), x)` with `0 < u`, `0 < v`, and `‖x‖ ^ 2 < 2 * u * v`. -/
theorem mem_interior_rotatedSecondOrderCone_iff {z : WithLp 2 (WithLp 2 (ℝ × ℝ) × E)} :
    z ∈ interior (rotatedSecondOrderCone E : Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × E))) ↔
      0 < z.fst.fst ∧ 0 < z.fst.snd ∧ ‖z.snd‖ ^ 2 < 2 * z.fst.fst * z.fst.snd := by
  let e := (rotatedSecondOrderEquiv E).toHomeomorph
  have hpre : (rotatedSecondOrderCone E : Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × E))) =
      e ⁻¹' (secondOrderCone (WithLp 2 (ℝ × E)) : Set (WithLp 2 (ℝ × WithLp 2 (ℝ × E)))) := by
    ext w
    exact rotatedSecondOrderEquiv_mem_secondOrderCone_iff.symm
  rw [hpre, ← e.preimage_interior, Set.mem_preimage]
  change rotatedSecondOrderEquiv E z ∈ interior (secondOrderCone (WithLp 2 (ℝ × E)) : Set _) ↔ _
  rw [mem_interior_secondOrderCone_iff]
  have hquad := rotated_lorentz_quad_eq z
  have hrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  refine ⟨fun hw ↦ ?_, fun ⟨hu, hv, hx⟩ ↦ ?_⟩
  · have hfst_lt : |(z.fst.fst - z.fst.snd) / √2| < (z.fst.fst + z.fst.snd) / √2 := by
      have hlt := (WithLp.norm_fst_le ℝ (rotatedSecondOrderEquiv E z).snd).trans_lt hw
      simpa only [rotatedSecondOrderEquiv_snd_fst, rotatedSecondOrderEquiv_fst,
        Real.norm_eq_abs] using hlt
    rw [abs_div, abs_of_pos hrt2, div_lt_div_iff_of_pos_right hrt2, abs_lt] at hfst_lt
    have hsq : ‖(rotatedSecondOrderEquiv E z).snd‖ ^ 2 < (rotatedSecondOrderEquiv E z).fst ^ 2 :=
      pow_lt_pow_left₀ hw (norm_nonneg _) two_ne_zero
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hfst_pos : 0 < (rotatedSecondOrderEquiv E z).fst := by
      rw [rotatedSecondOrderEquiv_fst]; positivity
    exact (sq_lt_sq₀ (norm_nonneg _) hfst_pos.le).mp (by linarith)

/-- `ProperCone.rotatedSecondOrderCone E` is salient over every real normed space `E`. -/
theorem isSalient_rotatedSecondOrderCone : (rotatedSecondOrderCone E).IsSalient := by
  rw [← secondOrderCone_comap_rotatedSecondOrderEquiv]
  exact isSalient_secondOrderCone.comap_of_injective (rotatedSecondOrderEquiv E).injective

/-- `ProperCone.rotatedSecondOrderCone E` is solid over every real normed space `E`. -/
theorem isSolid_rotatedSecondOrderCone : (rotatedSecondOrderCone E).IsSolid := by
  rw [isSolid_iff]
  exact ⟨WithLp.toLp 2 (WithLp.toLp 2 (1, 1), 0),
    mem_interior_rotatedSecondOrderCone_iff.mpr (by simp)⟩

/-- `ProperCone.rotatedSecondOrderCone E` is regular over every real normed space `E`. -/
theorem isRegular_rotatedSecondOrderCone : (rotatedSecondOrderCone E).IsRegular := by
  rw [isRegular_iff]
  exact ⟨isSalient_rotatedSecondOrderCone, isSolid_rotatedSecondOrderCone⟩
end NormedTheory

/-! ### Hilbert self-duality and closed-form spectral projection -/

section HilbertDualityAndProj
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Over any complete real Hilbert space `E`, `ProperCone.secondOrderCone E` equals its inner dual
cone. -/
@[simp] theorem innerDual_secondOrderCone :
    ProperCone.innerDual (secondOrderCone E : Set (WithLp 2 (ℝ × E))) = secondOrderCone E := by
  ext w
  simp only [mem_innerDual, SetLike.mem_coe, mem_secondOrderCone_iff]
  refine ⟨fun h ↦ ?_, fun hw z hz ↦ ?_⟩
  · rcases eq_or_ne w.snd 0 with hw0 | hw0
    · have h₁ : 0 ≤ inner ℝ (WithLp.toLp 2 ((1 : ℝ), (0 : E))) w := h (by simp)
      rw [WithLp.prod_inner_apply] at h₁
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, inner_zero_left, add_zero,
        RCLike.inner_apply, RCLike.conj_to_real, mul_one, hw0, norm_zero] at h₁ ⊢
      exact h₁
    · have hpos : 0 < ‖w.snd‖ := norm_pos_iff.mpr hw0
      let u : E := -(‖w.snd‖⁻¹ • w.snd)
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      have h₁ : 0 ≤ inner ℝ (WithLp.toLp 2 ((1 : ℝ), u)) w := h (by simp [hu_norm])
      rw [WithLp.prod_inner_apply] at h₁
      simp only [u, WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply,
        RCLike.conj_to_real, mul_one, inner_neg_left, inner_smul_left,
        real_inner_self_eq_norm_sq] at h₁
      have hcancel : ‖w.snd‖⁻¹ * ‖w.snd‖ ^ 2 = ‖w.snd‖ := by
        rw [sq, inv_mul_cancel_left₀ hpos.ne']
      linarith
  · change 0 ≤ inner ℝ z w
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply, RCLike.conj_to_real]
    have hcs : -(‖z.snd‖ * ‖w.snd‖) ≤ inner ℝ z.snd w.snd :=
      (abs_le.mp (abs_real_inner_le_norm z.snd w.snd)).1
    have hmul : ‖z.snd‖ * ‖w.snd‖ ≤ z.fst * w.fst :=
      mul_le_mul hz hw (norm_nonneg _) ((norm_nonneg _).trans hz)
    linarith

/-- Over any complete real Hilbert space `E`, `ProperCone.secondOrderCone E` is self-dual. -/
theorem isSelfDual_secondOrderCone : (secondOrderCone E).IsSelfDual := by
  rw [isSelfDual_iff]
  exact innerDual_secondOrderCone

/-- Membership in the polar cone of `ProperCone.secondOrderCone E` is equivalent to
`‖z.snd‖ ≤ -z.fst`. -/
theorem mem_polar_secondOrderCone_iff {z : WithLp 2 (ℝ × E)} :
    z ∈ (secondOrderCone E).polar ↔ ‖z.snd‖ ≤ -z.fst := by
  rw [mem_polar_iff_neg_mem_innerDual, innerDual_secondOrderCone, mem_secondOrderCone_iff,
    WithLp.neg_snd, WithLp.neg_fst, norm_neg]

/-- Over any complete real Hilbert space `E`, `ProperCone.rotatedSecondOrderCone E` equals its
inner dual cone. -/
@[simp] theorem innerDual_rotatedSecondOrderCone :
    ProperCone.innerDual
      (rotatedSecondOrderCone E : Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × E))) =
      rotatedSecondOrderCone E := by
  let Φ := rotatedSecondOrderEquiv E
  ext y
  rw [← rotatedSecondOrderEquiv_mem_secondOrderCone_iff]
  conv_rhs => rw [← innerDual_secondOrderCone]
  simp only [mem_innerDual, SetLike.mem_coe]
  refine ⟨fun h w hw ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Φ.surjective w
    rw [Φ.inner_map_map]
    exact h (rotatedSecondOrderEquiv_mem_secondOrderCone_iff.mp hw)
  · rw [← Φ.inner_map_map]
    exact h (rotatedSecondOrderEquiv_mem_secondOrderCone_iff.mpr hx)

/-- Over any complete real Hilbert space `E`, `ProperCone.rotatedSecondOrderCone E` is self-dual. -/
theorem isSelfDual_rotatedSecondOrderCone : (rotatedSecondOrderCone E).IsSelfDual := by
  rw [isSelfDual_iff]
  exact innerDual_rotatedSecondOrderCone

/-- Metric projection onto `ProperCone.secondOrderCone E` fixes points satisfying
`‖z.snd‖ ≤ z.fst`. -/
theorem secondOrderCone_proj_of_norm_le {z : WithLp 2 (ℝ × E)} (h : ‖z.snd‖ ≤ z.fst) :
    (secondOrderCone E).proj z = z :=
  proj_of_mem (mem_secondOrderCone_iff.mpr h)

/-- Metric projection onto `ProperCone.secondOrderCone E` maps points in the polar cone
(`z.fst ≤ -‖z.snd‖`) to `0`. -/
theorem secondOrderCone_proj_of_le_neg_norm {z : WithLp 2 (ℝ × E)} (h : z.fst ≤ -‖z.snd‖) :
    (secondOrderCone E).proj z = 0 := by
  rw [proj_eq_zero_iff, mem_polar_secondOrderCone_iff]
  linarith

/-- Spectral boundary branch of the metric projection onto `ProperCone.secondOrderCone E` when
`-‖z.snd‖ < z.fst` and `z.fst < ‖z.snd‖`. -/
theorem secondOrderCone_proj_of_abs_lt_norm {z : WithLp 2 (ℝ × E)}
    (h₁ : -‖z.snd‖ < z.fst) (h₂ : z.fst < ‖z.snd‖) :
    (secondOrderCone E).proj z =
      ((z.fst + ‖z.snd‖) / 2) • WithLp.toLp 2 (1, ‖z.snd‖⁻¹ • z.snd) := by
  have hnorm : 0 < ‖z.snd‖ := by linarith
  let u : E := ‖z.snd‖⁻¹ • z.snd
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
  let a : ℝ := (z.fst + ‖z.snd‖) / 2
  let b : ℝ := (z.fst - ‖z.snd‖) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : b < 0 := by dsimp [b]; linarith
  let p : WithLp 2 (ℝ × E) := a • WithLp.toLp 2 (1, u)
  let q : WithLp 2 (ℝ × E) := b • WithLp.toLp 2 (1, -u)
  have hmoreau : p = (secondOrderCone E).proj z ∧ q = (secondOrderCone E).polar.proj z := by
    rw [eq_proj_and_polar_proj_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_secondOrderCone_iff]
      simp only [p, WithLp.smul_snd, WithLp.smul_fst, WithLp.toLp_snd, WithLp.toLp_fst,
        smul_eq_mul, mul_one, norm_smul, Real.norm_of_nonneg ha.le, hu_norm]
      exact le_rfl
    · rw [mem_polar_secondOrderCone_iff]
      simp only [q, WithLp.smul_snd, WithLp.smul_fst, WithLp.toLp_snd, WithLp.toLp_fst,
        smul_eq_mul, mul_one, norm_smul, norm_neg, Real.norm_of_nonpos hb.le, hu_norm]
      exact le_rfl
    · simp only [p, q, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [WithLp.prod_inner_apply]
      simp only [RCLike.inner_apply, RCLike.conj_to_real, mul_one, inner_neg_right,
        real_inner_self_eq_norm_sq, hu_norm, one_pow, add_neg_cancel, mul_zero]
    · refine prodLp_ext ?_ ?_
      · simp only [p, q, a, b, WithLp.add_fst, WithLp.smul_fst, WithLp.toLp_fst, smul_eq_mul,
          mul_one]
        ring
      · simp only [p, q, WithLp.add_snd, WithLp.smul_snd, WithLp.toLp_snd, smul_neg]
        calc
          z.snd = ‖z.snd‖ • u := (smul_inv_smul₀ hnorm.ne' z.snd).symm
          _ = (a - b) • u := by congr 1; dsimp [a, b]; ring
          _ = a • u + -(b • u) := by rw [sub_smul, sub_eq_add_neg]
  exact hmoreau.1.symm

/-- **Closed-form spectral projection onto the Lorentz second-order cone** over any complete real
Hilbert space `E`. -/
theorem secondOrderCone_proj_eq (z : WithLp 2 (ℝ × E)) :
    (secondOrderCone E).proj z =
      if ‖z.snd‖ ≤ z.fst then z
      else if z.fst ≤ -‖z.snd‖ then 0
      else ((z.fst + ‖z.snd‖) / 2) • WithLp.toLp 2 (1, ‖z.snd‖⁻¹ • z.snd) := by
  split_ifs with h₁ h₂
  · exact secondOrderCone_proj_of_norm_le h₁
  · exact secondOrderCone_proj_of_le_neg_norm h₂
  · exact secondOrderCone_proj_of_abs_lt_norm (lt_of_not_ge h₂) (lt_of_not_ge h₁)
end HilbertDualityAndProj

/-! ### Boundary extreme rays of the second-order cone -/

section ExtremeRaysNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Over a nontrivial real normed space `E`, if the ray `ℝ ∙₊ z` generated by a nonzero
`z ∈ secondOrderCone E` is a face of `(secondOrderCone E).toPointedCone`, then `z` lies on the
Lorentz boundary `‖z.snd‖ = z.fst`. -/
theorem norm_snd_eq_fst_of_isFaceOf_secondOrderCone [Nontrivial E] {z : WithLp 2 (ℝ × E)}
    (hz : z ∈ secondOrderCone E) (hz0 : z ≠ 0)
    (hface : (PointedCone.hull ℝ ({z} : Set (WithLp 2 (ℝ × E)))).IsFaceOf
      (secondOrderCone E).toPointedCone) :
    ‖z.snd‖ = z.fst := by
  by_contra hne
  have hlt : ‖z.snd‖ < z.fst := lt_of_le_of_ne (mem_secondOrderCone_iff.mp hz) hne
  have ht : 0 < z.fst := fst_pos_of_mem_secondOrderCone hz hz0
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  let ε : ℝ := z.fst - ‖z.snd‖
  have hε : 0 < ε := sub_pos.mpr hlt
  let u₁ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (z.fst, z.snd + ε • e)
  let u₂ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (z.fst, z.snd - ε • e)
  have hu₁ : u₁ ∈ (secondOrderCone E).toPointedCone := by
    rw [mem_toPointedCone, mem_secondOrderCone_iff]
    simp only [u₁, WithLp.toLp_snd, WithLp.toLp_fst]
    calc
      ‖z.snd + ε • e‖ ≤ ‖z.snd‖ + ‖ε • e‖ := norm_add_le _ _
      _ = ‖z.snd‖ + ε := by rw [norm_smul, Real.norm_of_nonneg hε.le, he, mul_one]
      _ = z.fst := by dsimp [ε]; ring
  have hu₂ : u₂ ∈ (secondOrderCone E).toPointedCone := by
    rw [mem_toPointedCone, mem_secondOrderCone_iff]
    simp only [u₂, WithLp.toLp_snd, WithLp.toLp_fst]
    calc
      ‖z.snd - ε • e‖ ≤ ‖z.snd‖ + ‖ε • e‖ := norm_sub_le _ _
      _ = ‖z.snd‖ + ε := by rw [norm_smul, Real.norm_of_nonneg hε.le, he, mul_one]
      _ = z.fst := by dsimp [ε]; ring
  have hsum : u₁ + u₂ ∈ PointedCone.hull ℝ ({z} : Set (WithLp 2 (ℝ × E))) := by
    rw [PointedCone.mem_hull_singleton]
    refine ⟨2, zero_le_two, prodLp_ext ?_ ?_⟩
    · simp only [u₁, u₂, WithLp.smul_fst, WithLp.add_fst, WithLp.toLp_fst, smul_eq_mul]; ring
    · simp only [u₁, u₂, WithLp.add_snd, WithLp.toLp_snd, two_smul]
      abel
  have hu₁_mem := hface.mem_of_add_mem_left hu₁ hu₂ hsum
  obtain ⟨r, -, hr⟩ := PointedCone.mem_hull_singleton.mp hu₁_mem
  have hr_fst : r * z.fst = z.fst := by
    simpa only [u₁, WithLp.smul_fst, WithLp.toLp_fst, smul_eq_mul] using
      congrArg (fun w : WithLp 2 (ℝ × E) ↦ w.fst) hr
  have hr1 : r = 1 := mul_right_cancel₀ ht.ne' (hr_fst.trans (one_mul z.fst).symm)
  have hr_snd : z.snd = z.snd + ε • e := by
    have h₀ := congrArg (fun w : WithLp 2 (ℝ × E) ↦ w.snd) hr
    simpa only [u₁, hr1, one_smul, WithLp.toLp_snd] using h₀
  have hεe : ε • e = 0 := left_eq_add.mp hr_snd
  have he0 : e = 0 := (smul_eq_zero.mp hεe).resolve_left hε.ne'
  rw [he0, norm_zero] at he
  exact zero_ne_one he

/-- When `E` is subsingleton (`E = {0}`), every nonzero `z ∈ secondOrderCone E` generates the
entire cone `(secondOrderCone E).toPointedCone`. -/
theorem hull_singleton_eq_secondOrderCone_of_subsingleton [Subsingleton E]
    {z : WithLp 2 (ℝ × E)} (hz : z ∈ secondOrderCone E) (hz0 : z ≠ 0) :
    PointedCone.hull ℝ ({z} : Set (WithLp 2 (ℝ × E))) = (secondOrderCone E).toPointedCone := by
  have ht : 0 < z.fst := fst_pos_of_mem_secondOrderCone hz hz0
  refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz)) fun w hw ↦ ?_
  rw [PointedCone.mem_hull_singleton]
  have hw_nonneg : 0 ≤ w.fst := fst_nonneg_of_mem_secondOrderCone hw
  exact ⟨w.fst / z.fst, div_nonneg hw_nonneg ht.le,
    prodLp_ext (div_mul_cancel₀ w.fst ht.ne') (Subsingleton.elim _ _)⟩

/-- When `E` is subsingleton (`E = {0}`), the ray `ℝ ∙₊ z` generated by any nonzero
`z ∈ secondOrderCone E` is a face of `(secondOrderCone E).toPointedCone`. -/
theorem isFaceOf_secondOrderCone_of_subsingleton [Subsingleton E]
    {z : WithLp 2 (ℝ × E)} (hz : z ∈ secondOrderCone E) (hz0 : z ≠ 0) :
    (PointedCone.hull ℝ ({z} : Set (WithLp 2 (ℝ × E)))).IsFaceOf
      (secondOrderCone E).toPointedCone := by
  rw [hull_singleton_eq_secondOrderCone_of_subsingleton hz hz0]
end ExtremeRaysNormed

section ExtremeRaysInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Over any real inner product space `E` (without completeness), every nonzero boundary vector
`z ∈ secondOrderCone E` with `‖z.snd‖ = z.fst` generates an extreme ray (face) of
`(secondOrderCone E).toPointedCone`. -/
theorem isFaceOf_secondOrderCone_of_norm_eq {z : WithLp 2 (ℝ × E)}
    (hz : z ∈ secondOrderCone E) (hz0 : z ≠ 0) (hnorm : ‖z.snd‖ = z.fst) :
    (PointedCone.hull ℝ ({z} : Set (WithLp 2 (ℝ × E)))).IsFaceOf
      (secondOrderCone E).toPointedCone := by
  have ht : 0 < z.fst := fst_pos_of_mem_secondOrderCone hz hz0
  refine PointedCone.IsFaceOf.of_mem_of_add_mem_left
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz)) fun {u v} hu hv huv ↦ ?_
  obtain ⟨α, hα, hsum⟩ := PointedCone.mem_hull_singleton.mp huv
  have hu_le : ‖u.snd‖ ≤ u.fst := mem_secondOrderCone_iff.mp hu
  have hv_le : ‖v.snd‖ ≤ v.fst := mem_secondOrderCone_iff.mp hv
  have hu_nonneg : 0 ≤ u.fst := fst_nonneg_of_mem_secondOrderCone hu
  have hv_nonneg : 0 ≤ v.fst := fst_nonneg_of_mem_secondOrderCone hv
  have hfst_sum : α * z.fst = u.fst + v.fst := by
    simpa only [WithLp.smul_fst, WithLp.add_fst, smul_eq_mul] using
      congrArg (fun w : WithLp 2 (ℝ × E) ↦ w.fst) hsum
  have hsnd_sum : α • z.snd = u.snd + v.snd := by
    simpa only [WithLp.smul_snd, WithLp.add_snd] using
      congrArg (fun w : WithLp 2 (ℝ × E) ↦ w.snd) hsum
  rcases eq_or_ne α 0 with rfl | hα0
  · rw [zero_mul] at hfst_sum
    have hu_fst0 : u.fst = 0 := by linarith
    have hu0 : u = 0 := prodLp_ext hu_fst0 (norm_le_zero_iff.mp (hu_le.trans_eq hu_fst0))
    rw [hu0]; exact zero_mem _
  · have hchain1 : α * z.fst = ‖u.snd + v.snd‖ := by
      rw [← hsnd_sum, norm_smul, Real.norm_of_nonneg hα, hnorm]
    have htri : ‖u.snd + v.snd‖ ≤ ‖u.snd‖ + ‖v.snd‖ := norm_add_le u.snd v.snd
    have hu_eq : ‖u.snd‖ = u.fst := by linarith
    have hv_eq : ‖v.snd‖ = v.fst := by linarith
    have hadd_norm : ‖u.snd + v.snd‖ = u.fst + v.fst := by linarith
    have hinner : inner ℝ u.snd v.snd = u.fst * v.fst := by
      have hsq := norm_add_sq_real u.snd v.snd
      rw [hadd_norm, hu_eq, hv_eq] at hsq
      linarith
    have hdiff_sq : ‖v.fst • u.snd - u.fst • v.snd‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hv_nonneg,
        Real.norm_of_nonneg hu_nonneg, hu_eq, hv_eq, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hinner]
      ring
    have hcol : v.fst • u.snd = u.fst • v.snd :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    have hscale_α : α • (z.fst • u.snd) = α • (u.fst • z.snd) := by
      calc
        α • (z.fst • u.snd) = (α * z.fst) • u.snd := (mul_smul α z.fst u.snd).symm
        _ = (u.fst + v.fst) • u.snd := by rw [hfst_sum]
        _ = u.fst • u.snd + v.fst • u.snd := add_smul u.fst v.fst u.snd
        _ = u.fst • u.snd + u.fst • v.snd := by rw [hcol]
        _ = u.fst • (u.snd + v.snd) := (smul_add u.fst u.snd v.snd).symm
        _ = u.fst • (α • z.snd) := by rw [← hsnd_sum]
        _ = α • (u.fst • z.snd) := smul_comm u.fst α z.snd
    have hscale : z.fst • u.snd = u.fst • z.snd := smul_right_injective E hα0 hscale_α
    rw [PointedCone.mem_hull_singleton]
    refine ⟨u.fst / z.fst, div_nonneg hu_nonneg ht.le, prodLp_ext (div_mul_cancel₀ u.fst ht.ne') ?_⟩
    calc
      (u.fst / z.fst) • z.snd = z.fst⁻¹ • (u.fst • z.snd) := by
        rw [div_eq_inv_mul, mul_smul]
      _ = z.fst⁻¹ • (z.fst • u.snd) := by rw [← hscale]
      _ = u.snd := inv_smul_smul₀ ht.ne' u.snd

/-- **Characterization of extreme rays of the second-order cone**: over any nontrivial real inner
product space `E` (without completeness), for every nonzero `z ∈ secondOrderCone E`, the ray
`ℝ ∙₊ z` is a face of `(secondOrderCone E).toPointedCone` if and only if `‖z.snd‖ = z.fst`. -/
theorem isFaceOf_secondOrderCone_iff [Nontrivial E] {z : WithLp 2 (ℝ × E)}
    (hz : z ∈ secondOrderCone E) (hz0 : z ≠ 0) :
    (PointedCone.hull ℝ ({z} : Set (WithLp 2 (ℝ × E)))).IsFaceOf
      (secondOrderCone E).toPointedCone ↔ ‖z.snd‖ = z.fst :=
  ⟨norm_snd_eq_fst_of_isFaceOf_secondOrderCone hz hz0, isFaceOf_secondOrderCone_of_norm_eq hz hz0⟩
end ExtremeRaysInner

/-! ### Concrete `[Nontrivial]` witnesses in `ℝ × EuclideanSpace ℝ (Fin 2)` -/

section FinTwoWitnesses

private lemma norm_fin_two_e0 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]
  simp [Fin.sum_univ_two]

/-- The boundary point `(1, !₂[1, 0])` belongs to `ProperCone.secondOrderCone (ℝ²)`. -/
theorem mem_secondOrderCone_fin_two_boundary :
    WithLp.toLp 2 ((1 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ∈
      secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  simp [norm_fin_two_e0]

/-- The boundary point `(1, !₂[1, 0])` does not lie in the interior of
`ProperCone.secondOrderCone (ℝ²)`. -/
theorem not_mem_interior_secondOrderCone_fin_two_boundary :
    WithLp.toLp 2 ((1 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ∉
      interior (secondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _) := by
  rw [mem_interior_secondOrderCone_iff]
  simp [norm_fin_two_e0]

/-- The boundary ray generated by `(1, !₂[1, 0])` is an extreme ray (face) of
`ProperCone.secondOrderCone (ℝ²)`. -/
theorem isFaceOf_secondOrderCone_fin_two_boundary :
    (PointedCone.hull ℝ
      ({WithLp.toLp 2 ((1 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))} : Set _)).IsFaceOf
      (secondOrderCone (EuclideanSpace ℝ (Fin 2))).toPointedCone := by
  have hz0 : WithLp.toLp 2 ((1 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ≠ 0 := by
    intro h0
    have hc := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ w.fst) h0
    norm_num at hc
  exact (isFaceOf_secondOrderCone_iff mem_secondOrderCone_fin_two_boundary hz0).mpr
    norm_fin_two_e0

/-- The point `(2, !₂[1, 0])` lies in the interior of `ProperCone.secondOrderCone (ℝ²)`. -/
theorem mem_interior_secondOrderCone_fin_two :
    WithLp.toLp 2 ((2 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ∈
      interior (secondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _) := by
  rw [mem_interior_secondOrderCone_iff]
  norm_num [norm_fin_two_e0]

/-- The interior ray generated by `(2, !₂[1, 0])` is not a face of
`ProperCone.secondOrderCone (ℝ²)`. -/
theorem not_isFaceOf_secondOrderCone_fin_two_interior :
    ¬ (PointedCone.hull ℝ
      ({WithLp.toLp 2 ((2 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))} : Set _)).IsFaceOf
      (secondOrderCone (EuclideanSpace ℝ (Fin 2))).toPointedCone := by
  have hz : WithLp.toLp 2 ((2 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ∈
      secondOrderCone (EuclideanSpace ℝ (Fin 2)) :=
    interior_subset mem_interior_secondOrderCone_fin_two
  have hz0 : WithLp.toLp 2 ((2 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ≠ 0 := by
    intro h0
    have hc := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ w.fst) h0
    norm_num at hc
  rw [isFaceOf_secondOrderCone_iff hz hz0]
  norm_num [norm_fin_two_e0]

/-- The point `(0, !₂[1, 0])` lies outside `ProperCone.secondOrderCone (ℝ²)`. -/
theorem not_mem_secondOrderCone_fin_two_exterior :
    WithLp.toLp 2 ((0 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ∉
      secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  simp [norm_fin_two_e0]

/-- Closed-form metric projection of the exterior point `(0, !₂[1, 0])` onto
`ProperCone.secondOrderCone (ℝ²)` evaluates to `(1 / 2) • (1, !₂[1, 0])`. -/
theorem secondOrderCone_proj_fin_two_exterior :
    (secondOrderCone (EuclideanSpace ℝ (Fin 2))).proj
      (WithLp.toLp 2 ((0 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))) =
      (2⁻¹ : ℝ) • WithLp.toLp 2 (1, !₂[1, 0]) := by
  rw [secondOrderCone_proj_of_abs_lt_norm]
  · simp [norm_fin_two_e0]
  · norm_num [norm_fin_two_e0]
  · norm_num [norm_fin_two_e0]

/-- The point `((1, 1), !₂[1, 0])` lies in the interior of
`ProperCone.rotatedSecondOrderCone (ℝ²)`. -/
theorem mem_interior_rotatedSecondOrderCone_fin_two :
    WithLp.toLp 2 (WithLp.toLp 2 ((1 : ℝ), (1 : ℝ)), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ∈
      interior (rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _) := by
  rw [mem_interior_rotatedSecondOrderCone_iff]
  norm_num [norm_fin_two_e0]

/-- The point `((1, 0), !₂[1, 0])` lies outside `ProperCone.rotatedSecondOrderCone (ℝ²)`. -/
theorem not_mem_rotatedSecondOrderCone_fin_two :
    WithLp.toLp 2 (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ∉
      rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [mem_rotatedSecondOrderCone_iff]
  norm_num [norm_fin_two_e0]
end FinTwoWitnesses
end ProperCone
