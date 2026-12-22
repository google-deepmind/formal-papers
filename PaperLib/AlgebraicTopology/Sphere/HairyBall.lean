module

public import PaperLib.AlgebraicTopology.Sphere.Degree

/-!
# Tangent Vector Fields on Unit Spheres and the Brouwer–Poincaré Hairy Ball Theorem

This module formalizes continuous and nowhere-vanishing tangent vector fields on unit spheres of
real inner product spaces and proves the Brouwer–Poincaré hairy ball theorem: the unit sphere of a
nontrivial finite-dimensional real inner product space `E` admits a continuous nowhere-vanishing
tangent vector field if and only if `Module.finrank ℝ E` is even.

## Main declarations

- `TauCeti.IsSphereTangentField`, `TauCeti.IsNowhereVanishingSphereTangentField`: predicates for
  continuous and nowhere-vanishing tangent vector fields `V : sphere (0 : E) 1 → E` on the unit
  sphere (`⟪x, V x⟫ = 0`).
- `TauCeti.homotopic_sphereAntipodal_id_of_isNowhereVanishingSphereTangentField`: great-circle
  homotopy `cos (π (1 - t)) • x + sin (π (1 - t)) • (‖V x‖⁻¹ • V x)` from the antipodal map to the
  identity induced by a nowhere-vanishing tangent vector field.
- `TauCeti.exists_isNowhereVanishingSphereTangentField_iff`,
  `TauCeti.exists_eq_zero_of_isSphereTangentField`: full `iff` and vanishing forms of the
  Brouwer–Poincaré hairy ball theorem.
- `TauCeti.circleTangentField`, `TauCeti.isNowhereVanishingSphereTangentField_circleTangentField`,
  `TauCeti.not_isSphereTangentField_radial`,
  `TauCeti.not_isNowhereVanishingSphereTangentField_zero`,
  `TauCeti.not_exists_isNowhereVanishingSphereTangentField_fin_three`,
  `TauCeti.exists_eq_zero_of_isSphereTangentField_fin_three`: explicit `[Nontrivial]` positive and
  negative witnesses on `S¹`, `S²`, and nontrivial inner product spaces.
-/

public section

noncomputable section

open Metric Module NormedSpace
open scoped unitInterval RealInnerProductSpace

namespace TauCeti

section TangentFields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A map `V : sphere (0 : E) 1 → E` is a continuous tangent vector field on the unit sphere if `V`
is continuous and `⟪x, V x⟫ = 0` at every point `x` of the sphere. -/
def IsSphereTangentField (V : sphere (0 : E) 1 → E) : Prop :=
  Continuous V ∧ ∀ x : sphere (0 : E) 1, ⟪(x : E), V x⟫ = 0

/-- Characterization of `TauCeti.IsSphereTangentField` via continuity and pointwise
orthogonality. -/
@[grind =]
theorem isSphereTangentField_iff {V : sphere (0 : E) 1 → E} :
    IsSphereTangentField V ↔ Continuous V ∧ ∀ x : sphere (0 : E) 1, ⟪(x : E), V x⟫ = 0 := Iff.rfl

/-- A continuous sphere tangent vector field is continuous. -/
theorem IsSphereTangentField.continuous {V : sphere (0 : E) 1 → E} (hV : IsSphereTangentField V) :
    Continuous V := hV.1

/-- A continuous sphere tangent vector field is everywhere orthogonal to the base point. -/
theorem IsSphereTangentField.inner_eq_zero {V : sphere (0 : E) 1 → E}
    (hV : IsSphereTangentField V) (x : sphere (0 : E) 1) : ⟪(x : E), V x⟫ = 0 := hV.2 x

/-- The identically zero map on the unit sphere is a continuous tangent vector field. -/
theorem isSphereTangentField_zero : IsSphereTangentField (0 : sphere (0 : E) 1 → E) :=
  ⟨continuous_const, fun _ ↦ inner_zero_right _⟩

/-- The pointwise sum of two continuous sphere tangent vector fields is a continuous tangent vector
field. -/
theorem IsSphereTangentField.add {V W : sphere (0 : E) 1 → E} (hV : IsSphereTangentField V)
    (hW : IsSphereTangentField W) : IsSphereTangentField (V + W) :=
  ⟨hV.continuous.add hW.continuous, fun x ↦ by
    simp [Pi.add_apply, inner_add_right, hV.inner_eq_zero x, hW.inner_eq_zero x]⟩

/-- The negation of a continuous sphere tangent vector field is a continuous tangent vector
field. -/
theorem IsSphereTangentField.neg {V : sphere (0 : E) 1 → E} (hV : IsSphereTangentField V) :
    IsSphereTangentField (-V) :=
  ⟨hV.continuous.neg, fun x ↦ by simp [Pi.neg_apply, inner_neg_right, hV.inner_eq_zero x]⟩

/-- Any real scalar multiple of a continuous sphere tangent vector field is a continuous tangent
vector field. -/
theorem IsSphereTangentField.smul {V : sphere (0 : E) 1 → E} (c : ℝ)
    (hV : IsSphereTangentField V) : IsSphereTangentField (c • V) :=
  ⟨continuous_const.smul hV.continuous, fun x ↦ by
    simp [Pi.smul_apply, real_inner_smul_right, hV.inner_eq_zero x]⟩

/-- A map `V : sphere (0 : E) 1 → E` is a nowhere-vanishing continuous tangent vector field on the
unit sphere if it is a continuous tangent vector field and `V x ≠ 0` for all `x`. -/
def IsNowhereVanishingSphereTangentField (V : sphere (0 : E) 1 → E) : Prop :=
  IsSphereTangentField V ∧ ∀ x : sphere (0 : E) 1, V x ≠ 0

/-- Characterization of `TauCeti.IsNowhereVanishingSphereTangentField` via tangency and
nonvanishing. -/
@[grind =]
theorem isNowhereVanishingSphereTangentField_iff {V : sphere (0 : E) 1 → E} :
    IsNowhereVanishingSphereTangentField V ↔
      IsSphereTangentField V ∧ ∀ x : sphere (0 : E) 1, V x ≠ 0 := Iff.rfl

/-- A nowhere-vanishing sphere tangent vector field is in particular a continuous sphere tangent
vector field. -/
theorem IsNowhereVanishingSphereTangentField.isSphereTangentField {V : sphere (0 : E) 1 → E}
    (hV : IsNowhereVanishingSphereTangentField V) : IsSphereTangentField V := hV.1

/-- A nowhere-vanishing sphere tangent vector field is continuous. -/
theorem IsNowhereVanishingSphereTangentField.continuous {V : sphere (0 : E) 1 → E}
    (hV : IsNowhereVanishingSphereTangentField V) : Continuous V := hV.1.continuous

/-- A nowhere-vanishing sphere tangent vector field is everywhere orthogonal to the base point. -/
theorem IsNowhereVanishingSphereTangentField.inner_eq_zero {V : sphere (0 : E) 1 → E}
    (hV : IsNowhereVanishingSphereTangentField V) (x : sphere (0 : E) 1) : ⟪(x : E), V x⟫ = 0 :=
  hV.1.inner_eq_zero x

/-- A nowhere-vanishing sphere tangent vector field does not vanish at any point of the sphere. -/
theorem IsNowhereVanishingSphereTangentField.ne_zero {V : sphere (0 : E) 1 → E}
    (hV : IsNowhereVanishingSphereTangentField V) (x : sphere (0 : E) 1) : V x ≠ 0 := hV.2 x

/-- The negation of a nowhere-vanishing sphere tangent vector field is nowhere-vanishing. -/
theorem IsNowhereVanishingSphereTangentField.neg {V : sphere (0 : E) 1 → E}
    (hV : IsNowhereVanishingSphereTangentField V) :
    IsNowhereVanishingSphereTangentField (-V) :=
  ⟨hV.isSphereTangentField.neg, fun x ↦ neg_ne_zero.mpr (hV.ne_zero x)⟩

/-- Any nowhere-vanishing continuous tangent vector field on `sphere (0 : E) 1` induces an explicit
great-circle homotopy `cos (π (1 - t)) • x + sin (π (1 - t)) • (‖V x‖⁻¹ • V x)` from the antipodal
map to the identity. -/
theorem homotopic_sphereAntipodal_id_of_isNowhereVanishingSphereTangentField
    {V : sphere (0 : E) 1 → E} (hV : IsNowhereVanishingSphereTangentField V) :
    (ContinuousMap.sphereAntipodal E).Homotopic (ContinuousMap.id (sphere (0 : E) 1)) := by
  let W : C(sphere (0 : E) 1, sphere (0 : E) 1) :=
    normalizeToSphere V hV.continuous hV.ne_zero
  have hW_orth (x : sphere (0 : E) 1) : ⟪(x : E), (W x : E)⟫ = 0 := by
    rw [coe_normalizeToSphere_apply, NormedSpace.normalize, real_inner_smul_right,
      hV.inner_eq_zero x, mul_zero]
  let arc : I × sphere (0 : E) 1 → E := fun z ↦
    Real.cos (Real.pi * (1 - (z.1 : ℝ))) • (z.2 : E) +
      Real.sin (Real.pi * (1 - (z.1 : ℝ))) • (W z.2 : E)
  have harc_norm (z : I × sphere (0 : E) 1) : ‖arc z‖ = 1 := by
    have hx : ‖(z.2 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2.property
    have hW : ‖(W z.2 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (W z.2).property
    have hsq : ‖arc z‖ ^ 2 = 1 := by
      simp only [arc, norm_add_sq_real, norm_smul, Real.norm_eq_abs, sq_abs, hx, hW, mul_one,
        real_inner_smul_left, real_inner_smul_right, hW_orth z.2, mul_zero, add_zero]
      exact Real.cos_sq_add_sin_sq (Real.pi * (1 - (z.1 : ℝ)))
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq
  have harc_cont : Continuous arc := by
    refine Continuous.add ?_ ?_
    · exact (Real.continuous_cos.comp
        (continuous_const.mul (continuous_const.sub (continuous_subtypeVal.comp continuous_fst))))
        |>.smul (continuous_subtypeVal.comp continuous_snd)
    · exact (Real.continuous_sin.comp
        (continuous_const.mul (continuous_const.sub (continuous_subtypeVal.comp continuous_fst))))
        |>.smul (continuous_subtypeVal.comp (W.continuous.comp continuous_snd))
  refine ⟨{
    toFun z := ⟨arc z, mem_sphere_zero_iff_norm.mpr (harc_norm z)⟩
    continuous_toFun := harc_cont.subtype_mk _
    map_zero_left x := Subtype.ext (by simp [arc])
    map_one_left x := Subtype.ext (by simp [arc]) }⟩

end TangentFields

section HairyBall

private def stdSkewMap (m : ℕ) :
    EuclideanSpace ℝ (Fin m × Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin m × Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun w := WithLp.toLp 2 fun
        | (i, 0) => -w (i, 1)
        | (i, 1) => w (i, 0)
      map_add' x y := by
        ext ⟨i, k⟩
        fin_cases k
        · simp only [PiLp.add_apply]; ring
        · simp
      map_smul' r x := by
        ext ⟨i, k⟩
        fin_cases k <;> simp }

private lemma inner_stdSkewMap_self (m : ℕ) (w : EuclideanSpace ℝ (Fin m × Fin 2)) :
    ⟪w, stdSkewMap m w⟫ = 0 := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [stdSkewMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  ring

private lemma stdSkewMap_eq_zero_iff (m : ℕ) (w : EuclideanSpace ℝ (Fin m × Fin 2)) :
    stdSkewMap m w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext ⟨i, k⟩
  fin_cases k
  · simpa [stdSkewMap] using congrFun (congrArg WithLp.ofLp h) (i, 1)
  · have h0 := congrFun (congrArg WithLp.ofLp h) (i, 0)
    simp only [stdSkewMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply, neg_eq_zero] at h0
    simpa using h0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- **Brouwer–Poincaré hairy ball theorem (full `iff` form)**: the unit sphere of a nontrivial
finite-dimensional real inner product space `E` admits a nowhere-vanishing continuous tangent vector
field if and only if `Module.finrank ℝ E` is even. -/
theorem exists_isNowhereVanishingSphereTangentField_iff :
    (∃ V : sphere (0 : E) 1 → E, IsNowhereVanishingSphereTangentField V) ↔
      Even (Module.finrank ℝ E) := by
  refine ⟨fun ⟨V, hV⟩ ↦ ?_, fun heven ↦ ?_⟩
  · exact ContinuousMap.homotopic_sphereAntipodal_id_iff.mp
      (homotopic_sphereAntipodal_id_of_isNowhereVanishingSphereTangentField hV)
  · obtain ⟨m, hm0⟩ := heven
    have hm : Module.finrank ℝ E = 2 * m := hm0.trans (two_mul m).symm
    let eidx : Fin m × Fin 2 ≃ Fin (Module.finrank ℝ E) :=
      finProdFinEquiv.trans (finCongr ((Nat.mul_comm m 2).trans hm.symm))
    let b : OrthonormalBasis (Fin m × Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex eidx.symm
    let L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m × Fin 2) := b.repr
    let V : sphere (0 : E) 1 → E := fun x ↦ L.symm (stdSkewMap m (L (x : E)))
    refine ⟨V, ⟨⟨?_, fun x ↦ ?_⟩, fun x hx ↦ ?_⟩⟩
    · exact L.symm.continuous.comp ((stdSkewMap m).continuous.comp
        (L.continuous.comp continuous_subtypeVal))
    · calc ⟪(x : E), V x⟫ = ⟪L (x : E), L (L.symm (stdSkewMap m (L (x : E))))⟫ :=
          (L.inner_map_map _ _).symm
        _ = ⟪L (x : E), stdSkewMap m (L (x : E))⟫ := by rw [L.apply_symm_apply]
        _ = 0 := inner_stdSkewMap_self m (L (x : E))
    · have h0 : stdSkewMap m (L (x : E)) = 0 :=
        L.symm.injective (hx.trans (map_zero L.symm).symm)
      exact ne_zero_of_mem_unit_sphere x
        (L.injective (((stdSkewMap_eq_zero_iff m _).mp h0).trans (map_zero L).symm))

/-- **Brouwer–Poincaré hairy ball theorem (vanishing form)**: on any even-dimensional sphere
(`Odd (Module.finrank ℝ E)`), every continuous tangent vector field vanishes at some point. -/
theorem exists_eq_zero_of_isSphereTangentField (hodd : Odd (Module.finrank ℝ E))
    {V : sphere (0 : E) 1 → E} (hV : IsSphereTangentField V) :
    ∃ x : sphere (0 : E) 1, V x = 0 := by
  by_contra! hne
  exact (Nat.not_even_iff_odd.mpr hodd)
    (exists_isNowhereVanishingSphereTangentField_iff.mp ⟨V, hV, hne⟩)

end HairyBall

section HairyBallWitnesses

/-- Standard unit tangent vector field `(x₀, x₁) ↦ (-x₁, x₀)` on the unit circle
`S¹ = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
def circleTangentField (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun
    | 0 => -(x : EuclideanSpace ℝ (Fin 2)) 1
    | 1 => (x : EuclideanSpace ℝ (Fin 2)) 0

/-- Explicit formula for `TauCeti.circleTangentField`. -/
theorem circleTangentField_def (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleTangentField x =
      WithLp.toLp 2 fun
        | 0 => -(x : EuclideanSpace ℝ (Fin 2)) 1
        | 1 => (x : EuclideanSpace ℝ (Fin 2)) 0 := (rfl)

/-- Coordinate evaluation of `TauCeti.circleTangentField`. -/
@[grind =]
theorem circleTangentField_apply (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (i : Fin 2) :
    circleTangentField x i =
      match i with
      | 0 => -(x : EuclideanSpace ℝ (Fin 2)) 1
      | 1 => (x : EuclideanSpace ℝ (Fin 2)) 0 := (rfl)

/-- Zeroth coordinate of `TauCeti.circleTangentField`. -/
@[simp, grind =]
theorem circleTangentField_apply_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleTangentField x 0 = -(x : EuclideanSpace ℝ (Fin 2)) 1 :=
  circleTangentField_apply x 0

/-- First coordinate of `TauCeti.circleTangentField`. -/
@[simp, grind =]
theorem circleTangentField_apply_one (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleTangentField x 1 = (x : EuclideanSpace ℝ (Fin 2)) 0 :=
  circleTangentField_apply x 1

/-- Positive `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` (`S¹`):
`TauCeti.circleTangentField` is a nowhere-vanishing continuous tangent vector field. -/
theorem isNowhereVanishingSphereTangentField_circleTangentField :
    IsNowhereVanishingSphereTangentField circleTangentField := by
  refine ⟨⟨?_, fun x ↦ ?_⟩, fun x hx ↦ ?_⟩
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact ((PiLp.continuous_apply 2 _ 1).comp continuous_subtypeVal).neg
    · exact (PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [circleTangentField_apply_zero, circleTangentField_apply_one, RCLike.inner_apply,
      conj_trivial]
    ring
  · have h0 := congrFun (congrArg WithLp.ofLp hx) 1
    have h1 := congrFun (congrArg WithLp.ofLp hx) 0
    simp only [circleTangentField_def, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply,
      neg_eq_zero] at h0 h1
    refine ne_zero_of_mem_unit_sphere x ?_
    ext i; fin_cases i
    · exact h0
    · exact h1

/-- Negative `[Nontrivial]` witness for `IsSphereTangentField`: on any nontrivial real inner product
space `E`, the outward radial vector field `x ↦ (x : E)` fails `IsSphereTangentField` because
`⟪(x : E), (x : E)⟫ = 1 ≠ 0`. -/
theorem not_isSphereTangentField_radial (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ¬ IsSphereTangentField (fun x : sphere (0 : E) 1 ↦ (x : E)) := by
  intro h
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  have h0 : ⟪x, x⟫ = 0 := h.inner_eq_zero ⟨x, hx⟩
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx, one_pow] at h0
  exact one_ne_zero h0

/-- Non-tautology `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: the zero tangent vector
field is not nowhere-vanishing. -/
theorem not_isNowhereVanishingSphereTangentField_zero :
    ¬ IsNowhereVanishingSphereTangentField
      (0 : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) := by
  intro h; exact h.ne_zero ⟨EuclideanSpace.single 0 1, by simp⟩ rfl

/-- Negative `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 3)` (`S²`): the 2-sphere admits no
nowhere-vanishing continuous tangent vector field. -/
theorem not_exists_isNowhereVanishingSphereTangentField_fin_three :
    ¬ ∃ V : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3),
        IsNowhereVanishingSphereTangentField V := by
  rw [exists_isNowhereVanishingSphereTangentField_iff, finrank_euclideanSpace_fin]; decide

/-- Every continuous tangent vector field on the 2-sphere
`S² = sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` vanishes at some point. -/
theorem exists_eq_zero_of_isSphereTangentField_fin_three
    {V : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hV : IsSphereTangentField V) :
    ∃ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, V x = 0 :=
  exists_eq_zero_of_isSphereTangentField (by rw [finrank_euclideanSpace_fin]; decide) hV

end HairyBallWitnesses

end TauCeti

end
