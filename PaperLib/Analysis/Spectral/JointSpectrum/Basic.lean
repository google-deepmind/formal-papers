module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Projective Joint Spectrum and Unitary / Antiunitary Conjugation

The projective joint spectrum of a finite tuple of elements in a unital algebra, together with
unitary and antiunitary conjugation of bounded linear operators on a complex Hilbert space.

## Main declarations

* `Algebra.jointSpectrum`: the projective joint spectrum `{c | ¬ IsUnit (∑ i, c i • A i)}`.
* `Algebra.zero_mem_jointSpectrum`, `Algebra.smul_mem_jointSpectrum`,
  `Algebra.jointSpectrum_comp_equiv`, `Algebra.jointSpectrum_map_algEquiv`,
  `Algebra.jointSpectrum_star`, `Algebra.mem_jointSpectrum_conj_iff_of_isSelfAdjoint`.
* `ContinuousLinearMap.unitaryStarConj`, `ContinuousLinearMap.unitaryStarConjAlgEquiv`,
  `ContinuousLinearMap.jointSpectrum_unitaryStarConj`,
  `ContinuousLinearMap.range_unitaryStarConj`.
* `ContinuousLinearMap.antiunitaryConj`, `ContinuousLinearMap.antiunitaryConjRingEquiv`,
  `ContinuousLinearMap.mem_jointSpectrum_antiunitaryConj`,
  `ContinuousLinearMap.jointSpectrum_antiunitaryConj_of_isSelfAdjoint`,
  `ContinuousLinearMap.range_antiunitaryConj`.

## References

* Wenhua Qian, Dandan Xiao, Tanghong Tao, Wenming Wu, Xin Yi, *Joint spectrum shrinking maps on
  projections*, arXiv:2212.12895 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

/-! ### Part 1: Joint spectrum in a unital algebra -/

namespace Algebra

section Basic

variable (𝕜 : Type*) {R ι : Type*} [CommSemiring 𝕜] [Semiring R] [Algebra 𝕜 R] [Fintype ι]

/-- The projective **joint spectrum** of a finite tuple `A : ι → R` in a `𝕜`-algebra `R`,
consisting of all coefficient tuples `c : ι → 𝕜` such that `∑ i, c i • A i` is not a unit. -/
@[expose] def jointSpectrum (A : ι → R) : Set (ι → 𝕜) :=
  {c : ι → 𝕜 | ¬ IsUnit (∑ i, c i • A i)}

/-- Definitional unfolding of `Algebra.jointSpectrum`. -/
theorem jointSpectrum_def (A : ι → R) :
    jointSpectrum 𝕜 A = {c : ι → 𝕜 | ¬ IsUnit (∑ i, c i • A i)} :=
  rfl

@[simp, grind =]
theorem mem_jointSpectrum_iff (A : ι → R) (c : ι → 𝕜) :
    c ∈ jointSpectrum 𝕜 A ↔ ¬ IsUnit (∑ i, c i • A i) :=
  Iff.rfl

/-- In a nontrivial algebra, the zero tuple always belongs to the joint spectrum. -/
theorem zero_mem_jointSpectrum [Nontrivial R] (A : ι → R) :
    (0 : ι → 𝕜) ∈ jointSpectrum 𝕜 A := by
  simp [mem_jointSpectrum_iff]

/-- Scaling by a unit scalar preserves membership in the joint spectrum. -/
theorem smul_mem_jointSpectrum_iff_of_isUnit {A : ι → R} {c : ι → 𝕜} {r : 𝕜} (hr : IsUnit r) :
    r • c ∈ jointSpectrum 𝕜 A ↔ c ∈ jointSpectrum 𝕜 A := by
  simp only [mem_jointSpectrum_iff]
  have hsum : ∑ i, (r • c) i • A i = algebraMap 𝕜 R r * ∑ i, c i • A i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_smul, Algebra.smul_def]
  rw [hsum]
  have hru : IsUnit (algebraMap 𝕜 R r) := hr.map (algebraMap 𝕜 R)
  exact not_congr ⟨fun h ↦ by
    obtain ⟨u, hu⟩ := hru
    have h1 : IsUnit ((u⁻¹ : Rˣ) * (algebraMap 𝕜 R r * ∑ i, c i • A i)) := u⁻¹.isUnit.mul h
    rwa [← mul_assoc, ← hu, Units.inv_mul, one_mul] at h1,
    fun h ↦ hru.mul h⟩

/-- Reindexing a tuple by an equivalence transforms the joint spectrum by preimage. -/
theorem mem_jointSpectrum_comp_equiv {ι' : Type*} [Fintype ι'] (A : ι → R) (e : ι' ≃ ι)
    (c : ι' → 𝕜) :
    c ∈ jointSpectrum 𝕜 (A ∘ e) ↔ (c ∘ e.symm) ∈ jointSpectrum 𝕜 A := by
  simp only [mem_jointSpectrum_iff, Function.comp_apply]
  have hsum : ∑ i' : ι', c i' • A (e i') = ∑ i : ι, c (e.symm i) • A i :=
    Fintype.sum_equiv e _ _ (fun i' ↦ by simp)
  rw [hsum]

/-- Reindexing a tuple by an equivalence transforms the joint spectrum as a set preimage. -/
theorem jointSpectrum_comp_equiv {ι' : Type*} [Fintype ι'] (A : ι → R) (e : ι' ≃ ι) :
    jointSpectrum 𝕜 (A ∘ e) = (fun c : ι' → 𝕜 ↦ c ∘ e.symm) ⁻¹' jointSpectrum 𝕜 A := by
  ext c
  exact mem_jointSpectrum_comp_equiv 𝕜 A e c

/-- A `𝕜`-algebra equivalence preserves the joint spectrum. -/
theorem jointSpectrum_map_algEquiv {S : Type*} [Semiring S] [Algebra 𝕜 S]
    (e : R ≃ₐ[𝕜] S) (A : ι → R) :
    jointSpectrum 𝕜 (fun i ↦ e (A i)) = jointSpectrum 𝕜 A := by
  ext c
  simp only [mem_jointSpectrum_iff]
  have hsum : ∑ i, c i • e (A i) = e (∑ i, c i • A i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul e (c i) (A i)).symm
  rw [hsum]
  exact not_congr (MulEquiv.isUnit_map e.toMulEquiv)

/-- A semilinear ring equivalence `e : R ≃+* S` intertwining `σ : 𝕜 ≃+* 𝕜` transforms the joint
spectrum by applying `σ.symm` coordinatewise. -/
theorem mem_jointSpectrum_map_ringEquiv_semilinear {S : Type*} [Semiring S] [Algebra 𝕜 S]
    (σ : 𝕜 ≃+* 𝕜) (e : R ≃+* S) (hsmul : ∀ (r : 𝕜) (x : R), e (r • x) = σ r • e x)
    (A : ι → R) (c : ι → 𝕜) :
    c ∈ jointSpectrum 𝕜 (fun i ↦ e (A i)) ↔ (fun i ↦ σ.symm (c i)) ∈ jointSpectrum 𝕜 A := by
  simp only [mem_jointSpectrum_iff]
  have hsum : ∑ i, c i • e (A i) = e (∑ i, σ.symm (c i) • A i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsmul, σ.apply_symm_apply]
  rw [hsum]
  exact not_congr (MulEquiv.isUnit_map e.toMulEquiv)

end Basic

section Field

variable (𝕜 : Type*) {R ι : Type*} [Field 𝕜] [Semiring R] [Algebra 𝕜 R] [Fintype ι]

/-- Over a field, the joint spectrum in a nontrivial algebra is closed under all scalar
multiples. -/
theorem smul_mem_jointSpectrum [Nontrivial R] {A : ι → R} {c : ι → 𝕜}
    (hc : c ∈ jointSpectrum 𝕜 A) (r : 𝕜) :
    r • c ∈ jointSpectrum 𝕜 A := by
  by_cases hr : r = 0
  · subst hr
    rw [zero_smul]
    exact zero_mem_jointSpectrum 𝕜 A
  · exact (smul_mem_jointSpectrum_iff_of_isUnit 𝕜 (isUnit_iff_ne_zero.mpr hr)).mpr hc

end Field

section Star

variable (𝕜 : Type*) {R ι : Type*} [CommSemiring 𝕜] [Semiring R] [Algebra 𝕜 R] [Fintype ι]
variable [StarRing 𝕜] [StarRing R] [StarModule 𝕜 R]

/-- Membership in the joint spectrum of the adjoint tuple `i ↦ star (A i)` is equivalent to
membership of the conjugate coefficient tuple in the joint spectrum of `A`. -/
theorem mem_jointSpectrum_star (A : ι → R) (c : ι → 𝕜) :
    c ∈ jointSpectrum 𝕜 (fun i ↦ star (A i)) ↔ (fun i ↦ star (c i)) ∈ jointSpectrum 𝕜 A := by
  simp only [mem_jointSpectrum_iff]
  have hsum : ∑ i, c i • star (A i) = star (∑ i, star (c i) • A i) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_smul, star_star]
  rw [hsum]
  exact not_congr isUnit_star

/-- The joint spectrum of the adjoint tuple `i ↦ star (A i)` is the coordinatewise conjugate
preimage of `jointSpectrum 𝕜 A`. -/
theorem jointSpectrum_star (A : ι → R) :
    jointSpectrum 𝕜 (fun i ↦ star (A i)) =
      (fun c : ι → 𝕜 ↦ fun i ↦ star (c i)) ⁻¹' jointSpectrum 𝕜 A := by
  ext c
  exact mem_jointSpectrum_star 𝕜 A c

/-- For a tuple of self-adjoint elements, the joint spectrum is invariant under coordinatewise
conjugation. -/
theorem mem_jointSpectrum_conj_iff_of_isSelfAdjoint {A : ι → R}
    (hA : ∀ i, IsSelfAdjoint (A i)) (c : ι → 𝕜) :
    (fun i ↦ star (c i)) ∈ jointSpectrum 𝕜 A ↔ c ∈ jointSpectrum 𝕜 A := by
  have hstar : (fun i ↦ star (A i)) = A := funext fun i ↦ (hA i).star_eq
  rw [← mem_jointSpectrum_star 𝕜 A c, hstar]

end Star

end Algebra

/-! ### Part 2: Unitary and antiunitary conjugation of bounded operators -/

namespace ContinuousLinearMap

section Conjugation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma antiunitary_inner_map_map (V : H ≃ₗᵢ⋆[ℂ] H) (x y : H) :
    ⟪V x, V y⟫_ℂ = star ⟪x, y⟫_ℂ := by
  have h1 := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (V x) (V y)
  have h2 := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) x y
  have hI : (RCLike.I : ℂ) = Complex.I := rfl
  rw [hI] at h1 h2
  have hsmul : V (Complex.I • y) = (-Complex.I) • V y := by
    rw [V.map_smulₛₗ, Complex.conj_I]
  have hadd : ‖V x + V y‖ = ‖x + y‖ := by rw [← map_add, V.norm_map]
  have hsub : ‖V x - V y‖ = ‖x - y‖ := by rw [← map_sub, V.norm_map]
  have hisub : ‖V x - Complex.I • V y‖ = ‖x + Complex.I • y‖ := by
    calc
      ‖V x - Complex.I • V y‖ = ‖V x + (-Complex.I) • V y‖ := by rw [neg_smul, sub_eq_add_neg]
      _ = ‖V (x + Complex.I • y)‖ := by rw [map_add, hsmul]
      _ = ‖x + Complex.I • y‖ := V.norm_map _
  have hiadd : ‖V x + Complex.I • V y‖ = ‖x - Complex.I • y‖ := by
    calc
      ‖V x + Complex.I • V y‖ = ‖V x - (-Complex.I) • V y‖ := by rw [neg_smul, sub_neg_eq_add]
      _ = ‖V (x - Complex.I • y)‖ := by rw [map_sub, hsmul]
      _ = ‖x - Complex.I • y‖ := V.norm_map _
  rw [h1, h2, hadd, hsub, hisub, hiadd, ← starRingEnd_apply]
  rw [map_div₀, map_add, map_sub, map_mul, map_sub, Complex.conj_I, map_ofNat]
  simp only [map_pow, RCLike.conj_ofReal]
  ring

/-- Unitary conjugation `T ↦ U^* T U` on `H →L[ℂ] H` induced by `U : H ≃ₗᵢ[ℂ] H`. -/
@[expose] noncomputable def unitaryStarConj (U : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  U.symm.toLinearIsometry.toContinuousLinearMap.comp
    (T.comp U.toLinearIsometry.toContinuousLinearMap)

/-- Definitional unfolding of `ContinuousLinearMap.unitaryStarConj`. -/
theorem unitaryStarConj_def (U : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) :
    unitaryStarConj U T = U.symm.toLinearIsometry.toContinuousLinearMap.comp
      (T.comp U.toLinearIsometry.toContinuousLinearMap) :=
  rfl

@[simp, grind =]
theorem unitaryStarConj_apply (U : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) (x : H) :
    unitaryStarConj U T x = U.symm (T (U x)) :=
  rfl

@[simp]
theorem unitaryStarConj_zero (U : H ≃ₗᵢ[ℂ] H) :
    unitaryStarConj U 0 = 0 := by
  ext x; simp

@[simp]
theorem unitaryStarConj_one (U : H ≃ₗᵢ[ℂ] H) :
    unitaryStarConj U 1 = 1 := by
  ext x; simp

@[simp]
theorem unitaryStarConj_add (U : H ≃ₗᵢ[ℂ] H) (S T : H →L[ℂ] H) :
    unitaryStarConj U (S + T) = unitaryStarConj U S + unitaryStarConj U T := by
  ext x; simp

@[simp]
theorem unitaryStarConj_sub (U : H ≃ₗᵢ[ℂ] H) (S T : H →L[ℂ] H) :
    unitaryStarConj U (S - T) = unitaryStarConj U S - unitaryStarConj U T := by
  ext x; simp

@[simp]
theorem unitaryStarConj_mul (U : H ≃ₗᵢ[ℂ] H) (S T : H →L[ℂ] H) :
    unitaryStarConj U (S * T) = unitaryStarConj U S * unitaryStarConj U T := by
  ext x; simp [mul_apply_eq_comp]

@[simp]
theorem unitaryStarConj_smul (U : H ≃ₗᵢ[ℂ] H) (c : ℂ) (T : H →L[ℂ] H) :
    unitaryStarConj U (c • T) = c • unitaryStarConj U T := by
  ext x; simp

@[simp]
theorem unitaryStarConj_symm_unitaryStarConj (U : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) :
    unitaryStarConj U.symm (unitaryStarConj U T) = T := by
  ext x; simp

@[simp]
theorem unitaryStarConj_unitaryStarConj_symm (U : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) :
    unitaryStarConj U (unitaryStarConj U.symm T) = T := by
  ext x; simp

/-- Unitary conjugation `T ↦ U^* T U` packaged as a `ℂ`-algebra equivalence of `H →L[ℂ] H`. -/
@[expose] noncomputable def unitaryStarConjAlgEquiv (U : H ≃ₗᵢ[ℂ] H) :
    (H →L[ℂ] H) ≃ₐ[ℂ] (H →L[ℂ] H) where
  toFun := unitaryStarConj U
  invFun := unitaryStarConj U.symm
  left_inv := unitaryStarConj_symm_unitaryStarConj U
  right_inv := unitaryStarConj_unitaryStarConj_symm U
  map_mul' := unitaryStarConj_mul U
  map_add' := unitaryStarConj_add U
  map_smul' := unitaryStarConj_smul U

@[simp]
theorem unitaryStarConjAlgEquiv_apply (U : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) :
    unitaryStarConjAlgEquiv U T = unitaryStarConj U T :=
  rfl

@[simp]
theorem unitaryStarConjAlgEquiv_symm_apply (U : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) :
    (unitaryStarConjAlgEquiv U).symm T = unitaryStarConj U.symm T :=
  rfl

/-- Unitary conjugation commutes with the Hilbert-space adjoint. -/
@[simp]
theorem star_unitaryStarConj [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) :
    star (unitaryStarConj U T) = unitaryStarConj U (star T) := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [star_eq_adjoint, adjoint_inner_right, unitaryStarConj_apply, unitaryStarConj_apply]
  calc
    ⟪U.symm (T (U x)), y⟫_ℂ = ⟪T (U x), U y⟫_ℂ := by
      conv_lhs => rw [← U.symm_apply_apply y]
      exact U.symm.inner_map_map _ _
    _ = ⟪U x, (star T) (U y)⟫_ℂ := by
      rw [star_eq_adjoint, adjoint_inner_right]
    _ = ⟪x, U.symm ((star T) (U y))⟫_ℂ := by
      conv_rhs => rw [← U.symm_apply_apply x]
      exact (U.symm.inner_map_map _ _).symm

/-- Unitary conjugation preserves star projections. -/
theorem isStarProjection_unitaryStarConj [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) {T : H →L[ℂ] H}
    (hT : IsStarProjection T) :
    IsStarProjection (unitaryStarConj U T) := by
  refine ⟨?_, ?_⟩
  · change unitaryStarConj U T * unitaryStarConj U T = unitaryStarConj U T
    rw [← unitaryStarConj_mul, hT.isIdempotentElem.eq]
  · change star (unitaryStarConj U T) = unitaryStarConj U T
    rw [star_unitaryStarConj, hT.isSelfAdjoint.star_eq]

/-- An operator is a star projection iff its unitary conjugate is a star projection. -/
theorem isStarProjection_unitaryStarConj_iff [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) :
    IsStarProjection (unitaryStarConj U T) ↔ IsStarProjection T :=
  ⟨fun h ↦ by simpa using isStarProjection_unitaryStarConj U.symm h,
    isStarProjection_unitaryStarConj U⟩

/-- Unitary conjugation preserves invertibility. -/
theorem isUnit_unitaryStarConj_iff (U : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) :
    IsUnit (unitaryStarConj U T) ↔ IsUnit T :=
  MulEquiv.isUnit_map (unitaryStarConjAlgEquiv U).toMulEquiv

/-- Unitary conjugation preserves the joint spectrum of any finite operator tuple. -/
theorem jointSpectrum_unitaryStarConj {ι : Type*} [Fintype ι] (U : H ≃ₗᵢ[ℂ] H)
    (A : ι → H →L[ℂ] H) :
    Algebra.jointSpectrum ℂ (fun i ↦ unitaryStarConj U (A i)) = Algebra.jointSpectrum ℂ A :=
  Algebra.jointSpectrum_map_algEquiv ℂ (unitaryStarConjAlgEquiv U) A

/-- The range of `U^* T U` is the image of `T.range` under `U^*`. -/
theorem range_unitaryStarConj (U : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) :
    (unitaryStarConj U T).range = T.range.map U.symm.toLinearMap := by
  ext x
  simp only [LinearMap.mem_range, coe_coe, Submodule.mem_map]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨T (U y), ⟨U y, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨U.symm z, by simp⟩

/-- Antiunitary conjugation `T ↦ U^* T U` on `H →L[ℂ] H` induced by `U : H ≃ₗᵢ⋆[ℂ] H`. -/
@[expose] noncomputable def antiunitaryConj (U : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  U.symm.toLinearIsometry.toContinuousLinearMap.comp
    (T.comp U.toLinearIsometry.toContinuousLinearMap)

/-- Definitional unfolding of `ContinuousLinearMap.antiunitaryConj`. -/
theorem antiunitaryConj_def (U : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    antiunitaryConj U T = U.symm.toLinearIsometry.toContinuousLinearMap.comp
      (T.comp U.toLinearIsometry.toContinuousLinearMap) :=
  rfl

@[simp, grind =]
theorem antiunitaryConj_apply (U : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) (x : H) :
    antiunitaryConj U T x = U.symm (T (U x)) :=
  rfl

@[simp]
theorem antiunitaryConj_zero (U : H ≃ₗᵢ⋆[ℂ] H) :
    antiunitaryConj U 0 = 0 := by
  ext x; simp

@[simp]
theorem antiunitaryConj_one (U : H ≃ₗᵢ⋆[ℂ] H) :
    antiunitaryConj U 1 = 1 := by
  ext x; simp

@[simp]
theorem antiunitaryConj_add (U : H ≃ₗᵢ⋆[ℂ] H) (S T : H →L[ℂ] H) :
    antiunitaryConj U (S + T) = antiunitaryConj U S + antiunitaryConj U T := by
  ext x; simp

@[simp]
theorem antiunitaryConj_sub (U : H ≃ₗᵢ⋆[ℂ] H) (S T : H →L[ℂ] H) :
    antiunitaryConj U (S - T) = antiunitaryConj U S - antiunitaryConj U T := by
  ext x; simp

@[simp]
theorem antiunitaryConj_mul (U : H ≃ₗᵢ⋆[ℂ] H) (S T : H →L[ℂ] H) :
    antiunitaryConj U (S * T) = antiunitaryConj U S * antiunitaryConj U T := by
  ext x; simp [mul_apply_eq_comp]

@[simp]
theorem antiunitaryConj_smul (U : H ≃ₗᵢ⋆[ℂ] H) (c : ℂ) (T : H →L[ℂ] H) :
    antiunitaryConj U (c • T) = star c • antiunitaryConj U T := by
  ext x
  simp [map_smulₛₗ]

@[simp]
theorem antiunitaryConj_symm_antiunitaryConj (U : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    antiunitaryConj U.symm (antiunitaryConj U T) = T := by
  ext x; simp

@[simp]
theorem antiunitaryConj_antiunitaryConj_symm (U : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    antiunitaryConj U (antiunitaryConj U.symm T) = T := by
  ext x; simp

/-- Antiunitary conjugation `T ↦ U^* T U` packaged as a ring equivalence of `H →L[ℂ] H`. -/
@[expose] noncomputable def antiunitaryConjRingEquiv (U : H ≃ₗᵢ⋆[ℂ] H) :
    (H →L[ℂ] H) ≃+* (H →L[ℂ] H) where
  toFun := antiunitaryConj U
  invFun := antiunitaryConj U.symm
  left_inv := antiunitaryConj_symm_antiunitaryConj U
  right_inv := antiunitaryConj_antiunitaryConj_symm U
  map_mul' := antiunitaryConj_mul U
  map_add' := antiunitaryConj_add U

@[simp]
theorem antiunitaryConjRingEquiv_apply (U : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    antiunitaryConjRingEquiv U T = antiunitaryConj U T :=
  rfl

@[simp]
theorem antiunitaryConjRingEquiv_symm_apply (U : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    (antiunitaryConjRingEquiv U).symm T = antiunitaryConj U.symm T :=
  rfl

/-- Antiunitary conjugation commutes with the Hilbert-space adjoint. -/
@[simp]
theorem star_antiunitaryConj [CompleteSpace H] (U : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    star (antiunitaryConj U T) = antiunitaryConj U (star T) := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [star_eq_adjoint, adjoint_inner_right, antiunitaryConj_apply, antiunitaryConj_apply]
  calc
    ⟪U.symm (T (U x)), y⟫_ℂ = star ⟪T (U x), U y⟫_ℂ := by
      conv_lhs => rw [← U.symm_apply_apply y]
      exact antiunitary_inner_map_map U.symm _ _
    _ = ⟪(star T) (U y), U x⟫_ℂ := by
      rw [← starRingEnd_apply, inner_conj_symm, star_eq_adjoint, adjoint_inner_left]
    _ = star ⟪U.symm ((star T) (U y)), U.symm (U x)⟫_ℂ := by
      rw [← star_star ⟪(star T) (U y), U x⟫_ℂ]
      exact congrArg star (antiunitary_inner_map_map U.symm _ _).symm
    _ = ⟪x, U.symm ((star T) (U y))⟫_ℂ := by
      rw [U.symm_apply_apply, ← starRingEnd_apply, inner_conj_symm]

/-- Antiunitary conjugation preserves star projections. -/
theorem isStarProjection_antiunitaryConj [CompleteSpace H] (U : H ≃ₗᵢ⋆[ℂ] H) {T : H →L[ℂ] H}
    (hT : IsStarProjection T) :
    IsStarProjection (antiunitaryConj U T) := by
  refine ⟨?_, ?_⟩
  · change antiunitaryConj U T * antiunitaryConj U T = antiunitaryConj U T
    rw [← antiunitaryConj_mul, hT.isIdempotentElem.eq]
  · change star (antiunitaryConj U T) = antiunitaryConj U T
    rw [star_antiunitaryConj, hT.isSelfAdjoint.star_eq]

/-- An operator is a star projection iff its antiunitary conjugate is a star projection. -/
theorem isStarProjection_antiunitaryConj_iff [CompleteSpace H] (U : H ≃ₗᵢ⋆[ℂ] H)
    (T : H →L[ℂ] H) :
    IsStarProjection (antiunitaryConj U T) ↔ IsStarProjection T :=
  ⟨fun h ↦ by simpa using isStarProjection_antiunitaryConj U.symm h,
    isStarProjection_antiunitaryConj U⟩

/-- Antiunitary conjugation preserves invertibility. -/
theorem isUnit_antiunitaryConj_iff (U : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    IsUnit (antiunitaryConj U T) ↔ IsUnit T :=
  MulEquiv.isUnit_map (antiunitaryConjRingEquiv U).toMulEquiv

/-- Antiunitary conjugation transforms the joint spectrum by coordinatewise complex
conjugation. -/
theorem mem_jointSpectrum_antiunitaryConj {ι : Type*} [Fintype ι] (U : H ≃ₗᵢ⋆[ℂ] H)
    (A : ι → H →L[ℂ] H) (c : ι → ℂ) :
    c ∈ Algebra.jointSpectrum ℂ (fun i ↦ antiunitaryConj U (A i)) ↔
      (fun i ↦ star (c i)) ∈ Algebra.jointSpectrum ℂ A := by
  let σ : ℂ ≃+* ℂ :=
    { toFun := starRingEnd ℂ
      invFun := starRingEnd ℂ
      left_inv := star_star
      right_inv := star_star
      map_mul' := map_mul (starRingEnd ℂ)
      map_add' := map_add (starRingEnd ℂ) }
  exact Algebra.mem_jointSpectrum_map_ringEquiv_semilinear ℂ σ (antiunitaryConjRingEquiv U)
    (fun r x ↦ antiunitaryConj_smul U r x) A c

/-- Antiunitary conjugation preserves the joint spectrum of any finite tuple of self-adjoint
operators. -/
theorem jointSpectrum_antiunitaryConj_of_isSelfAdjoint [CompleteSpace H] {ι : Type*} [Fintype ι]
    (U : H ≃ₗᵢ⋆[ℂ] H) {A : ι → H →L[ℂ] H} (hA : ∀ i, IsSelfAdjoint (A i)) :
    Algebra.jointSpectrum ℂ (fun i ↦ antiunitaryConj U (A i)) = Algebra.jointSpectrum ℂ A := by
  ext c
  rw [mem_jointSpectrum_antiunitaryConj, Algebra.mem_jointSpectrum_conj_iff_of_isSelfAdjoint ℂ hA]

/-- The range of `U^* T U` for an antiunitary `U` is the image of `T.range` under `U^*`. -/
theorem range_antiunitaryConj (U : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    (antiunitaryConj U T).range = T.range.map U.symm.toLinearMap := by
  ext x
  simp only [LinearMap.mem_range, coe_coe, Submodule.mem_map]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨T (U y), ⟨U y, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨U.symm z, by simp⟩

end Conjugation

end ContinuousLinearMap
