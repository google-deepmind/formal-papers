module

public import PaperLib.Analysis.CStarAlgebra.ProjectionSpan
public import PaperLib.Analysis.VonNeumannAlgebra.TracialSubadditivity
public import PaperLib.RingTheory.TwoSidedIdeal.Martindale

/-!
# Type I₁ Central Summands, Factor Primality, and Real Rank Zero

This module develops three fundamental structural properties of concrete von Neumann algebras
`M : VonNeumannAlgebra H` on a complex Hilbert space `H`:

1. **Real rank zero** (`VonNeumannAlgebra.hasRealRankZero`): every concrete von Neumann algebra
   `M` has Brown–Pedersen real rank zero (`CStarAlgebra.HasRealRankZero M`), proved via the
   Borel functional calculus (`ContinuousLinearMap.borelCalculus`) by truncating small spectral
   values to `ε / 3`. Consequently, self-adjoint elements of `M` lie in the norm closure of the
   real span of $*$-projections (`VonNeumannAlgebra.mem_closure_realSpan_isStarProjection`).
2. **Factor primality** (`VonNeumannAlgebra.isPrimeRing_of_isFactor`): on a nontrivial Hilbert
   space `H`, every factor `M` (`M.center = ⊥`) is a prime ring (`IsPrimeRing M`), proved via the
   orthogonal projection `c(b)` onto the central-orbit subspace
   $K(b) = \overline{\mathrm{span}_{\mathbb{C}}\{r(b v) : r \in M,\, v \in H\}}$.
3. **Peirce nondegeneracy and Martindale additivity without Type $\mathrm{I}_1$ central summands**
   (`VonNeumannAlgebra.HasTypeIOneCentralSummand`,
   `VonNeumannAlgebra.exists_proj_peirce_nondegenerate_of_not_hasTypeIOneCentralSummand`,
   `VonNeumannAlgebra.map_add_of_bijective_mul_of_not_hasTypeIOneCentralSummand`,
   `VonNeumannAlgebra.ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand`): whenever `M` has no
   nonzero central abelian projection, Zorn's lemma and polar decomposition produce a
   $*$-projection `e : M` whose left and right Peirce corners are nondegenerate, so every
   multiplicative bijection out of `M` onto an associative ring is additive.

Positive and sharpness witnesses on `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))` and
`VonNeumannAlgebra.diagVonNeumannAlgebra` confirm both the prime factor case and the necessity of
omitting Type $\mathrm{I}_1$ central summands.

## Main declarations

* `VonNeumannAlgebra.HasTypeIOneCentralSummand`,
  `VonNeumannAlgebra.hasTypeIOneCentralSummand_def`,
  `VonNeumannAlgebra.hasTypeIOneCentralSummand_iff`.
* `VonNeumannAlgebra.hasRealRankZero`,
  `VonNeumannAlgebra.mem_closure_realSpan_isStarProjection`.
* `VonNeumannAlgebra.isPrimeRing_of_isFactor`.
* `VonNeumannAlgebra.exists_proj_peirce_nondegenerate_of_not_hasTypeIOneCentralSummand`,
  `VonNeumannAlgebra.map_add_of_bijective_mul_of_not_hasTypeIOneCentralSummand`,
  `VonNeumannAlgebra.ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand`,
  `VonNeumannAlgebra.ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand_def`,
  `VonNeumannAlgebra.ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand_apply`,
  `VonNeumannAlgebra.ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand_symm_apply_apply`,
  `VonNeumannAlgebra.apply_ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand_symm_apply`.
* `VonNeumannAlgebra.isPrimeRing_top_euclideanSpace_two`,
  `VonNeumannAlgebra.not_hasTypeIOneCentralSummand_top_euclideanSpace_two`,
  `VonNeumannAlgebra.map_add_of_bijective_mul_top_euclideanSpace_two`,
  `VonNeumannAlgebra.hasTypeIOneCentralSummand_diagVonNeumannAlgebra`,
  `VonNeumannAlgebra.diagScaleNormMap`, `VonNeumannAlgebra.diagScaleNormMap_def`,
  `VonNeumannAlgebra.diagScaleNormMap_apply`,
  `VonNeumannAlgebra.not_map_add_diagScaleNormMap`.

## References

* Yongqi Fan, Xiaofei Qi, Jinchuan Hou, *Algebraic Maximal Numerical Range and its preservers of
  Triple Products on $C^*$-Algebras*, arXiv:2607.12623 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace
open TauCeti

namespace VonNeumannAlgebra

/-! ### Section 1: Type I₁ Central Summands -/

section TypeIOneSummand

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A concrete von Neumann algebra `M : VonNeumannAlgebra H` has a **Type $\mathrm{I}_1$ central
summand** if there exists a nonzero central $*$-projection `z : M` that is abelian in `M`. -/
def HasTypeIOneCentralSummand (M : VonNeumannAlgebra H) : Prop :=
  ∃ z : M, z ≠ 0 ∧ StarProjection.IsCentralStarProjection z ∧ StarProjection.IsAbelianProjection z

/-- Definitional unfolding of `VonNeumannAlgebra.HasTypeIOneCentralSummand`. -/
lemma hasTypeIOneCentralSummand_def (M : VonNeumannAlgebra H) :
    M.HasTypeIOneCentralSummand =
      (∃ z : M, z ≠ 0 ∧ StarProjection.IsCentralStarProjection z ∧
        StarProjection.IsAbelianProjection z) := rfl

/-- Characterization of `VonNeumannAlgebra.HasTypeIOneCentralSummand`. -/
@[simp, grind =]
lemma hasTypeIOneCentralSummand_iff {M : VonNeumannAlgebra H} :
    M.HasTypeIOneCentralSummand ↔
      ∃ z : M, z ≠ 0 ∧ StarProjection.IsCentralStarProjection z ∧
        StarProjection.IsAbelianProjection z := Iff.rfl

end TypeIOneSummand

/-! ### Section 2: Real Rank Zero and Projection-Span Density -/

section RealRankZero

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma borelCalculus_mem {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} [IsStarNormal a]
    (haM : a ∈ M) (f : BoundedBorelFunction (spectrum ℂ a)) : a.borelCalculus f ∈ M := by
  rw [← M.commutant_commutant, mem_commutant_iff]; intro y hy
  exact ((a.forall_commute_borelCalculus_iff y).mpr (mem_commutant_iff.mp hy a haM).symm f).eq

/-- Every concrete von Neumann algebra `M : VonNeumannAlgebra H` has real rank zero. -/
theorem hasRealRankZero (M : VonNeumannAlgebra H) : CStarAlgebra.HasRealRankZero M := by
  rw [CStarAlgebra.hasRealRankZero_iff_unital]
  intro x hx ε hε
  obtain hH | hH := subsingleton_or_nontrivial H
  · have : Subsingleton M := ⟨fun u v ↦ Subtype.ext (Subsingleton.elim u.val v.val)⟩
    exact ⟨1, .one _, isUnit_one, by simpa [Subsingleton.elim (1 : M) x] using hε⟩
  let _ : NormOneClass (H →L[ℂ] H) := ContinuousLinearMap.normOneClass
  let a : H →L[ℂ] H := x
  have ha : IsSelfAdjoint a := congrArg Subtype.val hx.star_eq
  let _ : IsStarNormal a := ha.isStarNormal
  have hsr : SpectrumRestricts a Complex.reCLM := ha.spectrumRestricts
  have hreal : ∀ z : spectrum ℂ a, ((z : ℂ).re : ℂ) = (z : ℂ) := fun z ↦ hsr.rightInvOn z.property
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  let S : Set (spectrum ℂ a) := {z : spectrum ℂ a | |(z : ℂ).re| ≤ δ}
  have hre_cont : Continuous fun z : spectrum ℂ a ↦ (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtypeVal
  have hS : MeasurableSet S :=
    (isClosed_le (continuous_abs.comp hre_cont) continuous_const).measurableSet
  let φ : ℝ → ℝ := fun t ↦ t / (max δ |t|) ^ 2
  have hφ_cont : Continuous φ :=
    continuous_id.div ((continuous_const.max continuous_abs).pow 2) fun t ↦
      pow_ne_zero 2 (lt_of_lt_of_le hδ (le_max_left δ |t|)).ne'
  let gFun : spectrum ℂ a → ℂ :=
    fun z ↦ if |(z : ℂ).re| ≤ δ then (δ : ℂ) else ((z : ℂ).re : ℂ)
  let gInvFun : spectrum ℂ a → ℂ :=
    fun z ↦ if |(z : ℂ).re| ≤ δ then ((δ⁻¹ : ℝ) : ℂ) else ((φ (z : ℂ).re : ℝ) : ℂ)
  have hg_meas : Measurable gFun :=
    Measurable.ite hS measurable_const
      (Complex.continuous_ofReal.measurable.comp hre_cont.measurable)
  have hgInv_meas : Measurable gInvFun :=
    Measurable.ite hS measurable_const
      (Complex.continuous_ofReal.measurable.comp (hφ_cont.measurable.comp hre_cont.measurable))
  have hg_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : spectrum ℂ a, ‖gFun z‖ ≤ C := by
    refine ⟨max δ ‖a‖, le_max_of_le_left hδ.le, fun z ↦ ?_⟩
    by_cases hz : |(z : ℂ).re| ≤ δ
    · simp only [gFun, hz, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      exact le_max_left _ _
    · simp only [gFun, hz, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
      exact ((Complex.abs_re_le_norm (z : ℂ)).trans (spectrum.norm_le_norm_of_mem z.property)).trans
        (le_max_right _ _)
  have hgInv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : spectrum ℂ a, ‖gInvFun z‖ ≤ C := by
    refine ⟨δ⁻¹, inv_nonneg.mpr hδ.le, fun z ↦ ?_⟩
    by_cases hz : |(z : ℂ).re| ≤ δ
    · simp only [gInvFun, hz, ↓reduceIte, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      exact le_rfl
    · simp only [gInvFun, hz, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
      set t : ℝ := (z : ℂ).re
      set m : ℝ := max δ |t|
      have hm_pos : 0 < m := lt_of_lt_of_le hδ (le_max_left δ |t|)
      have htm : |t| ≤ m := le_max_right δ |t|
      calc |φ t| = |t| / m ^ 2 := by rw [abs_div, abs_pow, abs_of_pos hm_pos]
        _ ≤ m / m ^ 2 := div_le_div_of_nonneg_right htm (sq_nonneg m)
        _ = m⁻¹ := by rw [sq, div_mul_eq_div_div, div_self hm_pos.ne', one_div]
        _ ≤ δ⁻¹ := inv_anti₀ hδ (le_max_left δ |t|)
  let g : BoundedBorelFunction (spectrum ℂ a) :=
    BoundedBorelFunction.ofFunction gFun hg_meas hg_bound
  let gInv : BoundedBorelFunction (spectrum ℂ a) :=
    BoundedBorelFunction.ofFunction gInvFun hgInv_meas hgInv_bound
  have hg_star : star g = g := by
    ext z
    simp only [BoundedBorelFunction.star_apply]
    dsimp only [g]
    rw [BoundedBorelFunction.ofFunction_apply]
    by_cases hz : |(z : ℂ).re| ≤ δ <;> simp [gFun, hz]
  have hggInv : g * gInv = 1 := by
    ext z
    simp only [mul_apply, one_apply]
    dsimp only [g, gInv]
    rw [BoundedBorelFunction.ofFunction_apply, BoundedBorelFunction.ofFunction_apply]
    by_cases hz : |(z : ℂ).re| ≤ δ
    · simp only [gFun, gInvFun, hz, ↓reduceIte, ← Complex.ofReal_mul]
      rw [mul_inv_cancel₀ hδ.ne', Complex.ofReal_one]
    · simp only [gFun, gInvFun, hz, ↓reduceIte, ← Complex.ofReal_mul]
      have hgt : δ < |(z : ℂ).re| := lt_of_not_ge hz
      have hne : (z : ℂ).re ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hgt; linarith
      have hmax : max δ |(z : ℂ).re| = |(z : ℂ).re| := max_eq_right hgt.le
      dsimp only [φ]
      rw [hmax, sq_abs]
      have hreal_prod : (z : ℂ).re * ((z : ℂ).re / (z : ℂ).re ^ 2) = 1 := by
        field_simp [hne]
      rw [hreal_prod, Complex.ofReal_one]
  have hgInv_g : gInv * g = 1 := by rw [mul_comm, hggInv]
  let b : M := ⟨a.borelCalculus g, borelCalculus_mem x.property g⟩
  let bInv : M := ⟨a.borelCalculus gInv, borelCalculus_mem x.property gInv⟩
  have hb_sa : IsSelfAdjoint b := by
    apply Subtype.ext
    change star (a.borelCalculus g) = a.borelCalculus g
    rw [← map_star, hg_star]
  have hb_unit : IsUnit b :=
    ⟨⟨b, bInv,
      Subtype.ext (by
        change a.borelCalculus g * a.borelCalculus gInv = 1
        rw [← map_mul, hggInv, map_one]),
      Subtype.ext (by
        change a.borelCalculus gInv * a.borelCalculus g = 1
        rw [← map_mul, hgInv_g, map_one])⟩, rfl⟩
  have hdiff_bound : ∀ z : spectrum ℂ a, ‖(g - a.spectrumId) z‖ ≤ 2 * δ := fun z ↦ by
    rw [sub_apply, BoundedBorelFunction.ofFunction_apply,
      ContinuousLinearMap.spectrumId_apply, ← hreal z]
    by_cases hz : |(z : ℂ).re| ≤ δ
    · simp only [gFun, hz, ↓reduceIte, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by rw [abs_of_pos hδ]; linarith)
    · simp only [gFun, hz, ↓reduceIte, sub_self, norm_zero]
      positivity
  have hnorm_diff : ‖b - x‖ ≤ 2 * δ := by
    have hcalc : (b : H →L[ℂ] H) - a = a.borelCalculus (g - a.spectrumId) := by
      rw [map_sub, a.borelCalculus_spectrumId]
    change ‖(b : H →L[ℂ] H) - a‖ ≤ 2 * δ
    rw [hcalc]
    exact a.norm_borelCalculus_le (by positivity) hdiff_bound
  exact ⟨b, hb_sa, hb_unit, hnorm_diff.trans_lt (by dsimp only [δ]; linarith)⟩

/-- Every self-adjoint element of a concrete von Neumann algebra `M : VonNeumannAlgebra H`
belongs to the norm closure of the real linear span of $*$-projections in `M`. -/
theorem mem_closure_realSpan_isStarProjection (M : VonNeumannAlgebra H)
    {a : M} (ha : IsSelfAdjoint a) :
    a ∈ closure ((Submodule.span ℝ {p : M | IsStarProjection p} : Submodule ℝ M) : Set M) :=
  (hasRealRankZero M).mem_closure_realSpan_isStarProjection ha

end RealRankZero

/-! ### Section 3: Central-Orbit Projections and Factor Primality -/

section CentralOrbitAndFactorPrime

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def centralOrbitSubspace (M : VonNeumannAlgebra H) (b : H →L[ℂ] H) :
    Submodule ℂ H :=
  (Submodule.span ℂ {w : H | ∃ r ∈ M, ∃ v : H, r (b v) = w}).topologicalClosure

private instance instHasOrthogonalProjectionCentralOrbitSubspace
    (M : VonNeumannAlgebra H) (b : H →L[ℂ] H) :
    (centralOrbitSubspace M b).HasOrthogonalProjection :=
  have : CompleteSpace (centralOrbitSubspace M b) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  inferInstance

private lemma apply_mul_mem_centralOrbitSubspace {M : VonNeumannAlgebra H} {b r : H →L[ℂ] H}
    (hr : r ∈ M) (v : H) : r (b v) ∈ centralOrbitSubspace M b :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨r, hr, v, rfl⟩)

private lemma apply_mem_centralOrbitSubspace (M : VonNeumannAlgebra H) (b : H →L[ℂ] H) (v : H) :
    b v ∈ centralOrbitSubspace M b := by
  simpa using apply_mul_mem_centralOrbitSubspace (one_mem M) v

private lemma commute_starProjection_of_invariant {U : Submodule ℂ H}
    [U.HasOrthogonalProjection] {y : H →L[ℂ] H}
    (hy : ∀ u ∈ U, y u ∈ U) (hsy : ∀ u ∈ U, (star y) u ∈ U) :
    y * U.starProjection = U.starProjection * y := by
  ext x
  change y (U.starProjection x) = U.starProjection (y x)
  have h1 : U.starProjection (y (U.starProjection x)) = y (U.starProjection x) :=
    U.starProjection_eq_self_iff.mpr (hy _ (U.starProjection_apply_mem x))
  have h2 : U.starProjection (y (x - U.starProjection x)) = 0 := by
    rw [U.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    intro u hu
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    exact (Submodule.mem_orthogonal U _).mp (U.sub_starProjection_mem_orthogonal x) _ (hsy u hu)
  have hsplit : y x = y (U.starProjection x) + y (x - U.starProjection x) := by
    rw [← map_add, add_sub_cancel]
  rw [hsplit, map_add, h1, h2, add_zero]

private lemma inv_centralOrbitSubspace_of_mem (M : VonNeumannAlgebra H) (b : H →L[ℂ] H)
    {t : H →L[ℂ] H} (ht : t ∈ M) :
    ∀ u ∈ centralOrbitSubspace M b, t u ∈ centralOrbitSubspace M b := by
  have hle : centralOrbitSubspace M b ≤ (centralOrbitSubspace M b).comap t.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage t.continuous)
    rintro _ ⟨r, hr, v, rfl⟩
    change t (r (b v)) ∈ centralOrbitSubspace M b
    rw [← mul_apply_eq_comp]
    exact apply_mul_mem_centralOrbitSubspace (mul_mem ht hr) v
  exact fun u hu ↦ hle hu

private lemma starProjection_centralOrbitSubspace_mem_commutant
    (M : VonNeumannAlgebra H) (b : H →L[ℂ] H) :
    (centralOrbitSubspace M b).starProjection ∈ M.commutant := by
  rw [mem_commutant_iff]; intro t ht
  exact commute_starProjection_of_invariant
    (inv_centralOrbitSubspace_of_mem M b ht)
    (inv_centralOrbitSubspace_of_mem M b (star_mem ht))

private lemma inv_centralOrbitSubspace_of_mem_commutant (M : VonNeumannAlgebra H)
    {b : H →L[ℂ] H} (hb : b ∈ M) {y : H →L[ℂ] H} (hy : y ∈ M.commutant) :
    ∀ u ∈ centralOrbitSubspace M b, y u ∈ centralOrbitSubspace M b := by
  have hle : centralOrbitSubspace M b ≤ (centralOrbitSubspace M b).comap y.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage y.continuous)
    rintro _ ⟨r, hr, v, rfl⟩
    change y (r (b v)) ∈ centralOrbitSubspace M b
    have hyr : y * r = r * y := (mem_commutant_iff.mp hy r hr).symm
    have hyb : y * b = b * y := (mem_commutant_iff.mp hy b hb).symm
    have hact : y (r (b v)) = r (b (y v)) := by
      calc y (r (b v)) = (y * r) (b v) := (mul_apply_eq_comp y r (b v)).symm
        _ = (r * y) (b v) := by rw [hyr]
        _ = r (y (b v)) := mul_apply_eq_comp r y (b v)
        _ = r ((y * b) v) := by rw [mul_apply_eq_comp y b v]
        _ = r ((b * y) v) := by rw [hyb]
        _ = r (b (y v)) := by rw [mul_apply_eq_comp b y v]
    rw [hact]
    exact apply_mul_mem_centralOrbitSubspace hr (y v)
  exact fun u hu ↦ hle hu

private lemma starProjection_centralOrbitSubspace_mem
    (M : VonNeumannAlgebra H) {b : H →L[ℂ] H} (hb : b ∈ M) :
    (centralOrbitSubspace M b).starProjection ∈ M := by
  nth_rw 1 [← M.commutant_commutant]
  rw [mem_commutant_iff]; intro y hy
  exact commute_starProjection_of_invariant
    (inv_centralOrbitSubspace_of_mem_commutant M hb hy)
    (inv_centralOrbitSubspace_of_mem_commutant M hb (star_mem hy))

private noncomputable def centralCarrierProj (M : VonNeumannAlgebra H) {b : H →L[ℂ] H}
    (hb : b ∈ M) : M :=
  ⟨(centralOrbitSubspace M b).starProjection, starProjection_centralOrbitSubspace_mem M hb⟩

private lemma centralCarrierProj_mem_center (M : VonNeumannAlgebra H) {b : H →L[ℂ] H}
    (hb : b ∈ M) : (centralCarrierProj M hb : H →L[ℂ] H) ∈ M.center :=
  mem_center_iff.mpr
    ⟨(centralCarrierProj M hb).property, starProjection_centralOrbitSubspace_mem_commutant M b⟩

private lemma isCentralStarProjection_centralCarrierProj (M : VonNeumannAlgebra H)
    {b : H →L[ℂ] H} (hb : b ∈ M) :
    StarProjection.IsCentralStarProjection (centralCarrierProj M hb) := by
  refine ⟨⟨Subtype.ext isStarProjection_starProjection.isIdempotentElem.eq,
      Subtype.ext isStarProjection_starProjection.isSelfAdjoint.star_eq⟩, fun x ↦ Subtype.ext ?_⟩
  exact mem_commutant_iff.mp (starProjection_centralOrbitSubspace_mem_commutant M b) (x : H →L[ℂ] H)
    x.property

private lemma centralCarrierProj_mul_self (M : VonNeumannAlgebra H) {b : H →L[ℂ] H}
    (hb : b ∈ M) : centralCarrierProj M hb * ⟨b, hb⟩ = ⟨b, hb⟩ := by
  apply Subtype.ext; ext v
  change (centralOrbitSubspace M b).starProjection (b v) = b v
  exact Submodule.starProjection_eq_self_iff.mpr (apply_mem_centralOrbitSubspace M b v)

private lemma forall_mul_mul_eq_zero_iff_mul_centralCarrierProj (M : VonNeumannAlgebra H)
    {b : H →L[ℂ] H} (hb : b ∈ M) (x : M) :
    (∀ r : M, x * r * ⟨b, hb⟩ = 0) ↔ x * centralCarrierProj M hb = 0 := by
  set c := centralCarrierProj M hb
  have hc_central := isCentralStarProjection_centralCarrierProj M hb
  refine ⟨fun h ↦ ?_, fun hx r ↦ ?_⟩
  · apply Subtype.ext; ext w
    have hker : centralOrbitSubspace M b ≤ LinearMap.ker ((x : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (x : H →L[ℂ] H).isClosed_ker
      rintro _ ⟨r, hr, v, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      have h0 := DFunLike.congr_fun (congrArg Subtype.val (h ⟨r, hr⟩)) v
      simpa [mul_apply_eq_comp] using h0
    change (x : H →L[ℂ] H) ((centralOrbitSubspace M b).starProjection w) = 0
    exact LinearMap.mem_ker.mp (hker (Submodule.starProjection_apply_mem _ w))
  · calc x * r * ⟨b, hb⟩
        = x * r * (centralCarrierProj M hb * ⟨b, hb⟩) := by rw [centralCarrierProj_mul_self M hb]
      _ = x * (r * centralCarrierProj M hb) * ⟨b, hb⟩ := by simp only [mul_assoc]
      _ = (x * centralCarrierProj M hb) * r * ⟨b, hb⟩ := by
          rw [hc_central.mul_comm r]; simp only [mul_assoc]
      _ = 0 := by dsimp only [c] at hx; rw [hx, zero_mul, zero_mul]

omit [CompleteSpace H] in
private lemma starProjection_congr_eq {U V : Submodule ℂ H}
    [hU : U.HasOrthogonalProjection] [hV : V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h; exact congrArg (@Submodule.starProjection ℂ H _ _ _ U) (Subsingleton.elim hU hV)

private lemma eq_zero_or_one_of_mem_center_of_isFactor [Nontrivial H] {M : VonNeumannAlgebra H}
    (hM : M.IsFactor) {z : M} (hz_proj : IsStarProjection z)
    (hz_center : (z : H →L[ℂ] H) ∈ M.center) : z = 0 ∨ z = 1 := by
  rw [isFactor_iff.mp hM, mem_bot] at hz_center
  obtain ⟨k, hk⟩ := hz_center
  have hidem : k ^ 2 • (1 : H →L[ℂ] H) = k • (1 : H →L[ℂ] H) := by
    have hsq : (z : H →L[ℂ] H) * (z : H →L[ℂ] H) = (z : H →L[ℂ] H) :=
      congrArg Subtype.val hz_proj.isIdempotentElem.eq
    rw [← hk, Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm, mul_one, ← sq] at hsq
    exact hsq
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_eq : (k ^ 2 - k) • v = 0 := by
    have h0 := DFunLike.congr_fun hidem v
    simp only [smul_apply, one_apply_eq_self, sub_smul] at h0 ⊢
    exact sub_eq_zero.mpr h0
  rcases smul_eq_zero.mp hv_eq with hk0 | hv0
  · rcases mul_eq_zero.mp (by linear_combination hk0 : k * (k - 1) = 0) with rfl | h1
    · left; exact Subtype.ext (by simp [← hk])
    · right; have hk1 : k = 1 := eq_of_sub_eq_zero h1
      exact Subtype.ext (by simpa [hk1] using hk.symm)
  · exact absurd hv0 hv

/-- **Factor primality:** every concrete von Neumann factor `M` acting on a nontrivial complex
Hilbert space `H` is a prime ring. -/
theorem isPrimeRing_of_isFactor [Nontrivial H] {M : VonNeumannAlgebra H} (hM : M.IsFactor) :
    IsPrimeRing M := by
  have hntM : Nontrivial M := ⟨⟨1, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩
  rw [_root_.isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨hntM, fun a b hab ↦ ?_⟩
  by_cases hb0 : b = 0
  · exact Or.inr hb0
  · left
    let c := centralCarrierProj M b.property
    have hc_proj : IsStarProjection c := (isCentralStarProjection_centralCarrierProj M b.property).1
    have hc_center : (c : H →L[ℂ] H) ∈ M.center := centralCarrierProj_mem_center M b.property
    have hc1 : c = 1 := by
      rcases eq_zero_or_one_of_mem_center_of_isFactor hM hc_proj hc_center with hc0 | hc1
      · have hbc : b = 0 := by
          have hmul := centralCarrierProj_mul_self M b.property
          change c * ⟨b, b.property⟩ = ⟨b, b.property⟩ at hmul
          rw [hc0, zero_mul] at hmul
          exact hmul.symm
        exact absurd hbc hb0
      · exact hc1
    have hxc := (forall_mul_mul_eq_zero_iff_mul_centralCarrierProj M b.property a).mp hab
    change a * c = 0 at hxc
    rwa [hc1, mul_one] at hxc

end CentralOrbitAndFactorPrime

/-! ### Section 4: Peirce-Nondegenerate Projections and Martindale Additivity -/

section PeirceNondegenerateAndMartindale

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isStarProjection_coe_iff {M : VonNeumannAlgebra H} {p : M} :
    IsStarProjection (p : H →L[ℂ] H) ↔ IsStarProjection p :=
  ⟨fun ⟨hid, hsa⟩ ↦ ⟨Subtype.ext hid.eq, Subtype.ext hsa.star_eq⟩,
    fun ⟨hid, hsa⟩ ↦ ⟨congrArg Subtype.val hid.eq, congrArg Subtype.val hsa.star_eq⟩⟩

private lemma projLe_projSupFamily {M : VonNeumannAlgebra H} {ι : Type*} (q : ι → M)
    (hq : ∀ i, IsStarProjection (q i)) (j : ι) :
    StarProjection.ProjLe (q j) (projSupFamily q) := by
  rw [StarProjection.projLe_iff]; apply Subtype.ext
  have hqj := isStarProjection_coe_iff.mpr (hq j)
  obtain ⟨_, hqj_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hqj
  have hle : (q j : H →L[ℂ] H).range ≤
      (⨆ i, (q i : H →L[ℂ] H).range.topologicalClosure).topologicalClosure := by
    rw [← (ContinuousLinearMap.IsIdempotentElem.isClosed_range
      hqj.isIdempotentElem).submodule_topologicalClosure_eq]
    exact (le_iSup (fun i ↦ (q i : H →L[ℂ] H).range.topologicalClosure) j).trans
      (Submodule.le_topologicalClosure _)
  have hproj := Submodule.projLe_starProjection_iff.mpr hle
  rw [StarProjection.projLe_iff, ← hqj_eq, ← projSupFamily_def] at hproj
  exact hproj

private lemma projSupFamily_projLe {M : VonNeumannAlgebra H} {ι : Type*} {q : ι → M} {r : M}
    (hq : ∀ i, IsStarProjection (q i)) (hr : IsStarProjection r)
    (hle : ∀ i, StarProjection.ProjLe (q i) r) :
    StarProjection.ProjLe (projSupFamily q) r := by
  rw [StarProjection.projLe_iff]; apply Subtype.ext
  have hr' := isStarProjection_coe_iff.mpr hr
  obtain ⟨_, hr_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hr'
  have hsub : (⨆ i, (q i : H →L[ℂ] H).range.topologicalClosure).topologicalClosure ≤
      (r : H →L[ℂ] H).range := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_)
      (ContinuousLinearMap.IsIdempotentElem.isClosed_range hr'.isIdempotentElem)
    have hqi := isStarProjection_coe_iff.mpr (hq i)
    obtain ⟨_, hqi_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hqi
    rw [(ContinuousLinearMap.IsIdempotentElem.isClosed_range
      hqi.isIdempotentElem).submodule_topologicalClosure_eq]
    have hpi : StarProjection.ProjLe (q i : H →L[ℂ] H).range.starProjection
        (r : H →L[ℂ] H).range.starProjection := by
      rw [← hqi_eq, ← hr_eq, StarProjection.projLe_iff]
      exact congrArg Subtype.val (hle i).mul_eq
    exact Submodule.projLe_starProjection_iff.mp hpi
  have hproj := Submodule.projLe_starProjection_iff.mpr hsub
  rw [StarProjection.projLe_iff, ← hr_eq, ← projSupFamily_def] at hproj
  exact hproj

private lemma projSupFamily_mul_eq_zero {M : VonNeumannAlgebra H} {ι : Type*} {q : ι → M}
    {r : M} (hq : ∀ i, IsStarProjection (q i)) (hr : IsStarProjection r)
    (horth : ∀ i, q i * r = 0) : projSupFamily q * r = 0 := by
  have hle : StarProjection.ProjLe (projSupFamily q) (1 - r) :=
    projSupFamily_projLe hq hr.one_sub fun i ↦ by
      rw [StarProjection.projLe_iff, mul_sub, mul_one, horth i, sub_zero]
  have h1 := hle.mul_eq
  rw [mul_sub, mul_one, sub_eq_self] at h1
  exact h1

private lemma pairwise_orth_of_partialIsometry_orth {M : Type*} [NonUnitalRing M] [StarRing M]
    {S : Set M}
    (h1 : ∀ v ∈ S, IsStarPartialIsometry v ∧ (star v * v) * (v * star v) = 0)
    (h2 : S.Pairwise fun v w ↦ (star v * v + v * star v) * (star w * w + w * star w) = 0)
    {v w : S} (hvw : v ≠ w) :
    (star v.val * v.val) * (star w.val * w.val) = 0 ∧
      (v.val * star v.val) * (w.val * star w.val) = 0 ∧
      (star v.val * v.val) * (w.val * star w.val) = 0 := by
  rcases v with ⟨v, hv⟩
  rcases w with ⟨w, hw⟩
  have h0 := h2 hv hw (by rintro rfl; exact hvw rfl)
  have hv1 := (h1 v hv).1.isStarProjection_star_mul_self
  have hv2 := (h1 v hv).1.isStarProjection_mul_star_self
  have hw1 := (h1 w hw).1.isStarProjection_star_mul_self
  have hw2 := (h1 w hw).1.isStarProjection_mul_star_self
  have hle_v1 : star v * v * (star v * v + v * star v) = star v * v := by
    rw [mul_add, hv1.isIdempotentElem.eq, (h1 v hv).2, add_zero]
  have hle_v2 : v * star v * (star v * v + v * star v) = v * star v := by
    rw [mul_add, (StarProjection.mul_eq_zero_iff_of_isStarProjection hv1 hv2).mp
      (h1 v hv).2, hv2.isIdempotentElem.eq, zero_add]
  have hle_w1 : (star w * w + w * star w) * (star w * w) = star w * w := by
    rw [add_mul, hw1.isIdempotentElem.eq,
      (StarProjection.mul_eq_zero_iff_of_isStarProjection hw1 hw2).mp (h1 w hw).2, add_zero]
  have hle_w2 : (star w * w + w * star w) * (w * star w) = w * star w := by
    rw [add_mul, (h1 w hw).2, hw2.isIdempotentElem.eq, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · calc (star v * v) * (star w * w)
        = (star v * v * (star v * v + v * star v)) *
            ((star w * w + w * star w) * (star w * w)) := by rw [hle_v1, hle_w1]
      _ = star v * v * ((star v * v + v * star v) *
            (star w * w + w * star w)) * (star w * w) := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  · calc (v * star v) * (w * star w)
        = (v * star v * (star v * v + v * star v)) *
            ((star w * w + w * star w) * (w * star w)) := by rw [hle_v2, hle_w2]
      _ = v * star v * ((star v * v + v * star v) *
            (star w * w + w * star w)) * (w * star w) := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  · calc (star v * v) * (w * star w)
        = (star v * v * (star v * v + v * star v)) *
            ((star w * w + w * star w) * (w * star w)) := by rw [hle_v1, hle_w2]
      _ = star v * v * ((star v * v + v * star v) *
            (star w * w + w * star w)) * (w * star w) := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]

private lemma exists_noncomm_proj_of_nonabelian_central {M : VonNeumannAlgebra H} {z : M}
    (hz_central : StarProjection.IsCentralStarProjection z)
    (hnonab : ¬ StarProjection.IsAbelianProjection z) :
    ∃ a p₁ p₂ : M, IsStarProjection p₁ ∧ IsStarProjection p₂ ∧
      StarProjection.ProjLe p₁ z ∧ StarProjection.ProjLe p₂ z ∧
      p₁ * p₂ = 0 ∧ p₁ * a * p₂ ≠ 0 := by
  have hz_proj := hz_central.isStarProjection
  rw [StarProjection.isAbelianProjection_iff] at hnonab
  push Not at hnonab
  obtain ⟨x, y, hxy⟩ := hnonab hz_proj
  let b := z * x * z
  let a := z * y * z
  have hza : z * a = a := by
    dsimp only [a]; rw [← mul_assoc, ← mul_assoc, hz_proj.isIdempotentElem.eq]
  have haz : a * z = a := by dsimp only [a]; rw [mul_assoc, hz_proj.isIdempotentElem.eq]
  let h₁ : M := (2⁻¹ : ℂ) • (b + star b)
  let h₂ : M := (-(2⁻¹ : ℂ) * Complex.I) • (b - star b)
  have hh₁_sa : IsSelfAdjoint h₁ := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
    simp [h₁]
  have hh₂_sa : IsSelfAdjoint h₂ := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_star]
    have hsc : star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I := by simp
    rw [hsc]
    change ((2⁻¹ : ℂ) * Complex.I) • (star b - b) = (-(2⁻¹ : ℂ) * Complex.I) • (b - star b)
    rw [← neg_sub b (star b), smul_neg, ← neg_smul, neg_mul]
  have hb_decomp : b = h₁ + Complex.I • h₂ := by
    simp only [h₁, h₂, smul_smul, smul_add, smul_sub]
    have hci : Complex.I * (-2⁻¹ * Complex.I) = 2⁻¹ := by
      calc Complex.I * (-2⁻¹ * Complex.I) = -2⁻¹ * (Complex.I * Complex.I) := by ring
        _ = 2⁻¹ := by rw [Complex.I_mul_I]; ring
    rw [hci]
    have hhalf : (2⁻¹ : ℂ) • b + (2⁻¹ : ℂ) • b = b := by rw [← add_smul]; norm_num
    calc b = ((2⁻¹ : ℂ) • b + (2⁻¹ : ℂ) • b) + ((2⁻¹ : ℂ) • star b - (2⁻¹ : ℂ) • star b) := by
          rw [hhalf, sub_self, add_zero]
      _ = (2⁻¹ : ℂ) • b + (2⁻¹ : ℂ) • star b + ((2⁻¹ : ℂ) • b - (2⁻¹ : ℂ) • star b) := by abel
  have hha : ∃ h : M, IsSelfAdjoint h ∧ h * a ≠ a * h := by
    by_contra hcomm
    push Not at hcomm
    apply hxy
    calc b * a = (h₁ + Complex.I • h₂) * a := by rw [hb_decomp]
      _ = h₁ * a + Complex.I • (h₂ * a) := by rw [add_mul, smul_mul_assoc Complex.I h₂ a]
      _ = a * h₁ + Complex.I • (a * h₂) := by rw [hcomm h₁ hh₁_sa, hcomm h₂ hh₂_sa]
      _ = a * (h₁ + Complex.I • h₂) := by rw [mul_add, mul_smul_comm Complex.I a h₂]
      _ = a * b := by rw [← hb_decomp]
  obtain ⟨h, hh_sa, hh_ncomm⟩ := hha
  have hq : ∃ q : M, IsStarProjection q ∧ q * a ≠ a * q := by
    by_contra hq_all
    push Not at hq_all
    let C : Submodule ℝ M :=
      { carrier := {w : M | w * a = a * w}
        add_mem' := fun {u v} hu hv ↦ by
          simp only [Set.mem_ofPred_eq] at hu hv ⊢; rw [add_mul, mul_add, hu, hv]
        zero_mem' := by simp
        smul_mem' := fun r {u} hu ↦ by
          simp only [Set.mem_ofPred_eq] at hu ⊢; rw [smul_mul_assoc, mul_smul_comm, hu] }
    have hC_closed : IsClosed (C : Set M) :=
      isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    have hspan_le :
        ((Submodule.span ℝ {q : M | IsStarProjection q} : Submodule ℝ M) : Set M) ⊆ C := by
      intro w hw
      exact (Submodule.span_le.mpr fun q hq ↦ hq_all q hq) hw
    have hh_mem : h ∈ C := (closure_minimal hspan_le hC_closed)
      (M.mem_closure_realSpan_isStarProjection hh_sa)
    exact hh_ncomm hh_mem
  obtain ⟨q, hq_proj, hqa⟩ := hq
  let p := z * q
  have hp_proj : IsStarProjection p := hz_central.isStarProjection_mul hq_proj
  have hpz : StarProjection.ProjLe p z := by
    rw [StarProjection.projLe_iff]
    dsimp only [p]; rw [mul_assoc, hz_central.mul_comm q, ← mul_assoc, hz_proj.isIdempotentElem.eq]
  have hzp : z * p = p := (hpz.commute hp_proj hz_proj).eq.symm.trans hpz.mul_eq
  have hpa : p * a ≠ a * p := by
    have h1 : p * a = q * a := by
      dsimp only [p]; rw [← hz_central.mul_comm q, mul_assoc, hza]
    have h2 : a * p = a * q := by dsimp only [p]; rw [← mul_assoc, haz]
    rwa [h1, h2]
  have hdiff : p * a * (z - p) - (z - p) * a * p ≠ 0 := by
    have hcalc : p * a * (z - p) - (z - p) * a * p = p * a - a * p := by
      rw [mul_sub, sub_mul, sub_mul, mul_assoc p a z, haz, hza]
      abel
    rw [hcalc]
    exact sub_ne_zero.mpr hpa
  have hz_sub_p : IsStarProjection (z - p) := hpz.isStarProjection_sub hp_proj hz_proj
  have hz_sub_pz : StarProjection.ProjLe (z - p) z := by
    rw [StarProjection.projLe_iff, sub_mul, hz_proj.isIdempotentElem.eq, hpz.mul_eq]
  by_cases h1 : p * a * (z - p) ≠ 0
  · exact ⟨a, p, z - p, hp_proj, hz_sub_p, hpz, hz_sub_pz,
      by rw [mul_sub, hpz.mul_eq, hp_proj.isIdempotentElem.eq, sub_self], h1⟩
  · push Not at h1
    have h2 : (z - p) * a * p ≠ 0 := by
      intro h20; apply hdiff; rw [h1, h20, sub_zero]
    exact ⟨a, z - p, p, hz_sub_p, hp_proj, hz_sub_pz, hpz,
      by rw [sub_mul, hzp, hp_proj.isIdempotentElem.eq, sub_self], h2⟩

private lemma exists_partialIsometry_of_sandwich_ne_zero {M : VonNeumannAlgebra H} {a p₁ p₂ z : M}
    (hp₁ : IsStarProjection p₁) (hp₂ : IsStarProjection p₂)
    (hp₁z : StarProjection.ProjLe p₁ z) (hp₂z : StarProjection.ProjLe p₂ z)
    (h12 : p₁ * p₂ = 0) (hT : p₁ * a * p₂ ≠ 0) :
    ∃ v : M, v ≠ 0 ∧ IsStarPartialIsometry v ∧
      StarProjection.ProjLe (star v * v) z ∧ StarProjection.ProjLe (v * star v) z ∧
      (star v * v) * (v * star v) = 0 := by
  let T := p₁ * a * p₂
  let v : M := ⟨(T : H →L[ℂ] H).polarFactor, M.polarFactor_mem T.property⟩
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hT
    apply Subtype.ext
    have hfac : (T : H →L[ℂ] H).polarFactor = 0 := congrArg Subtype.val hv0
    have hpol := (T : H →L[ℂ] H).polarFactor_comp_modulus
    rw [hfac, ContinuousLinearMap.zero_comp] at hpol
    exact hpol.symm
  have hv_pi : IsStarPartialIsometry v := by
    rw [isStarPartialIsometry_iff]
    apply Subtype.ext
    exact (ContinuousLinearMap.isPartialIsometry_iff_isStarPartialIsometry.mp
      (T : H →L[ℂ] H).isPartialIsometry_polarFactor).mul_star_mul_self
  have hp₁v : p₁ * v = v := by
    apply Subtype.ext
    change (p₁ : H →L[ℂ] H) ∘L (T : H →L[ℂ] H).polarFactor = (T : H →L[ℂ] H).polarFactor
    refine ContinuousLinearMap.eq_polarFactor ?_ fun w hw ↦ ?_
    · rw [ContinuousLinearMap.comp_assoc, (T : H →L[ℂ] H).polarFactor_comp_modulus,
        ← ContinuousLinearMap.mul_def]
      have hmul : p₁ * T = T := by
        dsimp only [T]; simp only [← mul_assoc, hp₁.isIdempotentElem.eq]
      exact congrArg Subtype.val hmul
    · rw [ContinuousLinearMap.comp_apply, (T : H →L[ℂ] H).polarFactor_apply_of_mem_ker hw,
        map_zero]
  have hvp₂ : v * p₂ = v := by
    have hstar : p₂ * star v = star v := by
      apply Subtype.ext
      have hpadj : star (T : H →L[ℂ] H).polarFactor =
          (ContinuousLinearMap.adjoint (T : H →L[ℂ] H)).polarFactor := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.polarFactor_adjoint]
      change (p₂ : H →L[ℂ] H) * star (T : H →L[ℂ] H).polarFactor =
        star (T : H →L[ℂ] H).polarFactor
      rw [hpadj, ContinuousLinearMap.mul_def]
      refine ContinuousLinearMap.eq_polarFactor ?_ fun w hw ↦ ?_
      · rw [ContinuousLinearMap.comp_assoc,
          (ContinuousLinearMap.adjoint (T : H →L[ℂ] H)).polarFactor_comp_modulus,
          ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def]
        have hst : p₂ * star T = star T := by
          dsimp only [T]
          rw [star_mul, star_mul, hp₂.isSelfAdjoint.star_eq, hp₁.isSelfAdjoint.star_eq]
          simp only [← mul_assoc, hp₂.isIdempotentElem.eq]
        exact congrArg Subtype.val hst
      · rw [ContinuousLinearMap.comp_apply,
          (ContinuousLinearMap.adjoint (T : H →L[ℂ] H)).polarFactor_apply_of_mem_ker hw, map_zero]
    have h := congrArg star hstar
    rwa [star_mul, star_star, hp₂.isSelfAdjoint.star_eq] at h
  have hv_rng : StarProjection.ProjLe (v * star v) p₁ := by
    rw [StarProjection.projLe_iff]
    have h1 : p₁ * (v * star v) = v * star v := by rw [← mul_assoc, hp₁v]
    have h2 := congrArg star h1
    simpa [star_mul, hp₁.isSelfAdjoint.star_eq] using h2
  have hv_src : StarProjection.ProjLe (star v * v) p₂ := by
    rw [StarProjection.projLe_iff, mul_assoc, hvp₂]
  have h21 : p₂ * p₁ = 0 :=
    (StarProjection.mul_eq_zero_iff_of_isStarProjection hp₁ hp₂).mp h12
  have hv_orth : (star v * v) * (v * star v) = 0 := by
    have hp₁_rng : p₁ * (v * star v) = v * star v := by rw [← mul_assoc, hp₁v]
    calc (star v * v) * (v * star v)
        = ((star v * v) * p₂) * (p₁ * (v * star v)) := by rw [hv_src.mul_eq, hp₁_rng]
      _ = (star v * v) * (p₂ * p₁) * (v * star v) := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  exact ⟨v, hv_ne, hv_pi, hv_src.trans hp₂z, hv_rng.trans hp₁z, hv_orth⟩

private lemma centralOrbitSubspace_projSupFamily_le {M : VonNeumannAlgebra H} {ι : Type*}
    {p : ι → M} {q : M} (w : ι → M) (hw : ∀ i, w i * q * star (w i) = p i) :
    centralOrbitSubspace M (projSupFamily p : H →L[ℂ] H) ≤
      centralOrbitSubspace M (q : H →L[ℂ] H) := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨r, hr, u, rfl⟩
  let U := ⨆ i, ((p i : M) : H →L[ℂ] H).range.topologicalClosure
  have hmem : (projSupFamily p : H →L[ℂ] H) u ∈ U.topologicalClosure := by
    rw [projSupFamily_def]
    exact Submodule.starProjection_apply_mem _ u
  have hU_le : U.topologicalClosure ≤
      (centralOrbitSubspace M (q : H →L[ℂ] H)).comap (r : H →L[ℂ] H).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦
      Submodule.topologicalClosure_minimal _ ?_
        ((Submodule.isClosed_topologicalClosure _).preimage r.continuous))
      ((Submodule.isClosed_topologicalClosure _).preimage r.continuous)
    rintro _ ⟨x, rfl⟩
    change r (((p i : M) : H →L[ℂ] H) x) ∈ centralOrbitSubspace M (q : H →L[ℂ] H)
    have happly : r (((p i : M) : H →L[ℂ] H) x) =
        (r * (w i : H →L[ℂ] H)) ((q : H →L[ℂ] H) ((star (w i : H →L[ℂ] H)) x)) := by
      rw [← hw i]; simp [mul_apply_eq_comp]
    rw [happly]
    exact apply_mul_mem_centralOrbitSubspace (mul_mem hr (w i).property) _
  exact hU_le hmem

/-- **Peirce nondegeneracy without Type $\mathrm{I}_1$ central summands:** if `M` has no nonzero
central abelian projection, then there exists a $*$-projection `e : M` whose left and right Peirce
carriers are nondegenerate: `(∀ r : M, x * r * e = 0) → x = 0` and
`(∀ r : M, x * r * (1 - e) = 0) → x = 0`. -/
theorem exists_proj_peirce_nondegenerate_of_not_hasTypeIOneCentralSummand
    {M : VonNeumannAlgebra H} (hM : ¬ M.HasTypeIOneCentralSummand) :
    ∃ e : M, IsStarProjection e ∧
      (∀ x : M, (∀ r : M, x * r * e = 0) → x = 0) ∧
      (∀ x : M, (∀ r : M, x * r * (1 - e) = 0) → x = 0) := by
  let P : Set (Set M) := {S |
    (∀ v ∈ S, IsStarPartialIsometry v ∧ (star v * v) * (v * star v) = 0) ∧
    S.Pairwise fun v w ↦ (star v * v + v * star v) * (star w * w + w * star w) = 0}
  obtain ⟨S, hSmax⟩ := zorn_subset P fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun v ⟨T, hTc, hvT⟩ ↦ (hc hTc).1 v hvT,
      fun v ⟨T₁, hT₁, hv⟩ w ⟨T₂, hT₂, hw⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h hv) hw hne) (fun h ↦ (hc hT₁).2 hv (h hw) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hSP := hSmax.prop
  let e : M := projSupFamily (fun v : S ↦ star v.val * v.val)
  let f : M := projSupFamily (fun v : S ↦ v.val * star v.val)
  have he : IsStarProjection e := isStarProjection_projSupFamily _
  have hf : IsStarProjection f := isStarProjection_projSupFamily _
  have hef : e * f = 0 := by
    refine projSupFamily_mul_eq_zero (fun v : S ↦
        (hSP.1 v.val v.property).1.isStarProjection_star_mul_self)
      hf fun v ↦ (StarProjection.mul_eq_zero_iff_of_isStarProjection hf
        (hSP.1 v.val v.property).1.isStarProjection_star_mul_self).mp
        (projSupFamily_mul_eq_zero (fun w : S ↦
            (hSP.1 w.val w.property).1.isStarProjection_mul_star_self)
          (hSP.1 v.val v.property).1.isStarProjection_star_mul_self fun w ↦
            (StarProjection.mul_eq_zero_iff_of_isStarProjection
              (hSP.1 v.val v.property).1.isStarProjection_star_mul_self
              (hSP.1 w.val w.property).1.isStarProjection_mul_star_self).mp <| by
              by_cases hvw : v = w
              · subst hvw; exact (hSP.1 v.val v.property).2
              · exact (pairwise_orth_of_partialIsometry_orth hSP.1 hSP.2 hvw).2.2)
  have hf_le : StarProjection.ProjLe f (1 - e) := by
    rw [StarProjection.projLe_iff, mul_sub, mul_one,
      (StarProjection.mul_eq_zero_iff_of_isStarProjection he hf).mp hef, sub_zero]
  have hK_eq : centralOrbitSubspace M (e : H →L[ℂ] H) =
      centralOrbitSubspace M (f : H →L[ℂ] H) := by
    refine le_antisymm
      (centralOrbitSubspace_projSupFamily_le (fun v : S ↦ star v.val) fun v ↦ ?_)
      (centralOrbitSubspace_projSupFamily_le (fun v : S ↦ v.val) fun v ↦ ?_)
    · have hvf : f * (v.val * star v.val) = v.val * star v.val := by
        have hle := projLe_projSupFamily (fun w : S ↦ w.val * star w.val)
          (fun w ↦ (hSP.1 w.val w.property).1.isStarProjection_mul_star_self) v
        exact (hle.commute (hSP.1 v.val v.property).1.isStarProjection_mul_star_self
            hf).eq.symm.trans
          hle.mul_eq
      rw [star_star]
      calc star v.val * f * v.val
          = star v.val * (f * (v.val * star v.val * v.val)) := by
              rw [(hSP.1 v.val v.property).1.mul_star_mul_self, mul_assoc]
        _ = star v.val * ((f * (v.val * star v.val)) * v.val) := by simp only [mul_assoc]
        _ = star v.val * (v.val * star v.val * v.val) := by rw [hvf]
        _ = star v.val * v.val := by rw [(hSP.1 v.val v.property).1.mul_star_mul_self]
    · have hve : e * (star v.val * v.val) = star v.val * v.val := by
        have hle := projLe_projSupFamily (fun w : S ↦ star w.val * w.val)
          (fun w ↦ (hSP.1 w.val w.property).1.isStarProjection_star_mul_self) v
        exact (hle.commute (hSP.1 v.val v.property).1.isStarProjection_star_mul_self
            he).eq.symm.trans
          hle.mul_eq
      have hstar_pi : star v.val * v.val * star v.val = star v.val := by
        simpa [star_mul, star_star, mul_assoc] using
          congrArg star (hSP.1 v.val v.property).1.mul_star_mul_self
      calc v.val * e * star v.val
          = v.val * (e * (star v.val * v.val * star v.val)) := by rw [hstar_pi, mul_assoc]
        _ = v.val * ((e * (star v.val * v.val)) * star v.val) := by simp only [mul_assoc]
        _ = v.val * (star v.val * v.val * star v.val) := by rw [hve]
        _ = v.val * star v.val := by rw [hstar_pi]
  let ce := centralCarrierProj M e.property
  let cf := centralCarrierProj M f.property
  have hce_cf : ce = cf := Subtype.ext (starProjection_congr_eq hK_eq)
  let z : M := 1 - ce
  have hce_central := isCentralStarProjection_centralCarrierProj M e.property
  have hz_central : StarProjection.IsCentralStarProjection z :=
    ⟨hce_central.1.one_sub, fun x ↦ by
      dsimp only [z]; rw [mul_sub, sub_mul, mul_one, one_mul, hce_central.mul_comm x]⟩
  have hze : z * e = 0 := by
    dsimp only [z]; rw [sub_mul, one_mul, centralCarrierProj_mul_self M e.property, sub_self]
  have hzf : z * f = 0 := by
    dsimp only [z]; rw [hce_cf, sub_mul, one_mul, centralCarrierProj_mul_self M f.property,
        sub_self]
  have hz0 : z = 0 := by
    by_contra hz_ne
    have hnonab : ¬ StarProjection.IsAbelianProjection z := fun hab ↦
      hM ⟨z, hz_ne, hz_central, hab⟩
    obtain ⟨a, p₁, p₂, hp₁, hp₂, hp₁z, hp₂z, h12, hT⟩ :=
      exists_noncomm_proj_of_nonabelian_central hz_central hnonab
    obtain ⟨v₀, hv₀_ne, hv₀_pi, hv₀_src, hv₀_rng, hv₀_orth⟩ :=
      exists_partialIsometry_of_sandwich_ne_zero hp₁ hp₂ hp₁z hp₂z h12 hT
    have hv₀_orth_S : ∀ w ∈ S,
        (star v₀ * v₀ + v₀ * star v₀) * (star w * w + w * star w) = 0 ∧
        (star w * w + w * star w) * (star v₀ * v₀ + v₀ * star v₀) = 0 := fun w hw ↦ by
      have hw1 : StarProjection.ProjLe (star w * w) e :=
        projLe_projSupFamily (fun x : S ↦ star x.val * x.val)
          (fun x ↦ (hSP.1 x.val x.property).1.isStarProjection_star_mul_self) ⟨w, hw⟩
      have hw2 : StarProjection.ProjLe (w * star w) f :=
        projLe_projSupFamily (fun x : S ↦ x.val * star x.val)
          (fun x ↦ (hSP.1 x.val x.property).1.isStarProjection_mul_star_self) ⟨w, hw⟩
      have hez : e * z = 0 := by rw [hz_central.mul_comm e, hze]
      have hfz : f * z = 0 := by rw [hz_central.mul_comm f, hzf]
      have hwz : (star w * w + w * star w) * z = 0 := by
        rw [add_mul, ← hw1.mul_eq, mul_assoc, hez, mul_zero, ← hw2.mul_eq, mul_assoc, hfz, mul_zero,
          add_zero]
      have hzw : z * (star w * w + w * star w) = 0 := by rw [← hz_central.mul_comm _, hwz]
      have hv_z : (star v₀ * v₀ + v₀ * star v₀) * z = star v₀ * v₀ + v₀ * star v₀ := by
        rw [add_mul, hv₀_src.mul_eq, hv₀_rng.mul_eq]
      have hz_v : z * (star v₀ * v₀ + v₀ * star v₀) = star v₀ * v₀ + v₀ * star v₀ := by
        rw [mul_add, ← (hv₀_src.commute hv₀_pi.isStarProjection_star_mul_self
            hz_central.isStarProjection).eq, hv₀_src.mul_eq,
          ← (hv₀_rng.commute hv₀_pi.isStarProjection_mul_star_self
            hz_central.isStarProjection).eq, hv₀_rng.mul_eq]
      exact ⟨by rw [← hv_z, mul_assoc, hzw, mul_zero],
        by rw [← hz_v, ← mul_assoc, hwz, zero_mul]⟩
    have hv₀_not : v₀ ∉ S := fun hv₀S ↦ hv₀_ne <| by
      have hv₀_e : StarProjection.ProjLe (star v₀ * v₀) e :=
        projLe_projSupFamily (fun x : S ↦ star x.val * x.val)
          (fun x ↦ (hSP.1 x.val x.property).1.isStarProjection_star_mul_self) ⟨v₀, hv₀S⟩
      have hzv_src : z * (star v₀ * v₀) = 0 := by
        calc z * (star v₀ * v₀) = (star v₀ * v₀) * z := (hz_central.mul_comm _).symm
          _ = ((star v₀ * v₀) * e) * z := by rw [hv₀_e.mul_eq]
          _ = (star v₀ * v₀) * (z * e) := by rw [mul_assoc, ← hz_central.mul_comm e]
          _ = 0 := by rw [hze, mul_zero]
      have hsrc0 : star v₀ * v₀ = 0 := by
        rw [← hv₀_src.mul_eq, hz_central.mul_comm (star v₀ * v₀), hzv_src]
      rw [← hv₀_pi.mul_star_mul_self, mul_assoc, hsrc0, mul_zero]
    have hins : insert v₀ S ∈ P := ⟨by
      rintro w (rfl | hw)
      · exact ⟨hv₀_pi, hv₀_orth⟩
      · exact hSP.1 w hw, by
      rintro a (rfl | ha) b (rfl | hb) hab
      · exact (hab rfl).elim
      · exact (hv₀_orth_S b hb).1
      · exact (hv₀_orth_S a ha).2
      · exact hSP.2 ha hb hab⟩
    exact hv₀_not (hSmax.mem_of_prop_insert hins)
  have hce1 : ce = 1 := by
    have : 1 - ce = 0 := hz0; exact (sub_eq_zero.mp this).symm
  have hcf1 : cf = 1 := hce_cf.symm.trans hce1
  refine ⟨e, he, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hxc := (forall_mul_mul_eq_zero_iff_mul_centralCarrierProj M e.property x).mp hx
    change x * ce = 0 at hxc
    rwa [hce1, mul_one] at hxc
  · have hxf : ∀ r : M, x * r * f = 0 := fun r ↦ by
      have hf1e : (1 - e) * f = f :=
        (hf_le.commute hf he.one_sub).eq.symm.trans hf_le.mul_eq
      calc x * r * f = x * r * ((1 - e) * f) := by rw [hf1e]
        _ = (x * r * (1 - e)) * f := by rw [← mul_assoc]
        _ = 0 := by rw [hx r, zero_mul]
    have hxc := (forall_mul_mul_eq_zero_iff_mul_centralCarrierProj M f.property x).mp hxf
    change x * cf = 0 at hxc
    rwa [hcf1, mul_one] at hxc

/-- **Automatic additivity on von Neumann algebras without Type $\mathrm{I}_1$ central
summands:** every multiplicative bijection `φ : M → S` out of a concrete von Neumann algebra `M`
lacking nonzero central abelian projections into an associative (possibly non-unital) ring `S` is
additive. -/
theorem map_add_of_bijective_mul_of_not_hasTypeIOneCentralSummand
    {S : Type*} [NonUnitalRing S] {M : VonNeumannAlgebra H}
    (hM : ¬ M.HasTypeIOneCentralSummand)
    (φ : M → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : M, φ (a * b) = φ a * φ b) (a b : M) :
    φ (a + b) = φ a + φ b := by
  obtain ⟨e, he, h1, h2⟩ := exists_proj_peirce_nondegenerate_of_not_hasTypeIOneCentralSummand hM
  exact Ring.map_add_of_bijective_mul_of_idempotent φ hφ_bij hφ_mul he.isIdempotentElem h1 h2 a b

/-- Bundled ring isomorphism `M ≃+* S` induced by a multiplicative bijection `φ : M → S` out of a
concrete von Neumann algebra `M` having no Type $\mathrm{I}_1$ central summand into a unital ring
`S`. -/
noncomputable def ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand
    {S : Type*} [Ring S] {M : VonNeumannAlgebra H}
    (hM : ¬ M.HasTypeIOneCentralSummand)
    (φ : M → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : M, φ (a * b) = φ a * φ b) : M ≃+* S :=
  { Equiv.ofBijective φ hφ_bij with
    map_mul' := hφ_mul
    map_add' := map_add_of_bijective_mul_of_not_hasTypeIOneCentralSummand hM φ hφ_bij hφ_mul }

/-- Definitional underlying equivalence of
`VonNeumannAlgebra.ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand`. -/
theorem ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand_def
    {S : Type*} [Ring S] {M : VonNeumannAlgebra H}
    (hM : ¬ M.HasTypeIOneCentralSummand)
    (φ : M → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : M, φ (a * b) = φ a * φ b) :
    (ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand hM φ hφ_bij hφ_mul).toEquiv =
      Equiv.ofBijective φ hφ_bij := rfl

/-- Evaluating `VonNeumannAlgebra.ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand` at `a`
yields `φ a`. -/
@[simp, grind =]
theorem ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand_apply
    {S : Type*} [Ring S] {M : VonNeumannAlgebra H}
    (hM : ¬ M.HasTypeIOneCentralSummand)
    (φ : M → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : M, φ (a * b) = φ a * φ b) (a : M) :
    ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand hM φ hφ_bij hφ_mul a = φ a := rfl

/-- Applying the inverse of
`VonNeumannAlgebra.ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand` to `φ a` recovers
`a`. -/
@[simp]
theorem ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand_symm_apply_apply
    {S : Type*} [Ring S] {M : VonNeumannAlgebra H}
    (hM : ¬ M.HasTypeIOneCentralSummand)
    (φ : M → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : M, φ (a * b) = φ a * φ b) (a : M) :
    (ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand hM φ hφ_bij hφ_mul).symm (φ a) = a :=
  (ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand hM φ hφ_bij hφ_mul).symm_apply_apply a

/-- Evaluating `φ` on `(ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand ...).symm b`
recovers `b`. -/
theorem apply_ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand_symm_apply
    {S : Type*} [Ring S] {M : VonNeumannAlgebra H}
    (hM : ¬ M.HasTypeIOneCentralSummand)
    (φ : M → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : M, φ (a * b) = φ a * φ b) (b : S) :
    φ ((ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand hM φ hφ_bij hφ_mul).symm b) = b :=
  (ringEquivOfBijectiveMulOfNotHasTypeIOneCentralSummand hM φ hφ_bij hφ_mul).apply_symm_apply b

end PeirceNondegenerateAndMartindale

/-! ### Section 5: Positive and Sharpness Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section ConcreteWitnesses

private instance instNontrivialEuclideanSpaceTwo : Nontrivial (EuclideanSpace ℂ (Fin 2)) :=
  ⟨⟨PiLp.single 2 (0 : Fin 2) (1 : ℂ), 0, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
    simp at h0⟩⟩

/-- Positive witness: `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))` is a prime ring. -/
theorem isPrimeRing_top_euclideanSpace_two :
    IsPrimeRing (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
  isPrimeRing_of_isFactor (isFactor_top (H := EuclideanSpace ℂ (Fin 2)))

private noncomputable def coordMatrixUnit (i j : Fin 2) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j).comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).toContinuousLinearMap).smulRight
    (PiLp.single 2 i (1 : ℂ))

@[simp]
private lemma coordMatrixUnit_apply (i j : Fin 2) (v : EuclideanSpace ℂ (Fin 2)) :
    coordMatrixUnit i j v = v j • PiLp.single 2 i (1 : ℂ) := rfl

/-- Positive witness: `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))` has no Type
$\mathrm{I}_1$ central summand. -/
theorem not_hasTypeIOneCentralSummand_top_euclideanSpace_two :
    ¬ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).HasTypeIOneCentralSummand := by
  rw [hasTypeIOneCentralSummand_iff]
  rintro ⟨z, hz0, hz_central, hz_ab⟩
  have hz_center : (z : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∈
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).center :=
    mem_center_iff.mpr ⟨mem_top, by
      rw [commutant_top, mem_bot]
      have hcomm : (z : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∈
          (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).commutant :=
        mem_commutant_iff.mpr fun g _ ↦ by
          have h := congrArg Subtype.val (hz_central.mul_comm ⟨g, mem_top⟩)
          simpa only [MulMemClass.coe_mul] using h
      rw [commutant_top] at hcomm
      exact mem_bot.mp hcomm⟩
  have hz1 : z = 1 :=
    (eq_zero_or_one_of_mem_center_of_isFactor isFactor_top hz_central.isStarProjection
      hz_center).resolve_left hz0
  let e₀₀ : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) := ⟨coordMatrixUnit 0 0, mem_top⟩
  let e₀₁ : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) := ⟨coordMatrixUnit 0 1, mem_top⟩
  have hcomm := hz_ab.corner_mul_comm e₀₀ e₀₁
  rw [hz1, one_mul, mul_one] at hcomm
  have hval := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0)
    (DFunLike.congr_fun (congrArg Subtype.val hcomm) (PiLp.single 2 1 (1 : ℂ)))
  simp [e₀₀, e₀₁, mul_apply_eq_comp] at hval

/-- Positive witness: every multiplicative bijection out of
`⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))` into an associative ring is additive. -/
theorem map_add_of_bijective_mul_top_euclideanSpace_two {S : Type*} [NonUnitalRing S]
    (φ : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) → S)
    (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))),
      φ (a * b) = φ a * φ b)
    (a b : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) :
    φ (a + b) = φ a + φ b :=
  map_add_of_bijective_mul_of_not_hasTypeIOneCentralSummand
    not_hasTypeIOneCentralSummand_top_euclideanSpace_two φ hφ_bij hφ_mul a b

/-- Sharpness witness: the commutative diagonal von Neumann algebra `diagVonNeumannAlgebra` on
`EuclideanSpace ℂ (Fin 2)` has a Type $\mathrm{I}_1$ central summand (witnessed by `1`). -/
theorem hasTypeIOneCentralSummand_diagVonNeumannAlgebra :
    diagVonNeumannAlgebra.HasTypeIOneCentralSummand := by
  refine ⟨1, ?_, StarProjection.isCentralStarProjection_one, .one _, fun x y ↦ ?_⟩
  · intro h10
    have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0)
      (DFunLike.congr_fun (congrArg Subtype.val h10) (PiLp.single 2 0 (1 : ℂ)))
    simp at h0
  · rw [one_mul, mul_one]
    apply Subtype.ext
    exact mul_comm_of_mem_diagVonNeumannAlgebra x.property y.property

private noncomputable def mulNormComplex (z : ℂ) : ℂ := z * (‖z‖ : ℂ)

private lemma mulNormComplex_mul (z w : ℂ) :
    mulNormComplex (z * w) = mulNormComplex z * mulNormComplex w := by
  simp only [mulNormComplex, norm_mul, Complex.ofReal_mul]
  ring

private lemma mulNormComplex_bijective : Function.Bijective mulNormComplex := by
  let inv : ℂ → ℂ := fun w ↦ if w = 0 then 0 else w / ((Real.sqrt ‖w‖ : ℝ) : ℂ)
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun z ↦ ?_, fun w ↦ ?_⟩
  · by_cases hz : z = 0
    · simp [mulNormComplex, inv, hz]
    · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hfz_ne : mulNormComplex z ≠ 0 :=
        mul_ne_zero hz (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')
      have hnorm_fz : ‖mulNormComplex z‖ = ‖z‖ ^ 2 := by
        simp [mulNormComplex, Complex.norm_real, sq]
      simp only [inv, hfz_ne, ↓reduceIte, hnorm_fz, Real.sqrt_sq hnorm_pos.le]
      rw [mulNormComplex]
      exact mul_div_cancel_right₀ z (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')
  · by_cases hw : w = 0
    · simp [mulNormComplex, inv, hw]
    · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hsqrt_pos : 0 < Real.sqrt ‖w‖ := Real.sqrt_pos.mpr hnorm_pos
      have hnorm_gw : ‖inv w‖ = Real.sqrt ‖w‖ := by
        simp only [inv, hw, ↓reduceIte, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hsqrt_pos.le]
        rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hnorm_pos.le]
      simp only [mulNormComplex, hnorm_gw]
      simp only [inv, hw, ↓reduceIte]
      exact div_mul_cancel₀ w (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne')

/-- Multiplicative, non-additive bijection on `diagVonNeumannAlgebra` sending
`diag(λ₀, λ₁) ↦ diag(λ₀ ‖λ₀‖, λ₁)`. -/
noncomputable def diagScaleNormMap (a : diagVonNeumannAlgebra) : diagVonNeumannAlgebra :=
  ⟨diagTwoStarAlgHom ![((a : EuclideanSpace ℂ (Fin 2) →L[ℂ]
      EuclideanSpace ℂ (Fin 2)) (PiLp.single 2 0 1) 0) *
      (‖(a : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) (PiLp.single 2 0 1) 0‖ : ℂ),
    (a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (PiLp.single 2 1 1) 1],
    ⟨_, rfl⟩⟩

/-- Definitional unfolding of `VonNeumannAlgebra.diagScaleNormMap`. -/
theorem diagScaleNormMap_def (a : diagVonNeumannAlgebra) :
    (diagScaleNormMap a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      diagTwoStarAlgHom ![((a : EuclideanSpace ℂ (Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin 2)) (PiLp.single 2 0 1) 0) *
          (‖(a : EuclideanSpace ℂ (Fin 2) →L[ℂ]
            EuclideanSpace ℂ (Fin 2)) (PiLp.single 2 0 1) 0‖ : ℂ),
        (a : EuclideanSpace ℂ (Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin 2)) (PiLp.single 2 1 1) 1] := rfl

/-- Evaluating `VonNeumannAlgebra.diagScaleNormMap` on a diagonal operator `diagTwoStarAlgHom d`. -/
@[simp, grind =]
theorem diagScaleNormMap_apply (d : Fin 2 → ℂ) (hd : diagTwoStarAlgHom d ∈ diagVonNeumannAlgebra) :
    (diagScaleNormMap ⟨diagTwoStarAlgHom d, hd⟩ :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      diagTwoStarAlgHom ![d 0 * (‖d 0‖ : ℂ), d 1] := by
  rw [diagScaleNormMap_def]
  congr 1; ext i; fin_cases i <;> simp

private lemma diagTwoStarAlgHom_eq_of_mem {a : diagVonNeumannAlgebra} :
    ∃ d : Fin 2 → ℂ, (a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      diagTwoStarAlgHom d := by
  obtain ⟨d, hd⟩ := mem_diagVonNeumannAlgebra_iff.mp a.property
  exact ⟨d, by ext v i; exact (hd v i).trans (diagTwoStarAlgHom_apply d v i).symm⟩

private lemma diagTwoStarAlgHom_injective : Function.Injective diagTwoStarAlgHom := by
  intro d₁ d₂ h; ext i
  have hi := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w i)
    (DFunLike.congr_fun h (PiLp.single 2 i (1 : ℂ)))
  simpa using hi

/-- Sharpness witness: `diagScaleNormMap` is a multiplicative bijection on
`diagVonNeumannAlgebra` that fails to be additive. -/
theorem not_map_add_diagScaleNormMap :
    Function.Bijective diagScaleNormMap ∧
      (∀ a b : diagVonNeumannAlgebra,
        diagScaleNormMap (a * b) = diagScaleNormMap a * diagScaleNormMap b) ∧
      ¬ (∀ a b : diagVonNeumannAlgebra,
        diagScaleNormMap (a + b) = diagScaleNormMap a + diagScaleNormMap b) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro a b hab
      obtain ⟨d₁, hd₁⟩ := diagTwoStarAlgHom_eq_of_mem (a := a)
      obtain ⟨d₂, hd₂⟩ := diagTwoStarAlgHom_eq_of_mem (a := b)
      have ha_eq : a = ⟨diagTwoStarAlgHom d₁, hd₁ ▸ a.property⟩ := Subtype.ext hd₁
      have hb_eq : b = ⟨diagTwoStarAlgHom d₂, hd₂ ▸ b.property⟩ := Subtype.ext hd₂
      rw [ha_eq, hb_eq] at hab ⊢
      have hval := congrArg Subtype.val hab
      rw [diagScaleNormMap_apply d₁ (hd₁ ▸ a.property), diagScaleNormMap_apply d₂
          (hd₂ ▸ b.property)] at hval
      have hvec := diagTwoStarAlgHom_injective hval
      have h0 : mulNormComplex (d₁ 0) = mulNormComplex (d₂ 0) := by
        simpa [mulNormComplex] using congrFun hvec 0
      have h1 : d₁ 1 = d₂ 1 := by simpa using congrFun hvec 1
      have hd : d₁ = d₂ := by
        ext i; fin_cases i
        · exact mulNormComplex_bijective.1 h0
        · exact h1
      exact Subtype.ext (congrArg diagTwoStarAlgHom hd)
    · intro b
      obtain ⟨d, hd⟩ := diagTwoStarAlgHom_eq_of_mem (a := b)
      obtain ⟨z₀, hz₀⟩ := mulNormComplex_bijective.2 (d 0)
      let d' : Fin 2 → ℂ := ![z₀, d 1]
      refine ⟨⟨diagTwoStarAlgHom d', ⟨d', rfl⟩⟩, Subtype.ext ?_⟩
      rw [diagScaleNormMap_apply d' ⟨d', rfl⟩, hd]
      congr 1; ext i; fin_cases i
      · simpa [d', mulNormComplex] using hz₀
      · simp [d']
  · intro a b
    obtain ⟨d₁, hd₁⟩ := diagTwoStarAlgHom_eq_of_mem (a := a)
    obtain ⟨d₂, hd₂⟩ := diagTwoStarAlgHom_eq_of_mem (a := b)
    have ha_eq : a = ⟨diagTwoStarAlgHom d₁, hd₁ ▸ a.property⟩ := Subtype.ext hd₁
    have hb_eq : b = ⟨diagTwoStarAlgHom d₂, hd₂ ▸ b.property⟩ := Subtype.ext hd₂
    have hab_val : (a * b : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
        diagTwoStarAlgHom (d₁ * d₂) := by
      rw [hd₁, hd₂, map_mul]
    have hab_eq : a * b = ⟨diagTwoStarAlgHom (d₁ * d₂), hab_val ▸ (a * b).property⟩ :=
      Subtype.ext hab_val
    apply Subtype.ext
    rw [hab_eq, diagScaleNormMap_apply (d₁ * d₂)]
    change _ = (diagScaleNormMap a).val * (diagScaleNormMap b).val
    rw [ha_eq, hb_eq, diagScaleNormMap_apply d₁ (hd₁ ▸ a.property),
      diagScaleNormMap_apply d₂ (hd₂ ▸ b.property), ← map_mul]
    congr 1; ext i; fin_cases i
    · simpa [mulNormComplex] using mulNormComplex_mul (d₁ 0) (d₂ 0)
    · simp
  · intro hadd
    have h1 := congrArg (fun x : diagVonNeumannAlgebra ↦
        (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (PiLp.single 2 0 (1 : ℂ)) 0)
      (hadd 1 1)
    change ((diagScaleNormMap (1 + 1) :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (PiLp.single 2 0 (1 : ℂ)) 0) =
      ((diagScaleNormMap 1 :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
        (diagScaleNormMap 1 :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
        (PiLp.single 2 0 (1 : ℂ)) 0 at h1
    rw [diagScaleNormMap_def, diagScaleNormMap_def] at h1
    simp only [add_apply, PiLp.add_apply, diagTwoStarAlgHom_apply, Matrix.cons_val_zero,
      PiLp.single_eq_same, mul_one] at h1
    have h11 : ((1 + 1 : diagVonNeumannAlgebra) :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (PiLp.single 2 0 (1 : ℂ)) 0 =
        2 := by
      change ((1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) + 1)
          (PiLp.single 2 0 (1 : ℂ)) 0 = 2
      simp [one_add_one_eq_two]
    have h10 : ((1 : diagVonNeumannAlgebra) :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (PiLp.single 2 0 (1 : ℂ)) 0 =
        1 := by
      change (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          (PiLp.single 2 0 (1 : ℂ)) 0 = 1
      simp
    rw [h11, h10] at h1
    norm_num at h1

end ConcreteWitnesses

end VonNeumannAlgebra
