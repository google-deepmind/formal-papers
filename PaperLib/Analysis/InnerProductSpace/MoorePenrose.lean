module

public import TauCeti.Analysis.Fredholm.Adjoint
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

/-!
# Bounded Moore–Penrose Pseudoinverses on Hilbert Spaces

Bounded Hilbert-space operator theory for finite-order linear isometries, monotone operator
kernel-range duality on real Hilbert spaces, and the bounded Moore–Penrose pseudoinverse of
closed-range operators between complete Hilbert spaces, building directly on
`TauCeti.Analysis.Fredholm.Adjoint` (`ContinuousLinearMap.orthogonalKerEquivRange`,
`ContinuousLinearMap.range_adjoint_eq_orthogonal_ker_of_isClosed_range`,
`ContinuousLinearMap.isClosed_range_adjoint_of_isClosed_range`,
`ContinuousLinearMap.isClosed_range_adjoint_iff`) and bridging to
`TauCeti.Analysis.InnerProductSpace.MoorePenrose` (`LinearMap.IsMoorePenroseInverse` and
finite-dimensional `LinearMap.moorePenroseInverse`).

## Main declarations

* Finite-order isometries: `surjective_of_pow_eq_one`, `opNorm_eq_one_of_isometry`,
  `linearIsometryEquivOfPowEqOne`, `adjoint_comp_self_eq_one_of_isometry`,
  `self_comp_adjoint_eq_one_of_isometry_of_surjective`, `adjoint_eq_pow_sub_one_of_isometry`.
* Monotone kernel-range duality: `ker_eq_ker_adjoint_of_forall_inner_nonneg`,
  `topologicalClosure_range_eq_adjoint_of_forall_inner_nonneg`.
* Bounded Moore–Penrose pseudoinverse: `moorePenrose`, `moorePenrose_def`,
  `moorePenrose_apply_mem_ker_orthogonal`, `moorePenrose_apply_of_mem_orthogonal_range`,
  `comp_moorePenrose_eq_starProjection_range`, `apply_moorePenrose_eq_starProjection`,
  `apply_moorePenrose_of_mem_range`, `moorePenrose_comp_eq_starProjection_ker_orthogonal`,
  `isMoorePenroseInverse_moorePenrose`, `eq_moorePenrose_iff_isMoorePenroseInverse`,
  `isMoorePenroseInverse_adjoint`, `moorePenrose_adjoint`, `range_moorePenrose`,
  `ker_moorePenrose`, `isClosed_range_moorePenrose`, `moorePenrose_moorePenrose`,
  `moorePenrose_eq_linearMap_moorePenroseInverse`, `preimage_singleton_eq_moorePenrose_add_ker`.
* Least-squares characterization: `norm_sub_le_iff_apply_eq_starProjection`,
  `moorePenrose_isLeastSquares`, `norm_moorePenrose_le_of_isLeastSquares`,
  `eq_moorePenrose_of_isLeastSquares_of_norm_le`, `existsUnique_minNorm_leastSquares`.
* Nontrivial witnesses on `EuclideanSpace ℝ (Fin 2)`:
  `exists_moorePenrose_projection_witness_finTwo`,
  `exists_finiteOrder_isometry_monotone_witness_finTwo`.

## References

* Fapeng Du, Yifeng Xue, *Perturbation analysis of $A_{T,S}^{(2)}$ on Hilbert spaces*,
  arXiv:1209.1767 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

/-! ### Finite-order linear isometries -/

section FiniteOrder

/-- A continuous linear endomorphism `R` satisfying `R ^ m = 1` for some `1 ≤ m` is surjective,
with right inverse `R ^ (m - 1)`. -/
theorem surjective_of_pow_eq_one {𝕜 H : Type*} [Semiring 𝕜] [AddCommMonoid H] [Module 𝕜 H]
    [TopologicalSpace H] {R : H →L[𝕜] H} {m : ℕ} (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    Function.Surjective R := by
  intro y
  refine ⟨(R ^ (m - 1)) y, ?_⟩
  change (R * R ^ (m - 1)) y = y
  rw [← pow_succ', Nat.sub_add_cancel hm, hpow, one_apply_eq_self]

/-- Any continuous linear isometry from a nontrivial normed space has operator norm `1`. -/
theorem opNorm_eq_one_of_isometry {𝕜 H₁ H₂ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁] [Nontrivial H₁]
    [SeminormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    {R : H₁ →L[𝕜] H₂} (hR : Isometry R) : ‖R‖ = 1 := by
  let f : H₁ →ₗᵢ[𝕜] H₂ :=
    { toLinearMap := R.toLinearMap
      norm_map' := fun x ↦ by simpa using hR.dist_eq x 0 }
  have hRf : f.toContinuousLinearMap = R := by
    ext x
    rfl
  rw [← hRf]
  exact f.norm_toContinuousLinearMap

/-- A continuous linear isometry `R : H →L[𝕜] H` of finite order (`R ^ m = 1`, `1 ≤ m`) defines a
linear isometric equivalence `H ≃ₗᵢ[𝕜] H` with inverse `R ^ (m - 1)`. -/
def linearIsometryEquivOfPowEqOne {𝕜 H : Type*} [Semiring 𝕜] [SeminormedAddCommGroup H]
    [Module 𝕜 H] (R : H →L[𝕜] H) (hR : Isometry R) {m : ℕ} (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    H ≃ₗᵢ[𝕜] H where
  toFun := R
  invFun := ⇑(R ^ (m - 1))
  map_add' := R.map_add
  map_smul' := R.map_smul
  left_inv x := by
    change (R ^ (m - 1) * R) x = x
    rw [← pow_succ, Nat.sub_add_cancel hm, hpow, one_apply_eq_self]
  right_inv x := by
    change (R * R ^ (m - 1)) x = x
    rw [← pow_succ', Nat.sub_add_cancel hm, hpow, one_apply_eq_self]
  norm_map' x := by simpa using hR.dist_eq x 0

@[simp, grind =]
theorem linearIsometryEquivOfPowEqOne_apply {𝕜 H : Type*} [Semiring 𝕜] [SeminormedAddCommGroup H]
    [Module 𝕜 H] (R : H →L[𝕜] H) (hR : Isometry R) {m : ℕ} (hm : 1 ≤ m) (hpow : R ^ m = 1)
    (x : H) :
    R.linearIsometryEquivOfPowEqOne hR hm hpow x = R x := rfl

@[simp, grind =]
theorem linearIsometryEquivOfPowEqOne_symm_apply {𝕜 H : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup H] [Module 𝕜 H] (R : H →L[𝕜] H) (hR : Isometry R) {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) (x : H) :
    (R.linearIsometryEquivOfPowEqOne hR hm hpow).symm x = (R ^ (m - 1)) x := rfl

end FiniteOrder

section HilbertIsometry

variable {𝕜 H H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- The adjoint of a bounded linear isometry between Hilbert spaces is a left inverse:
`R† ∘L R = 1`. -/
theorem adjoint_comp_self_eq_one_of_isometry {R : H₁ →L[𝕜] H₂} (hR : Isometry R) :
    R.adjoint ∘L R = 1 :=
  R.isometry_iff_adjoint_comp_self.mp hR

/-- The adjoint of a surjective bounded linear isometry between Hilbert spaces is also a right
inverse: `R ∘L R† = 1`. -/
theorem self_comp_adjoint_eq_one_of_isometry_of_surjective {R : H₁ →L[𝕜] H₂}
    (hR : Isometry R) (hsurj : Function.Surjective R) :
    R ∘L R.adjoint = 1 := by
  ext y
  obtain ⟨x, rfl⟩ := hsurj y
  have hleft : R.adjoint (R x) = x :=
    DFunLike.congr_fun (adjoint_comp_self_eq_one_of_isometry hR) x
  simp [hleft]

/-- The adjoint of a finite-order linear isometry `R : H →L[𝕜] H` (`R ^ m = 1`, `1 ≤ m`) on a
complete Hilbert space equals `R ^ (m - 1)`. -/
theorem adjoint_eq_pow_sub_one_of_isometry {R : H →L[𝕜] H} (hR : Isometry R)
    {m : ℕ} (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    R.adjoint = R ^ (m - 1) := by
  have he : (R.linearIsometryEquivOfPowEqOne hR hm hpow : H →L[𝕜] H) = R := by
    ext x
    rfl
  rw [← he, LinearIsometryEquiv.adjoint_eq_symm, he]
  ext x
  rfl

end HilbertIsometry

/-! ### Monotone bounded linear operator kernel-range duality -/

section MonotoneDuality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma ker_le_ker_adjoint_of_forall_inner_nonneg {M : H →L[ℝ] H}
    (hM : ∀ x : H, 0 ≤ ⟪x, M x⟫_ℝ) : M.ker ≤ M.adjoint.ker := by
  intro x hx
  rw [LinearMap.mem_ker, coe_coe] at hx ⊢
  set y : H := M.adjoint x
  have hxy : ⟪x, M y⟫_ℝ = ‖y‖ ^ 2 := by
    rw [← adjoint_inner_left, real_inner_self_eq_norm_sq]
  have hnonneg : ∀ t : ℝ, 0 ≤ t * ‖y‖ ^ 2 + t ^ 2 * ⟪y, M y⟫_ℝ := fun t ↦ by
    have ht := hM (x + t • y)
    have hMz : M (x + t • y) = t • M y := by simp [map_add, map_smul, hx]
    rw [hMz, inner_add_left, inner_smul_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hxy] at ht
    linarith [ht]
  have ha : 0 ≤ ⟪y, M y⟫_ℝ := hM y
  have hpos : 0 < ⟪y, M y⟫_ℝ + 1 := by linarith
  have hspec := hnonneg (-(‖y‖ ^ 2) / (⟪y, M y⟫_ℝ + 1))
  have halg :
      (-(‖y‖ ^ 2) / (⟪y, M y⟫_ℝ + 1)) * ‖y‖ ^ 2 +
        (-(‖y‖ ^ 2) / (⟪y, M y⟫_ℝ + 1)) ^ 2 * ⟪y, M y⟫_ℝ =
      -(‖y‖ ^ 2) ^ 2 / (⟪y, M y⟫_ℝ + 1) ^ 2 := by
    have hne : ⟪y, M y⟫_ℝ + 1 ≠ 0 := hpos.ne'
    field_simp [hne]
    ring
  rw [halg] at hspec
  have hnum : (‖y‖ ^ 2) ^ 2 ≤ 0 := by
    have hsq : 0 < (⟪y, M y⟫_ℝ + 1) ^ 2 := sq_pos_of_pos hpos
    have hdiv := mul_nonneg hspec hsq.le
    rw [div_mul_cancel₀ _ hsq.ne'] at hdiv
    linarith
  have hsq0 : ‖y‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖y‖ ^ 2)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- A monotone bounded linear operator `M : H →L[ℝ] H` (`∀ x, 0 ≤ ⟪x, M x⟫_ℝ`) on a real Hilbert
space has the same kernel as its adjoint, without assuming self-adjointness. -/
theorem ker_eq_ker_adjoint_of_forall_inner_nonneg {M : H →L[ℝ] H}
    (hM : ∀ x : H, 0 ≤ ⟪x, M x⟫_ℝ) : M.ker = M.adjoint.ker := by
  refine le_antisymm (ker_le_ker_adjoint_of_forall_inner_nonneg hM) ?_
  have hMadj : ∀ x : H, 0 ≤ ⟪x, M.adjoint x⟫_ℝ := fun x ↦ by
    rw [adjoint_inner_right, real_inner_comm]
    exact hM x
  simpa only [adjoint_adjoint] using ker_le_ker_adjoint_of_forall_inner_nonneg hMadj

/-- A monotone bounded linear operator `M : H →L[ℝ] H` (`∀ x, 0 ≤ ⟪x, M x⟫_ℝ`) on a real Hilbert
space has the same closure of range as its adjoint. -/
theorem topologicalClosure_range_eq_adjoint_of_forall_inner_nonneg {M : H →L[ℝ] H}
    (hM : ∀ x : H, 0 ≤ ⟪x, M x⟫_ℝ) :
    M.range.topologicalClosure = M.adjoint.range.topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, ← Submodule.orthogonal_orthogonal_eq_closure,
    M.orthogonal_range, M.adjoint.orthogonal_range, adjoint_adjoint,
    ker_eq_ker_adjoint_of_forall_inner_nonneg hM]

end MonotoneDuality

/-! ### Bounded closed-range Moore–Penrose pseudoinverse -/

section MoorePenrose

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- The bounded **Moore–Penrose pseudoinverse** of a continuous linear operator `A : H₁ →L[𝕜] H₂`
with closed range between complete Hilbert spaces. It projects orthogonally onto `A.range`, applies
the inverse of `A.orthogonalKerEquivRange hA : A.kerᗮ ≃L[𝕜] A.range`, and embeds `A.kerᗮ` into
`H₁`. -/
noncomputable def moorePenrose (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    H₂ →L[𝕜] H₁ :=
  have : CompleteSpace A.range := hA.completeSpace_coe
  A.kerᗮ.subtypeL.comp
    ((A.orthogonalKerEquivRange hA).symm.toContinuousLinearMap.comp
      A.range.orthogonalProjectionOnto)

/-- Explicit composition formula for `ContinuousLinearMap.moorePenrose`. -/
theorem moorePenrose_def (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    [A.range.HasOrthogonalProjection] :
    A.moorePenrose hA =
      A.kerᗮ.subtypeL.comp
        ((A.orthogonalKerEquivRange hA).symm.toContinuousLinearMap.comp
          A.range.orthogonalProjectionOnto) := rfl

/-- The Moore–Penrose pseudoinverse maps every vector into `A.kerᗮ`. -/
@[simp]
theorem moorePenrose_apply_mem_ker_orthogonal (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (y : H₂) :
    A.moorePenrose hA y ∈ A.kerᗮ := by
  have : CompleteSpace A.range := hA.completeSpace_coe
  rw [moorePenrose_def]
  exact Subtype.coe_prop _

/-- The Moore–Penrose pseudoinverse vanishes on `A.rangeᗮ`. -/
theorem moorePenrose_apply_of_mem_orthogonal_range (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) {y : H₂} (hy : y ∈ A.rangeᗮ) :
    A.moorePenrose hA y = 0 := by
  have : CompleteSpace A.range := hA.completeSpace_coe
  rw [moorePenrose_def, comp_apply, comp_apply,
    A.range.orthogonalProjectionOnto_apply_of_mem_orthogonal hy, map_zero, map_zero]

/-- `A ∘L A⁺` is the orthogonal projection onto `A.range`. -/
@[simp]
theorem comp_moorePenrose_eq_starProjection_range (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) [A.range.HasOrthogonalProjection] :
    A ∘L A.moorePenrose hA = A.range.starProjection := by
  ext y
  simp only [comp_apply, moorePenrose_def, Submodule.subtypeL_apply, ContinuousLinearEquiv.coe_coe,
    orthogonalKerEquivRange_symm_apply, Submodule.coe_orthogonalProjectionOnto_apply]

/-- Pointwise form of `A ∘L A⁺ = P_{ran A}`. -/
theorem apply_moorePenrose_eq_starProjection (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) [A.range.HasOrthogonalProjection] (y : H₂) :
    A (A.moorePenrose hA y) = A.range.starProjection y :=
  DFunLike.congr_fun (A.comp_moorePenrose_eq_starProjection_range hA) y

/-- On `A.range`, `A.moorePenrose hA` is a right inverse of `A`. -/
theorem apply_moorePenrose_of_mem_range (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) {y : H₂} (hy : y ∈ A.range) :
    A (A.moorePenrose hA y) = y := by
  have : CompleteSpace A.range := hA.completeSpace_coe
  rw [apply_moorePenrose_eq_starProjection, Submodule.starProjection_eq_self_iff.mpr hy]

/-- `A⁺ ∘L A` is the orthogonal projection onto `A.kerᗮ`. -/
@[simp]
theorem moorePenrose_comp_eq_starProjection_ker_orthogonal (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) :
    A.moorePenrose hA ∘L A = A.kerᗮ.starProjection := by
  have : CompleteSpace A.range := hA.completeSpace_coe
  have hkerClosed : IsClosed (A.ker : Set H₁) := isClosed_singleton.preimage A.continuous
  have : CompleteSpace A.ker := hkerClosed.completeSpace_coe
  ext x
  rw [comp_apply, moorePenrose_def, comp_apply, comp_apply, Submodule.subtypeL_apply,
    ContinuousLinearEquiv.coe_coe]
  have hAx : A (A.kerᗮ.orthogonalProjectionOnto x : H₁) = A x := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
      map_sub]
    have hmem : A.ker.starProjection x ∈ A.ker := A.ker.starProjection_apply_mem x
    rw [LinearMap.mem_ker, coe_coe] at hmem
    rw [hmem, sub_zero]
  have hproj : A.range.orthogonalProjectionOnto (A x) =
      A.orthogonalKerEquivRange hA (A.kerᗮ.orthogonalProjectionOnto x) := by
    have hxA : A x ∈ A.range := ⟨x, rfl⟩
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      A.range.starProjection_eq_self_iff.mpr hxA,
      orthogonalKerEquivRange_apply, hAx]
  rw [hproj, ContinuousLinearEquiv.symm_apply_apply, Submodule.coe_orthogonalProjectionOnto_apply]

/-- The bounded Moore–Penrose pseudoinverse satisfies all four Penrose equations in
`TauCeti`'s `LinearMap.IsMoorePenroseInverse`. -/
@[simp]
theorem isMoorePenroseInverse_moorePenrose (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) :
    LinearMap.IsMoorePenroseInverse (A : H₁ →ₗ[𝕜] H₂) (A.moorePenrose hA : H₂ →ₗ[𝕜] H₁) where
  comp_comp_self := LinearMap.ext fun x ↦ by
    simpa only [LinearMap.comp_apply, coe_coe] using
      A.apply_moorePenrose_of_mem_range hA (LinearMap.mem_range_self _ x)
  comp_comp_self' := LinearMap.ext fun y ↦ by
    have hcomp := DFunLike.congr_fun
      (A.moorePenrose_comp_eq_starProjection_ker_orthogonal hA) (A.moorePenrose hA y)
    simpa only [LinearMap.comp_apply, coe_coe, comp_apply,
      Submodule.starProjection_eq_self_iff.mpr (A.moorePenrose_apply_mem_ker_orthogonal hA y)]
      using hcomp
  isSymmetric_comp := by
    have : CompleteSpace A.range := hA.completeSpace_coe
    have hcomp : (A : H₁ →ₗ[𝕜] H₂) ∘ₗ (A.moorePenrose hA : H₂ →ₗ[𝕜] H₁) =
        (A.range.starProjection : H₂ →ₗ[𝕜] H₂) := by
      exact congrArg ContinuousLinearMap.toLinearMap
        (A.comp_moorePenrose_eq_starProjection_range hA)
    rw [hcomp]
    exact A.range.starProjection_isSymmetric
  isSymmetric_comp' := by
    have hcomp : (A.moorePenrose hA : H₂ →ₗ[𝕜] H₁) ∘ₗ (A : H₁ →ₗ[𝕜] H₂) =
        (A.kerᗮ.starProjection : H₁ →ₗ[𝕜] H₁) := by
      exact congrArg ContinuousLinearMap.toLinearMap
        (A.moorePenrose_comp_eq_starProjection_ker_orthogonal hA)
    rw [hcomp]
    exact A.kerᗮ.starProjection_isSymmetric

/-- A bounded linear operator `B : H₂ →L[𝕜] H₁` satisfies the four Penrose equations for a
closed-range operator `A : H₁ →L[𝕜] H₂` if and only if `B = A.moorePenrose hA`. -/
theorem eq_moorePenrose_iff_isMoorePenroseInverse (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (B : H₂ →L[𝕜] H₁) :
    LinearMap.IsMoorePenroseInverse (A : H₁ →ₗ[𝕜] H₂) (B : H₂ →ₗ[𝕜] H₁) ↔
      B = A.moorePenrose hA :=
  ⟨fun h ↦ coe_injective (h.unique (A.isMoorePenroseInverse_moorePenrose hA)),
    fun h ↦ h ▸ A.isMoorePenroseInverse_moorePenrose hA⟩

/-- Taking Hilbert-space adjoints preserves the Moore–Penrose relation for arbitrary bounded
operators between complete Hilbert spaces. -/
theorem isMoorePenroseInverse_adjoint {A : H₁ →L[𝕜] H₂} {B : H₂ →L[𝕜] H₁}
    (h : LinearMap.IsMoorePenroseInverse (A : H₁ →ₗ[𝕜] H₂) (B : H₂ →ₗ[𝕜] H₁)) :
    LinearMap.IsMoorePenroseInverse (A.adjoint : H₂ →ₗ[𝕜] H₁) (B.adjoint : H₁ →ₗ[𝕜] H₂) := by
  have hABA : A ∘L B ∘L A = A := coe_injective h.comp_comp_self
  have hBAB : B ∘L A ∘L B = B := coe_injective h.comp_comp_self'
  have hABadj : (A ∘L B).adjoint = A ∘L B :=
    ((eq_adjoint_iff (A ∘L B) (A ∘L B)).mpr fun x y ↦ h.isSymmetric_comp x y).symm
  have hBAadj : (B ∘L A).adjoint = B ∘L A :=
    ((eq_adjoint_iff (B ∘L A) (B ∘L A)).mpr fun x y ↦ h.isSymmetric_comp' x y).symm
  have h1 : A.adjoint ∘L B.adjoint ∘L A.adjoint = A.adjoint := by
    rw [← adjoint_comp, ← adjoint_comp, comp_assoc, hABA]
  have h2 : B.adjoint ∘L A.adjoint ∘L B.adjoint = B.adjoint := by
    rw [← adjoint_comp, ← adjoint_comp, comp_assoc, hBAB]
  have h3 : A.adjoint ∘L B.adjoint = B ∘L A := by
    rw [← adjoint_comp, hBAadj]
  have h4 : B.adjoint ∘L A.adjoint = A ∘L B := by
    rw [← adjoint_comp, hABadj]
  refine
    { comp_comp_self := congrArg ContinuousLinearMap.toLinearMap h1
      comp_comp_self' := congrArg ContinuousLinearMap.toLinearMap h2
      isSymmetric_comp := ?_
      isSymmetric_comp' := ?_ }
  · rw [show (A.adjoint : H₂ →ₗ[𝕜] H₁) ∘ₗ (B.adjoint : H₁ →ₗ[𝕜] H₂) =
        (B : H₂ →ₗ[𝕜] H₁) ∘ₗ (A : H₁ →ₗ[𝕜] H₂) from
        congrArg ContinuousLinearMap.toLinearMap h3]
    exact h.isSymmetric_comp'
  · rw [show (B.adjoint : H₁ →ₗ[𝕜] H₂) ∘ₗ (A.adjoint : H₂ →ₗ[𝕜] H₁) =
        (A : H₁ →ₗ[𝕜] H₂) ∘ₗ (B : H₂ →ₗ[𝕜] H₁) from
        congrArg ContinuousLinearMap.toLinearMap h4]
    exact h.isSymmetric_comp

/-- The Moore–Penrose pseudoinverse commutes with the Hilbert-space adjoint:
`(A†)⁺ = (A⁺)†`. -/
@[simp]
theorem moorePenrose_adjoint (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    A.adjoint.moorePenrose (A.isClosed_range_adjoint_of_isClosed_range hA) =
      (A.moorePenrose hA).adjoint :=
  ((A.adjoint.eq_moorePenrose_iff_isMoorePenroseInverse
      (A.isClosed_range_adjoint_of_isClosed_range hA) (A.moorePenrose hA).adjoint).mp
    (isMoorePenroseInverse_adjoint (A.isMoorePenroseInverse_moorePenrose hA))).symm

/-- The range of `A.moorePenrose hA` is `A.kerᗮ`. -/
@[simp]
theorem range_moorePenrose (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    (A.moorePenrose hA).range = A.kerᗮ := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨y, rfl⟩
    exact A.moorePenrose_apply_mem_ker_orthogonal hA y
  · refine ⟨A x, ?_⟩
    have hcomp := DFunLike.congr_fun (A.moorePenrose_comp_eq_starProjection_ker_orthogonal hA) x
    simpa only [coe_coe, comp_apply, Submodule.starProjection_eq_self_iff.mpr hx] using hcomp

/-- The kernel of `A.moorePenrose hA` is `A.rangeᗮ`. -/
@[simp]
theorem ker_moorePenrose (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    (A.moorePenrose hA).ker = A.rangeᗮ := by
  have : CompleteSpace A.range := hA.completeSpace_coe
  ext y
  rw [LinearMap.mem_ker, coe_coe]
  refine ⟨fun hy ↦ ?_, fun hy ↦ A.moorePenrose_apply_of_mem_orthogonal_range hA hy⟩
  have hproj : A.range.starProjection y = 0 := by
    rw [← A.apply_moorePenrose_eq_starProjection hA y, hy, map_zero]
  exact A.range.starProjection_apply_eq_zero_iff.mp hproj

/-- The Moore–Penrose pseudoinverse of a closed-range operator also has closed range. -/
theorem isClosed_range_moorePenrose (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    IsClosed ((A.moorePenrose hA).range : Set H₁) := by
  rw [range_moorePenrose]
  exact A.ker.isClosed_orthogonal

/-- The bounded Moore–Penrose pseudoinverse is involutive: `(A⁺)⁺ = A`. -/
@[simp]
theorem moorePenrose_moorePenrose (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    (A.moorePenrose hA).moorePenrose (A.isClosed_range_moorePenrose hA) = A :=
  (((A.moorePenrose hA).eq_moorePenrose_iff_isMoorePenroseInverse
      (A.isClosed_range_moorePenrose hA) A).mp
    (A.isMoorePenroseInverse_moorePenrose hA).symm).symm

/-- On finite-dimensional inner product spaces, the bounded Moore–Penrose pseudoinverse coincides
with `TauCeti`'s singular-system `LinearMap.moorePenroseInverse`. -/
theorem moorePenrose_eq_linearMap_moorePenroseInverse [FiniteDimensional 𝕜 H₁]
    [FiniteDimensional 𝕜 H₂] (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    (A.moorePenrose hA : H₂ →ₗ[𝕜] H₁) = (A : H₁ →ₗ[𝕜] H₂).moorePenroseInverse :=
  (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse (A : H₁ →ₗ[𝕜] H₂)).mp
    (A.isMoorePenroseInverse_moorePenrose hA)

/-- For every `y ∈ A.range`, the solution set `A ⁻¹' {y}` is the affine translate
`A.moorePenrose hA y + A.ker`. -/
theorem preimage_singleton_eq_moorePenrose_add_ker (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) {y : H₂} (hy : y ∈ A.range) :
    A ⁻¹' {y} = (A.moorePenrose hA y + ·) '' (A.ker : Set H₁) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, SetLike.mem_coe,
    LinearMap.mem_ker, coe_coe]
  constructor
  · intro hx
    refine ⟨x - A.moorePenrose hA y, ?_, add_sub_cancel _ _⟩
    rw [map_sub, hx, A.apply_moorePenrose_of_mem_range hA hy, sub_self]
  · rintro ⟨z, hz, rfl⟩
    rw [map_add, A.apply_moorePenrose_of_mem_range hA hy, hz, add_zero]

/-! ### Least-squares minimum-norm characterization -/

/-- A vector `x : H₁` minimizes the residual norm `‖A x - y‖` over `H₁` if and only if `A x` is
the orthogonal projection of `y` onto `A.range`. -/
theorem norm_sub_le_iff_apply_eq_starProjection (A : H₁ →L[𝕜] H₂)
    [A.range.HasOrthogonalProjection] (x : H₁) (y : H₂) :
    (∀ z : H₁, ‖A x - y‖ ≤ ‖A z - y‖) ↔ A x = A.range.starProjection y := by
  have hrev : (∀ z : H₁, ‖A x - y‖ ≤ ‖A z - y‖) ↔ ∀ z : H₁, ‖y - A x‖ ≤ ‖y - A z‖ := by
    simp only [norm_sub_rev]
  rw [hrev, A.forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero y x, ← coe_coe,
    ← LinearMap.mem_ker, ← A.orthogonal_range]
  constructor
  · intro h
    exact (Submodule.eq_starProjection_of_mem_orthogonal (LinearMap.mem_range_self _ x) h).symm
  · intro h
    rw [h]
    exact A.range.sub_starProjection_mem_orthogonal y

/-- `A.moorePenrose hA y` is a least-squares minimizer for `z ↦ ‖A z - y‖`. -/
theorem moorePenrose_isLeastSquares (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    (y : H₂) (z : H₁) :
    ‖A (A.moorePenrose hA y) - y‖ ≤ ‖A z - y‖ := by
  have : CompleteSpace A.range := hA.completeSpace_coe
  exact (A.norm_sub_le_iff_apply_eq_starProjection (A.moorePenrose hA y) y).mpr
    (A.apply_moorePenrose_eq_starProjection hA y) z

private lemma norm_sq_eq_norm_moorePenrose_sq_add_of_isLeastSquares (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) {x : H₁} {y : H₂}
    (hx : ∀ z : H₁, ‖A x - y‖ ≤ ‖A z - y‖) :
    ‖x‖ ^ 2 = ‖A.moorePenrose hA y‖ ^ 2 + ‖x - A.moorePenrose hA y‖ ^ 2 := by
  have : CompleteSpace A.range := hA.completeSpace_coe
  have hAx : A x = A (A.moorePenrose hA y) := by
    rw [(A.norm_sub_le_iff_apply_eq_starProjection x y).mp hx,
      A.apply_moorePenrose_eq_starProjection hA y]
  have hker : x - A.moorePenrose hA y ∈ A.ker := by
    rw [LinearMap.mem_ker, coe_coe, map_sub, hAx, sub_self]
  have hortho : ⟪A.moorePenrose hA y, x - A.moorePenrose hA y⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal' _ _).mp (A.moorePenrose_apply_mem_ker_orthogonal hA y) _ hker
  have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (A.moorePenrose hA y) (x - A.moorePenrose hA y) hortho
  rw [add_sub_cancel] at hadd
  simpa only [sq] using hadd

/-- Every least-squares solution `x` of `A x ≈ y` has norm at least `‖A.moorePenrose hA y‖`. -/
theorem norm_moorePenrose_le_of_isLeastSquares (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) {x : H₁} {y : H₂}
    (hx : ∀ z : H₁, ‖A x - y‖ ≤ ‖A z - y‖) :
    ‖A.moorePenrose hA y‖ ≤ ‖x‖ := by
  have hpyth := norm_sq_eq_norm_moorePenrose_sq_add_of_isLeastSquares A hA hx
  have hsq : ‖A.moorePenrose hA y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [sq_nonneg ‖x - A.moorePenrose hA y‖]
  nlinarith [norm_nonneg (A.moorePenrose hA y), norm_nonneg x]

/-- A least-squares solution whose norm is at most `‖A.moorePenrose hA y‖` must equal
`A.moorePenrose hA y`. -/
theorem eq_moorePenrose_of_isLeastSquares_of_norm_le (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) {x : H₁} {y : H₂}
    (hx : ∀ z : H₁, ‖A x - y‖ ≤ ‖A z - y‖) (hnorm : ‖x‖ ≤ ‖A.moorePenrose hA y‖) :
    x = A.moorePenrose hA y := by
  have hpyth := norm_sq_eq_norm_moorePenrose_sq_add_of_isLeastSquares A hA hx
  have hle : ‖x‖ ^ 2 ≤ ‖A.moorePenrose hA y‖ ^ 2 := by
    nlinarith [norm_nonneg x, norm_nonneg (A.moorePenrose hA y)]
  have hsub : ‖x - A.moorePenrose hA y‖ = 0 := by
    nlinarith [norm_nonneg (x - A.moorePenrose hA y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hsub)

/-- `A.moorePenrose hA y` is the unique minimum-norm least-squares solution to `A x ≈ y`. -/
theorem existsUnique_minNorm_leastSquares (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (y : H₂) :
    ∃! x : H₁, (∀ z : H₁, ‖A x - y‖ ≤ ‖A z - y‖) ∧
      ∀ x' : H₁, (∀ z : H₁, ‖A x' - y‖ ≤ ‖A z - y‖) → ‖x‖ ≤ ‖x'‖ :=
  ⟨A.moorePenrose hA y,
    ⟨A.moorePenrose_isLeastSquares hA y,
      fun _ hx' ↦ A.norm_moorePenrose_le_of_isLeastSquares hA hx'⟩,
    fun _ ⟨hx, hmin⟩ ↦ A.eq_moorePenrose_of_isLeastSquares_of_norm_le hA hx
      (hmin _ (A.moorePenrose_isLeastSquares hA y))⟩

end MoorePenrose

/-! ### Nontrivial witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def finTwoFirstCoordProj :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 else 0)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private lemma finTwoFirstCoordProj_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (finTwoFirstCoordProj x) i = if i = 0 then x 0 else 0 := rfl

private noncomputable def finTwoQuarterTurn :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -x 1 else x 0)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private lemma finTwoQuarterTurn_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (finTwoQuarterTurn x) i = if i = 0 then -x 1 else x 0 := rfl

/-- Nontrivial witness on `EuclideanSpace ℝ (Fin 2)`: the first-coordinate orthogonal projection
`P` has closed range, nontrivial kernel and range, and satisfies `P.moorePenrose hP = P`. -/
theorem exists_moorePenrose_projection_witness_finTwo :
    ∃ (P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hP : IsClosed (P.range : Set (EuclideanSpace ℝ (Fin 2)))),
      P.moorePenrose hP = P ∧ P.ker ≠ ⊥ ∧ P.range ≠ ⊥ := by
  let P := finTwoFirstCoordProj
  have hP : IsClosed (P.range : Set (EuclideanSpace ℝ (Fin 2))) :=
    Submodule.isClosed_of_finiteDimensional _
  have hPP_lin : (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
      (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    congrArg ContinuousLinearMap.toLinearMap
      (show P ∘L P = P by ext x i; fin_cases i <;> simp [P, finTwoFirstCoordProj_apply])
  have hsymm : (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric := by
    intro x y
    simp only [coe_coe, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two]
    change y 0 * P x 0 + y 1 * P x 1 = P y 0 * x 0 + P y 1 * x 1
    simp only [P, finTwoFirstCoordProj_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one]
    ring
  have hmp : LinearMap.IsMoorePenroseInverse
      (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ⟨by rw [hPP_lin, hPP_lin], by rw [hPP_lin, hPP_lin], by rw [hPP_lin]; exact hsymm,
      by rw [hPP_lin]; exact hsymm⟩
  have hker : P.ker ≠ ⊥ := fun hbot ↦ by
    have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ P.ker := by
      rw [LinearMap.mem_ker, coe_coe]; ext i; fin_cases i <;> simp [P, finTwoFirstCoordProj_apply]
    rw [hbot, Submodule.mem_bot] at hmem
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hmem
  have hrange : P.range ≠ ⊥ := fun hbot ↦ by
    have hmem : P (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈ P.range :=
      LinearMap.mem_range_self _ _
    rw [hbot, Submodule.mem_bot] at hmem
    simpa [P, finTwoFirstCoordProj_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmem
  exact ⟨P, hP, ((P.eq_moorePenrose_iff_isMoorePenroseInverse hP P).mp hmp).symm, hker, hrange⟩

/-- Nontrivial witness on `EuclideanSpace ℝ (Fin 2)`: the quarter-turn rotation `R` is a
non-self-adjoint linear isometry of order `4` with `‖R‖ = 1`, `R.adjoint = R ^ 3`, and
`∀ x, 0 ≤ ⟪x, R x⟫_ℝ` (satisfying monotone kernel-range duality with `R.adjoint ≠ R`). -/
theorem exists_finiteOrder_isometry_monotone_witness_finTwo :
    ∃ R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      Isometry R ∧ R ^ 4 = 1 ∧ ‖R‖ = 1 ∧ R.adjoint = R ^ 3 ∧ R.adjoint ≠ R ∧
        (∀ x, 0 ≤ ⟪x, R x⟫_ℝ) ∧ R.ker = R.adjoint.ker := by
  let R := finTwoQuarterTurn
  have hR : Isometry R := AddMonoidHomClass.isometry_of_norm R fun x ↦ by
    have hsq : ‖R x‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      change R x 0 ^ 2 + R x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2
      simp only [R, finTwoQuarterTurn_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one]
      ring
    nlinarith [norm_nonneg (R x), norm_nonneg x]
  have hpow : R ^ 4 = 1 := by ext x i; fin_cases i <;> simp [pow_succ, R, finTwoQuarterTurn_apply]
  have hmono : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪x, R x⟫_ℝ := fun x ↦ by
    have hzero : ⟪x, R x⟫_ℝ = 0 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two]
      change R x 0 * x 0 + R x 1 * x 1 = 0
      simp only [R, finTwoQuarterTurn_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one]
      ring
    linarith
  have hadj : R.adjoint = R ^ 3 := adjoint_eq_pow_sub_one_of_isometry hR (by decide) hpow
  have hne : R.adjoint ≠ R := fun heq ↦ by
    have hval := congrArg
      (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
        (T (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 1) (hadj.symm.trans heq)
    simp [pow_succ, R, finTwoQuarterTurn_apply] at hval
    linarith
  exact ⟨R, hR, hpow, opNorm_eq_one_of_isometry hR, hadj, hne, hmono,
    ker_eq_ker_adjoint_of_forall_inner_nonneg hmono⟩

end Witnesses

end ContinuousLinearMap
