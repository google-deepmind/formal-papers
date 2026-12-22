module

public import PaperLib.Analysis.InnerProductSpace.EqualNormFrame

/-!
# Dual Finite Frames, Affine Nullspace Parametrization, and Trace Identities

Dual pairs of finite-indexed families in inner product spaces over `𝕜` (`[RCLike 𝕜]`), reindexing
and isometric/unitary invariance, operator and one-sided reconstruction characterizations via
sesquilinear symmetry, automatic finite-dimensionality and frame bounds without a priori dimension
or completeness assumptions, canonical-dual inner-product and tight-frame formulas, affine
synthesis-nullspace parametrization of all dual frames, and overlap/operator trace laws.

## Main declarations & source correspondence

* `def:finite-dual-frame`:
  `PaperLib.FiniteFrame.IsDual`, `PaperLib.FiniteFrame.isDual_def`,
  `PaperLib.FiniteFrame.isDual_iff`, `PaperLib.FiniteFrame.IsDual.sum_inner_smul_right`,
  `PaperLib.FiniteFrame.IsDual.sum_inner_smul_left`, `PaperLib.FiniteFrame.IsDual.symm`,
  `PaperLib.FiniteFrame.isDual_comm`.
* `prop:finite-dual-invariance`:
  `PaperLib.FiniteFrame.isDual_comp_equiv_iff`,
  `PaperLib.FiniteFrame.isDual_comp_linearIsometryEquiv_iff`,
  `PaperLib.FiniteFrame.isDual_comp_unitary_iff`,
  `PaperLib.FiniteFrame.isParseval_iff_isDual_self`,
  `PaperLib.FiniteFrame.IsParseval.isDual_self`,
  `PaperLib.FiniteFrame.isDual_orthonormalBasis_self`,
  `PaperLib.FiniteFrame.IsTight.isDual_smul_inv`.
* `thm:finite-dual-characterizations`:
  `PaperLib.FiniteFrame.isDual_iff_synthesisMap_comp_analysisMap`,
  `PaperLib.FiniteFrame.inner_sum_inner_smul_left`,
  `PaperLib.FiniteFrame.forall_sum_inner_smul_eq_zero_comm`,
  `PaperLib.FiniteFrame.isDual_iff_forall_sum_inner_smul_right`,
  `PaperLib.FiniteFrame.isDual_iff_forall_sum_inner_smul_left`,
  `PaperLib.FiniteFrame.isDual_iff_synthesisMap_comp_analysisMap_left`,
  `PaperLib.FiniteFrame.isDual_iff_synthesisMap_comp_analysisMap_right`,
  `PaperLib.FiniteFrame.HasBounds.injective_analysisMap`,
  `PaperLib.FiniteFrame.IsFrame.injective_analysisMap`,
  `PaperLib.FiniteFrame.IsFrame.finiteDimensional`,
  `PaperLib.FiniteFrame.IsDual.injective_analysisMap`,
  `PaperLib.FiniteFrame.IsDual.surjective_synthesisMap`,
  `PaperLib.FiniteFrame.IsDual.finiteDimensional`,
  `PaperLib.FiniteFrame.IsDual.span_range_left`,
  `PaperLib.FiniteFrame.IsDual.span_range_right`,
  `PaperLib.FiniteFrame.IsDual.isFrame_left`,
  `PaperLib.FiniteFrame.IsDual.isFrame_right`,
  `PaperLib.FiniteFrame.IsFrame.isDual_canonicalDual`,
  `PaperLib.FiniteFrame.inner_canonicalDual_right`,
  `PaperLib.FiniteFrame.inner_canonicalDual_left`,
  `PaperLib.FiniteFrame.norm_inner_canonicalDual_right`,
  `PaperLib.FiniteFrame.norm_inner_canonicalDual_left`,
  `PaperLib.FiniteFrame.IsParseval.canonicalDual_eq_self`,
  `PaperLib.FiniteFrame.IsTight.canonicalParseval_apply`,
  `PaperLib.FiniteFrame.IsTight.norm_canonicalParseval`,
  `PaperLib.FiniteFrame.IsTight.canonicalDual_apply`,
  `PaperLib.FiniteFrame.IsFrame.isDual_iff_sub_canonicalDual_left`,
  `PaperLib.FiniteFrame.IsFrame.isDual_iff_sub_canonicalDual_right`,
  `PaperLib.FiniteFrame.IsFrame.isDual_canonicalDual_add_iff_left`,
  `PaperLib.FiniteFrame.IsFrame.isDual_canonicalDual_add_iff_right`.
* `thm:dual-frame-trace-laws`:
  `PaperLib.FiniteFrame.trace_overlapOperator`,
  `PaperLib.FiniteFrame.trace_synthesisMap_comp_analysisMap`,
  `PaperLib.FiniteFrame.trace_frameOperator`,
  `PaperLib.FiniteFrame.sum_inner_rev_eq_zero_of_forall_sum_inner_smul_eq_zero`,
  `PaperLib.FiniteFrame.sum_inner_eq_zero_of_forall_sum_inner_smul_eq_zero`,
  `PaperLib.FiniteFrame.re_sum_inner_eq_zero_of_forall_sum_inner_smul_eq_zero`,
  `PaperLib.FiniteFrame.IsDual.sum_inner_eq_finrank`,
  `PaperLib.FiniteFrame.IsDual.sum_inner_rev_eq_finrank`,
  `PaperLib.FiniteFrame.IsDual.re_sum_inner_eq_finrank`,
  `PaperLib.FiniteFrame.IsFrame.sum_norm_canonicalParseval_sq_eq_finrank`,
  `PaperLib.FiniteFrame.redundantFrameFinTwo`,
  `PaperLib.FiniteFrame.obliqueDualRedundantFrameFinTwo`,
  `PaperLib.FiniteFrame.isDual_redundantFrameFinTwo_obliqueDual`,
  `PaperLib.FiniteFrame.isFrame_redundantFrameFinTwo`,
  `PaperLib.FiniteFrame.injective_obliqueDualRedundantFrameFinTwo`,
  `PaperLib.FiniteFrame.isDual_mercedesBenzParsevalFrameFinTwo_self`.

## References

* Shankhadeep Mondal, Ram Narayan Mohapatra, *On the paper Optimal dual frames of probabilistic
  erasures*, arXiv:2507.11452 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace InnerProduct

namespace PaperLib.FiniteFrame

open _root_.FiniteFrame

/-! ### Dual Frame Predicate and Symmetry / Equivariance Laws -/

section PredicateAndInvariance

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- Two finite families `Φ, Ψ : ι → E` form a dual frame pair over `𝕜` if both mixed
analysis-synthesis expansions `∑ i, ⟪Φ i, x⟫_𝕜 • Ψ i = x` and `∑ i, ⟪Ψ i, x⟫_𝕜 • Φ i = x` hold for
every `x : E`. -/
@[expose]
def IsDual (Φ Ψ : ι → E) : Prop :=
  (∀ x : E, ∑ i, ⟪Φ i, x⟫_𝕜 • Ψ i = x) ∧ (∀ x : E, ∑ i, ⟪Ψ i, x⟫_𝕜 • Φ i = x)

variable (𝕜) in
/-- Definitional equation for `PaperLib.FiniteFrame.IsDual`. -/
theorem isDual_def (Φ Ψ : ι → E) :
    IsDual 𝕜 Φ Ψ =
      ((∀ x : E, ∑ i, ⟪Φ i, x⟫_𝕜 • Ψ i = x) ∧ (∀ x : E, ∑ i, ⟪Ψ i, x⟫_𝕜 • Φ i = x)) := rfl

/-- Characterization of `PaperLib.FiniteFrame.IsDual` by the two mixed reconstruction identities. -/
@[grind =]
theorem isDual_iff {Φ Ψ : ι → E} :
    IsDual 𝕜 Φ Ψ ↔
      (∀ x : E, ∑ i, ⟪Φ i, x⟫_𝕜 • Ψ i = x) ∧ (∀ x : E, ∑ i, ⟪Ψ i, x⟫_𝕜 • Φ i = x) := Iff.rfl

/-- Right reconstruction identity `∑ i, ⟪Φ i, x⟫_𝕜 • Ψ i = x` for a dual pair `(Φ, Ψ)`. -/
theorem IsDual.sum_inner_smul_right {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) (x : E) :
    ∑ i, ⟪Φ i, x⟫_𝕜 • Ψ i = x := h.1 x

/-- Left reconstruction identity `∑ i, ⟪Ψ i, x⟫_𝕜 • Φ i = x` for a dual pair `(Φ, Ψ)`. -/
theorem IsDual.sum_inner_smul_left {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) (x : E) :
    ∑ i, ⟪Ψ i, x⟫_𝕜 • Φ i = x := h.2 x

/-- Symmetry of the dual frame relation `IsDual`. -/
@[symm]
theorem IsDual.symm {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) : IsDual 𝕜 Ψ Φ :=
  ⟨h.2, h.1⟩

/-- Commutativity equivalence `IsDual 𝕜 Φ Ψ ↔ IsDual 𝕜 Ψ Φ`. -/
theorem isDual_comm {Φ Ψ : ι → E} : IsDual 𝕜 Φ Ψ ↔ IsDual 𝕜 Ψ Φ :=
  ⟨IsDual.symm, IsDual.symm⟩

/-- Simultaneous index reparametrization along `σ : ι' ≃ ι` preserves and reflects `IsDual`. -/
theorem isDual_comp_equiv_iff {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι) (Φ Ψ : ι → E) :
    IsDual 𝕜 (Φ ∘ σ) (Ψ ∘ σ) ↔ IsDual 𝕜 Φ Ψ := by
  simp only [isDual_iff, Function.comp_apply]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [← Equiv.sum_comp σ (fun i ↦ ⟪Φ i, x⟫_𝕜 • Ψ i)]
    exact h1 x
  · rw [← Equiv.sum_comp σ (fun i ↦ ⟪Ψ i, x⟫_𝕜 • Φ i)]
    exact h2 x
  · rw [Equiv.sum_comp σ (fun i ↦ ⟪Φ i, x⟫_𝕜 • Ψ i)]
    exact h1 x
  · rw [Equiv.sum_comp σ (fun i ↦ ⟪Ψ i, x⟫_𝕜 • Φ i)]
    exact h2 x

private lemma sum_inner_smul_map_linearIsometryEquiv {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] (U : E ≃ₗᵢ[𝕜] E') {Φ Ψ : ι → E}
    (h : ∀ x : E, ∑ i, ⟪Φ i, x⟫_𝕜 • Ψ i = x) (y : E') :
    ∑ i, ⟪U (Φ i), y⟫_𝕜 • U (Ψ i) = y := by
  have hy : ∑ i, ⟪U (Φ i), y⟫_𝕜 • U (Ψ i) = U (∑ i, ⟪Φ i, U.symm y⟫_𝕜 • Ψ i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, ← U.inner_map_map (Φ i) (U.symm y), U.apply_symm_apply]
  rw [hy, h (U.symm y), U.apply_symm_apply]

/-- A linear isometric equivalence `U : E ≃ₗᵢ[𝕜] E'` preserves and reflects dual frame pairs. -/
theorem isDual_comp_linearIsometryEquiv_iff {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] (U : E ≃ₗᵢ[𝕜] E') (Φ Ψ : ι → E) :
    IsDual 𝕜 (fun i ↦ U (Φ i)) (fun i ↦ U (Ψ i)) ↔ IsDual 𝕜 Φ Ψ := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨sum_inner_smul_map_linearIsometryEquiv U h1,
      sum_inner_smul_map_linearIsometryEquiv U h2⟩⟩
  · simpa only [U.symm_apply_apply] using sum_inner_smul_map_linearIsometryEquiv U.symm h1 x
  · simpa only [U.symm_apply_apply] using sum_inner_smul_map_linearIsometryEquiv U.symm h2 x

/-- Unitary operators on a complete Hilbert space preserve and reflect dual frame pairs. -/
theorem isDual_comp_unitary_iff [CompleteSpace E] (U : unitary (E →L[𝕜] E)) (Φ Ψ : ι → E) :
    IsDual 𝕜 (fun i ↦ (U : E →L[𝕜] E) (Φ i)) (fun i ↦ (U : E →L[𝕜] E) (Ψ i)) ↔ IsDual 𝕜 Φ Ψ :=
  isDual_comp_linearIsometryEquiv_iff (Unitary.linearIsometryEquiv U) Φ Ψ

/-- A finite family `Φ` is a Parseval frame if and only if `(Φ, Φ)` is a dual pair. -/
theorem isParseval_iff_isDual_self {Φ : ι → E} :
    IsParseval 𝕜 Φ ↔ IsDual 𝕜 Φ Φ := by
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · have hinner := (isParseval_iff_inner_analysisMap_eq Φ).mp h
    have hrec : ∀ x : E, ∑ i, ⟪Φ i, x⟫_𝕜 • Φ i = x := fun x ↦ by
      set w : E := (∑ i, ⟪Φ i, x⟫_𝕜 • Φ i) - x
      have hw : ⟪w, w⟫_𝕜 = 0 := by
        rw [inner_sub_left, ← TauCeti.frameOperator_apply, TauCeti.frameOperator_def,
          LinearMap.comp_apply, TauCeti.inner_synthesisMap_left, hinner x w, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hw)
    exact ⟨hrec, hrec⟩
  · rw [← re_inner_frameOp_self, frameOp_apply, h.sum_inner_smul_right x, inner_self_eq_norm_sq]

/-- Every Parseval frame is self-dual. -/
theorem IsParseval.isDual_self {Φ : ι → E} (h : IsParseval 𝕜 Φ) : IsDual 𝕜 Φ Φ :=
  isParseval_iff_isDual_self.mp h

/-- Every finite orthonormal basis is self-dual as a frame. -/
theorem isDual_orthonormalBasis_self (b : OrthonormalBasis ι 𝕜 E) : IsDual 𝕜 b b :=
  IsParseval.isDual_self (isParseval_orthonormalBasis b)

/-- If `Φ` is an `A`-tight frame, then `(Φ, i ↦ A⁻¹ • Φ i)` is a dual pair. -/
theorem IsTight.isDual_smul_inv {A : ℝ} {Φ : ι → E} (h : IsTight 𝕜 A Φ) :
    IsDual 𝕜 Φ (fun i ↦ ((A⁻¹ : ℝ) : 𝕜) • Φ i) := by
  have hpos : 0 < Real.sqrt A := Real.sqrt_pos.mpr h.pos
  set Ψ : ι → E := fun i ↦ (((Real.sqrt A)⁻¹ : ℝ) : 𝕜) • Φ i
  have hΨ : IsParseval 𝕜 Ψ := fun x ↦ by
    have hterm : ∀ i : ι, ‖⟪Ψ i, x⟫_𝕜‖ ^ 2 = A⁻¹ * ‖⟪Φ i, x⟫_𝕜‖ ^ 2 := fun i ↦ by
      rw [inner_smul_left, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr hpos), mul_pow, inv_pow, Real.sq_sqrt h.pos.le]
    simp_rw [hterm]
    rw [← Finset.mul_sum, h.sum_norm_inner_sq x, ← mul_assoc, inv_mul_cancel₀ h.pos.ne', one_mul]
  have hself := IsParseval.isDual_self hΨ
  have hscale : (((Real.sqrt A)⁻¹ : ℝ) : 𝕜) * (((Real.sqrt A)⁻¹ : ℝ) : 𝕜) =
      ((A⁻¹ : ℝ) : 𝕜) := by
    rw [← RCLike.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h.pos.le]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · conv_rhs => rw [← hself.sum_inner_smul_right x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Ψ, inner_smul_left, RCLike.conj_ofReal, smul_smul]
    rw [mul_right_comm, hscale, mul_comm]
  · conv_rhs => rw [← hself.sum_inner_smul_right x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Ψ, inner_smul_left, RCLike.conj_ofReal, smul_smul]
    rw [mul_right_comm, hscale]

end PredicateAndInvariance

/-! ### Operator, One-Sided, Automatic-Frame, and Canonical-Dual Characterizations -/

section Characterizations

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- Operator characterization of `IsDual`: `T_Ψ ∘ Θ_Φ = id` and `T_Φ ∘ Θ_Ψ = id`. -/
theorem isDual_iff_synthesisMap_comp_analysisMap {Φ Ψ : ι → E} :
    IsDual 𝕜 Φ Ψ ↔
      TauCeti.synthesisMap 𝕜 Ψ ∘ₗ TauCeti.analysisMap 𝕜 Φ = LinearMap.id ∧
        TauCeti.synthesisMap 𝕜 Φ ∘ₗ TauCeti.analysisMap 𝕜 Ψ = LinearMap.id := by
  simp only [isDual_iff, LinearMap.ext_iff, LinearMap.comp_apply, LinearMap.id_apply,
    TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply]

/-- Sesquilinear symmetry of mixed analysis-synthesis operators without finite-dimensionality or
completeness hypotheses:
`⟪∑ i, ⟪Φ i, x⟫_𝕜 • Ψ i, y⟫_𝕜 = ⟪x, ∑ i, ⟪Ψ i, y⟫_𝕜 • Φ i⟫_𝕜`. -/
theorem inner_sum_inner_smul_left (Φ Ψ : ι → E) (x y : E) :
    ⟪∑ i, ⟪Φ i, x⟫_𝕜 • Ψ i, y⟫_𝕜 = ⟪x, ∑ i, ⟪Ψ i, y⟫_𝕜 • Φ i⟫_𝕜 := by
  rw [sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, inner_conj_symm, inner_smul_right, mul_comm]

private lemma forall_sum_inner_smul_eq_zero_imp {Φ Ψ : ι → E}
    (h : ∀ x : E, ∑ i, ⟪Φ i, x⟫_𝕜 • Ψ i = 0) (y : E) :
    ∑ i, ⟪Ψ i, y⟫_𝕜 • Φ i = 0 := by
  set v : E := ∑ i, ⟪Ψ i, y⟫_𝕜 • Φ i
  have hv : ⟪v, v⟫_𝕜 = 0 := by
    rw [← inner_sum_inner_smul_left Φ Ψ v y, h v, inner_zero_left]
  exact inner_self_eq_zero.mp hv

/-- Symmetry of the mixed zero-operator condition: `T_Ψ ∘ Θ_Φ = 0` holds on `E` if and only if
`T_Φ ∘ Θ_Ψ = 0` holds on `E`. -/
theorem forall_sum_inner_smul_eq_zero_comm {Φ Ψ : ι → E} :
    (∀ x : E, ∑ i, ⟪Φ i, x⟫_𝕜 • Ψ i = 0) ↔ (∀ x : E, ∑ i, ⟪Ψ i, x⟫_𝕜 • Φ i = 0) :=
  ⟨forall_sum_inner_smul_eq_zero_imp, forall_sum_inner_smul_eq_zero_imp⟩

/-- **One-sided right reconstruction characterization.** A single mixed reconstruction identity
`∀ x, ∑ i, ⟪Φ i, x⟫_𝕜 • Ψ i = x` suffices for `IsDual 𝕜 Φ Ψ`, with no finite-dimensionality or
completeness assumptions. -/
theorem isDual_iff_forall_sum_inner_smul_right {Φ Ψ : ι → E} :
    IsDual 𝕜 Φ Ψ ↔ ∀ x : E, ∑ i, ⟪Φ i, x⟫_𝕜 • Ψ i = x := by
  refine ⟨IsDual.sum_inner_smul_right, fun h ↦ ⟨h, fun y ↦ ?_⟩⟩
  set w : E := (∑ i, ⟪Ψ i, y⟫_𝕜 • Φ i) - y
  have hw : ⟪w, w⟫_𝕜 = 0 := by
    rw [inner_sub_right, ← inner_sum_inner_smul_left Φ Ψ w y, h w, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hw)

/-- **One-sided left reconstruction characterization.** A single mixed reconstruction identity
`∀ x, ∑ i, ⟪Ψ i, x⟫_𝕜 • Φ i = x` suffices for `IsDual 𝕜 Φ Ψ`. -/
theorem isDual_iff_forall_sum_inner_smul_left {Φ Ψ : ι → E} :
    IsDual 𝕜 Φ Ψ ↔ ∀ x : E, ∑ i, ⟪Ψ i, x⟫_𝕜 • Φ i = x := by
  rw [isDual_comm, isDual_iff_forall_sum_inner_smul_right]

/-- One-sided operator characterization `IsDual 𝕜 Φ Ψ ↔ T_Ψ ∘ Θ_Φ = id`. -/
theorem isDual_iff_synthesisMap_comp_analysisMap_left {Φ Ψ : ι → E} :
    IsDual 𝕜 Φ Ψ ↔ TauCeti.synthesisMap 𝕜 Ψ ∘ₗ TauCeti.analysisMap 𝕜 Φ = LinearMap.id := by
  simp only [isDual_iff_forall_sum_inner_smul_right, LinearMap.ext_iff, LinearMap.comp_apply,
    LinearMap.id_apply, TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply]

/-- One-sided operator characterization `IsDual 𝕜 Φ Ψ ↔ T_Φ ∘ Θ_Ψ = id`. -/
theorem isDual_iff_synthesisMap_comp_analysisMap_right {Φ Ψ : ι → E} :
    IsDual 𝕜 Φ Ψ ↔ TauCeti.synthesisMap 𝕜 Φ ∘ₗ TauCeti.analysisMap 𝕜 Ψ = LinearMap.id := by
  rw [isDual_comm, isDual_iff_synthesisMap_comp_analysisMap_left]

/-- The analysis map of any family with frame bounds `(A, B)` is injective. -/
theorem HasBounds.injective_analysisMap {A B : ℝ} {Φ : ι → E} (h : HasBounds 𝕜 A B Φ) :
    Function.Injective (TauCeti.analysisMap 𝕜 Φ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hsum : ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = 0 := by
    rw [← TauCeti.norm_analysisMap_sq, hx, norm_zero, zero_pow two_ne_zero]
  have hlo := h.lower_bound x
  rw [hsum] at hlo
  have hsq0 : ‖x‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hlo h.pos_lower) (sq_nonneg ‖x‖)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- The analysis map of any finite frame is injective. -/
theorem IsFrame.injective_analysisMap {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    Function.Injective (TauCeti.analysisMap 𝕜 Φ) := by
  obtain ⟨_, _, hAB⟩ := hΦ
  exact HasBounds.injective_analysisMap hAB

/-- **Automatic finite-dimensionality for finite frames.** If `E` admits a finite-indexed frame
`Φ : ι → E`, then `E` is automatically finite-dimensional over `𝕜`. -/
theorem IsFrame.finiteDimensional {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    FiniteDimensional 𝕜 E :=
  Module.Finite.of_injective (TauCeti.analysisMap 𝕜 Φ) (IsFrame.injective_analysisMap hΦ)

/-- For any dual pair `(Φ, Ψ)`, the analysis map `TauCeti.analysisMap 𝕜 Φ` is injective. -/
theorem IsDual.injective_analysisMap {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    Function.Injective (TauCeti.analysisMap 𝕜 Φ) := by
  refine Function.LeftInverse.injective (g := TauCeti.synthesisMap 𝕜 Ψ) fun x ↦ ?_
  rw [TauCeti.synthesisMap_apply]
  simpa only [TauCeti.analysisMap_apply] using h.sum_inner_smul_right x

/-- For any dual pair `(Φ, Ψ)`, the synthesis map `TauCeti.synthesisMap 𝕜 Ψ` is surjective. -/
theorem IsDual.surjective_synthesisMap {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    Function.Surjective (TauCeti.synthesisMap 𝕜 Ψ) := by
  intro x
  refine ⟨TauCeti.analysisMap 𝕜 Φ x, ?_⟩
  rw [TauCeti.synthesisMap_apply]
  simpa only [TauCeti.analysisMap_apply] using h.sum_inner_smul_right x

/-- **Automatic finite-dimensionality for dual pairs.** If `E` admits a finite dual pair
`(Φ, Ψ)`, then `E` is automatically finite-dimensional over `𝕜`. -/
theorem IsDual.finiteDimensional {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    FiniteDimensional 𝕜 E :=
  Module.Finite.of_injective (TauCeti.analysisMap 𝕜 Φ) h.injective_analysisMap

/-- In any dual pair `(Φ, Ψ)`, the vectors of `Φ` span `E`. -/
theorem IsDual.span_range_left {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    Submodule.span 𝕜 (Set.range Φ) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [← h.sum_inner_smul_left x]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- In any dual pair `(Φ, Ψ)`, the vectors of `Ψ` span `E`. -/
theorem IsDual.span_range_right {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    Submodule.span 𝕜 (Set.range Ψ) = ⊤ :=
  h.symm.span_range_left

/-- **Automatic frame theorem (left factor).** In any dual pair `(Φ, Ψ)`, the family `Φ` is
automatically a finite frame, with explicit Cauchy--Schwarz frame bounds requiring neither
completeness nor a priori finite-dimensionality. -/
theorem IsDual.isFrame_left {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    IsFrame 𝕜 Φ := by
  set M : ℝ := ∑ i : ι, ‖Ψ i‖ ^ 2 + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_lt_one
  set B : ℝ := max M⁻¹ (∑ i : ι, ‖Φ i‖ ^ 2)
  refine ⟨M⁻¹, B, inv_pos.mpr hM, le_max_left _ _, fun x ↦ ⟨?_, ?_⟩⟩
  · have hnx : ‖x‖ ≤ ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ * ‖Ψ i‖ :=
      calc ‖x‖ = ‖∑ i : ι, ⟪Φ i, x⟫_𝕜 • Ψ i‖ := by rw [h.sum_inner_smul_right x]
        _ ≤ ∑ i : ι, ‖⟪Φ i, x⟫_𝕜 • Ψ i‖ := norm_sum_le _ _
        _ = ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ * ‖Ψ i‖ :=
            Finset.sum_congr rfl fun i _ ↦ norm_smul _ _
    have hsq : ‖x‖ ^ 2 ≤ M * ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 :=
      calc ‖x‖ ^ 2 ≤ (∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ * ‖Ψ i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg x) hnx 2
        _ ≤ (∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2) * ∑ i : ι, ‖Ψ i‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ ≤ (∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2) * M :=
            mul_le_mul_of_nonneg_left (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = M * ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 := mul_comm _ _
    exact (inv_mul_le_iff₀ hM).mpr hsq
  · calc ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2
        ≤ ∑ i : ι, (‖Φ i‖ * ‖x‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (Φ i) x) 2
      _ = (∑ i : ι, ‖Φ i‖ ^ 2) * ‖x‖ ^ 2 := by
          simp_rw [mul_pow]
          rw [← Finset.sum_mul]
      _ ≤ B * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖x‖)

/-- **Automatic frame theorem (right factor).** In any dual pair `(Φ, Ψ)`, the family `Ψ` is
automatically a finite frame. -/
theorem IsDual.isFrame_right {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    IsFrame 𝕜 Ψ :=
  h.symm.isFrame_left

section RealSmulOneHelper

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

private lemma real_smul_one_apply (c : ℝ) (x : E) :
    (c • (1 : E →L[𝕜] E)) x = (c : 𝕜) • x := by
  rw [← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply ℝ 𝕜 (E →L[𝕜] E),
    Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal, smul_apply, one_apply_eq_self]

end RealSmulOneHelper

section CanonicalDualAndTight

variable [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- Every finite frame `Φ` forms a dual pair with its canonical dual `canonicalDual 𝕜 Φ`. -/
theorem IsFrame.isDual_canonicalDual {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    IsDual 𝕜 Φ (canonicalDual 𝕜 Φ) :=
  ⟨hΦ.sum_inner_smul_canonicalDual, hΦ.sum_canonicalDual_inner_smul⟩

/-- Diagonal inner product between `Φ i` and its canonical dual vector `canonicalDual 𝕜 Φ i` equals
`(‖canonicalParseval 𝕜 Φ i‖ ^ 2 : 𝕜)`. -/
theorem inner_canonicalDual_right (Φ : ι → E) (i : ι) :
    ⟪Φ i, canonicalDual 𝕜 Φ i⟫_𝕜 = (‖canonicalParseval 𝕜 Φ i‖ ^ 2 : 𝕜) := by
  rw [canonicalDual_eq_invSqrt_canonicalParseval, ← ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_invSqrt, ← canonicalParseval_apply, inner_self_eq_norm_sq_to_K]

/-- Diagonal inner product `⟪canonicalDual 𝕜 Φ i, Φ i⟫_𝕜 = (‖canonicalParseval 𝕜 Φ i‖ ^ 2 : 𝕜)`.
-/
theorem inner_canonicalDual_left (Φ : ι → E) (i : ι) :
    ⟪canonicalDual 𝕜 Φ i, Φ i⟫_𝕜 = (‖canonicalParseval 𝕜 Φ i‖ ^ 2 : 𝕜) := by
  rw [← inner_conj_symm, inner_canonicalDual_right]
  simp

/-- Norm of the diagonal inner product `⟪Φ i, canonicalDual 𝕜 Φ i⟫_𝕜`. -/
theorem norm_inner_canonicalDual_right (Φ : ι → E) (i : ι) :
    ‖⟪Φ i, canonicalDual 𝕜 Φ i⟫_𝕜‖ = ‖canonicalParseval 𝕜 Φ i‖ ^ 2 := by
  rw [inner_canonicalDual_right, norm_pow, RCLike.norm_ofReal, abs_norm]

/-- Norm of the diagonal inner product `⟪canonicalDual 𝕜 Φ i, Φ i⟫_𝕜`. -/
theorem norm_inner_canonicalDual_left (Φ : ι → E) (i : ι) :
    ‖⟪canonicalDual 𝕜 Φ i, Φ i⟫_𝕜‖ = ‖canonicalParseval 𝕜 Φ i‖ ^ 2 := by
  rw [norm_inner_symm, norm_inner_canonicalDual_right]

/-- A Parseval frame coincides with its canonical dual frame. -/
theorem IsParseval.canonicalDual_eq_self {Φ : ι → E} (hΦ : IsParseval 𝕜 Φ) :
    canonicalDual 𝕜 Φ = Φ := by
  funext i
  rw [canonicalDual_eq_invSqrt_canonicalParseval, hΦ.canonicalParseval_eq_self,
    ← canonicalParseval_apply, hΦ.canonicalParseval_eq_self]

private lemma invSqrt_frameOp_of_isTight {A : ℝ} {Φ : ι → E} (h : IsTight 𝕜 A Φ) :
    (frameOp 𝕜 Φ).invSqrt = (Real.sqrt A)⁻¹ • (1 : E →L[𝕜] E) := by
  obtain ⟨hA, hS⟩ := isTight_iff_frameOp_eq_smul_one.mp h
  have hsp : IsStrictlyPositive (frameOp 𝕜 Φ) := isFrame_iff_isStrictlyPositive_frameOp.mp h.isFrame
  exact le_antisymm (ContinuousLinearMap.invSqrt_le_inv_sqrt_smul_one hA hS.ge)
    (ContinuousLinearMap.inv_sqrt_smul_one_le_invSqrt hsp hS.le)

private lemma canonicalParseval_eq_invSqrt (Φ : ι → E) (i : ι) :
    canonicalParseval 𝕜 Φ i = (frameOp 𝕜 Φ).invSqrt (Φ i) :=
  canonicalParseval_apply Φ i

/-- For an `A`-tight frame `Φ`, the canonical Parseval vectors are `(√A)⁻¹ • Φ i`. -/
theorem IsTight.canonicalParseval_apply {A : ℝ} {Φ : ι → E} (h : IsTight 𝕜 A Φ) (i : ι) :
    canonicalParseval 𝕜 Φ i = ((Real.sqrt A)⁻¹ : 𝕜) • Φ i := by
  rw [canonicalParseval_eq_invSqrt, invSqrt_frameOp_of_isTight h, real_smul_one_apply]
  push_cast
  rfl

/-- For an `A`-tight frame `Φ`, `‖canonicalParseval 𝕜 Φ i‖ = (√A)⁻¹ * ‖Φ i‖`. -/
theorem IsTight.norm_canonicalParseval {A : ℝ} {Φ : ι → E} (h : IsTight 𝕜 A Φ) (i : ι) :
    ‖canonicalParseval 𝕜 Φ i‖ = (Real.sqrt A)⁻¹ * ‖Φ i‖ := by
  rw [IsTight.canonicalParseval_apply h i, norm_smul, norm_inv, RCLike.norm_ofReal,
    abs_of_nonneg (Real.sqrt_nonneg A)]

/-- For an `A`-tight frame `Φ`, the canonical dual vectors are `A⁻¹ • Φ i`. -/
theorem IsTight.canonicalDual_apply {A : ℝ} {Φ : ι → E} (h : IsTight 𝕜 A Φ) (i : ι) :
    canonicalDual 𝕜 Φ i = ((A⁻¹ : ℝ) : 𝕜) • Φ i := by
  rw [canonicalDual_eq_invSqrt_canonicalParseval, invSqrt_frameOp_of_isTight h,
    real_smul_one_apply, IsTight.canonicalParseval_apply h i, smul_smul]
  congr 1
  rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h.pos.le]

/-- **Affine nullspace characterization of dual frames (left difference form).** For a finite frame
`Φ`, a family `Ψ` is dual to `Φ` if and only if `Ψ - canonicalDual 𝕜 Φ` annihilates `Φ` in the
left slot: `∀ x, ∑ i, ⟪Ψ i - canonicalDual 𝕜 Φ i, x⟫_𝕜 • Φ i = 0`. -/
theorem IsFrame.isDual_iff_sub_canonicalDual_left {Φ Ψ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    IsDual 𝕜 Φ Ψ ↔ ∀ x : E, ∑ i, ⟪Ψ i - canonicalDual 𝕜 Φ i, x⟫_𝕜 • Φ i = 0 := by
  rw [isDual_iff_forall_sum_inner_smul_left]
  refine forall_congr' fun x ↦ ?_
  have hdiff : ∑ i, ⟪Ψ i - canonicalDual 𝕜 Φ i, x⟫_𝕜 • Φ i =
      (∑ i, ⟪Ψ i, x⟫_𝕜 • Φ i) - x := by
    simp_rw [inner_sub_left, sub_smul]
    rw [Finset.sum_sub_distrib, hΦ.sum_canonicalDual_inner_smul x]
  rw [hdiff, sub_eq_zero]

/-- **Affine nullspace characterization of dual frames (right difference form).** For a finite
frame `Φ`, `Ψ` is dual to `Φ` if and only if
`∀ x, ∑ i, ⟪Φ i, x⟫_𝕜 • (Ψ i - canonicalDual 𝕜 Φ i) = 0`. -/
theorem IsFrame.isDual_iff_sub_canonicalDual_right {Φ Ψ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    IsDual 𝕜 Φ Ψ ↔ ∀ x : E, ∑ i, ⟪Φ i, x⟫_𝕜 • (Ψ i - canonicalDual 𝕜 Φ i) = 0 :=
  (IsFrame.isDual_iff_sub_canonicalDual_left hΦ).trans forall_sum_inner_smul_eq_zero_comm

/-- **Affine parametrization of dual frames (left perturbation form).** Adding `U : ι → E` to
`canonicalDual 𝕜 Φ` yields a dual of `Φ` if and only if `∀ x, ∑ i, ⟪U i, x⟫_𝕜 • Φ i = 0`. -/
theorem IsFrame.isDual_canonicalDual_add_iff_left {Φ U : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    IsDual 𝕜 Φ (fun i ↦ canonicalDual 𝕜 Φ i + U i) ↔ ∀ x : E, ∑ i, ⟪U i, x⟫_𝕜 • Φ i = 0 := by
  simpa only [add_sub_cancel_left] using
    IsFrame.isDual_iff_sub_canonicalDual_left (Ψ := fun i ↦ canonicalDual 𝕜 Φ i + U i) hΦ

/-- **Affine parametrization of dual frames (right perturbation form).** Adding `U : ι → E` to
`canonicalDual 𝕜 Φ` yields a dual of `Φ` if and only if `∀ x, ∑ i, ⟪Φ i, x⟫_𝕜 • U i = 0`. -/
theorem IsFrame.isDual_canonicalDual_add_iff_right {Φ U : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    IsDual 𝕜 Φ (fun i ↦ canonicalDual 𝕜 Φ i + U i) ↔ ∀ x : E, ∑ i, ⟪Φ i, x⟫_𝕜 • U i = 0 :=
  (IsFrame.isDual_canonicalDual_add_iff_left hΦ).trans forall_sum_inner_smul_eq_zero_comm

end CanonicalDualAndTight

end Characterizations

/-! ### Overlap, Synthesis-Analysis, Zero-Sum, and Dual-Pair Trace Identities -/

section TraceLaws

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- The trace of the `TauCeti` overlap operator `Θ_U ∘ T_F` on `EuclideanSpace 𝕜 ι` equals the
diagonal inner-product sum `∑ i, ⟪U i, F i⟫_𝕜`. -/
theorem trace_overlapOperator (U F : ι → E) :
    LinearMap.trace 𝕜 (EuclideanSpace 𝕜 ι) (TauCeti.overlapOperator 𝕜 U F) = ∑ i, ⟪U i, F i⟫_𝕜 := by
  classical
  rw [LinearMap.trace_eq_sum_inner (TauCeti.overlapOperator 𝕜 U F) (EuclideanSpace.basisFun ι 𝕜)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, TauCeti.overlapOperator_single, one_smul,
    EuclideanSpace.inner_single_left, map_one, one_mul, TauCeti.analysisMap_apply]

/-- On a finite-dimensional inner product space `E`, the trace of `T_F ∘ Θ_U` equals
`∑ i, ⟪U i, F i⟫_𝕜`. -/
theorem trace_synthesisMap_comp_analysisMap [FiniteDimensional 𝕜 E] (F U : ι → E) :
    LinearMap.trace 𝕜 E (TauCeti.synthesisMap 𝕜 F ∘ₗ TauCeti.analysisMap 𝕜 U) =
      ∑ i, ⟪U i, F i⟫_𝕜 := by
  rw [LinearMap.trace_comp_comm', ← TauCeti.overlapOperator_def, trace_overlapOperator]

/-- On a finite-dimensional inner product space `E`, the trace of `TauCeti.frameOperator 𝕜 Φ`
equals `∑ i, (‖Φ i‖ ^ 2 : 𝕜)`. -/
theorem trace_frameOperator [FiniteDimensional 𝕜 E] (Φ : ι → E) :
    LinearMap.trace 𝕜 E (TauCeti.frameOperator 𝕜 Φ) = ∑ i, (‖Φ i‖ ^ 2 : 𝕜) := by
  rw [TauCeti.frameOperator_def, trace_synthesisMap_comp_analysisMap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact inner_self_eq_norm_sq_to_K (Φ i)

/-- **Dimension-free zero-sum trace law (reversed order).** In any inner product space `E`, if
`∀ x : E, ∑ i, ⟪U i, x⟫_𝕜 • F i = 0`, then `∑ i, ⟪U i, F i⟫_𝕜 = 0`. -/
theorem sum_inner_rev_eq_zero_of_forall_sum_inner_smul_eq_zero {F U : ι → E}
    (h : ∀ x : E, ∑ i, ⟪U i, x⟫_𝕜 • F i = 0) :
    ∑ i, ⟪U i, F i⟫_𝕜 = 0 := by
  let W : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range F ∪ Set.range U)
  have hfin : (Set.range F ∪ Set.range U).Finite := (Set.finite_range F).union (Set.finite_range U)
  have hfd : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 hfin
  let FW : ι → W := fun i ↦ ⟨F i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩
  let UW : ι → W := fun i ↦ ⟨U i, Submodule.subset_span (Or.inr ⟨i, rfl⟩)⟩
  have hzero : TauCeti.synthesisMap 𝕜 FW ∘ₗ TauCeti.analysisMap 𝕜 UW = 0 := by
    ext w
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, TauCeti.synthesisMap_apply,
      TauCeti.analysisMap_apply, Submodule.coe_zero]
    change W.subtype (∑ i : ι, ⟪UW i, w⟫_𝕜 • FW i) = 0
    rw [map_sum]
    simpa only [map_smul, Submodule.coe_subtype, Submodule.coe_inner] using h (w : E)
  have htr := trace_synthesisMap_comp_analysisMap (𝕜 := 𝕜) FW UW
  rw [hzero, map_zero] at htr
  simpa only [Submodule.coe_inner] using htr.symm

/-- **Dimension-free zero-sum trace law.** In any inner product space `E`, if
`∀ x : E, ∑ i, ⟪U i, x⟫_𝕜 • F i = 0`, then `∑ i, ⟪F i, U i⟫_𝕜 = 0`. -/
theorem sum_inner_eq_zero_of_forall_sum_inner_smul_eq_zero {F U : ι → E}
    (h : ∀ x : E, ∑ i, ⟪U i, x⟫_𝕜 • F i = 0) :
    ∑ i, ⟪F i, U i⟫_𝕜 = 0 :=
  sum_inner_rev_eq_zero_of_forall_sum_inner_smul_eq_zero (forall_sum_inner_smul_eq_zero_comm.mp h)

/-- Real-part corollary of the zero-sum trace law: if `∀ x : E, ∑ i, ⟪U i, x⟫_𝕜 • F i = 0`, then
`RCLike.re (∑ i, ⟪F i, U i⟫_𝕜) = 0`. -/
theorem re_sum_inner_eq_zero_of_forall_sum_inner_smul_eq_zero {F U : ι → E}
    (h : ∀ x : E, ∑ i, ⟪U i, x⟫_𝕜 • F i = 0) :
    RCLike.re (∑ i, ⟪F i, U i⟫_𝕜) = 0 := by
  rw [sum_inner_eq_zero_of_forall_sum_inner_smul_eq_zero h, map_zero]

/-- **Dual-pair trace law.** For every dual pair `(Φ, Ψ)` in `E`, the inner products
`∑ i, ⟪Φ i, Ψ i⟫_𝕜` sum to `(Module.finrank 𝕜 E : 𝕜)` without assuming `[FiniteDimensional 𝕜 E]`
a priori. -/
theorem IsDual.sum_inner_eq_finrank {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    ∑ i, ⟪Φ i, Ψ i⟫_𝕜 = (Module.finrank 𝕜 E : 𝕜) := by
  have : FiniteDimensional 𝕜 E := h.finiteDimensional
  rw [← trace_synthesisMap_comp_analysisMap Ψ Φ,
    isDual_iff_synthesisMap_comp_analysisMap_left.mp h, LinearMap.trace_id]

/-- Reversed-order dual-pair trace law `∑ i, ⟪Ψ i, Φ i⟫_𝕜 = (Module.finrank 𝕜 E : 𝕜)`. -/
theorem IsDual.sum_inner_rev_eq_finrank {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    ∑ i, ⟪Ψ i, Φ i⟫_𝕜 = (Module.finrank 𝕜 E : 𝕜) :=
  h.symm.sum_inner_eq_finrank

/-- Real-part dual-pair trace law `RCLike.re (∑ i, ⟪Φ i, Ψ i⟫_𝕜) = Module.finrank 𝕜 E`. -/
theorem IsDual.re_sum_inner_eq_finrank {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    RCLike.re (∑ i, ⟪Φ i, Ψ i⟫_𝕜) = (Module.finrank 𝕜 E : ℝ) := by
  rw [h.sum_inner_eq_finrank, RCLike.natCast_re]

/-- **Canonical Parseval squared-norm trace law.** For any finite frame `Φ` in a complete inner
product space `E`, `∑ i, ‖canonicalParseval 𝕜 Φ i‖ ^ 2 = (Module.finrank 𝕜 E : ℝ)` without an
explicit `[FiniteDimensional 𝕜 E]` hypothesis. -/
theorem IsFrame.sum_norm_canonicalParseval_sq_eq_finrank [CompleteSpace E]
    [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    ∑ i, ‖canonicalParseval 𝕜 Φ i‖ ^ 2 = (Module.finrank 𝕜 E : ℝ) := by
  have : FiniteDimensional 𝕜 E := IsFrame.finiteDimensional hΦ
  exact hΦ.isParseval_canonicalParseval.sum_norm_sq_eq_finrank

end TraceLaws

/-! ### Non-Vacuity and Non-Canonical Dual Separation Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Redundant `3`-element frame `(e₀, e₁, e₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def redundantFrameFinTwo : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![0, 1]

/-- One-parameter affine family `(e₀, t • e₁, (1 - t) • e₁)` of dual frames for
`redundantFrameFinTwo`, interpolating between the canonical dual (`t = 1 / 2`) and single-erasure
duals (`t = 0` and `t = 1`). -/
@[expose]
def obliqueDualRedundantFrameFinTwo (t : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => t • WithLp.toLp 2 ![0, 1]
  | 2 => (1 - t) • WithLp.toLp 2 ![0, 1]

/-- Every member `obliqueDualRedundantFrameFinTwo t` (`t : ℝ`) is dual to `redundantFrameFinTwo`. -/
theorem isDual_redundantFrameFinTwo_obliqueDual (t : ℝ) :
    IsDual ℝ redundantFrameFinTwo (obliqueDualRedundantFrameFinTwo t) := by
  rw [isDual_iff_forall_sum_inner_smul_right]
  intro x
  ext j
  rw [Fin.sum_univ_three]
  fin_cases j
  · simp [redundantFrameFinTwo, obliqueDualRedundantFrameFinTwo,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  · simp only [Fin.mk_one, Fin.isValue, redundantFrameFinTwo, obliqueDualRedundantFrameFinTwo,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- `redundantFrameFinTwo` is a finite frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_redundantFrameFinTwo : IsFrame ℝ redundantFrameFinTwo :=
  (isDual_redundantFrameFinTwo_obliqueDual 0).isFrame_left

/-- Non-uniqueness witness: `t ↦ obliqueDualRedundantFrameFinTwo t` is injective, exhibiting
infinitely many distinct dual frames of `redundantFrameFinTwo`. -/
theorem injective_obliqueDualRedundantFrameFinTwo :
    Function.Injective obliqueDualRedundantFrameFinTwo := by
  intro s t hst
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (congrFun hst 1)
  simpa [obliqueDualRedundantFrameFinTwo] using h1

/-- Non-vacuity witness on an overcomplete equal-norm Parseval frame: the `3`-vector Mercedes--Benz
frame on `EuclideanSpace ℝ (Fin 2)` is self-dual. -/
theorem isDual_mercedesBenzParsevalFrameFinTwo_self :
    IsDual ℝ mercedesBenzParsevalFrameFinTwo mercedesBenzParsevalFrameFinTwo :=
  IsParseval.isDual_self isEqualNormParseval_mercedesBenzParsevalFrameFinTwo.isParseval

end Witnesses

end PaperLib.FiniteFrame
