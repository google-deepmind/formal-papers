module

public import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis

import Mathlib.Analysis.PSeries

/-!
# Frame Sequences, Synthesis Characterization, and Dual-Frame Reconstruction

Theory of Hilbert-space frame sequences over `𝕜` (`[RCLike 𝕜]`) on an arbitrary index type `ι`
without separability or countability hypotheses. A family `v : ι → H` is an `(A, B)`-frame sequence
if `0 < A ≤ B` and the frame inequalities hold on its closed linear span
`V := (Submodule.span 𝕜 (Set.range v)).topologicalClosure`.

## Main declarations

- Predicates & API (`InnerProductSpace`): `IsFrameSequenceWithBounds`, `IsFrameSequence`,
  `IsTightFrameSequenceWithBound`, `IsParsevalFrameSequence` (`_def` and `@[simp, grind =]`
  `*_iff`), `IsFrameSequenceWithBounds.mono`.
- Closed-span reduction & invariances (`InnerProductSpace`):
  `isFrameSequenceWithBounds_iff_isHilbertFrame_subtype`,
  `IsHilbertFrame.isFrameSequenceWithBounds`, `IsTightFrame.isTightFrameSequenceWithBound`,
  `IsParsevalFrame.isParsevalFrameSequence`, `IsFrameSequenceWithBounds.isHilbertFrame_of_dense`,
  `isHilbertFrame_iff_isFrameSequenceWithBounds_and_dense`,
  `IsFrameSequenceWithBounds.isBesselFamily`, `Orthonormal.isParsevalFrameSequence`,
  `Orthonormal.isFrameSequence`, `IsRieszSequence.isFrameSequenceWithBounds`,
  `IsRieszSequence.isFrameSequence`, `isFrameSequenceWithBounds_comp_equiv_iff`,
  `isFrameSequenceWithBounds_map_linearIsometryEquiv_iff`.
- Synthesis-operator characterization (`InnerProductSpace`):
  `IsFrameSequenceWithBounds.synthesisCLM_bounds_orth_ker`,
  `isFrameSequenceWithBounds_iff_synthesis_orth_ker`,
  `isFrameSequenceWithBounds_iff_summable_and_synthesis_orth_ker`,
  `isFrameSequence_iff_synthesis_orth_ker`.
- General dual-frame reconstruction (`InnerProductSpace`):
  `hasSum_inner_smul_of_mem_topologicalClosure`, `isFrameSequenceWithBounds_of_hasSum_inner`,
  `isFrameSequence_of_hasSum_inner`, `hasSum_inner_smul_of_tendsto_sum_range`,
  `tendsto_sum_range_inner_smul_of_mem_topologicalClosure`,
  `isFrameSequenceWithBounds_of_tendsto_sum_range_inner`,
  `isFrameSequence_of_tendsto_sum_range_inner`, `tendsto_sum_range_inner_smul_of_nat_bessel`,
  `isFrameSequence_of_nat_bessel_tendsto_sum_range`.
- Witnesses (`InnerProductSpace`): `shiftedBasisL2`, `isParsevalFrameSequence_shiftedBasisL2`,
  `single_zero_notMem_topologicalClosure_shiftedBasisL2`, `not_isHilbertFrame_shiftedBasisL2`,
  `exists_parsevalFrameSequence_not_isHilbertFrame_l2`, `exists_bessel_reconstruction_sharpness`.

## References

* Prasadini Mahapatra, Divya Singh, *Properties of translates of frames on Vilenkin group*,
  arXiv:2205.06248 (2022) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace InnerProductSpace

/-! ### Frame sequence definitions and basic API -/

section Defs

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- An indexed family `v : ι → H` over `𝕜` is an `(A, B)`-frame sequence if `0 < A ≤ B` and,
for every `x` in `(Submodule.span 𝕜 (Set.range v)).topologicalClosure`, `(‖⟪v i, x⟫_𝕜‖ ^ 2)`
is summable with sum in `[A * ‖x‖ ^ 2, B * ‖x‖ ^ 2]`. -/
def IsFrameSequenceWithBounds (v : ι → H) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧
    ∀ x ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure,
      Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
        A * ‖x‖ ^ 2 ≤ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
        (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsFrameSequenceWithBounds`. -/
theorem isFrameSequenceWithBounds_def (v : ι → H) (A B : ℝ) :
    IsFrameSequenceWithBounds 𝕜 v A B =
      (0 < A ∧ A ≤ B ∧
        ∀ x ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure,
          Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
            A * ‖x‖ ^ 2 ≤ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
            (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2) := by rfl

/-- Characterization of `InnerProductSpace.IsFrameSequenceWithBounds`. -/
@[simp, grind =]
theorem isFrameSequenceWithBounds_iff {v : ι → H} {A B : ℝ} :
    IsFrameSequenceWithBounds 𝕜 v A B ↔
      0 < A ∧ A ≤ B ∧
        ∀ x ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure,
          Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
            A * ‖x‖ ^ 2 ≤ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
            (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2 := by rfl

/-- Positivity of the lower bound `A` of an `(A, B)`-frame sequence. -/
theorem IsFrameSequenceWithBounds.pos {v : ι → H} {A B : ℝ}
    (hf : IsFrameSequenceWithBounds 𝕜 v A B) : 0 < A := hf.1

/-- Ordering `A ≤ B` of the bounds of an `(A, B)`-frame sequence. -/
theorem IsFrameSequenceWithBounds.le {v : ι → H} {A B : ℝ}
    (hf : IsFrameSequenceWithBounds 𝕜 v A B) : A ≤ B := hf.2.1

/-- Summability of `i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2` on the closed span of a frame sequence. -/
theorem IsFrameSequenceWithBounds.summable {v : ι → H} {A B : ℝ}
    (hf : IsFrameSequenceWithBounds 𝕜 v A B) {x : H}
    (hx : x ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure) :
    Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) := (hf.2.2 x hx).1

/-- Lower frame-sequence bound `A * ‖x‖ ^ 2 ≤ ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2` on the closed span. -/
theorem IsFrameSequenceWithBounds.le_tsum {v : ι → H} {A B : ℝ}
    (hf : IsFrameSequenceWithBounds 𝕜 v A B) {x : H}
    (hx : x ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure) :
    A * ‖x‖ ^ 2 ≤ ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := (hf.2.2 x hx).2.1

/-- Upper frame-sequence bound `∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2` on the closed span. -/
theorem IsFrameSequenceWithBounds.tsum_le {v : ι → H} {A B : ℝ}
    (hf : IsFrameSequenceWithBounds 𝕜 v A B) {x : H}
    (hx : x ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure) :
    (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2 := (hf.2.2 x hx).2.2

/-- Monotonicity of frame-sequence bounds: widening `[A, B]` to `[A', B']` with `0 < A' ≤ A`
and `B ≤ B'` preserves `IsFrameSequenceWithBounds`. -/
theorem IsFrameSequenceWithBounds.mono {v : ι → H} {A B A' B' : ℝ}
    (hf : IsFrameSequenceWithBounds 𝕜 v A B) (hA' : 0 < A') (hAA' : A' ≤ A) (hBB' : B ≤ B') :
    IsFrameSequenceWithBounds 𝕜 v A' B' :=
  ⟨hA', hAA'.trans (hf.le.trans hBB'), fun x hx ↦
    ⟨hf.summable hx,
      (mul_le_mul_of_nonneg_right hAA' (sq_nonneg ‖x‖)).trans (hf.le_tsum hx),
      (hf.tsum_le hx).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖x‖))⟩⟩

variable (𝕜) in
/-- An indexed family `v : ι → H` over `𝕜` is a frame sequence if there exist bounds `A, B : ℝ`
such that `IsFrameSequenceWithBounds 𝕜 v A B`. -/
def IsFrameSequence (v : ι → H) : Prop := ∃ A B : ℝ, IsFrameSequenceWithBounds 𝕜 v A B

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsFrameSequence`. -/
theorem isFrameSequence_def (v : ι → H) :
    IsFrameSequence 𝕜 v = ∃ A B : ℝ, IsFrameSequenceWithBounds 𝕜 v A B := by rfl

/-- Characterization of `InnerProductSpace.IsFrameSequence`. -/
@[simp, grind =]
theorem isFrameSequence_iff {v : ι → H} :
    IsFrameSequence 𝕜 v ↔ ∃ A B : ℝ, IsFrameSequenceWithBounds 𝕜 v A B := by rfl

/-- An `(A, B)`-frame sequence is a frame sequence. -/
theorem IsFrameSequenceWithBounds.isFrameSequence {v : ι → H} {A B : ℝ}
    (hf : IsFrameSequenceWithBounds 𝕜 v A B) : IsFrameSequence 𝕜 v := ⟨A, B, hf⟩

variable (𝕜) in
/-- An `A`-tight frame sequence is an `(A, A)`-frame sequence. -/
def IsTightFrameSequenceWithBound (v : ι → H) (A : ℝ) : Prop :=
  IsFrameSequenceWithBounds 𝕜 v A A

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsTightFrameSequenceWithBound`. -/
theorem isTightFrameSequenceWithBound_def (v : ι → H) (A : ℝ) :
    IsTightFrameSequenceWithBound 𝕜 v A = IsFrameSequenceWithBounds 𝕜 v A A := by rfl

/-- Characterization of `InnerProductSpace.IsTightFrameSequenceWithBound`. -/
@[simp, grind =]
theorem isTightFrameSequenceWithBound_iff {v : ι → H} {A : ℝ} :
    IsTightFrameSequenceWithBound 𝕜 v A ↔ IsFrameSequenceWithBounds 𝕜 v A A := by rfl

/-- An `A`-tight frame sequence is a frame sequence. -/
theorem IsTightFrameSequenceWithBound.isFrameSequence {v : ι → H} {A : ℝ}
    (hf : IsTightFrameSequenceWithBound 𝕜 v A) : IsFrameSequence 𝕜 v := ⟨A, A, hf⟩

variable (𝕜) in
/-- A Parseval frame sequence is a `(1, 1)`-frame sequence. -/
def IsParsevalFrameSequence (v : ι → H) : Prop := IsFrameSequenceWithBounds 𝕜 v 1 1

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsParsevalFrameSequence`. -/
theorem isParsevalFrameSequence_def (v : ι → H) :
    IsParsevalFrameSequence 𝕜 v = IsFrameSequenceWithBounds 𝕜 v 1 1 := by rfl

/-- Characterization of `InnerProductSpace.IsParsevalFrameSequence`. -/
@[simp, grind =]
theorem isParsevalFrameSequence_iff {v : ι → H} :
    IsParsevalFrameSequence 𝕜 v ↔ IsFrameSequenceWithBounds 𝕜 v 1 1 := by rfl

/-- A Parseval frame sequence is a `1`-tight frame sequence. -/
theorem IsParsevalFrameSequence.isTightFrameSequenceWithBound {v : ι → H}
    (hf : IsParsevalFrameSequence 𝕜 v) : IsTightFrameSequenceWithBound 𝕜 v 1 := hf

/-- A Parseval frame sequence is a frame sequence. -/
theorem IsParsevalFrameSequence.isFrameSequence {v : ι → H}
    (hf : IsParsevalFrameSequence 𝕜 v) : IsFrameSequence 𝕜 v := ⟨1, 1, hf⟩

end Defs

/-! ### Closed-span subtype equivalence, Bessel projection, and invariances -/

section SubspaceAndInvariance

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma mem_topologicalClosure_span_of_index (v : ι → H) (i : ι) :
    v i ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)

/-- A family `v : ι → H` is an `(A, B)`-frame sequence iff its corestriction to the closed
linear span `V := (Submodule.span 𝕜 (Set.range v)).topologicalClosure` is an `(A, B)`-Hilbert
frame on `V`. -/
theorem isFrameSequenceWithBounds_iff_isHilbertFrame_subtype {v : ι → H} {A B : ℝ} :
    IsFrameSequenceWithBounds 𝕜 v A B ↔
      IsHilbertFrame 𝕜
        (fun i : ι ↦ (⟨v i, Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨i, rfl⟩)⟩ :
          (Submodule.span 𝕜 (Set.range v)).topologicalClosure))
        A B := by
  simp only [isFrameSequenceWithBounds_iff, isHilbertFrame_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h y ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa [Submodule.coe_inner] using h (y : H) y.property
  · simpa [Submodule.coe_inner] using h ⟨x, hx⟩

/-- Every `(A, B)`-Hilbert frame on `H` is an `(A, B)`-frame sequence in `H`. -/
theorem IsHilbertFrame.isFrameSequenceWithBounds {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) : IsFrameSequenceWithBounds 𝕜 v A B := by
  obtain ⟨hA, hAB, hbound⟩ := isHilbertFrame_iff.mp hf
  exact isFrameSequenceWithBounds_iff.mpr ⟨hA, hAB, fun x _ ↦ hbound x⟩

/-- Every `A`-tight frame on `H` is an `A`-tight frame sequence in `H`. -/
theorem IsTightFrame.isTightFrameSequenceWithBound {v : ι → H} {A : ℝ}
    (hf : IsTightFrame 𝕜 v A) : IsTightFrameSequenceWithBound 𝕜 v A :=
  (isTightFrame_iff.mp hf).isFrameSequenceWithBounds

/-- Every Parseval frame on `H` is a Parseval frame sequence in `H`. -/
theorem IsParsevalFrame.isParsevalFrameSequence {v : ι → H}
    (hf : IsParsevalFrame 𝕜 v) : IsParsevalFrameSequence 𝕜 v :=
  (isParsevalFrame_iff.mp hf).isFrameSequenceWithBounds

/-- A frame sequence with dense linear span in `H` is a Hilbert frame for `H`. -/
theorem IsFrameSequenceWithBounds.isHilbertFrame_of_dense {v : ι → H} {A B : ℝ}
    (hf : IsFrameSequenceWithBounds 𝕜 v A B)
    (hd : Dense (Submodule.span 𝕜 (Set.range v) : Set H)) : IsHilbertFrame 𝕜 v A B := by
  obtain ⟨hA, hAB, hbound⟩ := isFrameSequenceWithBounds_iff.mp hf
  have htop : (Submodule.span 𝕜 (Set.range v)).topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp hd
  refine isHilbertFrame_iff.mpr ⟨hA, hAB, fun x ↦ hbound x (by rw [htop]; trivial)⟩

/-- In a complete Hilbert space, a family is an `(A, B)`-Hilbert frame iff it is an
`(A, B)`-frame sequence with dense linear span. -/
theorem isHilbertFrame_iff_isFrameSequenceWithBounds_and_dense [CompleteSpace H] {v : ι → H}
    {A B : ℝ} :
    IsHilbertFrame 𝕜 v A B ↔
      IsFrameSequenceWithBounds 𝕜 v A B ∧ Dense (Submodule.span 𝕜 (Set.range v) : Set H) := by
  refine ⟨fun hf ↦ ⟨hf.isFrameSequenceWithBounds, ?_⟩, fun ⟨hf, hd⟩ ↦ hf.isHilbertFrame_of_dense hd⟩
  let V : Submodule 𝕜 H := (Submodule.span 𝕜 (Set.range v)).topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have horth : Vᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact hf.eq_zero_of_forall_inner_eq_zero fun i ↦
      (Submodule.mem_orthogonal V x).mp hx (v i) (mem_topologicalClosure_span_of_index v i)
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  calc V = Vᗮᗮ := V.orthogonal_orthogonal.symm
    _ = (⊥ : Submodule 𝕜 H)ᗮ := by rw [horth]
    _ = ⊤ := Submodule.bot_orthogonal_eq_top

/-- Every `(A, B)`-frame sequence in a complete Hilbert space `H` is a `B`-Bessel family in `H`,
via orthogonal projection onto `(Submodule.span 𝕜 (Set.range v)).topologicalClosure`. -/
theorem IsFrameSequenceWithBounds.isBesselFamily [CompleteSpace H] {v : ι → H} {A B : ℝ}
    (hf : IsFrameSequenceWithBounds 𝕜 v A B) : IsBesselFamily 𝕜 v B := by
  let V : Submodule 𝕜 H := (Submodule.span 𝕜 (Set.range v)).topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine isBesselFamily_iff.mpr ⟨(hf.pos.trans_le hf.le).le, fun x ↦ ?_⟩
  have hinner : ∀ i : ι, ⟪v i, x⟫_𝕜 = ⟪v i, V.starProjection x⟫_𝕜 := fun i ↦ by
    have hsub : ⟪v i, x - V.starProjection x⟫_𝕜 = 0 := inner_eq_zero_symm.mp
      (Submodule.starProjection_inner_eq_zero x (v i) (mem_topologicalClosure_span_of_index v i))
    rwa [inner_sub_right, sub_eq_zero] at hsub
  simp_rw [hinner]
  refine ⟨hf.summable (V.starProjection_apply_mem x), ?_⟩
  calc (∑' i, ‖⟪v i, V.starProjection x⟫_𝕜‖ ^ 2)
      ≤ B * ‖V.starProjection x‖ ^ 2 := hf.tsum_le (V.starProjection_apply_mem x)
    _ ≤ B * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (V.norm_starProjection_apply_le x) 2)
        (hf.pos.trans_le hf.le).le

/-- Every orthonormal family in an inner product space is a `(1, 1)`-Parseval frame sequence. -/
theorem _root_.Orthonormal.isParsevalFrameSequence {v : ι → H} (hv : Orthonormal 𝕜 v) :
    IsParsevalFrameSequence 𝕜 v := by
  classical
  have hbes : IsBesselFamily 𝕜 v 1 := hv.isBesselFamily
  let T : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 := hbes.analysisCLM
  have hspan_eq : ∀ y ∈ Submodule.span 𝕜 (Set.range v), ‖T y‖ = ‖y‖ := by
    intro y hy
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
    rw [Finsupp.sum]
    have hnorm_sq : ‖∑ i ∈ c.support, c i • v i‖ ^ 2 = ∑ i ∈ c.support, ‖c i‖ ^ 2 := by
      simpa [LinearIsometry.toSpanSingleton_apply] using
        hv.orthogonalFamily.norm_sum (fun i ↦ c i) c.support
    have hT_sq : ‖T (∑ i ∈ c.support, c i • v i)‖ ^ 2 = ∑ i ∈ c.support, ‖c i‖ ^ 2 := by
      rw [hbes.norm_analysisCLM_apply_sq]
      have hterm : ∀ i : ι, ‖⟪v i, ∑ j ∈ c.support, c j • v j⟫_𝕜‖ ^ 2 =
          if i ∈ c.support then ‖c i‖ ^ 2 else 0 := fun i ↦ by
        rw [inner_sum]
        have hinner : ∀ j ∈ c.support, ⟪v i, c j • v j⟫_𝕜 = if j = i then c i else 0 :=
          fun j _ ↦ by
            rw [inner_smul_right]
            by_cases hij : j = i
            · subst hij; rw [inner_self_eq_norm_sq_to_K, hv.1 j]; simp
            · rw [hv.2 (Ne.symm hij), mul_zero]
              by_cases hji : j = i
              · exact absurd hji hij
              · simp [hji]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
        split_ifs with hi <;> simp
      simp_rw [hterm]
      rw [tsum_eq_sum (s := c.support) fun i hi ↦ by simp [hi]]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    rw [← Real.sqrt_sq (norm_nonneg (T _)), hT_sq, ← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hclosure_eq : ∀ x ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure,
      ‖T x‖ = ‖x‖ := fun x hx ↦
    closure_minimal (fun y hy ↦ hspan_eq y hy)
      (isClosed_eq T.continuous.norm continuous_norm) hx
  refine isParsevalFrameSequence_iff.mpr
    (isFrameSequenceWithBounds_iff.mpr ⟨zero_lt_one, le_rfl, fun x hx ↦ ?_⟩)
  have hsq : ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← hbes.norm_analysisCLM_apply_sq]
    change ‖T x‖ ^ 2 = ‖x‖ ^ 2
    rw [hclosure_eq x hx]
  exact ⟨hbes.summable x, by simp [hsq], by simp [hsq]⟩

/-- Every orthonormal family in an inner product space is a frame sequence. -/
theorem _root_.Orthonormal.isFrameSequence {v : ι → H} (hv : Orthonormal 𝕜 v) :
    IsFrameSequence 𝕜 v := hv.isParsevalFrameSequence.isFrameSequence

/-- Every `(A, B)`-Riesz sequence in a complete Hilbert space `H` is an `(A, B)`-frame sequence. -/
theorem IsRieszSequence.isFrameSequenceWithBounds [CompleteSpace H] {v : ι → H} {A B : ℝ}
    (hr : IsRieszSequence 𝕜 v A B) : IsFrameSequenceWithBounds 𝕜 v A B := by
  let V : Submodule 𝕜 H := (Submodule.span 𝕜 (Set.range v)).topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let vSub : ι → V := fun i ↦ ⟨v i, mem_topologicalClosure_span_of_index v i⟩
  have hriesz : IsRieszSequence 𝕜 vSub A B := by
    obtain ⟨hA, hAB, hfin⟩ := isRieszSequence_iff_finset.mp hr
    refine isRieszSequence_iff_finset.mpr ⟨hA, hAB, fun s c ↦ ?_⟩
    have hnorm : ‖∑ i ∈ s, c i • vSub i‖ = ‖∑ i ∈ s, c i • v i‖ := by
      have hcoe : ((∑ i ∈ s, c i • vSub i : V) : H) = ∑ i ∈ s, c i • v i := by simp [vSub]
      rw [← hcoe]; rfl
    rw [hnorm]; exact hfin s c
  have hdense : Dense (Submodule.span 𝕜 (Set.range vSub) : Set V) := by
    rw [Metric.dense_iff]
    rintro ⟨x, hx⟩ ε hε
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε
    have hyV : y ∈ V := Submodule.le_topologicalClosure _ hy
    refine ⟨⟨y, hyV⟩, by simpa [Subtype.dist_eq, dist_comm] using hdist, ?_⟩
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
    have hmem : (∑ i ∈ c.support, c i • vSub i : V) = ⟨y, hyV⟩ := by
      ext; simpa [vSub, Finsupp.sum] using hc
    rw [← hmem]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact isFrameSequenceWithBounds_iff_isHilbertFrame_subtype.mpr
    (IsRieszBasis.isHilbertFrame (isRieszBasis_iff.mpr ⟨hriesz, hdense⟩))

/-- Every `(A, B)`-Riesz sequence in a complete Hilbert space `H` is a frame sequence. -/
theorem IsRieszSequence.isFrameSequence [CompleteSpace H] {v : ι → H} {A B : ℝ}
    (hr : IsRieszSequence 𝕜 v A B) : IsFrameSequence 𝕜 v :=
  hr.isFrameSequenceWithBounds.isFrameSequence

/-- Equivalence of `IsFrameSequenceWithBounds` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isFrameSequenceWithBounds_comp_equiv_iff {ι' : Type*} {v : ι → H} {A B : ℝ}
    (σ : ι' ≃ ι) :
    IsFrameSequenceWithBounds 𝕜 (v ∘ σ) A B ↔ IsFrameSequenceWithBounds 𝕜 v A B := by
  have hrng : Set.range (v ∘ σ) = Set.range v := σ.surjective.range_comp v
  simp only [isFrameSequenceWithBounds_iff, hrng]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  have hs := σ.summable_iff (f := fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2)
  dsimp only [Function.comp_def] at hs ⊢
  rw [hs, σ.tsum_eq (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2)]

/-- Equivalence of `IsFrameSequence` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isFrameSequence_comp_equiv_iff {ι' : Type*} {v : ι → H} (σ : ι' ≃ ι) :
    IsFrameSequence 𝕜 (v ∘ σ) ↔ IsFrameSequence 𝕜 v := by
  simp only [isFrameSequence_iff, isFrameSequenceWithBounds_comp_equiv_iff σ]

/-- Equivalence of `IsTightFrameSequenceWithBound` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isTightFrameSequenceWithBound_comp_equiv_iff {ι' : Type*} {v : ι → H} {A : ℝ}
    (σ : ι' ≃ ι) :
    IsTightFrameSequenceWithBound 𝕜 (v ∘ σ) A ↔ IsTightFrameSequenceWithBound 𝕜 v A :=
  isFrameSequenceWithBounds_comp_equiv_iff σ

/-- Equivalence of `IsParsevalFrameSequence` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isParsevalFrameSequence_comp_equiv_iff {ι' : Type*} {v : ι → H} (σ : ι' ≃ ι) :
    IsParsevalFrameSequence 𝕜 (v ∘ σ) ↔ IsParsevalFrameSequence 𝕜 v :=
  isFrameSequenceWithBounds_comp_equiv_iff σ

section MapLinearIsometryEquiv

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] {v : ι → H}

private lemma mem_topologicalClosure_span_map_linearIsometryEquiv_iff
    (e : H ≃ₗᵢ[𝕜] H') (x : H) :
    e x ∈ (Submodule.span 𝕜 (Set.range fun i ↦ e (v i))).topologicalClosure ↔
      x ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure := by
  have hmap : Submodule.map (e.toLinearEquiv : H →ₗ[𝕜] H') (Submodule.span 𝕜 (Set.range v)) =
      Submodule.span 𝕜 (Set.range fun i ↦ e (v i)) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  have hpre : e.toHomeomorph ⁻¹'
      (Submodule.span 𝕜 (Set.range fun i ↦ e (v i)) : Set H') =
      (Submodule.span 𝕜 (Set.range v) : Set H) := by
    ext y
    simp only [mem_preimage, SetLike.mem_coe, LinearIsometryEquiv.coe_toHomeomorph, ← hmap,
      Submodule.mem_map]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ e.injective hzy ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hcl : e.toHomeomorph ⁻¹'
      closure (Submodule.span 𝕜 (Set.range fun i ↦ e (v i)) : Set H') =
      closure (Submodule.span 𝕜 (Set.range v) : Set H) := by
    rw [e.toHomeomorph.preimage_closure, hpre]
  simpa only [mem_preimage, LinearIsometryEquiv.coe_toHomeomorph, ← SetLike.mem_coe,
    Submodule.topologicalClosure_coe] using Set.ext_iff.mp hcl x

private lemma inner_map_eq_inner_symm (e : H ≃ₗᵢ[𝕜] H') (x : H) (y : H') :
    ⟪e x, y⟫_𝕜 = ⟪x, e.symm y⟫_𝕜 := by
  simpa using e.inner_map_map x (e.symm y)

/-- Invariance of `IsFrameSequenceWithBounds` under a surjective linear isometry
`e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isFrameSequenceWithBounds_map_linearIsometryEquiv_iff {A B : ℝ} (e : H ≃ₗᵢ[𝕜] H') :
    IsFrameSequenceWithBounds 𝕜 (fun i ↦ e (v i)) A B ↔ IsFrameSequenceWithBounds 𝕜 v A B := by
  simp only [isFrameSequenceWithBounds_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have hex : e x ∈ (Submodule.span 𝕜 (Set.range fun i ↦ e (v i))).topologicalClosure :=
      (mem_topologicalClosure_span_map_linearIsometryEquiv_iff e x).mpr hx
    simpa [e.inner_map_map, e.norm_map] using h (e x) hex
  · have hy' : e.symm y ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure :=
      (mem_topologicalClosure_span_map_linearIsometryEquiv_iff e (e.symm y)).mp
        (by simpa using hy)
    simpa [inner_map_eq_inner_symm, e.symm.norm_map] using h (e.symm y) hy'

/-- Invariance of `IsFrameSequence` under a surjective linear isometry `e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isFrameSequence_map_linearIsometryEquiv_iff (e : H ≃ₗᵢ[𝕜] H') :
    IsFrameSequence 𝕜 (fun i ↦ e (v i)) ↔ IsFrameSequence 𝕜 v := by
  simp only [isFrameSequence_iff, isFrameSequenceWithBounds_map_linearIsometryEquiv_iff e]

/-- Invariance of `IsTightFrameSequenceWithBound` under a surjective linear isometry
`e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isTightFrameSequenceWithBound_map_linearIsometryEquiv_iff {A : ℝ} (e : H ≃ₗᵢ[𝕜] H') :
    IsTightFrameSequenceWithBound 𝕜 (fun i ↦ e (v i)) A ↔
      IsTightFrameSequenceWithBound 𝕜 v A :=
  isFrameSequenceWithBounds_map_linearIsometryEquiv_iff e

/-- Invariance of `IsParsevalFrameSequence` under a surjective linear isometry
`e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isParsevalFrameSequence_map_linearIsometryEquiv_iff (e : H ≃ₗᵢ[𝕜] H') :
    IsParsevalFrameSequence 𝕜 (fun i ↦ e (v i)) ↔ IsParsevalFrameSequence 𝕜 v :=
  isFrameSequenceWithBounds_map_linearIsometryEquiv_iff e

end MapLinearIsometryEquiv

end SubspaceAndInvariance

/-! ### Synthesis-operator characterization of frame sequences -/

section SynthesisCharacterization

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma synthesisCLM_eq_subtypeL_comp {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B)
    (hvSub : IsBesselFamily 𝕜
      (fun i : ι ↦ (⟨v i, mem_topologicalClosure_span_of_index v i⟩ :
        (Submodule.span 𝕜 (Set.range v)).topologicalClosure)) B)
    (c : lp (fun _ : ι ↦ 𝕜) 2) :
    hv.synthesisCLM c =
      (Submodule.span 𝕜 (Set.range v)).topologicalClosure.subtypeL (hvSub.synthesisCLM c) := by
  let V := (Submodule.span 𝕜 (Set.range v)).topologicalClosure
  exact (hv.hasSum_synthesisCLM c).unique (V.subtypeL.hasSum (hvSub.hasSum_synthesisCLM c))

private lemma synthesisCLM_apply_orth_proj {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B)
    (c : lp (fun _ : ι ↦ 𝕜) 2) :
    let K : Submodule 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) :=
      LinearMap.ker (hv.synthesisCLM : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H)
    have : CompleteSpace K :=
      (isClosed_eq hv.synthesisCLM.continuous continuous_zero).completeSpace_coe
    hv.synthesisCLM (Kᗮ.starProjection c) = hv.synthesisCLM c := by
  intro K hK
  have hsub : c - Kᗮ.starProjection c ∈ K := by
    simpa only [K.orthogonal_orthogonal] using Kᗮ.sub_starProjection_mem_orthogonal c
  have hzero : hv.synthesisCLM (c - Kᗮ.starProjection c) = 0 := hsub
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.symm

/-- On `(ker T_v^*)ᗮ`, the synthesis operator `T_v^*` of an `(A, B)`-frame sequence satisfies
`A * ‖c‖ ^ 2 ≤ ‖T_v^* c‖ ^ 2 ≤ B * ‖c‖ ^ 2`. -/
theorem IsFrameSequenceWithBounds.synthesisCLM_bounds_orth_ker {v : ι → H} {A B : ℝ}
    (hf : IsFrameSequenceWithBounds 𝕜 v A B) :
    ∀ c ∈ (LinearMap.ker (hf.isBesselFamily.synthesisCLM :
        lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H))ᗮ,
      A * ‖c‖ ^ 2 ≤ ‖hf.isBesselFamily.synthesisCLM c‖ ^ 2 ∧
        ‖hf.isBesselFamily.synthesisCLM c‖ ^ 2 ≤ B * ‖c‖ ^ 2 := by
  let V : Submodule 𝕜 H := (Submodule.span 𝕜 (Set.range v)).topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let vSub : ι → V := fun i ↦ ⟨v i, mem_topologicalClosure_span_of_index v i⟩
  have hfSub : IsHilbertFrame 𝕜 vSub A B :=
    isFrameSequenceWithBounds_iff_isHilbertFrame_subtype.mp hf
  have hbes := hf.isBesselFamily
  have hbesSub := hfSub.isBesselFamily
  let T := hbes.synthesisCLM
  let U := hbesSub.synthesisCLM
  have hT_eq : ∀ c : lp (fun _ : ι ↦ 𝕜) 2, T c = V.subtypeL (U c) :=
    synthesisCLM_eq_subtypeL_comp hbes hbesSub
  have hker_eq : LinearMap.ker (T : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H) =
      LinearMap.ker (U : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] V) := by
    ext c
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hT_eq c]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  have hlow_range : ∀ d ∈ hbesSub.analysisCLM.range, A * ‖d‖ ^ 2 ≤ ‖T d‖ ^ 2 := by
    rintro d ⟨y, rfl⟩
    rw [hT_eq]
    change A * ‖hbesSub.analysisCLM y‖ ^ 2 ≤ ‖U (hbesSub.analysisCLM y)‖ ^ 2
    have hUy : U (hbesSub.analysisCLM y) = hfSub.frameEquiv y := by
      rw [hfSub.frameEquiv_apply, IsBesselFamily.frameCLM_apply]
    have hre : RCLike.re ⟪hfSub.frameEquiv.symm (U (hbesSub.analysisCLM y)),
        U (hbesSub.analysisCLM y)⟫_𝕜 = ‖hbesSub.analysisCLM y‖ ^ 2 := by
      rw [hUy, hfSub.frameEquiv.symm_apply_apply, hfSub.frameEquiv_apply, inner_re_symm,
        hbesSub.re_inner_frameCLM_self, hbesSub.norm_analysisCLM_apply_sq]
    have hbd := (hfSub.re_inner_frameEquiv_symm_bounds (U (hbesSub.analysisCLM y))).2
    rw [hre] at hbd
    exact (le_inv_mul_iff₀ hf.pos).mp hbd
  have hlow_closure : ∀ c ∈ hbesSub.analysisCLM.range.topologicalClosure,
      A * ‖c‖ ^ 2 ≤ ‖T c‖ ^ 2 := fun c hc ↦
    closure_minimal (fun d hd ↦ hlow_range d hd)
      (isClosed_le (continuous_const.mul (continuous_norm.pow 2)) (T.continuous.norm.pow 2)) hc
  intro c hc
  rw [hker_eq] at hc
  have horth : (LinearMap.ker (U : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] V))ᗮ =
      hbesSub.analysisCLM.range.topologicalClosure := by
    have hker := U.orthogonal_ker
    rw [hbesSub.adjoint_synthesisCLM] at hker
    exact hker
  rw [horth] at hc
  refine ⟨hlow_closure c hc, ?_⟩
  calc ‖T c‖ ^ 2 ≤ (‖T‖ * ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm c) 2
    _ ≤ (√B * ‖c‖) ^ 2 := by gcongr; exact hbes.norm_synthesisCLM_le
    _ = B * ‖c‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hbes.nonneg]

/-- **Synthesis-operator characterization of frame sequences**: for `0 < A ≤ B` in a complete
Hilbert space `H`, `v : ι → H` is an `(A, B)`-frame sequence iff `v` is `B`-Bessel and its
synthesis operator `T_v^*` satisfies `A * ‖c‖ ^ 2 ≤ ‖T_v^* c‖ ^ 2 ≤ B * ‖c‖ ^ 2` for all
`c ∈ (LinearMap.ker T_v^*)ᗮ`. -/
theorem isFrameSequenceWithBounds_iff_synthesis_orth_ker {v : ι → H} {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) :
    IsFrameSequenceWithBounds 𝕜 v A B ↔
      ∃ hv : IsBesselFamily 𝕜 v B,
        ∀ c ∈ (LinearMap.ker (hv.synthesisCLM : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H))ᗮ,
          A * ‖c‖ ^ 2 ≤ ‖hv.synthesisCLM c‖ ^ 2 ∧ ‖hv.synthesisCLM c‖ ^ 2 ≤ B * ‖c‖ ^ 2 := by
  refine ⟨fun hf ↦ ⟨hf.isBesselFamily, hf.synthesisCLM_bounds_orth_ker⟩, ?_⟩
  rintro ⟨hv, hker_bd⟩
  let V : Submodule 𝕜 H := (Submodule.span 𝕜 (Set.range v)).topologicalClosure
  let T := hv.synthesisCLM
  let K : Submodule 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) := LinearMap.ker (T : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H)
  have : CompleteSpace K := (isClosed_eq T.continuous continuous_zero).completeSpace_coe
  have : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  let T_orth : Kᗮ →L[𝕜] H := T.comp Kᗮ.subtypeL
  let cA : ℝ≥0 := ⟨(√A)⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg A)⟩
  have hanti : AntilipschitzWith cA T_orth :=
    T_orth.antilipschitz_of_bound fun c ↦ by
      change ‖c‖ ≤ (√A)⁻¹ * ‖T_orth c‖
      refine (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hA)).mpr ?_
      rw [← Real.sqrt_sq (norm_nonneg (T_orth c)), ← Real.sqrt_sq (norm_nonneg c),
        ← Real.sqrt_mul hA.le]
      exact Real.sqrt_le_sqrt (hker_bd c.val c.property).1
  have hrange_eq : T.range = T_orth.range := by
    refine le_antisymm ?_ ?_
    · rintro y ⟨c, rfl⟩
      exact ⟨⟨Kᗮ.starProjection c, Kᗮ.starProjection_apply_mem c⟩,
        synthesisCLM_apply_orth_proj hv c⟩
    · rintro y ⟨⟨c, _⟩, rfl⟩; exact ⟨c, rfl⟩
  have hT_closed : IsClosed (T.range : Set H) := by
    rw [hrange_eq]; exact hanti.isClosed_range T_orth.uniformContinuous
  have hT_range_eq_V : T.range = V := by
    refine le_antisymm ?_ ?_
    · rintro y ⟨c, rfl⟩
      exact mem_closure_of_tendsto (hv.hasSum_synthesisCLM c)
        (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩))
    · refine (Submodule.span 𝕜 (Set.range v)).topologicalClosure_minimal
        (Submodule.span_le.mpr ?_) hT_closed
      rintro y ⟨i, rfl⟩
      classical
      exact ⟨lp.single 2 i (1 : 𝕜), by simp [T]⟩
  refine isFrameSequenceWithBounds_iff.mpr ⟨hA, hAB, fun x hx ↦ ⟨hv.summable x, ?_, hv.tsum_le x⟩⟩
  have hx_range : x ∈ T_orth.range := by rw [← hrange_eq, hT_range_eq_V]; exact hx
  obtain ⟨⟨c, hc_mem⟩, hcx⟩ := hx_range
  change T c = x at hcx
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero, zero_pow two_ne_zero, mul_zero]; exact tsum_nonneg fun _ ↦ sq_nonneg _
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hc_norm : ‖c‖ ≤ (√A)⁻¹ * ‖x‖ := by
    have hlow := (hker_bd c hc_mem).1; rw [hcx] at hlow
    have hsqrt : √A * ‖c‖ ≤ ‖x‖ := by
      rw [← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hA.le]
      exact Real.sqrt_le_sqrt hlow
    exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hA)).mpr hsqrt
  have hinner : ‖x‖ * ‖x‖ ≤ ‖x‖ * ((√A)⁻¹ * ‖hv.analysisCLM x‖) := by
    calc ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq _).symm
      _ = RCLike.re ⟪x, x⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) x).symm
      _ = RCLike.re ⟪T c, x⟫_𝕜 := by rw [hcx]
      _ = RCLike.re ⟪c, hv.analysisCLM x⟫_𝕜 := by rw [hv.inner_synthesisCLM_left]
      _ ≤ ‖c‖ * ‖hv.analysisCLM x‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ((√A)⁻¹ * ‖x‖) * ‖hv.analysisCLM x‖ :=
          mul_le_mul_of_nonneg_right hc_norm (norm_nonneg _)
      _ = ‖x‖ * ((√A)⁻¹ * ‖hv.analysisCLM x‖) := by ring
  have hnorm_le : √A * ‖x‖ ≤ ‖hv.analysisCLM x‖ :=
    (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hA)).mp (le_of_mul_le_mul_left hinner hx_pos)
  rw [← hv.norm_analysisCLM_apply_sq]
  calc A * ‖x‖ ^ 2 = (√A * ‖x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hA.le]
    _ ≤ ‖hv.analysisCLM x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hnorm_le 2

/-- **Summable synthesis characterization of frame sequences**: for `0 < A ≤ B` in a complete
Hilbert space `H`, `v : ι → H` is an `(A, B)`-frame sequence iff `i ↦ c i • v i` is summable for
all `c : ℓ²(ι, 𝕜)` and its synthesis operator `T : ℓ²(ι, 𝕜) →L[𝕜] H` satisfies
`A * ‖c‖ ^ 2 ≤ ‖T c‖ ^ 2 ≤ B * ‖c‖ ^ 2` for all `c ∈ (LinearMap.ker T)ᗮ`. -/
theorem isFrameSequenceWithBounds_iff_summable_and_synthesis_orth_ker {v : ι → H} {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) :
    IsFrameSequenceWithBounds 𝕜 v A B ↔
      (∀ c : lp (fun _ : ι ↦ 𝕜) 2, Summable (fun i ↦ c i • v i)) ∧
        ∃ T : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H,
          (∀ c : lp (fun _ : ι ↦ 𝕜) 2, HasSum (fun i ↦ c i • v i) (T c)) ∧
          ∀ c ∈ (LinearMap.ker (T : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H))ᗮ,
            A * ‖c‖ ^ 2 ≤ ‖T c‖ ^ 2 ∧ ‖T c‖ ^ 2 ≤ B * ‖c‖ ^ 2 := by
  refine ⟨fun hf ↦ ?_, fun ⟨hsum, T, hT, hker_bd⟩ ↦ ?_⟩
  · have hv := hf.isBesselFamily
    refine ⟨isBesselFamily_iff_summable_lp_smul.mp ⟨B, hv⟩,
      hv.synthesisCLM, hv.hasSum_synthesisCLM, hf.synthesisCLM_bounds_orth_ker⟩
  · obtain ⟨B', hv'⟩ := isBesselFamily_iff_summable_lp_smul.mpr hsum
    have hTeq : hv'.synthesisCLM = T :=
      ContinuousLinearMap.ext fun c ↦ (hv'.hasSum_synthesisCLM c).unique (hT c)
    subst hTeq
    let K : Submodule 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) :=
      LinearMap.ker (hv'.synthesisCLM : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H)
    have : CompleteSpace K :=
      (isClosed_eq hv'.synthesisCLM.continuous continuous_zero).completeSpace_coe
    have hB_nonneg : 0 ≤ B := (hA.trans_le hAB).le
    have hsyn_norm : ‖hv'.synthesisCLM‖ ≤ √B := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg B) fun c ↦ ?_
      let p : lp (fun _ : ι ↦ 𝕜) 2 := Kᗮ.starProjection c
      have hsq : ‖hv'.synthesisCLM c‖ ^ 2 ≤ B * ‖c‖ ^ 2 := by
        calc ‖hv'.synthesisCLM c‖ ^ 2
              = ‖hv'.synthesisCLM p‖ ^ 2 := by rw [synthesisCLM_apply_orth_proj hv' c]
          _ ≤ B * ‖p‖ ^ 2 := (hker_bd p (Kᗮ.starProjection_apply_mem c)).2
          _ ≤ B * ‖c‖ ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (Kᗮ.norm_starProjection_apply_le c) 2) hB_nonneg
      rw [← Real.sqrt_sq (norm_nonneg (hv'.synthesisCLM c)),
        ← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul hB_nonneg]
      exact Real.sqrt_le_sqrt hsq
    have hvB : IsBesselFamily 𝕜 v B := by
      refine isBesselFamily_iff.mpr ⟨hB_nonneg, fun x ↦ ⟨hv'.summable x, ?_⟩⟩
      have hana_norm : ‖hv'.analysisCLM‖ ≤ √B := by
        rw [← hv'.adjoint_synthesisCLM, LinearIsometryEquiv.norm_map]; exact hsyn_norm
      rw [← hv'.norm_analysisCLM_apply_sq]
      calc ‖hv'.analysisCLM x‖ ^ 2 ≤ (‖hv'.analysisCLM‖ * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hv'.analysisCLM.le_opNorm x) 2
        _ ≤ (√B * ‖x‖) ^ 2 := by gcongr
        _ = B * ‖x‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB_nonneg]
    have hs_eq : hvB.synthesisCLM = hv'.synthesisCLM :=
      ContinuousLinearMap.ext fun c ↦
        (hvB.hasSum_synthesisCLM c).unique (hv'.hasSum_synthesisCLM c)
    refine (isFrameSequenceWithBounds_iff_synthesis_orth_ker hA hAB).mpr ⟨hvB, fun c hc ↦ ?_⟩
    rw [hs_eq]; exact hker_bd c (by simpa [hs_eq] using hc)

/-- Existential synthesis-operator characterization of frame sequences in a complete Hilbert
space `H`: `v` is a frame sequence iff `v` is `B`-Bessel for some `B ≥ 0` and `hv.synthesisCLM` is
bounded below on `(LinearMap.ker hv.synthesisCLM)ᗮ`. -/
theorem isFrameSequence_iff_synthesis_orth_ker {v : ι → H} :
    IsFrameSequence 𝕜 v ↔
      ∃ B : ℝ, ∃ hv : IsBesselFamily 𝕜 v B, ∃ A > 0,
        ∀ c ∈ (LinearMap.ker (hv.synthesisCLM : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H))ᗮ,
          A * ‖c‖ ^ 2 ≤ ‖hv.synthesisCLM c‖ ^ 2 := by
  refine ⟨fun ⟨A, B, hf⟩ ↦
      ⟨B, hf.isBesselFamily, A, hf.pos, fun c hc ↦ (hf.synthesisCLM_bounds_orth_ker c hc).1⟩,
    fun ⟨B, hv, A, hA, hlow⟩ ↦ ?_⟩
  have hle : A ≤ max A B := le_max_left A B
  have hv' : IsBesselFamily 𝕜 v (max A B) := hv.mono (le_max_right A B)
  have hsyn_eq : hv'.synthesisCLM = hv.synthesisCLM :=
    ContinuousLinearMap.ext fun c ↦ (hv'.hasSum_synthesisCLM c).unique (hv.hasSum_synthesisCLM c)
  refine ⟨A, max A B, (isFrameSequenceWithBounds_iff_synthesis_orth_ker hA hle).mpr
    ⟨hv', fun c hc ↦ ?_⟩⟩
  rw [hsyn_eq]
  refine ⟨hlow c (by simpa [hsyn_eq] using hc), ?_⟩
  calc ‖hv.synthesisCLM c‖ ^ 2 ≤ (‖hv.synthesisCLM‖ * ‖c‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hv.synthesisCLM.le_opNorm c) 2
    _ ≤ (√B * ‖c‖) ^ 2 := by gcongr; exact hv.norm_synthesisCLM_le
    _ = B * ‖c‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hv.nonneg]
    _ ≤ max A B * ‖c‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right A B) (sq_nonneg _)

end SynthesisCharacterization

/-! ### General Hilbert-space dual-frame reconstruction lemma (`bessel1`) -/

section DualFrameReconstruction

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- **Dual-frame closed-span reconstruction (`bessel1`, part (a))**: if `f, g : ι → H` are Bessel
families in a complete Hilbert space `H` satisfying `HasSum (fun k ↦ ⟪g k, f j⟫_𝕜 • f k) (f j)`
for all `j : ι`, then `HasSum (fun k ↦ ⟪g k, x⟫_𝕜 • f k) x` holds for every `x` in the closed
linear span `(Submodule.span 𝕜 (Set.range f)).topologicalClosure`. -/
theorem hasSum_inner_smul_of_mem_topologicalClosure {f g : ι → H} {Bf Bg : ℝ}
    (hf : IsBesselFamily 𝕜 f Bf) (hg : IsBesselFamily 𝕜 g Bg)
    (hrec : ∀ j : ι, HasSum (fun k ↦ ⟪g k, f j⟫_𝕜 • f k) (f j))
    {x : H} (hx : x ∈ (Submodule.span 𝕜 (Set.range f)).topologicalClosure) :
    HasSum (fun k ↦ ⟪g k, x⟫_𝕜 • f k) x := by
  let L : H →L[𝕜] H := hf.synthesisCLM.comp hg.analysisCLM
  have hL_hasSum : ∀ y : H, HasSum (fun k ↦ ⟪g k, y⟫_𝕜 • f k) (L y) := fun y ↦ by
    simpa [L, ContinuousLinearMap.comp_apply, IsBesselFamily.analysisCLM_apply] using
      hf.hasSum_synthesisCLM (hg.analysisCLM y)
  have hL_gen : ∀ j : ι, L (f j) = f j := fun j ↦ (hL_hasSum (f j)).unique (hrec j)
  have hL_closure : ∀ y ∈ (Submodule.span 𝕜 (Set.range f)).topologicalClosure, L y = y := by
    let E : Submodule 𝕜 H := LinearMap.eqLocus (L : H →ₗ[𝕜] H) LinearMap.id
    have hE_span : Submodule.span 𝕜 (Set.range f) ≤ E := Submodule.span_le.mpr (by
      rintro _ ⟨j, rfl⟩; exact hL_gen j)
    exact fun y hy ↦ (Submodule.span 𝕜 (Set.range f)).topologicalClosure_minimal
      hE_span (isClosed_eq L.continuous continuous_id) hy
  simpa [hL_closure x hx] using hL_hasSum x

/-- **Dual-frame quantitative frame-sequence lemma (`bessel1`, part (b), explicit bounds)**: if
`f, g : ι → H` are `Bf`- and `Bg`-Bessel families (`0 < Bg`) in a complete Hilbert space `H`
satisfying `HasSum (fun k ↦ ⟪g k, f j⟫_𝕜 • f k) (f j)` for all `j : ι`, then `f` is a
`(Bg⁻¹, max Bg⁻¹ Bf)`-frame sequence. -/
theorem isFrameSequenceWithBounds_of_hasSum_inner {f g : ι → H} {Bf Bg : ℝ}
    (hf : IsBesselFamily 𝕜 f Bf) (hg : IsBesselFamily 𝕜 g Bg) (hBg : 0 < Bg)
    (hrec : ∀ j : ι, HasSum (fun k ↦ ⟪g k, f j⟫_𝕜 • f k) (f j)) :
    IsFrameSequenceWithBounds 𝕜 f Bg⁻¹ (max Bg⁻¹ Bf) := by
  refine isFrameSequenceWithBounds_iff.mpr
    ⟨inv_pos.mpr hBg, le_max_left _ _, fun x hx ↦ ⟨hf.summable x, ?_, ?_⟩⟩
  · by_cases hx0 : x = 0
    · rw [hx0, norm_zero, zero_pow two_ne_zero, mul_zero]; exact tsum_nonneg fun _ ↦ sq_nonneg _
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hhas : HasSum (fun k ↦ ⟪g k, x⟫_𝕜 • f k) x :=
      hasSum_inner_smul_of_mem_topologicalClosure hf hg hrec hx
    have hsyn : hf.synthesisCLM (hg.analysisCLM x) = x := by
      have hhas' : HasSum (fun k ↦ ⟪g k, x⟫_𝕜 • f k) (hf.synthesisCLM (hg.analysisCLM x)) := by
        simpa [IsBesselFamily.analysisCLM_apply] using hf.hasSum_synthesisCLM (hg.analysisCLM x)
      exact hhas'.unique hhas
    have hg_norm : ‖hg.analysisCLM x‖ ≤ √Bg * ‖x‖ :=
      (hg.analysisCLM.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hg.norm_analysisCLM_le (norm_nonneg x))
    have hinner : ‖x‖ * ‖x‖ ≤ ‖x‖ * (√Bg * ‖hf.analysisCLM x‖) := by
      calc ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq _).symm
        _ = RCLike.re ⟪x, x⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) x).symm
        _ = RCLike.re ⟪hf.synthesisCLM (hg.analysisCLM x), x⟫_𝕜 := by rw [hsyn]
        _ = RCLike.re ⟪hg.analysisCLM x, hf.analysisCLM x⟫_𝕜 := by
            rw [hf.inner_synthesisCLM_left]
        _ ≤ ‖hg.analysisCLM x‖ * ‖hf.analysisCLM x‖ :=
            (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ (√Bg * ‖x‖) * ‖hf.analysisCLM x‖ :=
            mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
        _ = ‖x‖ * (√Bg * ‖hf.analysisCLM x‖) := by ring
    have hmul : ‖x‖ ≤ √Bg * ‖hf.analysisCLM x‖ := le_of_mul_le_mul_left hinner hx_pos
    have hsq : ‖x‖ ^ 2 ≤ Bg * ∑' k, ‖⟪f k, x⟫_𝕜‖ ^ 2 := by
      rw [← hf.norm_analysisCLM_apply_sq]
      calc ‖x‖ ^ 2 ≤ (√Bg * ‖hf.analysisCLM x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmul 2
        _ = Bg * ‖hf.analysisCLM x‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hBg.le]
    exact (inv_mul_le_iff₀ hBg).mpr hsq
  · exact (hf.tsum_le x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- **General Hilbert-space dual-frame reconstruction lemma (`bessel1`, part (b))**: if
`f, g : ι → H` are Bessel families in a complete Hilbert space `H` satisfying
`HasSum (fun k ↦ ⟪g k, f j⟫_𝕜 • f k) (f j)` for all `j : ι`, then `f` is a frame sequence. -/
theorem isFrameSequence_of_hasSum_inner {f g : ι → H} {Bf Bg : ℝ}
    (hf : IsBesselFamily 𝕜 f Bf) (hg : IsBesselFamily 𝕜 g Bg)
    (hrec : ∀ j : ι, HasSum (fun k ↦ ⟪g k, f j⟫_𝕜 • f k) (f j)) : IsFrameSequence 𝕜 f :=
  (isFrameSequenceWithBounds_of_hasSum_inner hf
    (hg.mono (le_add_of_nonneg_right zero_le_one))
    (add_pos_of_nonneg_of_pos hg.nonneg zero_lt_one) hrec).isFrameSequence

/-- Upgrading generator-wise ordered `ℕ`-series convergence to unconditional `HasSum` for Bessel
families `f, g : ℕ → H`. -/
theorem hasSum_inner_smul_of_tendsto_sum_range {f g : ℕ → H} {Bf Bg : ℝ}
    (hf : IsBesselFamily 𝕜 f Bf) (hg : IsBesselFamily 𝕜 g Bg)
    (hrec : ∀ j : ℕ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪g k, f j⟫_𝕜 • f k) atTop (𝓝 (f j)))
    (j : ℕ) : HasSum (fun k ↦ ⟪g k, f j⟫_𝕜 • f k) (f j) := by
  have hhas : HasSum (fun k ↦ ⟪g k, f j⟫_𝕜 • f k) (hf.synthesisCLM (hg.analysisCLM (f j))) := by
    simpa [IsBesselFamily.analysisCLM_apply] using hf.hasSum_synthesisCLM (hg.analysisCLM (f j))
  have heq : hf.synthesisCLM (hg.analysisCLM (f j)) = f j :=
    tendsto_nhds_unique hhas.tendsto_sum_nat (hrec j)
  nth_rw 2 [← heq]; exact hhas

/-- Ordered `ℕ`-series dual-frame closed-span reconstruction for Bessel families `f, g : ℕ → H`. -/
theorem tendsto_sum_range_inner_smul_of_mem_topologicalClosure {f g : ℕ → H} {Bf Bg : ℝ}
    (hf : IsBesselFamily 𝕜 f Bf) (hg : IsBesselFamily 𝕜 g Bg)
    (hrec : ∀ j : ℕ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪g k, f j⟫_𝕜 • f k) atTop (𝓝 (f j)))
    {x : H} (hx : x ∈ (Submodule.span 𝕜 (Set.range f)).topologicalClosure) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪g k, x⟫_𝕜 • f k) atTop (𝓝 x) :=
  (hasSum_inner_smul_of_mem_topologicalClosure hf hg
    (hasSum_inner_smul_of_tendsto_sum_range hf hg hrec) hx).tendsto_sum_nat

/-- Ordered `ℕ`-series dual-frame quantitative frame-sequence lemma (`0 < Bg`). -/
theorem isFrameSequenceWithBounds_of_tendsto_sum_range_inner {f g : ℕ → H} {Bf Bg : ℝ}
    (hf : IsBesselFamily 𝕜 f Bf) (hg : IsBesselFamily 𝕜 g Bg) (hBg : 0 < Bg)
    (hrec : ∀ j : ℕ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪g k, f j⟫_𝕜 • f k) atTop (𝓝 (f j))) :
    IsFrameSequenceWithBounds 𝕜 f Bg⁻¹ (max Bg⁻¹ Bf) :=
  isFrameSequenceWithBounds_of_hasSum_inner hf hg hBg
    (hasSum_inner_smul_of_tendsto_sum_range hf hg hrec)

/-- Ordered `ℕ`-series dual-frame sequence lemma from Bessel hypotheses. -/
theorem isFrameSequence_of_tendsto_sum_range_inner {f g : ℕ → H} {Bf Bg : ℝ}
    (hf : IsBesselFamily 𝕜 f Bf) (hg : IsBesselFamily 𝕜 g Bg)
    (hrec : ∀ j : ℕ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪g k, f j⟫_𝕜 • f k) atTop (𝓝 (f j))) :
    IsFrameSequence 𝕜 f :=
  isFrameSequence_of_hasSum_inner hf hg (hasSum_inner_smul_of_tendsto_sum_range hf hg hrec)

/-- Ordered `ℕ`-series closed-span reconstruction via `isBesselFamily_nat_iff_tendsto_sum_range`. -/
theorem tendsto_sum_range_inner_smul_of_nat_bessel {f g : ℕ → H}
    (hf : ∀ c : lp (fun _ : ℕ ↦ 𝕜) 2,
      ∃ x : H, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, c k • f k) atTop (𝓝 x))
    (hg : ∀ c : lp (fun _ : ℕ ↦ 𝕜) 2,
      ∃ y : H, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, c k • g k) atTop (𝓝 y))
    (hrec : ∀ j : ℕ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪g k, f j⟫_𝕜 • f k) atTop (𝓝 (f j)))
    {x : H} (hx : x ∈ (Submodule.span 𝕜 (Set.range f)).topologicalClosure) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪g k, x⟫_𝕜 • f k) atTop (𝓝 x) := by
  obtain ⟨_, hBf⟩ := isBesselFamily_nat_iff_tendsto_sum_range.mpr hf
  obtain ⟨_, hBg⟩ := isBesselFamily_nat_iff_tendsto_sum_range.mpr hg
  exact tendsto_sum_range_inner_smul_of_mem_topologicalClosure hBf hBg hrec hx

/-- Ordered `ℕ`-series frame-sequence lemma via `isBesselFamily_nat_iff_tendsto_sum_range`. -/
theorem isFrameSequence_of_nat_bessel_tendsto_sum_range {f g : ℕ → H}
    (hf : ∀ c : lp (fun _ : ℕ ↦ 𝕜) 2,
      ∃ x : H, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, c k • f k) atTop (𝓝 x))
    (hg : ∀ c : lp (fun _ : ℕ ↦ 𝕜) 2,
      ∃ y : H, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, c k • g k) atTop (𝓝 y))
    (hrec : ∀ j : ℕ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪g k, f j⟫_𝕜 • f k) atTop (𝓝 (f j))) :
    IsFrameSequence 𝕜 f := by
  obtain ⟨_, hBf⟩ := isBesselFamily_nat_iff_tendsto_sum_range.mpr hf
  obtain ⟨_, hBg⟩ := isBesselFamily_nat_iff_tendsto_sum_range.mpr hg
  exact isFrameSequence_of_tendsto_sum_range_inner hBf hBg hrec

end DualFrameReconstruction

/-! ### Non-vacuity and sharpness witnesses on `ℓ²(ℕ, ℂ)` -/

section Witnesses

/-- Shifted standard basis `n ↦ lp.single 2 (n + 1) (1 : ℂ)` in `ℓ²(ℕ, ℂ)`. -/
def shiftedBasisL2 (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.single (E := fun _ : ℕ ↦ ℂ) 2 (n + 1) (1 : ℂ)

/-- Definitional equation for `InnerProductSpace.shiftedBasisL2`. -/
theorem shiftedBasisL2_def (n : ℕ) :
    shiftedBasisL2 n = lp.single (E := fun _ : ℕ ↦ ℂ) 2 (n + 1) (1 : ℂ) := by rfl

/-- Coordinate evaluation of `InnerProductSpace.shiftedBasisL2`. -/
@[simp, grind =]
theorem shiftedBasisL2_apply (n k : ℕ) :
    (shiftedBasisL2 n : ℕ → ℂ) k = if k = n + 1 then 1 else 0 := by
  simp [shiftedBasisL2, lp.single_apply, Pi.single_apply]

/-- The shifted standard basis `shiftedBasisL2` is orthonormal in `ℓ²(ℕ, ℂ)`. -/
theorem orthonormal_shiftedBasisL2 : Orthonormal ℂ shiftedBasisL2 := by
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  rw [shiftedBasisL2_def, lp.inner_single_left]; simp [shiftedBasisL2_apply]

/-- `shiftedBasisL2` is a `(1, 1)`-Parseval frame sequence in `ℓ²(ℕ, ℂ)`. -/
theorem isParsevalFrameSequence_shiftedBasisL2 : IsParsevalFrameSequence ℂ shiftedBasisL2 :=
  orthonormal_shiftedBasisL2.isParsevalFrameSequence

/-- The vector `lp.single 2 0 (1 : ℂ)` does not lie in the closed span of `shiftedBasisL2`. -/
theorem single_zero_notMem_topologicalClosure_shiftedBasisL2 :
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) ∉
      (Submodule.span ℂ (Set.range shiftedBasisL2)).topologicalClosure := by
  let L0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0
  let Z0 : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := LinearMap.ker (L0 : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] ℂ)
  have hspan : Submodule.span ℂ (Set.range shiftedBasisL2) ≤ Z0 := Submodule.span_le.mpr (by
    rintro _ ⟨n, rfl⟩; change (shiftedBasisL2 n : ℕ → ℂ) 0 = 0; simp [shiftedBasisL2_apply])
  have hclosed : IsClosed (Z0 : Set (lp (fun _ : ℕ ↦ ℂ) 2)) :=
    isClosed_eq L0.continuous continuous_zero
  intro hmem
  have h0 : (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) : ℕ → ℂ) 0 = 0 :=
    (Submodule.span ℂ (Set.range shiftedBasisL2)).topologicalClosure_minimal hspan hclosed hmem
  simp [lp.single_apply] at h0

/-- `shiftedBasisL2` is not a Hilbert frame for the ambient space `ℓ²(ℕ, ℂ)` for any bounds. -/
theorem not_isHilbertFrame_shiftedBasisL2 (A B : ℝ) : ¬ IsHilbertFrame ℂ shiftedBasisL2 A B := by
  intro hf
  let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  have he0 : e0 = 0 := hf.eq_zero_of_forall_inner_eq_zero fun n ↦ by
    rw [shiftedBasisL2_def, lp.inner_single_left]; simp [e0, lp.single_apply]
  have hcoord := congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (u : ℕ → ℂ) 0) he0
  simp [e0, lp.single_apply] at hcoord

/-- Positive witness separating frame sequences from Hilbert frames: `shiftedBasisL2` in
`ℓ²(ℕ, ℂ)` is a `(1, 1)`-Parseval frame sequence whose closed span omits `lp.single 2 0 1`, hence
is not a Hilbert frame for `ℓ²(ℕ, ℂ)`. -/
theorem exists_parsevalFrameSequence_not_isHilbertFrame_l2 :
    ∃ v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2,
      IsParsevalFrameSequence ℂ v ∧
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) ∉
        (Submodule.span ℂ (Set.range v)).topologicalClosure ∧
      ∀ A B : ℝ, ¬ IsHilbertFrame ℂ v A B :=
  ⟨shiftedBasisL2, isParsevalFrameSequence_shiftedBasisL2,
    single_zero_notMem_topologicalClosure_shiftedBasisL2, not_isHilbertFrame_shiftedBasisL2⟩

private def scaledBasisL2 (k : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ((k + 1 : ℂ)⁻¹) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)

private def dualScaledBasisL2 (k : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  (k + 1 : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)

private def standardBasisL2 (k : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)

private def altSignBasisL2 (k : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  if Even k then lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k / 2) (1 : ℂ)
  else -(lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k / 2) (1 : ℂ))

private def altSignUnboundedDualL2 (k : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  if Even k then ((k / 2 + 2 : ℕ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k / 2) (1 : ℂ)
  else ((k / 2 + 1 : ℕ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k / 2) (1 : ℂ)

private lemma norm_nat_add_one (n : ℕ) : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
  rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma summable_lp_norm_sq (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)

private lemma tsum_lp_norm_sq (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    (∑' n : ℕ, ‖x n‖ ^ 2) = ‖x‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
  rw [h2] at hn; simpa [Real.rpow_two] using hn.symm

private lemma isBesselFamily_scaledBasisL2 : IsBesselFamily ℂ scaledBasisL2 1 := by
  refine isBesselFamily_iff.mpr ⟨zero_le_one, fun x ↦ ?_⟩
  have hxsum := summable_lp_norm_sq x
  have hle : ∀ n : ℕ, ‖⟪scaledBasisL2 n, x⟫_ℂ‖ ^ 2 ≤ ‖x n‖ ^ 2 := fun n ↦ by
    have hcoeff : ‖((n + 1 : ℂ)⁻¹)‖ ≤ 1 := by
      rw [norm_inv, inv_le_one_iff₀]; right
      exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)
    have hval : ⟪scaledBasisL2 n, x⟫_ℂ = conj ((n + 1 : ℂ)⁻¹) * x n := by
      simp [scaledBasisL2, inner_smul_left, lp.inner_single_left]
    rw [hval, norm_mul, RCLike.norm_conj, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hcoeff)
  have hsum := hxsum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle
  exact ⟨hsum, by simpa [tsum_lp_norm_sq x] using hsum.tsum_le_tsum hle hxsum⟩

private lemma not_isFrameSequence_scaledBasisL2 : ¬ IsFrameSequence ℂ scaledBasisL2 := by
  rintro ⟨A, B, hf⟩
  obtain ⟨N, hN⟩ := exists_nat_gt A⁻¹
  let eN : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (1 : ℂ)
  have heN_mem : eN ∈ (Submodule.span ℂ (Set.range scaledBasisL2)).topologicalClosure := by
    have hmul : ((N + 1 : ℂ) • scaledBasisL2 N) = eN := by
      rw [scaledBasisL2, smul_smul, mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero N),
        one_smul]
    exact Submodule.le_topologicalClosure _ (hmul ▸ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨N, rfl⟩))
  have heN_norm : ‖eN‖ = 1 := by simp [eN, lp.norm_single]
  have hlow := hf.le_tsum heN_mem
  have hsupp : ∀ n : ℕ, n ∉ ({N} : Finset ℕ) → ‖⟪scaledBasisL2 n, eN⟫_ℂ‖ ^ 2 = 0 :=
    fun n hn ↦ by
      simp [scaledBasisL2, eN, inner_smul_left, lp.inner_single_left, lp.single_apply,
        Pi.single_eq_of_ne (show n ≠ N by simpa using hn)]
  have htsum : (∑' n : ℕ, ‖⟪scaledBasisL2 n, eN⟫_ℂ‖ ^ 2) = ((N : ℝ) + 1)⁻¹ ^ 2 := by
    rw [tsum_eq_sum hsupp, Finset.sum_singleton,
      show ⟪scaledBasisL2 N, eN⟫_ℂ = conj ((N + 1 : ℂ)⁻¹) by
        simp [scaledBasisL2, eN, inner_smul_left], RCLike.norm_conj, norm_inv,
      norm_nat_add_one N]
  rw [htsum, heN_norm, one_pow, mul_one] at hlow
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hinv_lt : ((N : ℝ) + 1)⁻¹ < A := (inv_lt_comm₀ hN1_pos hf.pos).mpr (by linarith)
  have hle1 : ((N : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
  nlinarith [inv_nonneg.mpr hN1_pos.le]

private lemma isBesselFamily_altSignBasisL2 : IsBesselFamily ℂ altSignBasisL2 2 := by
  refine isBesselFamily_iff.mpr ⟨by norm_num, fun x ↦ ?_⟩
  have hxsum := summable_lp_norm_sq x
  have hhalf : ∀ k : ℕ, ‖⟪altSignBasisL2 k, x⟫_ℂ‖ ^ 2 = ‖x (k / 2)‖ ^ 2 := fun k ↦ by
    by_cases hk : Even k
    · simp [altSignBasisL2, hk, lp.inner_single_left]
    · simp [altSignBasisL2, hk, inner_neg_left, lp.inner_single_left]
  have heven : Summable (fun m : ℕ ↦ ‖⟪altSignBasisL2 (2 * m), x⟫_ℂ‖ ^ 2) := by
    simpa [hhalf] using hxsum
  have hodd : Summable (fun m : ℕ ↦ ‖⟪altSignBasisL2 (2 * m + 1), x⟫_ℂ‖ ^ 2) := by
    simpa [hhalf, Nat.mul_add_div (by decide : 0 < 2)] using hxsum
  refine ⟨heven.even_add_odd hodd, ?_⟩
  rw [← tsum_even_add_odd heven hodd]
  simp_rw [hhalf, Nat.mul_div_right _ (by decide : 0 < 2),
    Nat.mul_add_div (by decide : 0 < 2), show 1 / 2 = 0 by decide, add_zero, tsum_lp_norm_sq x]
  linarith

private lemma not_isBesselFamily_of_unbounded_single {g : ℕ → lp (fun _ : ℕ ↦ ℂ) 2}
    (hgrow : ∀ N : ℕ, ∃ k : ℕ,
      (N : ℝ) + 1 ≤ ‖⟪g k, lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (1 : ℂ)⟫_ℂ‖)
    (B : ℝ) : ¬ IsBesselFamily ℂ g B := by
  intro hg
  obtain ⟨N, hN⟩ := exists_nat_gt B
  obtain ⟨k, hk⟩ := hgrow N
  let eN : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (1 : ℂ)
  have heN : ‖eN‖ = 1 := by simp [eN, lp.norm_single]
  have hsingle : ‖⟪g k, eN⟫_ℂ‖ ^ 2 ≤ ∑' m : ℕ, ‖⟪g m, eN⟫_ℂ‖ ^ 2 :=
    (hg.summable eN).le_tsum k fun _ _ ↦ sq_nonneg _
  have htsum := hg.tsum_le eN
  rw [heN, one_pow, mul_one] at htsum
  have hsq : (N : ℝ) + 1 ≤ ‖⟪g k, eN⟫_ℂ‖ ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  linarith [hsq.trans (hsingle.trans htsum)]

private lemma invNatL2_memℓp : Memℓp (fun n : ℕ ↦ ((n + 1 : ℂ)⁻¹)) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine memℓp_gen ?_
  rw [h2]; simp_rw [Real.rpow_two]
  have heq : (fun n : ℕ ↦ ‖((n + 1 : ℂ)⁻¹)‖ ^ 2) =
      fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    funext n; rw [norm_inv, norm_nat_add_one n, one_div, inv_pow]; push_cast; rfl
  rw [heq]
  exact (Real.summable_one_div_nat_pow.mpr (by norm_num)).comp_injective Nat.succ_injective

private def invNatL2 : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n : ℕ ↦ ((n + 1 : ℂ)⁻¹), invNatL2_memℓp⟩

private lemma hasSum_dualScaledBasisL2 (j : ℕ) :
    HasSum (fun k ↦ ⟪dualScaledBasisL2 k, scaledBasisL2 j⟫_ℂ • scaledBasisL2 k)
      (scaledBasisL2 j) := by
  have hterm : (fun k : ℕ ↦ ⟪dualScaledBasisL2 k, scaledBasisL2 j⟫_ℂ • scaledBasisL2 k) =
      fun k ↦ if k = j then scaledBasisL2 j else 0 := by
    funext k
    by_cases hkj : k = j
    · subst hkj
      have hinner : ⟪dualScaledBasisL2 k, scaledBasisL2 k⟫_ℂ = 1 := by
        simp only [dualScaledBasisL2, scaledBasisL2, inner_smul_left, inner_smul_right,
          lp.inner_single_left, lp.single_apply, Pi.single_eq_same, RCLike.inner_apply, map_one,
          mul_one]
        rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.conj_ofReal]
        exact inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k)
      simp [hinner]
    · have hinner : ⟪dualScaledBasisL2 k, scaledBasisL2 j⟫_ℂ = 0 := by
        simp [dualScaledBasisL2, scaledBasisL2, inner_smul_left, inner_smul_right,
          lp.inner_single_left, lp.single_apply, Ne.symm hkj]
      simp [hkj, hinner]
  rw [hterm]; exact hasSum_ite_eq j (scaledBasisL2 j)

private lemma hasSum_altSignUnboundedDualL2 (j : ℕ) :
    HasSum (fun k ↦ ⟪altSignUnboundedDualL2 k, altSignBasisL2 j⟫_ℂ • altSignBasisL2 k)
      (altSignBasisL2 j) := by
  let m : ℕ := j / 2
  have hsupp : ∀ k : ℕ, k ∉ ({2 * m, 2 * m + 1} : Finset ℕ) →
      ⟪altSignUnboundedDualL2 k, altSignBasisL2 j⟫_ℂ • altSignBasisL2 k = 0 := fun k hk ↦ by
    have hne1 : k ≠ 2 * m := fun h ↦ hk (by simp [h])
    have hne2 : k ≠ 2 * m + 1 := fun h ↦ hk (by simp [h])
    have hdiv_ne : k / 2 ≠ m := by omega
    have hinner : ⟪altSignUnboundedDualL2 k, altSignBasisL2 j⟫_ℂ = 0 := by
      by_cases hk_even : Even k <;> by_cases hj_even : Even j <;>
        simp [altSignUnboundedDualL2, altSignBasisL2, hk_even, hj_even, inner_smul_left,
          inner_neg_right, lp.inner_single_left, lp.single_apply, hdiv_ne.symm, m]
    simp [hinner]
  have hfin : ∑ k ∈ ({2 * m, 2 * m + 1} : Finset ℕ),
      ⟪altSignUnboundedDualL2 k, altSignBasisL2 j⟫_ℂ • altSignBasisL2 k = altSignBasisL2 j := by
    rw [Finset.sum_pair (by omega : (2 * m : ℕ) ≠ 2 * m + 1)]
    have hev : Even (2 * m) := even_two_mul m
    have hodd : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
    have hd1 : (2 * m) / 2 = m := by omega
    have hd2 : (2 * m + 1) / 2 = m := by omega
    by_cases hj : Even j
    · have h1 : ⟪altSignUnboundedDualL2 (2 * m), altSignBasisL2 j⟫_ℂ = ((m : ℂ) + 2) := by
        simp [altSignUnboundedDualL2, altSignBasisL2, hev, hj, hd1, m, inner_smul_left, map_ofNat]
      have h2 : ⟪altSignUnboundedDualL2 (2 * m + 1), altSignBasisL2 j⟫_ℂ = ((m : ℂ) + 1) := by
        simp [altSignUnboundedDualL2, altSignBasisL2, hodd, hj, hd2, m, inner_smul_left]
      rw [h1, h2]
      simp only [altSignBasisL2, hev, hodd, hd1, hd2, ↓reduceIte, hj]
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, show ((m : ℂ) + 2) - ((m : ℂ) + 1) = 1 by ring,
        one_smul]
    · have h1 : ⟪altSignUnboundedDualL2 (2 * m), altSignBasisL2 j⟫_ℂ = -((m : ℂ) + 2) := by
        simp [altSignUnboundedDualL2, altSignBasisL2, hev, hj, hd1, m, inner_smul_left,
          inner_neg_right, map_ofNat]
      have h2 : ⟪altSignUnboundedDualL2 (2 * m + 1), altSignBasisL2 j⟫_ℂ = -((m : ℂ) + 1) := by
        simp [altSignUnboundedDualL2, altSignBasisL2, hodd, hj, hd2, m, inner_smul_left,
          inner_neg_right]
      rw [h1, h2]
      simp only [altSignBasisL2, hev, hodd, hd1, hd2, ↓reduceIte, hj]
      change -((m : ℂ) + 2) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 m (1 : ℂ) +
          -((m : ℂ) + 1) • (-lp.single (E := fun _ : ℕ ↦ ℂ) 2 m (1 : ℂ)) =
        -lp.single (E := fun _ : ℕ ↦ ℂ) 2 m (1 : ℂ)
      module
  simpa [hfin] using hasSum_sum_of_ne_finset_zero hsupp

private lemma not_hasSum_altSignUnboundedDualL2_invNatL2 :
    ¬ HasSum (fun k ↦ ⟪altSignUnboundedDualL2 k, invNatL2⟫_ℂ • altSignBasisL2 k) invNatL2 := by
  intro hhas
  have htend : Tendsto (fun k : ℕ ↦ ⟪altSignUnboundedDualL2 k, invNatL2⟫_ℂ • altSignBasisL2 k)
      cofinite (𝓝 0) := hhas.summable.tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at htend
  have hnat : Tendsto (fun n : ℕ ↦ ⟪altSignUnboundedDualL2 (2 * n), invNatL2⟫_ℂ •
      altSignBasisL2 (2 * n)) atTop (𝓝 0) :=
    htend.comp (strictMono_mul_left_of_pos zero_lt_two).tendsto_atTop
  have hnorm : Tendsto (fun n : ℕ ↦ ‖⟪altSignUnboundedDualL2 (2 * n), invNatL2⟫_ℂ •
      altSignBasisL2 (2 * n)‖) atTop (𝓝 0) := by simpa using hnat.norm
  have hge1 : ∀ n : ℕ, 1 ≤ ‖⟪altSignUnboundedDualL2 (2 * n), invNatL2⟫_ℂ •
      altSignBasisL2 (2 * n)‖ := fun n ↦ by
    have hev : Even (2 * n) := even_two_mul n
    have hd : (2 * n) / 2 = n := by omega
    have hinner : ⟪altSignUnboundedDualL2 (2 * n), invNatL2⟫_ℂ =
        ((n : ℂ) + 2) * ((n + 1 : ℂ)⁻¹) := by
      simp [altSignUnboundedDualL2, hev, hd, inner_smul_left, lp.inner_single_left, invNatL2,
        map_ofNat]
    have hsingle_norm : ‖altSignBasisL2 (2 * n)‖ = 1 := by
      simp [altSignBasisL2, hev, lp.norm_single]
    rw [norm_smul, hsingle_norm, mul_one, hinner, norm_mul, norm_inv, norm_nat_add_one n,
      show ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 by
        rw [show (n : ℂ) + 2 = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    linarith
  have h0_ge1 : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm (Eventually.of_forall hge1)
  linarith

/-- Sharpness witnesses for the general dual-frame reconstruction lemma (`bessel1`) on `ℓ²(ℕ, ℂ)`:
1. Failure of the Bessel condition on `g` breaks the frame-sequence conclusion;
2. Failure of the Bessel condition on `g` breaks closed-span reconstruction even when `f` is a
   `2`-Bessel frame;
3. Missing generator reconstruction breaks both `IsFrameSequence` and reconstruction even when
   both `f` and `g` are `1`-Bessel. -/
theorem exists_bessel_reconstruction_sharpness :
    (∃ f g : ℕ → lp (fun _ : ℕ ↦ ℂ) 2,
      IsBesselFamily ℂ f 1 ∧
      (∀ j : ℕ, HasSum (fun k ↦ ⟪g k, f j⟫_ℂ • f k) (f j)) ∧
      (∀ B : ℝ, ¬ IsBesselFamily ℂ g B) ∧
      ¬ IsFrameSequence ℂ f) ∧
    (∃ f g : ℕ → lp (fun _ : ℕ ↦ ℂ) 2,
      IsBesselFamily ℂ f 2 ∧
      (∀ j : ℕ, HasSum (fun k ↦ ⟪g k, f j⟫_ℂ • f k) (f j)) ∧
      (∀ B : ℝ, ¬ IsBesselFamily ℂ g B) ∧
      ∃ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosure,
        ¬ HasSum (fun k ↦ ⟪g k, x⟫_ℂ • f k) x) ∧
    (∃ f g : ℕ → lp (fun _ : ℕ ↦ ℂ) 2,
      IsBesselFamily ℂ f 1 ∧ IsBesselFamily ℂ g 1 ∧
      (¬ ∀ j : ℕ, HasSum (fun k ↦ ⟪g k, f j⟫_ℂ • f k) (f j)) ∧
      ¬ IsFrameSequence ℂ f ∧
      ∃ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosure,
        ¬ HasSum (fun k ↦ ⟪g k, x⟫_ℂ • f k) x) := by
  refine ⟨⟨scaledBasisL2, dualScaledBasisL2, isBesselFamily_scaledBasisL2,
      hasSum_dualScaledBasisL2, not_isBesselFamily_of_unbounded_single (fun N ↦ ⟨N, ?_⟩),
      not_isFrameSequence_scaledBasisL2⟩,
    ⟨altSignBasisL2, altSignUnboundedDualL2, isBesselFamily_altSignBasisL2,
      hasSum_altSignUnboundedDualL2,
      not_isBesselFamily_of_unbounded_single (fun N ↦ ⟨2 * N + 1, ?_⟩),
      invNatL2, ?_, not_hasSum_altSignUnboundedDualL2_invNatL2⟩,
    ⟨scaledBasisL2, standardBasisL2, isBesselFamily_scaledBasisL2, ?_, ?_,
      not_isFrameSequence_scaledBasisL2, lp.single 2 1 (1 : ℂ), ?_, ?_⟩⟩
  · have hinner : ⟪dualScaledBasisL2 N, lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (1 : ℂ)⟫_ℂ =
        ((N : ℂ) + 1) := by simp [dualScaledBasisL2, inner_smul_left]
    rw [hinner, norm_nat_add_one N]
  · have hodd : ¬ Even (2 * N + 1) := Nat.not_even_two_mul_add_one N
    have hdiv : (2 * N + 1) / 2 = N := by omega
    have hinner : ⟪altSignUnboundedDualL2 (2 * N + 1),
        lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (1 : ℂ)⟫_ℂ = ((N : ℂ) + 1) := by
      simp [altSignUnboundedDualL2, hodd, hdiv, inner_smul_left]
    rw [hinner, norm_nat_add_one N]
  · have hdense : (Submodule.span ℂ (Set.range altSignBasisL2)).topologicalClosure = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hhas := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top x
      refine mem_closure_of_tendsto hhas (Eventually.of_forall fun F ↦ Submodule.sum_mem _ ?_)
      intro n _
      have hsmul : lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (x n) = x n • altSignBasisL2 (2 * n) := by
        have h1 := lp.single_smul (E := fun _ : ℕ ↦ ℂ) 2 n (x n) (1 : ℂ)
        simp only [smul_eq_mul, mul_one] at h1
        simpa [altSignBasisL2, even_two_mul n] using h1
      rw [hsmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2 * n, rfl⟩)
    rw [hdense]; trivial
  · refine Orthonormal.isBesselFamily (orthonormal_iff_ite.mpr fun m n ↦ ?_)
    rw [standardBasisL2, lp.inner_single_left]
    simp [standardBasisL2, lp.single_apply, Pi.single_apply]
  · intro hall
    have h1 := hall 1
    have hterm : (fun k : ℕ ↦ ⟪standardBasisL2 k, scaledBasisL2 1⟫_ℂ • scaledBasisL2 k) =
        fun k ↦ if k = 1 then (2⁻¹ : ℂ) • scaledBasisL2 1 else 0 := by
      funext k
      by_cases hk : k = 1
      · subst hk
        have hinner : ⟪standardBasisL2 1, scaledBasisL2 1⟫_ℂ = (2⁻¹ : ℂ) := by
          simp only [standardBasisL2, scaledBasisL2, inner_smul_right, lp.inner_single_left,
            lp.single_apply, Pi.single_eq_same]
          norm_num
        simp [hinner]
      · have hinner : ⟪standardBasisL2 k, scaledBasisL2 1⟫_ℂ = 0 := by
          simp [standardBasisL2, scaledBasisL2, inner_smul_right, lp.inner_single_left,
            lp.single_apply, Ne.symm hk]
        simp [hk, hinner]
    rw [hterm] at h1
    have heq := (hasSum_ite_eq 1 ((2⁻¹ : ℂ) • scaledBasisL2 1)).unique h1
    have hcoord := congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (u : ℕ → ℂ) 1) heq
    simp [scaledBasisL2, lp.single_apply] at hcoord
  · refine Submodule.le_topologicalClosure _ ?_
    have hmul : ((2 : ℂ) • scaledBasisL2 1) = lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ) := by
      rw [scaledBasisL2, smul_smul]; norm_num
    rw [← hmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · intro hhas
    have hterm : (fun k : ℕ ↦ ⟪standardBasisL2 k, lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ)⟫_ℂ •
        scaledBasisL2 k) = fun k ↦ if k = 1 then scaledBasisL2 1 else 0 := by
      funext k
      by_cases hk : k = 1
      · subst hk; simp [standardBasisL2]
      · simp [standardBasisL2, hk, lp.inner_single_left, lp.single_apply]
    rw [hterm] at hhas
    have heq := (hasSum_ite_eq 1 (scaledBasisL2 1)).unique hhas
    have hcoord := congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (u : ℕ → ℂ) 1) heq
    simp [scaledBasisL2, lp.single_apply] at hcoord

end Witnesses

end InnerProductSpace
