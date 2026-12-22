module

public import PaperLib.Analysis.InnerProductSpace.BesselCharacterization
public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.InnerProductSpace.Adjoint
import PaperLib.Analysis.OperatorDilation.MonotoneLimit

/-!
# Semi-Frames, Reproducing Pairs, and Unbounded Frame Operators

Total families, upper/lower semi-frames, reproducing/weakly dual pairs, bounded-operator Riesz basis
characterizations, and unbounded analysis, synthesis, frame, and Gram operators (`LinearPMap`) over
`[RCLike 𝕜]`, after Casazza, Christensen, Li, and Lindner (2002), Antoine and Balazs (2011), Balazs,
Stoeva, and Antoine (2011), Speckbacher and Balazs (2015), and Christensen (2016).

## Main declarations
- `IsTotalFamily`, `IsUpperSemiFrame`, `IsLowerSemiFrame`, `adjointEquiv_refl`,
  `conjLinearIsometryEquiv`, `IsReproducingPairWith`, `IsReproducingPair`, `IsWeaklyDualPair`,
  `hilbertBasisOfRieszBasisMap`, `isRieszBasis_exists_iff_exists_hilbertBasis_bijective`,
  `analysisPMap`, `synthesisPMap`, `framePMap`, `gramMatrix`, `gramPMap`,
  `harmonicUpperSemiFrameL2`, `weightedLowerSemiFrameL2`,
  `exists_isLowerSemiFrame_iff_exists_isBesselFamily_leftInv`.

## References

* Peter Balazs, Giorgia Bellomonte, Hessam Hosseinnezhad, *Frame-related Sequences in Chains and
  Scales of Hilbert Spaces*, arXiv:2202.08749 (2022) (source licensed under CC BY 4.0).
-/
public noncomputable section
open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp LinearPMap
namespace InnerProductSpace
section SemiFrames
variable {𝕜 H H' ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
variable (𝕜) in
/-- An indexed family `v : ι → H` over `𝕜` is total in `H` if its `𝕜`-linear span is dense. -/
@[expose] def IsTotalFamily (v : ι → H) : Prop := Dense (Submodule.span 𝕜 (Set.range v) : Set H)

variable (𝕜) in
/-- Definitional unfolding of `IsTotalFamily 𝕜 v`. -/
theorem isTotalFamily_def (v : ι → H) :
    IsTotalFamily 𝕜 v = Dense (Submodule.span 𝕜 (Set.range v) : Set H) := rfl

/-- Equivalence characterization of `IsTotalFamily 𝕜 v`. -/
@[simp, grind =] theorem isTotalFamily_iff {v : ι → H} :
    IsTotalFamily 𝕜 v ↔ Dense (Submodule.span 𝕜 (Set.range v) : Set H) := Iff.rfl

/-- Every Hilbert basis is a total family. -/
theorem isTotalFamily_hilbertBasis (b : HilbertBasis ι 𝕜 H) : IsTotalFamily 𝕜 b :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span

/-- Continuous linear maps with dense range preserve total families. -/
theorem IsTotalFamily.of_denseRange_clm {v : ι → H} (hv : IsTotalFamily 𝕜 v) {T : H →L[𝕜] H'}
    (hT : DenseRange T) : IsTotalFamily 𝕜 (fun i ↦ T (v i)) := by
  rw [isTotalFamily_iff, dense_iff_closure_eq] at hv ⊢
  refine Set.eq_univ_of_univ_subset (hT.closure_eq ▸ closure_minimal ?_ isClosed_closure)
  rw [show Set.range T = T '' closure (Submodule.span 𝕜 (Set.range v) : Set H) by
    rw [hv, Set.image_univ]]
  refine (image_closure_subset_closure_image T.continuous).trans (closure_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  have hmap : Submodule.map (T : H →ₗ[𝕜] H') (Submodule.span 𝕜 (Set.range v)) =
      Submodule.span 𝕜 (Set.range fun i ↦ T (v i)) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  exact hmap ▸ Submodule.mem_map_of_mem hx

/-- Surjective linear isometries preserve totality of families. -/
theorem isTotalFamily_map_linearIsometryEquiv_iff {v : ι → H} (e : H ≃ₗᵢ[𝕜] H') :
    IsTotalFamily 𝕜 (fun i ↦ e (v i)) ↔ IsTotalFamily 𝕜 v :=
  ⟨fun h ↦ by
    simpa using h.of_denseRange_clm (T := (e.symm : H' →L[𝕜] H)) e.symm.surjective.denseRange,
   fun h ↦ h.of_denseRange_clm (T := (e : H →L[𝕜] H')) e.surjective.denseRange⟩

variable (𝕜) in
/-- A family `v : ι → H` is a `B`-upper semi-frame if `0 < B`, `v` is `B`-Bessel, and total. -/
@[expose] def IsUpperSemiFrame (v : ι → H) (B : ℝ) : Prop :=
  0 < B ∧ IsBesselFamily 𝕜 v B ∧ IsTotalFamily 𝕜 v

variable (𝕜) in
/-- Definitional unfolding of `IsUpperSemiFrame 𝕜 v B`. -/
theorem isUpperSemiFrame_def (v : ι → H) (B : ℝ) :
    IsUpperSemiFrame 𝕜 v B = (0 < B ∧ IsBesselFamily 𝕜 v B ∧ IsTotalFamily 𝕜 v) := rfl

/-- Equivalence characterization of `IsUpperSemiFrame 𝕜 v B`. -/
@[simp, grind =] theorem isUpperSemiFrame_iff {v : ι → H} {B : ℝ} :
    IsUpperSemiFrame 𝕜 v B ↔ 0 < B ∧ IsBesselFamily 𝕜 v B ∧ IsTotalFamily 𝕜 v := Iff.rfl

/-- Surjective linear isometries preserve `B`-upper semi-frames. -/
theorem isUpperSemiFrame_map_linearIsometryEquiv_iff {v : ι → H} {B : ℝ} (e : H ≃ₗᵢ[𝕜] H') :
    IsUpperSemiFrame 𝕜 (fun i ↦ e (v i)) B ↔ IsUpperSemiFrame 𝕜 v B := by
  rw [isUpperSemiFrame_iff, isUpperSemiFrame_iff, isBesselFamily_map_linearIsometryEquiv_iff,
    isTotalFamily_map_linearIsometryEquiv_iff]

variable (𝕜) in
/-- A family `v : ι → H` is an `A`-lower semi-frame if `0 < A` and `A ‖x‖² ≤ ∑' i, ‖⟪v i, x⟫‖²`. -/
@[expose] def IsLowerSemiFrame (v : ι → H) (A : ℝ) : Prop :=
  0 < A ∧ ∀ x : H, ENNReal.ofReal (A * ‖x‖ ^ 2) ≤ ∑' i : ι, ENNReal.ofReal (‖⟪v i, x⟫_𝕜‖ ^ 2)

variable (𝕜) in
/-- Definitional unfolding of `IsLowerSemiFrame 𝕜 v A`. -/
theorem isLowerSemiFrame_def (v : ι → H) (A : ℝ) : IsLowerSemiFrame 𝕜 v A =
    (0 < A ∧ ∀ x, ENNReal.ofReal (A * ‖x‖ ^ 2) ≤ ∑' i, ENNReal.ofReal (‖⟪v i, x⟫_𝕜‖ ^ 2)) := rfl

/-- Equivalence characterization of `IsLowerSemiFrame 𝕜 v A`. -/
@[simp, grind =] theorem isLowerSemiFrame_iff {v : ι → H} {A : ℝ} : IsLowerSemiFrame 𝕜 v A ↔
    0 < A ∧ ∀ x, ENNReal.ofReal (A * ‖x‖ ^ 2) ≤ ∑' i, ENNReal.ofReal (‖⟪v i, x⟫_𝕜‖ ^ 2) := Iff.rfl

/-- Real-valued characterization of `IsLowerSemiFrame` restricted to square-summable vectors. -/
theorem isLowerSemiFrame_iff_summable {v : ι → H} {A : ℝ} : IsLowerSemiFrame 𝕜 v A ↔ 0 < A ∧
    ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) → A * ‖x‖ ^ 2 ≤ ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  by_cases hs : Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2)
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs,
      ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ sq_nonneg _)]
    exact ⟨fun h _ ↦ h, fun h ↦ h hs⟩
  · have htop : (∑' i : ι, ENNReal.ofReal (‖⟪v i, x⟫_𝕜‖ ^ 2)) = ⊤ := by
      by_contra hne; let g : ι → ℝ≥0 := fun i ↦ ⟨‖⟪v i, x⟫_𝕜‖ ^ 2, sq_nonneg _⟩
      have hne' := (funext fun _ ↦ ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _) : _ = fun i ↦
        (g i : ℝ≥0∞)) ▸ hne
      exact hs (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne'))
    rw [htop]; exact ⟨fun _ h ↦ absurd h hs, fun _ ↦ le_top⟩

/-- Every `(A, B)`-Hilbert frame is an `A`-lower semi-frame. -/
theorem IsHilbertFrame.isLowerSemiFrame {v : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B) :
    IsLowerSemiFrame 𝕜 v A :=
  let ⟨hA, _, hx⟩ := isHilbertFrame_iff.mp hf
  isLowerSemiFrame_iff_summable.mpr ⟨hA, fun x _ ↦ (hx x).2.1⟩

/-- An `(A, B)`-Hilbert frame is equivalently an `A`-lower semi-frame and `B`-Bessel (`A ≤ B`). -/
theorem isHilbertFrame_iff_isLowerSemiFrame_and_isBesselFamily {v : ι → H} {A B : ℝ} :
    IsHilbertFrame 𝕜 v A B ↔ A ≤ B ∧ IsLowerSemiFrame 𝕜 v A ∧ IsBesselFamily 𝕜 v B := by
  rw [isHilbertFrame_iff, isLowerSemiFrame_iff_summable, isBesselFamily_iff]
  exact ⟨fun ⟨hA, hAB, hx⟩ ↦ ⟨hAB, ⟨hA, fun x _ ↦ (hx x).2.1⟩,
      ⟨(hA.trans_le hAB).le, fun x ↦ ⟨(hx x).1, (hx x).2.2⟩⟩⟩,
    fun ⟨hAB, ⟨hA, hlow⟩, ⟨_, hb⟩⟩ ↦ ⟨hA, hAB, fun x ↦ ⟨(hb x).1, hlow x (hb x).1, (hb x).2⟩⟩⟩

/-- Surjective linear isometries preserve `A`-lower semi-frames. -/
theorem isLowerSemiFrame_map_linearIsometryEquiv_iff {v : ι → H} {A : ℝ} (e : H ≃ₗᵢ[𝕜] H') :
    IsLowerSemiFrame 𝕜 (fun i ↦ e (v i)) A ↔ IsLowerSemiFrame 𝕜 v A :=
  ⟨fun ⟨hA, hx⟩ ↦ ⟨hA, fun x ↦ by simpa [e.inner_map_map, e.norm_map] using hx (e x)⟩,
   fun ⟨hA, hx⟩ ↦ ⟨hA, fun y ↦ by simpa [e.inner_map_eq_flip, e.symm.norm_map] using hx (e.symm y)⟩⟩

/-- Orthogonal-complement characterization of total families in complete `H`. -/
theorem isTotalFamily_iff_forall_inner_eq_zero [CompleteSpace H] {v : ι → H} :
    IsTotalFamily 𝕜 v ↔ ∀ x : H, (∀ i, ⟪v i, x⟫_𝕜 = 0) → x = 0 := by
  rw [isTotalFamily_iff, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  refine forall_congr' fun x ↦ imp_congr_left ?_; rw [Submodule.mem_orthogonal]
  exact ⟨fun h i ↦ h (v i) (Submodule.subset_span ⟨i, rfl⟩), fun h _ hu ↦
    Submodule.span_induction (fun z ⟨i, hz⟩ ↦ hz ▸ h i) (inner_zero_left x)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu⟩

/-- Antoine–Balazs strict positivity characterization of `B`-upper semi-frames in complete `H`. -/
theorem isUpperSemiFrame_iff_forall_ne_zero [CompleteSpace H] {v : ι → H} {B : ℝ} :
    IsUpperSemiFrame 𝕜 v B ↔ 0 < B ∧ ∀ x : H, x ≠ 0 → Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
      0 < (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2 := by
  rw [isUpperSemiFrame_iff, isTotalFamily_iff_forall_inner_eq_zero]
  refine and_congr_right fun hB ↦ ⟨fun ⟨hv, htot⟩ x hx ↦ ⟨hv.summable x, ?_, hv.tsum_le x⟩,
    fun h ↦ ⟨isBesselFamily_iff.mpr ⟨hB.le, fun x ↦ ?_⟩, fun x hx0 ↦ ?_⟩⟩
  · have hnot : ¬ ∀ i, ⟪v i, x⟫_𝕜 = 0 := fun hall ↦ hx (htot x hall)
    push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
    exact (sq_pos_of_pos (norm_pos_iff.mpr hi₀)).trans_le
      ((hv.summable x).le_tsum i₀ fun _ _ ↦ sq_nonneg _)
  · by_cases hx : x = 0; · subst hx; simp [summable_zero]
    exact ⟨(h x hx).1, (h x hx).2.2⟩
  · by_contra hx; have hpos := (h x hx).2.1; simp [hx0] at hpos

/-- Every `(A, B)`-Hilbert frame in complete `H` is a `B`-upper semi-frame. -/
theorem IsHilbertFrame.isUpperSemiFrame [CompleteSpace H] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) : IsUpperSemiFrame 𝕜 v B :=
  let ⟨hA, hAB, _⟩ := isHilbertFrame_iff.mp hf
  ⟨hA.trans_le hAB, hf.isBesselFamily, hf.dense_span_range⟩

/-- Every `A`-lower semi-frame in complete `H` is a total family. -/
theorem IsLowerSemiFrame.isTotalFamily [CompleteSpace H] {v : ι → H} {A : ℝ}
    (hl : IsLowerSemiFrame 𝕜 v A) : IsTotalFamily 𝕜 v := by
  obtain ⟨hA, hlow⟩ := isLowerSemiFrame_iff_summable.mp hl
  refine isTotalFamily_iff_forall_inner_eq_zero.mpr fun x hx ↦ ?_
  have hle : A * ‖x‖ ^ 2 ≤ 0 := by simpa [hx] using hlow x (by simp [hx])
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle hA) (sq_nonneg _)))
end SemiFrames

section ReproducingPairs
variable {𝕜 H H' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']

/-- The adjoint equivalence of `.refl 𝕜 H` is `.refl 𝕜 H`. -/
@[simp] theorem adjointEquiv_refl [CompleteSpace H] :
    (ContinuousLinearEquiv.refl 𝕜 H).adjointEquiv = .refl 𝕜 H := by
  ext x
  rw [ContinuousLinearEquiv.adjointEquiv_apply, ContinuousLinearEquiv.coe_refl, adjoint_id]
  rfl

/-- Inverse operator norm identity `‖S.adjointEquiv⁻¹‖ = ‖S⁻¹‖`. -/
theorem norm_adjointEquiv_symm [CompleteSpace H] [CompleteSpace H'] (S : H ≃L[𝕜] H') :
    ‖(S.adjointEquiv.symm : H →L[𝕜] H')‖ = ‖(S.symm : H' →L[𝕜] H)‖ := by
  rw [ContinuousLinearEquiv.adjointEquiv_symm, ContinuousLinearEquiv.norm_adjointEquiv]

/-- Conjugation `U ∘ S ∘ U⁻¹ : H' ≃L[𝕜] H'` of `S : H ≃L[𝕜] H` by `U : H ≃ₗᵢ[𝕜] H'`. -/
@[expose] def conjLinearIsometryEquiv (U : H ≃ₗᵢ[𝕜] H') (S : H ≃L[𝕜] H) : H' ≃L[𝕜] H' :=
  U.symm.toContinuousLinearEquiv.trans (S.trans U.toContinuousLinearEquiv)

/-- Definitional unfolding of `conjLinearIsometryEquiv U S`. -/
theorem conjLinearIsometryEquiv_def (U : H ≃ₗᵢ[𝕜] H') (S : H ≃L[𝕜] H) :
    conjLinearIsometryEquiv U S =
      U.symm.toContinuousLinearEquiv.trans (S.trans U.toContinuousLinearEquiv) := rfl

/-- Evaluation `conjLinearIsometryEquiv U S y = U (S (U.symm y))`. -/
@[simp, grind =] theorem conjLinearIsometryEquiv_apply (U : H ≃ₗᵢ[𝕜] H') (S : H ≃L[𝕜] H) (y : H') :
    conjLinearIsometryEquiv U S y = U (S (U.symm y)) := rfl

/-- Inverse `(conjLinearIsometryEquiv U S).symm = conjLinearIsometryEquiv U S.symm`. -/
@[simp, grind =] theorem conjLinearIsometryEquiv_symm (U : H ≃ₗᵢ[𝕜] H') (S : H ≃L[𝕜] H) :
    (conjLinearIsometryEquiv U S).symm = conjLinearIsometryEquiv U S.symm := rfl

/-- Conjugating `.refl 𝕜 H` by `U : H ≃ₗᵢ[𝕜] H'` yields `.refl 𝕜 H'`. -/
@[simp] theorem conjLinearIsometryEquiv_refl (U : H ≃ₗᵢ[𝕜] H') :
    conjLinearIsometryEquiv U (.refl 𝕜 H) = .refl 𝕜 H' := by ext y; simp

/-- Isometric conjugation preserves operator norm `‖U ∘ S ∘ U⁻¹‖ = ‖S‖`. -/
@[simp] theorem norm_conjLinearIsometryEquiv (U : H ≃ₗᵢ[𝕜] H') (S : H ≃L[𝕜] H) :
    ‖(conjLinearIsometryEquiv U S : H' →L[𝕜] H')‖ = ‖(S : H →L[𝕜] H)‖ := by
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_)
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
  · change ‖U (S (U.symm y))‖ ≤ _; rw [U.norm_map]
    exact ((S : H →L[𝕜] H).le_opNorm (U.symm y)).trans_eq (by rw [U.symm.norm_map])
  · have hx : (S : H →L[𝕜] H) x = U.symm (conjLinearIsometryEquiv U S (U x)) := by simp
    rw [hx, U.symm.norm_map]
    exact ((conjLinearIsometryEquiv U S : H' →L[𝕜] H').le_opNorm (U x)).trans_eq
      (by rw [U.norm_map])

/-- Isometric conjugation preserves inverse operator norm `‖(U ∘ S ∘ U⁻¹)⁻¹‖ = ‖S⁻¹‖`. -/
theorem norm_conjLinearIsometryEquiv_symm (U : H ≃ₗᵢ[𝕜] H') (S : H ≃L[𝕜] H) :
    ‖((conjLinearIsometryEquiv U S).symm : H' →L[𝕜] H')‖ = ‖(S.symm : H →L[𝕜] H)‖ :=
  norm_conjLinearIsometryEquiv U S.symm

variable (𝕜) in
/-- Reproducing pairs `(ψ, φ)` with correlation operator `S : H ≃L[𝕜] H`. -/
@[expose] def IsReproducingPairWith (ψ φ : ℕ → H) (S : H ≃L[𝕜] H) : Prop :=
  ∀ f g : H, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪ψ k, f⟫_𝕜 * ⟪g, φ k⟫_𝕜) atTop (𝓝 ⟪g, S f⟫_𝕜)

variable (𝕜) in
/-- Definitional unfolding of `IsReproducingPairWith 𝕜 ψ φ S`. -/
theorem isReproducingPairWith_def (ψ φ : ℕ → H) (S : H ≃L[𝕜] H) :
    IsReproducingPairWith 𝕜 ψ φ S = ∀ f g : H,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪ψ k, f⟫_𝕜 * ⟪g, φ k⟫_𝕜) atTop (𝓝 ⟪g, S f⟫_𝕜) := rfl

/-- Equivalence characterization of `IsReproducingPairWith 𝕜 ψ φ S`. -/
@[simp, grind =] theorem isReproducingPairWith_iff {ψ φ : ℕ → H} {S : H ≃L[𝕜] H} :
    IsReproducingPairWith 𝕜 ψ φ S ↔ ∀ f g : H,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪ψ k, f⟫_𝕜 * ⟪g, φ k⟫_𝕜) atTop (𝓝 ⟪g, S f⟫_𝕜) :=
  Iff.rfl

variable (𝕜) in
/-- Sequences `ψ, φ : ℕ → H` form a reproducing pair if they do so with some `S : H ≃L[𝕜] H`. -/
@[expose] def IsReproducingPair (ψ φ : ℕ → H) : Prop :=
  ∃ S : H ≃L[𝕜] H, IsReproducingPairWith 𝕜 ψ φ S

variable (𝕜) in
/-- Definitional unfolding of `IsReproducingPair 𝕜 ψ φ`. -/
theorem isReproducingPair_def (ψ φ : ℕ → H) :
    IsReproducingPair 𝕜 ψ φ = ∃ S : H ≃L[𝕜] H, IsReproducingPairWith 𝕜 ψ φ S := rfl

/-- Equivalence characterization of `IsReproducingPair 𝕜 ψ φ`. -/
@[simp, grind =] theorem isReproducingPair_iff {ψ φ : ℕ → H} :
    IsReproducingPair 𝕜 ψ φ ↔ ∃ S : H ≃L[𝕜] H, IsReproducingPairWith 𝕜 ψ φ S := Iff.rfl

variable (𝕜) in
/-- Sequences `ψ, φ : ℕ → H` form a weakly dual pair if their correlation operator is `refl`. -/
@[expose] def IsWeaklyDualPair (ψ φ : ℕ → H) : Prop := IsReproducingPairWith 𝕜 ψ φ (.refl 𝕜 H)

variable (𝕜) in
/-- Definitional unfolding of `IsWeaklyDualPair 𝕜 ψ φ`. -/
theorem isWeaklyDualPair_def (ψ φ : ℕ → H) :
    IsWeaklyDualPair 𝕜 ψ φ = IsReproducingPairWith 𝕜 ψ φ (.refl 𝕜 H) := rfl

/-- Equivalence characterization of `IsWeaklyDualPair 𝕜 ψ φ`. -/
@[simp, grind =] theorem isWeaklyDualPair_iff {ψ φ : ℕ → H} : IsWeaklyDualPair 𝕜 ψ φ ↔ ∀ f g : H,
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪ψ k, f⟫_𝕜 * ⟪g, φ k⟫_𝕜) atTop (𝓝 ⟪g, f⟫_𝕜) := Iff.rfl

/-- Uniqueness of the correlation operator `S` of a reproducing pair `(ψ, φ)`. -/
theorem IsReproducingPairWith.unique {ψ φ : ℕ → H} {S₁ S₂ : H ≃L[𝕜] H}
    (h₁ : IsReproducingPairWith 𝕜 ψ φ S₁) (h₂ : IsReproducingPairWith 𝕜 ψ φ S₂) : S₁ = S₂ := by
  ext f; exact ext_inner_left 𝕜 fun g ↦ tendsto_nhds_unique (h₁ f g) (h₂ f g)

/-- Applying `S.symm` to `φ` turns a reproducing pair `(ψ, φ)` with `S` into a weakly dual pair. -/
theorem IsReproducingPairWith.isWeaklyDualPair_symm_left [CompleteSpace H] {ψ φ : ℕ → H}
    {S : H ≃L[𝕜] H} (h : IsReproducingPairWith 𝕜 ψ φ S) :
    IsWeaklyDualPair 𝕜 ψ (fun k ↦ S.symm (φ k)) := fun f g ↦ by
  simpa only [adjoint_inner_left, ContinuousLinearEquiv.coe_coe, S.symm_apply_apply,
    ContinuousLinearEquiv.refl_apply] using h f ((S.symm : H →L[𝕜] H).adjoint g)

/-- Swapping `(ψ, φ)` replaces the correlation operator `S` by `S.adjointEquiv`. -/
theorem IsReproducingPairWith.flip [CompleteSpace H] {ψ φ : ℕ → H} {S : H ≃L[𝕜] H}
    (h : IsReproducingPairWith 𝕜 ψ φ S) : IsReproducingPairWith 𝕜 φ ψ S.adjointEquiv :=
  fun f g ↦ by
  have hconj := (RCLike.conjCLE (K := 𝕜)).continuous.tendsto _ |>.comp (h g f)
  rw [show RCLike.conjCLE ⟪f, S g⟫_𝕜 = ⟪g, S.adjointEquiv f⟫_𝕜 by
    rw [ContinuousLinearEquiv.adjointEquiv_apply]
    change conj ⟪f, S g⟫_𝕜 = ⟪g, (S : H →L[𝕜] H).adjoint f⟫_𝕜
    rw [inner_conj_symm, adjoint_inner_right]; rfl] at hconj
  refine hconj.congr fun N ↦ ?_; change conj (∑ k ∈ Finset.range N, _) = _; rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, inner_conj_symm, inner_conj_symm, mul_comm]

/-- Symmetry of `IsReproducingPair` in complete `H`. -/
theorem IsReproducingPair.symm [CompleteSpace H] {ψ φ : ℕ → H} (h : IsReproducingPair 𝕜 ψ φ) :
    IsReproducingPair 𝕜 φ ψ := let ⟨S, hS⟩ := h; ⟨S.adjointEquiv, hS.flip⟩

/-- Symmetry of `IsWeaklyDualPair` in complete `H`. -/
theorem IsWeaklyDualPair.symm [CompleteSpace H] {ψ φ : ℕ → H} (h : IsWeaklyDualPair 𝕜 ψ φ) :
    IsWeaklyDualPair 𝕜 φ ψ := by simpa only [IsWeaklyDualPair, adjointEquiv_refl] using h.flip

/-- Transporting a reproducing pair along `U : H ≃ₗᵢ[𝕜] H'` conjugates `S` by `U`. -/
theorem IsReproducingPairWith.map_linearIsometryEquiv (U : H ≃ₗᵢ[𝕜] H') {ψ φ : ℕ → H}
    {S : H ≃L[𝕜] H} (h : IsReproducingPairWith 𝕜 ψ φ S) :
    IsReproducingPairWith 𝕜 (fun k ↦ U (ψ k)) (fun k ↦ U (φ k))
      (conjLinearIsometryEquiv U S) := fun f g ↦ by
  have hin2 : ∀ k, ⟪g, U (φ k)⟫_𝕜 = ⟪U.symm g, φ k⟫_𝕜 :=
    fun k ↦ by simpa using U.inner_map_map (U.symm g) (φ k)
  have hlim : ⟪g, conjLinearIsometryEquiv U S f⟫_𝕜 = ⟪U.symm g, S (U.symm f)⟫_𝕜 := by
    simpa [conjLinearIsometryEquiv_apply] using U.inner_map_map (U.symm g) (S (U.symm f))
  simpa only [U.inner_map_eq_flip, hin2, hlim] using h (U.symm f) (U.symm g)

/-- Surjective linear isometries preserve weakly dual pairs. -/
theorem IsWeaklyDualPair.map_linearIsometryEquiv (U : H ≃ₗᵢ[𝕜] H') {ψ φ : ℕ → H}
    (h : IsWeaklyDualPair 𝕜 ψ φ) : IsWeaklyDualPair 𝕜 (fun k ↦ U (ψ k)) (fun k ↦ U (φ k)) := by
  simpa only [IsWeaklyDualPair, conjLinearIsometryEquiv_refl] using
    IsReproducingPairWith.map_linearIsometryEquiv U h
end ReproducingPairs
section RieszBasisOperator
variable {𝕜 H H' ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
/-- **Operator characterization of Riesz bases**: in complete `H`, `v : ι → H` is a Riesz basis
iff `v i = T (e i)` for some `e : HilbertBasis ι 𝕜 H` and bijective `T : H →L[𝕜] H`. -/
theorem isRieszBasis_exists_iff_exists_hilbertBasis_bijective {v : ι → H} :
    (∃ A B : ℝ, IsRieszBasis 𝕜 v A B) ↔
      ∃ (e : HilbertBasis ι 𝕜 H) (T : H →L[𝕜] H), Function.Bijective T ∧ ∀ i, v i = T (e i) := by
  classical
  refine ⟨fun ⟨A, B, hb⟩ ↦ ?_, fun ⟨e, T, hT, hv⟩ ↦ ?_⟩
  · have hf := hb.isHilbertFrame; obtain ⟨hA, hAB, _⟩ := isHilbertFrame_iff.mp hf
    let P : H →L[𝕜] H := (hf.frameEquiv.symm : H →L[𝕜] H)
    have hP : 0 ≤ P := ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (P.isPositive_def'.mpr ⟨hf.isSelfAdjoint_frameEquiv_symm, fun x ↦ le_trans
        (mul_nonneg (inv_nonneg.mpr (hA.trans_le hAB).le) (sq_nonneg ‖x‖))
        (hf.re_inner_frameEquiv_symm_bounds x).1⟩)
    let K : H →L[𝕜] H := P.posSqrt
    have hKK : ∀ x, K (K x) = hf.frameEquiv.symm x := ContinuousLinearMap.posSqrt_posSqrt_apply hP
    have hinj : Function.Injective K := fun x y hxy ↦
      hf.frameEquiv.symm.injective (by rw [← hKK x, ← hKK y, hxy])
    have hsurj : Function.Surjective K := fun y ↦
      ⟨K (hf.frameEquiv y), by rw [hKK, hf.frameEquiv.symm_apply_apply]⟩
    let E : H ≃L[𝕜] H := .ofBijective K (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsurj)
    have hu_ortho : Orthonormal 𝕜 (fun i ↦ K (v i)) := orthonormal_iff_ite.mpr fun i j ↦ by
      rw [P.isPositive_posSqrt.inner_left_eq_inner_right, hKK, ← hf.dualFamily_apply]
      exact hb.inner_dualFamily_eq_ite i j
    have hu_tot : IsTotalFamily 𝕜 (fun i ↦ K (v i)) := IsTotalFamily.of_denseRange_clm
      (T := K) (isRieszBasis_iff.mp hb).2 hsurj.denseRange
    let b := HilbertBasis.mk hu_ortho (Submodule.dense_iff_topologicalClosure_eq_top.mp hu_tot).ge
    exact ⟨b, (E.symm : H →L[𝕜] H), E.symm.bijective,
      fun i ↦ by rw [HilbertBasis.coe_mk]; exact (E.symm_apply_apply (v i)).symm⟩
  · let E : H ≃L[𝕜] H := .ofBijective T (LinearMap.ker_eq_bot.mpr hT.1)
      (LinearMap.range_eq_top.mpr hT.2)
    let M₁ : ℝ := max ‖(E.symm : H →L[𝕜] H)‖ 1; let M₂ : ℝ := max ‖T‖ 1
    have hM₁_ge : 1 ≤ M₁ := le_max_right _ _; have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le hM₁_ge
    have hAB : M₁⁻¹ ^ 2 ≤ M₂ ^ 2 :=
      ((sq_le_one_iff₀ (inv_nonneg.mpr hM₁_pos.le)).mpr (inv_le_one_of_one_le₀ hM₁_ge)).trans
        (by nlinarith [le_max_right ‖T‖ 1])
    refine ⟨M₁⁻¹ ^ 2, M₂ ^ 2, isRieszBasis_iff.mpr
      ⟨isRieszSequence_iff_finset.mpr ⟨sq_pos_of_pos (inv_pos.mpr hM₁_pos), hAB, fun s c ↦ ?_⟩,
        funext hv ▸ (isTotalFamily_hilbertBasis e).of_denseRange_clm hT.2.denseRange⟩⟩
    let w : H := ∑ i ∈ s, c i • e i; have hw_sq : ‖w‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
      simpa [w, LinearIsometry.toSpanSingleton_apply] using
        e.orthonormal.orthogonalFamily.norm_sum c s
    rw [show ∑ i ∈ s, c i • v i = T w by simp only [w, map_sum, map_smul, hv], ← hw_sq]
    have hu_le : ‖w‖ ≤ M₁ * ‖T w‖ := by
      calc ‖w‖ = ‖(E.symm : H →L[𝕜] H) (E w)‖ := by
            rw [ContinuousLinearEquiv.coe_coe, E.symm_apply_apply]
        _ ≤ M₁ * ‖T w‖ := ((E.symm : H →L[𝕜] H).le_opNorm (T w)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hTw_le : ‖T w‖ ≤ M₂ * ‖w‖ :=
      (T.le_opNorm w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    exact ⟨(by ring : M₁⁻¹ ^ 2 * ‖w‖ ^ 2 = (M₁⁻¹ * ‖w‖) ^ 2).trans_le
      (pow_le_pow_left₀ (by positivity) ((inv_mul_le_iff₀ hM₁_pos).mpr hu_le) 2),
      (pow_le_pow_left₀ (norm_nonneg _) hTw_le 2).trans_eq (mul_pow M₂ ‖w‖ 2)⟩

private theorem completeSpace_of_lie (U : H ≃ₗᵢ[𝕜] H') : CompleteSpace H' :=
  ⟨fun {f} hf ↦ by
    obtain ⟨x, hx⟩ := CompleteSpace.complete (hf.map U.symm.isometry.uniformContinuous)
    refine ⟨U x, ?_⟩
    have ht := (U.continuous.tendsto x).comp hx
    have hcomp : ((U : H → H') ∘ (U.symm : H' → H)) = id := funext fun y ↦ U.apply_symm_apply y
    simpa [Filter.Tendsto, Filter.map_map, hcomp] using ht⟩

/-- Transporting a Riesz basis `v i = T (e i)` by `U ∘ T⁻¹` produces a `HilbertBasis ι 𝕜 H'`. -/
def hilbertBasisOfRieszBasisMap (e : HilbertBasis ι 𝕜 H) {T : H →L[𝕜] H}
    (hT : Function.Bijective T) {v : ι → H} (hv : ∀ i, v i = T (e i))
    (U : H ≃ₗᵢ[𝕜] H') : HilbertBasis ι 𝕜 H' :=
  let E : H ≃L[𝕜] H := .ofBijective T (LinearMap.ker_eq_bot.mpr hT.1)
    (LinearMap.range_eq_top.mpr hT.2)
  let w : ι → H' := fun i ↦ U (E.symm (v i))
  have hw_eq : ∀ i, w i = U (e i) := fun i ↦ by
    dsimp only [w]; rw [hv i, ContinuousLinearEquiv.ofBijective_symm_apply_apply]
  have hw_ortho : Orthonormal 𝕜 w := by
    classical
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    rw [hw_eq i, hw_eq j, U.inner_map_map]
    exact (orthonormal_iff_ite.mp e.orthonormal) i j
  have hw_tot : ⊤ ≤ (Submodule.span 𝕜 (Set.range w)).topologicalClosure := by
    have hsp : Submodule.span 𝕜 (Set.range w) =
        (Submodule.span 𝕜 (Set.range (e : ι → H))).map (U : H →ₗ[𝕜] H') := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact congrArg (Submodule.span 𝕜) (congrArg Set.range (funext fun i ↦ hw_eq i))
    have hd : Dense (Submodule.span 𝕜 (Set.range w) : Set H') := by
      rw [hsp]
      have h1 : Dense (Submodule.span 𝕜 (Set.range (e : ι → H)) : Set H) :=
        Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span
      have h2 : Dense ((U : H → H') '' (Submodule.span 𝕜 (Set.range (e : ι → H)) : Set H)) :=
        DenseRange.dense_image U.surjective.denseRange U.continuous h1
      simpa [SetLike.mem_coe] using h2
    exact (Submodule.dense_iff_topologicalClosure_eq_top.mp hd).ge
  @HilbertBasis.mk ι 𝕜 _ H' _ _ (completeSpace_of_lie U) w hw_ortho hw_tot

/-- Evaluation `hilbertBasisOfRieszBasisMap e hT hv U i = U (T⁻¹ (v i))`. -/
@[simp, grind =] theorem hilbertBasisOfRieszBasisMap_apply (e : HilbertBasis ι 𝕜 H)
    {T : H →L[𝕜] H} (hT : Function.Bijective T) {v : ι → H} (hv : ∀ i, v i = T (e i))
    (U : H ≃ₗᵢ[𝕜] H') (i : ι) : hilbertBasisOfRieszBasisMap e hT hv U i =
      U ((ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT.1)
        (LinearMap.range_eq_top.mpr hT.2)).symm (v i)) := by
  let _ := completeSpace_of_lie U
  dsimp only [hilbertBasisOfRieszBasisMap]
  rw [HilbertBasis.coe_mk]
end RieszBasisOperator
section UnboundedFrameOperators
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
private lemma norm_l2_sq_eq_tsum (c : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ‖c‖ ^ 2 = ∑' k : ℕ, ‖(c : ℕ → 𝕜) k‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  simpa [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c

variable (𝕜) in
/-- Unbounded analysis operator `C_ψ : H →ₗ.[𝕜] ℓ²(ℕ, 𝕜)` of a sequence `ψ : ℕ → H`. -/
@[expose] def analysisPMap (ψ : ℕ → H) : H →ₗ.[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 where
  domain := {
    carrier := {f : H | Summable (fun k ↦ ‖⟪ψ k, f⟫_𝕜‖ ^ 2)}, zero_mem' := by simp [summable_zero]
    add_mem' := fun hf hg ↦ by
      simpa only [Set.mem_ofPred_eq, FunLike.coe_add, Pi.add_apply, lpOfSummableNormSq_apply,
        ← inner_add_right] using memℓp_two_iff_summable_norm_sq.mp
          (lp.memℓp (lpOfSummableNormSq hf + lpOfSummableNormSq hg))
    smul_mem' := fun c _ hf ↦ by
      simpa only [Set.mem_ofPred_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        lpOfSummableNormSq_apply, ← inner_smul_right] using
        memℓp_two_iff_summable_norm_sq.mp (lp.memℓp (c • lpOfSummableNormSq hf)) }
  toFun := { toFun :=
      fun f ↦ ⟨fun k ↦ ⟪ψ k, (f : H)⟫_𝕜, memℓp_two_iff_summable_norm_sq.mpr f.property⟩
             map_add' := fun f g ↦ by ext k; exact inner_add_right (ψ k) (f : H) (g : H)
             map_smul' := fun _ _ ↦ by ext k; simp [inner_smul_right] }

/-- Membership in the domain of `analysisPMap 𝕜 ψ` is square-summability of `k ↦ ⟪ψ k, f⟫_𝕜`. -/
@[simp, grind =] theorem mem_analysisPMap_domain {ψ : ℕ → H} {f : H} :
    f ∈ (analysisPMap 𝕜 ψ).domain ↔ Summable (fun k ↦ ‖⟪ψ k, f⟫_𝕜‖ ^ 2) := Iff.rfl

/-- Coordinate evaluation `(C_ψ f)_k = ⟪ψ k, f⟫_𝕜` of `analysisPMap`. -/
@[simp, grind =] theorem analysisPMap_apply (ψ : ℕ → H) (f : (analysisPMap 𝕜 ψ).domain) (k : ℕ) :
    (analysisPMap 𝕜 ψ f : ℕ → 𝕜) k = ⟪ψ k, (f : H)⟫_𝕜 := rfl

/-- Squared `ℓ²` norm identity `‖C_ψ f‖² = ∑' k, ‖⟪ψ k, f⟫_𝕜‖²` on `dom(C_ψ)`. -/
theorem norm_analysisPMap_apply_sq (ψ : ℕ → H) (f : (analysisPMap 𝕜 ψ).domain) :
    ‖analysisPMap 𝕜 ψ f‖ ^ 2 = ∑' k, ‖⟪ψ k, (f : H)⟫_𝕜‖ ^ 2 := norm_l2_sq_eq_tsum _

variable (𝕜) in
/-- Unbounded synthesis operator `D_ψ : ℓ²(ℕ, 𝕜) →ₗ.[𝕜] H` of a sequence `ψ : ℕ → H`. -/
@[expose] def synthesisPMap (ψ : ℕ → H) : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ.[𝕜] H where
  domain := { carrier := {c | ∃ x, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, c k • ψ k) atTop (𝓝 x)}
              zero_mem' := ⟨0, by simp⟩
              add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦
                ⟨x + y, by simpa [add_smul, Finset.sum_add_distrib] using hx.add hy⟩
              smul_mem' := fun a _ ⟨x, hx⟩ ↦
                ⟨a • x, by simpa [mul_smul, Finset.smul_sum] using hx.const_smul a⟩ }
  toFun := { toFun := fun c ↦ Classical.choose c.property
             map_add' := fun c d ↦ tendsto_nhds_unique (Classical.choose_spec (c + d).property) (by
               simpa [add_smul, Finset.sum_add_distrib] using
                 (Classical.choose_spec c.property).add (Classical.choose_spec d.property))
             map_smul' := fun a c ↦ tendsto_nhds_unique (Classical.choose_spec (a • c).property) (by
               simpa [mul_smul, Finset.smul_sum] using
                   (Classical.choose_spec c.property).const_smul a) }

/-- Membership in `dom(D_ψ)` is convergence of partial sums `∑ k ∈ range N, c k • ψ k` in `H`. -/
@[simp, grind =] theorem mem_synthesisPMap_domain {ψ : ℕ → H} {c : lp (fun _ : ℕ ↦ 𝕜) 2} :
    c ∈ (synthesisPMap 𝕜 ψ).domain ↔
      ∃ x : H, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, c k • ψ k) atTop (𝓝 x) := Iff.rfl

/-- Partial sums `∑ k ∈ range N, c k • ψ k` converge in `H` to `synthesisPMap 𝕜 ψ c`. -/
theorem tendsto_synthesisPMap (ψ : ℕ → H) (c : (synthesisPMap 𝕜 ψ).domain) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (c : lp (fun _ : ℕ ↦ 𝕜) 2) k • ψ k)
      atTop (𝓝 (synthesisPMap 𝕜 ψ c)) := Classical.choose_spec c.property

/-- Uniqueness characterization of `synthesisPMap 𝕜 ψ c` from its partial-sum limit. -/
theorem synthesisPMap_apply_eq {ψ : ℕ → H} {c : (synthesisPMap 𝕜 ψ).domain} {x : H}
    (hx : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (c : lp (fun _ : ℕ ↦ 𝕜) 2) k • ψ k)
      atTop (𝓝 x)) : synthesisPMap 𝕜 ψ c = x := tendsto_nhds_unique (tendsto_synthesisPMap ψ c) hx

variable (𝕜) in
/-- Unbounded frame operator `S_ψ : H →ₗ.[𝕜] H` of a sequence `ψ : ℕ → H`. -/
@[expose] def framePMap (ψ : ℕ → H) : H →ₗ.[𝕜] H where
  domain := {
    carrier := {f | ∃ x, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪ψ k, f⟫_𝕜 • ψ k) atTop (𝓝 x)}
    zero_mem' := ⟨0, by simp⟩
    add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦
      ⟨x + y, by simpa [inner_add_right, add_smul, Finset.sum_add_distrib] using hx.add hy⟩
    smul_mem' := fun a _ ⟨x, hx⟩ ↦
      ⟨a • x, by simpa [inner_smul_right, mul_smul, Finset.smul_sum] using hx.const_smul a⟩ }
  toFun := { toFun := fun f ↦ Classical.choose f.property
             map_add' := fun f g ↦ tendsto_nhds_unique (Classical.choose_spec (f + g).property) (by
               simpa [inner_add_right, add_smul, Finset.sum_add_distrib] using
                 (Classical.choose_spec f.property).add (Classical.choose_spec g.property))
             map_smul' := fun a f ↦ tendsto_nhds_unique (Classical.choose_spec (a • f).property) (by
               simpa [inner_smul_right, mul_smul, Finset.smul_sum] using
                 (Classical.choose_spec f.property).const_smul a) }

/-- Membership in `dom(S_ψ)` is convergence of partial sums `∑ k ∈ range N, ⟪ψ k, f⟫_𝕜 • ψ k`. -/
@[simp, grind =] theorem mem_framePMap_domain {ψ : ℕ → H} {f : H} : f ∈ (framePMap 𝕜 ψ).domain ↔
    ∃ x : H, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪ψ k, f⟫_𝕜 • ψ k) atTop (𝓝 x) := Iff.rfl

/-- Frame partial sums `∑ k ∈ range N, ⟪ψ k, f⟫_𝕜 • ψ k` converge to `framePMap 𝕜 ψ f`. -/
theorem tendsto_framePMap (ψ : ℕ → H) (f : (framePMap 𝕜 ψ).domain) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪ψ k, (f : H)⟫_𝕜 • ψ k)
      atTop (𝓝 (framePMap 𝕜 ψ f)) := Classical.choose_spec f.property

/-- Uniqueness characterization of `framePMap 𝕜 ψ f` from its partial-sum limit. -/
theorem framePMap_apply_eq {ψ : ℕ → H} {f : (framePMap 𝕜 ψ).domain} {x : H}
    (hx : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪ψ k, (f : H)⟫_𝕜 • ψ k) atTop (𝓝 x)) :
    framePMap 𝕜 ψ f = x := tendsto_nhds_unique (tendsto_framePMap ψ f) hx

variable (𝕜) in
/-- Gram matrix `G_{k, l} = ⟪ψ k, ψ l⟫_𝕜` of `ψ : ℕ → H`. -/
@[expose] def gramMatrix (ψ : ℕ → H) (k l : ℕ) : 𝕜 := ⟪ψ k, ψ l⟫_𝕜

variable (𝕜) in
/-- Definitional unfolding of `gramMatrix 𝕜 ψ k l`. -/
theorem gramMatrix_def (ψ : ℕ → H) (k l : ℕ) : gramMatrix 𝕜 ψ k l = ⟪ψ k, ψ l⟫_𝕜 := rfl

/-- Entry evaluation `gramMatrix 𝕜 ψ k l = ⟪ψ k, ψ l⟫_𝕜`. -/
@[simp, grind =] theorem gramMatrix_apply (ψ : ℕ → H) (k l : ℕ) :
    gramMatrix 𝕜 ψ k l = ⟪ψ k, ψ l⟫_𝕜 := rfl

variable (𝕜) in
/-- Unbounded Gram operator `G_ψ : ℓ²(ℕ, 𝕜) →ₗ.[𝕜] ℓ²(ℕ, 𝕜)` of a sequence `ψ : ℕ → H`. -/
@[expose] def gramPMap (ψ : ℕ → H) : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ.[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 where
  domain := { carrier := {c | ∃ d : lp (fun _ : ℕ ↦ 𝕜) 2, ∀ k : ℕ,
                Tendsto (fun N ↦ ∑ l ∈ Finset.range N, gramMatrix 𝕜 ψ k l * c l) atTop (𝓝 (d k))}
              zero_mem' := ⟨0, fun _ ↦ by simp⟩
              add_mem' := fun ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ ↦ ⟨d₁ + d₂, fun k ↦ by
                simpa [mul_add, Finset.sum_add_distrib] using (hd₁ k).add (hd₂ k)⟩
              smul_mem' := fun a _ ⟨d, hd⟩ ↦ ⟨a • d, fun k ↦ by
                simpa [mul_left_comm _ a, Finset.mul_sum] using (hd k).const_mul a⟩ }
  toFun := { toFun := fun c ↦ Classical.choose c.property
             map_add' := fun c₁ c₂ ↦ by
               ext k; exact tendsto_nhds_unique (Classical.choose_spec (c₁ + c₂).property k)
                 (((Classical.choose_spec c₁.property k).add
                     (Classical.choose_spec c₂.property k)).congr fun _ ↦
                   by rw [← Finset.sum_add_distrib]
                      exact Finset.sum_congr rfl fun _ _ ↦ (mul_add _ _ _).symm)
             map_smul' := fun a c ↦ by
               ext k; exact tendsto_nhds_unique (Classical.choose_spec (a • c).property k)
                 (((Classical.choose_spec c.property k).const_mul a).congr fun _ ↦ by
                   rw [Finset.mul_sum]
                   exact Finset.sum_congr rfl fun _ _ ↦ (mul_left_comm _ a _).symm) }

/-- Membership in `dom(G_ψ)` is coordinatewise convergence to an `ℓ²(ℕ, 𝕜)` sequence. -/
@[simp, grind =] theorem mem_gramPMap_domain {ψ : ℕ → H} {c : lp (fun _ : ℕ ↦ 𝕜) 2} :
    c ∈ (gramPMap 𝕜 ψ).domain ↔ ∃ d : lp (fun _ : ℕ ↦ 𝕜) 2, ∀ k : ℕ,
      Tendsto (fun N ↦ ∑ l ∈ Finset.range N, gramMatrix 𝕜 ψ k l * c l) atTop (𝓝 (d k)) := Iff.rfl

/-- Coordinatewise partial sums `∑ l ∈ range N, G_{k, l} c_l` converge to `(G_ψ c)_k`. -/
theorem tendsto_gramPMap (ψ : ℕ → H) (c : (gramPMap 𝕜 ψ).domain) (k : ℕ) :
    Tendsto (fun N ↦ ∑ l ∈ Finset.range N, gramMatrix 𝕜 ψ k l * (c : lp (fun _ : ℕ ↦ 𝕜) 2) l)
      atTop (𝓝 ((gramPMap 𝕜 ψ c : ℕ → 𝕜) k)) := Classical.choose_spec c.property k

private lemma sum_range_single_smul_eq (ψ : ℕ → H) (k : ℕ) (a : 𝕜) {N : ℕ} (hN : k + 1 ≤ N) :
    ∑ l ∈ Finset.range N, (lp.single 2 k a : lp (fun _ : ℕ ↦ 𝕜) 2) l • ψ l = a • ψ k := by
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Pi.single_eq_of_ne hlk])
    (fun hk ↦ absurd (Finset.mem_range.mpr hN) hk)]; simp

/-- Every coordinate vector `lp.single 2 k a` belongs to `dom(D_ψ)`. -/
theorem lp_single_mem_synthesisPMap_domain (ψ : ℕ → H) (k : ℕ) (a : 𝕜) :
    lp.single 2 k a ∈ (synthesisPMap 𝕜 ψ).domain :=
  ⟨a • ψ k, tendsto_const_nhds.congr'
    (eventually_atTop.mpr ⟨k + 1, fun _ hN ↦ (sum_range_single_smul_eq ψ k a hN).symm⟩)⟩

/-- Action `D_ψ (lp.single 2 k a) = a • ψ k` of `synthesisPMap` on coordinate vectors. -/
@[simp, grind =] theorem synthesisPMap_single (ψ : ℕ → H) (k : ℕ) (a : 𝕜) :
    synthesisPMap 𝕜 ψ ⟨lp.single 2 k a, lp_single_mem_synthesisPMap_domain ψ k a⟩ = a • ψ k :=
  synthesisPMap_apply_eq (tendsto_const_nhds.congr'
    (eventually_atTop.mpr ⟨k + 1, fun _ hN ↦ (sum_range_single_smul_eq ψ k a hN).symm⟩))

/-- The domain of `synthesisPMap 𝕜 ψ` is dense in `ℓ²(ℕ, 𝕜)` for any sequence `ψ : ℕ → H`. -/
theorem dense_synthesisPMap_domain (ψ : ℕ → H) :
    Dense ((synthesisPMap 𝕜 ψ).domain : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) := fun c ↦
  mem_closure_of_tendsto (lp.hasSum_single (E := fun _ : ℕ ↦ 𝕜) (p := 2) (by norm_num) c)
    (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun k _ ↦
      lp_single_mem_synthesisPMap_domain ψ k (c k))

/-- The Hilbert-space adjoint `(synthesisPMap 𝕜 ψ)†` equals `analysisPMap 𝕜 ψ`. -/
theorem adjoint_synthesisPMap (ψ : ℕ → H) : (synthesisPMap 𝕜 ψ)† = analysisPMap 𝕜 ψ := by
  have hdense := dense_synthesisPMap_domain (𝕜 := 𝕜) ψ
  have hformal : (synthesisPMap 𝕜 ψ).IsFormalAdjoint (analysisPMap 𝕜 ψ) := fun c f ↦ by
    have ht1 : Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
        conj ((c : lp (fun _ : ℕ ↦ 𝕜) 2) k) * ⟪ψ k, (f : H)⟫_𝕜)
        atTop (𝓝 ⟪synthesisPMap 𝕜 ψ c, (f : H)⟫_𝕜) :=
      ((continuous_id.inner continuous_const).tendsto _ |>.comp
        (tendsto_synthesisPMap ψ c)).congr fun _ ↦ by simp [sum_inner, inner_smul_left]
    have ht2 := (lp.hasSum_inner (𝕜 := 𝕜) (c : lp (fun _ : ℕ ↦ 𝕜) 2)
      (analysisPMap 𝕜 ψ f)).tendsto_sum_nat
    exact tendsto_nhds_unique ht1
      (by simpa only [RCLike.inner_apply, analysisPMap_apply, mul_comm _ (conj _)] using ht2)
  have hle : analysisPMap 𝕜 ψ ≤ (synthesisPMap 𝕜 ψ)† := hformal.le_adjoint hdense
  refine (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 fun f hf ↦ ?_)).symm
  let g : lp (fun _ : ℕ ↦ 𝕜) 2 := (synthesisPMap 𝕜 ψ)† ⟨f, hf⟩
  have hgk : ∀ k : ℕ, (g : ℕ → 𝕜) k = ⟪ψ k, f⟫_𝕜 := fun k ↦ by
    have hadj := LinearPMap.adjoint_isFormalAdjoint hdense ⟨f, hf⟩
      ⟨lp.single 2 k (1 : 𝕜), lp_single_mem_synthesisPMap_domain ψ k 1⟩
    change ⟪g, lp.single 2 k (1 : 𝕜)⟫_𝕜 = _ at hadj
    rw [lp.inner_single_right, synthesisPMap_single, one_smul, RCLike.inner_apply, one_mul,
      ← inner_conj_symm] at hadj; exact star_injective hadj
  simpa only [mem_analysisPMap_domain, ← hgk] using memℓp_two_iff_summable_norm_sq.mp (lp.memℓp g)

/-- The unbounded analysis operator `analysisPMap 𝕜 ψ` is closed. -/
theorem isClosed_analysisPMap (ψ : ℕ → H) : (analysisPMap 𝕜 ψ).IsClosed := by
  rw [← adjoint_synthesisPMap ψ]; exact LinearPMap.adjoint_isClosed (dense_synthesisPMap_domain ψ)

/-- Partial-operator inclusion `D_ψ ∘ C_ψ ≤ S_ψ`. -/
theorem synthesisPMap_comp_analysisPMap_le_framePMap (ψ : ℕ → H) :
    PaperLib.LinearPMap.pcomp (synthesisPMap 𝕜 ψ) (analysisPMap 𝕜 ψ) ≤ framePMap 𝕜 ψ := by
  refine ⟨fun f hf ↦ ?_, fun x y hxy ↦ ?_⟩
  · obtain ⟨_, z, hz⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp hf
    exact ⟨z, by simpa only [analysisPMap_apply] using hz⟩
  · obtain ⟨hxa, hxs⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp x.property
    rw [PaperLib.LinearPMap.pcomp_apply_mk hxa hxs]
    exact (framePMap_apply_eq (by
      simpa only [analysisPMap_apply, hxy] using
        tendsto_synthesisPMap ψ ⟨analysisPMap 𝕜 ψ ⟨(x : H), hxa⟩, hxs⟩)).symm

/-- Partial-operator inclusion `C_ψ ∘ D_ψ ≤ G_ψ`. -/
theorem analysisPMap_comp_synthesisPMap_le_gramPMap (ψ : ℕ → H) :
    PaperLib.LinearPMap.pcomp (analysisPMap 𝕜 ψ) (synthesisPMap 𝕜 ψ) ≤ gramPMap 𝕜 ψ := by
  have hlim : ∀ (c : (synthesisPMap 𝕜 ψ).domain) (k : ℕ),
      Tendsto (fun N ↦ ∑ l ∈ Finset.range N, gramMatrix 𝕜 ψ k l * (c : lp (fun _ : ℕ ↦ 𝕜) 2) l)
        atTop (𝓝 ⟪ψ k, synthesisPMap 𝕜 ψ c⟫_𝕜) := fun c k ↦ by
    have ht := (innerSL 𝕜 (ψ k)).continuous.tendsto _ |>.comp (tendsto_synthesisPMap ψ c)
    rw [innerSL_apply_apply] at ht; exact ht.congr fun _ ↦ by
      simp only [Function.comp_apply, map_sum, innerSL_apply_apply, inner_smul_right,
        gramMatrix_apply, mul_comm ((c : lp (fun _ : ℕ ↦ 𝕜) 2) _)]
  refine ⟨fun c hc ↦ ?_, fun x y hxy ↦ ?_⟩
  · obtain ⟨hcs, hca⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp hc
    exact ⟨analysisPMap 𝕜 ψ ⟨synthesisPMap 𝕜 ψ ⟨c, hcs⟩, hca⟩, fun k ↦ hlim ⟨c, hcs⟩ k⟩
  · obtain ⟨hxs, hxa⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp x.property
    rw [PaperLib.LinearPMap.pcomp_apply_mk hxs hxa]; ext k; rw [analysisPMap_apply]
    exact tendsto_nhds_unique (by simpa only [hxy] using hlim ⟨x.val, hxs⟩ k)
        (tendsto_gramPMap ψ y k)

/-- For a Bessel sequence `ψ`, `dom(C_ψ) = ⊤`. -/
theorem IsBesselFamily.analysisPMap_domain_eq_top {ψ : ℕ → H} {B : ℝ} (hv : IsBesselFamily 𝕜 ψ B) :
    (analysisPMap 𝕜 ψ).domain = ⊤ := Submodule.eq_top_iff'.mpr fun f ↦ hv.summable f

/-- For a Bessel sequence `ψ`, `analysisPMap 𝕜 ψ` agrees with `hv.analysisCLM`. -/
theorem IsBesselFamily.analysisPMap_eq_analysisCLM {ψ : ℕ → H} {B : ℝ} (hv : IsBesselFamily 𝕜 ψ B)
    (f : (analysisPMap 𝕜 ψ).domain) : analysisPMap 𝕜 ψ f = hv.analysisCLM (f : H) := by
  ext k; rw [analysisPMap_apply, hv.analysisCLM_apply]

/-- For a Bessel sequence `ψ` in complete `H`, `dom(D_ψ) = ⊤`. -/
theorem IsBesselFamily.synthesisPMap_domain_eq_top [CompleteSpace H] {ψ : ℕ → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 ψ B) : (synthesisPMap 𝕜 ψ).domain = ⊤ :=
  Submodule.eq_top_iff'.mpr fun c ↦ ⟨hv.synthesisCLM c, (hv.hasSum_synthesisCLM c).tendsto_sum_nat⟩

/-- For a Bessel sequence `ψ` in complete `H`, `synthesisPMap 𝕜 ψ` agrees with `hv.synthesisCLM`. -/
theorem IsBesselFamily.synthesisPMap_eq_synthesisCLM [CompleteSpace H] {ψ : ℕ → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 ψ B) (c : (synthesisPMap 𝕜 ψ).domain) :
    synthesisPMap 𝕜 ψ c = hv.synthesisCLM (c : lp (fun _ : ℕ ↦ 𝕜) 2) :=
  synthesisPMap_apply_eq (hv.hasSum_synthesisCLM (c : lp (fun _ : ℕ ↦ 𝕜) 2)).tendsto_sum_nat

/-- For a Bessel sequence `ψ` in complete `H`, `dom(S_ψ) = ⊤`. -/
theorem IsBesselFamily.framePMap_domain_eq_top [CompleteSpace H] {ψ : ℕ → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 ψ B) : (framePMap 𝕜 ψ).domain = ⊤ :=
  Submodule.eq_top_iff'.mpr fun f ↦ ⟨hv.frameCLM f, by
    simpa only [hv.analysisCLM_apply, ← hv.frameCLM_apply] using
      (hv.hasSum_synthesisCLM (hv.analysisCLM f)).tendsto_sum_nat⟩

/-- For a Bessel sequence `ψ` in complete `H`, `framePMap 𝕜 ψ` agrees with `hv.frameCLM`. -/
theorem IsBesselFamily.framePMap_eq_frameCLM [CompleteSpace H] {ψ : ℕ → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 ψ B) (f : (framePMap 𝕜 ψ).domain) : framePMap 𝕜 ψ f =
        hv.frameCLM f.val :=
  framePMap_apply_eq (by simpa only [hv.analysisCLM_apply, ← hv.frameCLM_apply] using
    (hv.hasSum_synthesisCLM (hv.analysisCLM (f : H))).tendsto_sum_nat)

/-- In complete `H`, `ker(C_ψ) = ⊥` if and only if `ψ` is total in `H`. -/
theorem ker_analysisPMap_eq_bot_iff_isTotalFamily [CompleteSpace H] (ψ : ℕ → H) :
    (analysisPMap 𝕜 ψ).ker = ⊥ ↔ IsTotalFamily 𝕜 ψ := by
  rw [Submodule.eq_bot_iff, isTotalFamily_iff_forall_inner_eq_zero]
  refine forall_congr' fun x ↦ imp_congr_left ?_; rw [LinearPMap.mem_ker_iff]
  exact ⟨fun ⟨y, hxy, hy0⟩ k ↦ by
      simpa [← hxy] using congrArg (fun u : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ (u : ℕ → 𝕜) k) hy0,
    fun hx ↦ ⟨⟨x, by simp [mem_analysisPMap_domain, hx]⟩, rfl, by ext k; simpa using hx k⟩⟩

/-- In complete `H`, `dom(D_ψ) = ⊤` if and only if `ψ` is `B`-Bessel for some `B > 0`. -/
theorem synthesisPMap_domain_eq_top_iff_exists_isBesselFamily [CompleteSpace H] (ψ : ℕ → H) :
    (synthesisPMap 𝕜 ψ).domain = ⊤ ↔ ∃ B > 0, IsBesselFamily 𝕜 ψ B := by
  rw [Submodule.eq_top_iff']
  simp only [mem_synthesisPMap_domain, ← isBesselFamily_nat_iff_tendsto_sum_range]
  exact ⟨fun ⟨B, hv⟩ ↦ ⟨max B 1, zero_lt_one.trans_le (le_max_right B 1),
      hv.mono (le_max_left B 1)⟩, fun ⟨B, _, hv⟩ ↦ ⟨B, hv⟩⟩

/-- **Casazza–Christensen–Li–Lindner lower semi-frame duality**: in complete `H`, `ψ : ℕ → H` is a
lower semi-frame iff some Bessel sequence `φ : ℕ → H` synthesizes every `f ∈ dom(C_ψ)`. -/
theorem exists_isLowerSemiFrame_iff_exists_isBesselFamily_leftInv [CompleteSpace H] {ψ : ℕ → H} :
    (∃ A : ℝ, IsLowerSemiFrame 𝕜 ψ A) ↔ ∃ (φ : ℕ → H) (B : ℝ), IsBesselFamily 𝕜 φ B ∧
      ∀ f : (analysisPMap 𝕜 ψ).domain,
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪ψ k, (f : H)⟫_𝕜 • φ k) atTop (𝓝 (f : H)) := by
  set C := analysisPMap 𝕜 ψ; refine ⟨fun ⟨A, hl⟩ ↦ ?_, fun ⟨φ, B, hφ, hinv⟩ ↦ ?_⟩
  · obtain ⟨hA, hlow⟩ := isLowerSemiFrame_iff_summable.mp hl; have hrtA := Real.sqrt_pos.mpr hA
    have hker : C.ker = ⊥ := (ker_analysisPMap_eq_bot_iff_isTotalFamily ψ).mpr hl.isTotalFamily
    have hbound : ∀ f : C.domain, ‖(f : H)‖ ≤ (√A)⁻¹ * ‖C f‖ := fun f ↦ by
      have hsq : (√A * ‖(f : H)‖) ^ 2 ≤ ‖C f‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hA.le, norm_analysisPMap_apply_sq]; exact hlow f.val f.property
      exact (le_inv_mul_iff₀ hrtA).mpr
        ((sq_le_sq₀ (mul_nonneg hrtA.le (norm_nonneg _)) (norm_nonneg _)).mp hsq)
    let V : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := C.inverse.domain
    have hVeq : V = PaperLib.LinearPMap.range C := PaperLib.LinearPMap.inverse_domain_eq_range C
    have hV_closed : _root_.IsClosed (V : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) :=
      IsSeqClosed.isClosed fun u y hu hy ↦ by
        choose f hf using fun n ↦ PaperLib.LinearPMap.mem_range.mp (hVeq ▸ hu n)
        have hcauchy : CauchySeq (fun n ↦ (f n : H)) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
          obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (√A * ε) (mul_pos hrtA hε)
          refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
          calc ‖(f m : H) - (f n : H)‖ ≤ (√A)⁻¹ * ‖C (f m - f n)‖ := hbound (f m - f n)
            _ = (√A)⁻¹ * dist (u m) (u n) := by rw [C.map_sub, hf m, hf n, dist_eq_norm]
            _ < (√A)⁻¹ * (√A * ε) := mul_lt_mul_of_pos_left (hN m hm n hn) (inv_pos.mpr hrtA)
            _ = ε := inv_mul_cancel_left₀ hrtA.ne' ε
        obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
        obtain ⟨z, _, hzy⟩ := C.mem_graph_iff.mp ((isClosed_analysisPMap ψ).mem_of_tendsto
          (hx.prodMk_nhds (by simpa only [hf] using hy))
          (Eventually.of_forall fun n ↦ C.mem_graph (f n)))
        exact hVeq.symm ▸ PaperLib.LinearPMap.mem_range.mpr ⟨z, hzy⟩
    have : CompleteSpace V := hV_closed.completeSpace_coe
    let invCLM : V →L[𝕜] H := C.inverse.toFun.mkContinuous (√A)⁻¹ fun w ↦ by
      obtain ⟨f, hf⟩ :=
          PaperLib.LinearPMap.mem_range.mp ((SetLike.ext_iff.mp hVeq w.val).mp w.property)
      change ‖C.inverse w‖ ≤ (√A)⁻¹ * ‖(w : lp (fun _ : ℕ ↦ 𝕜) 2)‖
      rw [show C.inverse w = (f : H) from C.inverse_apply_eq hker w.property f.property hf, ← hf]
      exact hbound f
    let L : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] H := invCLM.comp V.orthogonalProjectionOnto
    let φ : ℕ → H := fun k ↦ L (lp.single 2 k 1)
    have hφ_inner : ∀ (x : H) (k : ℕ), ⟪φ k, x⟫_𝕜 = (L.adjoint x : ℕ → 𝕜) k := fun x k ↦ by
      rw [← L.adjoint_inner_right, lp.inner_single_left]; simp
    have hφ_bessel : IsBesselFamily 𝕜 φ (‖L‖ ^ 2) := isBesselFamily_iff.mpr ⟨sq_nonneg _, fun x ↦ by
      simp_rw [hφ_inner x, ← norm_l2_sq_eq_tsum (L.adjoint x)]
      exact ⟨memℓp_two_iff_summable_norm_sq.mp (lp.memℓp (L.adjoint x)),
        (pow_le_pow_left₀ (norm_nonneg _) (L.adjoint.le_opNorm x) 2).trans_eq
          (by rw [LinearIsometryEquiv.norm_map, mul_pow])⟩⟩
    have hφ_syn : hφ_bessel.synthesisCLM = L := by
      rw [IsBesselFamily.synthesisCLM_def, show hφ_bessel.analysisCLM = L.adjoint by
        ext x k; rw [hφ_bessel.analysisCLM_apply, hφ_inner x k], adjoint_adjoint]
    refine ⟨φ, ‖L‖ ^ 2, hφ_bessel, fun f ↦ ?_⟩
    have hmem : C f ∈ V := hVeq.symm ▸ PaperLib.LinearPMap.apply_mem_range C f
    have hLCf : L (C f) = (f : H) := by
      change invCLM (V.orthogonalProjectionOnto (C f)) = (f : H)
      rw [show V.orthogonalProjectionOnto (C f) = ⟨C f, hmem⟩ from
        Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hmem)]
      exact C.inverse_apply_eq hker hmem f.property rfl
    simpa only [C, analysisPMap_apply, hφ_syn, hLCf] using
      (hφ_bessel.hasSum_synthesisCLM (C f)).tendsto_sum_nat
  · let B' : ℝ := max B 1; have hB' : 0 < B' := zero_lt_one.trans_le (le_max_right B 1)
    have hφ' : IsBesselFamily 𝕜 φ B' := hφ.mono (le_max_left B 1)
    refine ⟨B'⁻¹, isLowerSemiFrame_iff_summable.mpr ⟨inv_pos.mpr hB', fun x hx ↦ ?_⟩⟩
    let f : C.domain := ⟨x, mem_analysisPMap_domain.mpr hx⟩
    have heq : x = hφ'.synthesisCLM (C f) := tendsto_nhds_unique (hinv f)
      (by simpa only [C, analysisPMap_apply] using (hφ'.hasSum_synthesisCLM (C f)).tendsto_sum_nat)
    have hnorm : ‖x‖ ≤ √B' * ‖C f‖ := heq ▸ (hφ'.synthesisCLM.le_opNorm (C f)).trans
      (mul_le_mul_of_nonneg_right hφ'.norm_synthesisCLM_le (norm_nonneg _))
    have hsq : ‖x‖ ^ 2 ≤ B' * ‖C f‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hB'.le])
    rw [norm_analysisPMap_apply_sq] at hsq; exact (inv_mul_le_iff₀ hB').mpr hsq
end UnboundedFrameOperators
section Witnesses
/-- Harmonic diagonal sequence `ψ_k = (k + 1)⁻¹ • e_k` on `ℓ²(ℕ, ℂ)`. -/
def harmonicUpperSemiFrameL2 (k : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 := ((k : ℂ) + 1)⁻¹ • lp.single 2 k 1

/-- Weighted diagonal sequence `ψ_k = (k + 1) • e_k` on `ℓ²(ℕ, ℂ)`. -/
def weightedLowerSemiFrameL2 (k : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 := ((k : ℂ) + 1) • lp.single 2 k 1

private lemma norm_natCast_add_one_complex (k : ℕ) : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
  rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma inner_smul_single_l2 (a : ℂ) (k : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪a • lp.single 2 k (1 : ℂ), x⟫_ℂ = conj a * x k := by
  simp [inner_smul_left, lp.inner_single_left]

/-- The harmonic sequence `harmonicUpperSemiFrameL2` is a `1`-upper semi-frame on `ℓ²(ℕ, ℂ)`. -/
theorem isUpperSemiFrame_harmonicUpperSemiFrameL2 :
    IsUpperSemiFrame ℂ harmonicUpperSemiFrameL2 1 := by
  refine isUpperSemiFrame_iff.mpr ⟨zero_lt_one, isBesselFamily_iff.mpr ⟨zero_le_one, fun x ↦ ?_⟩,
    isTotalFamily_iff_forall_inner_eq_zero.mpr fun x hbot ↦ ?_⟩
  · have hxsum : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := memℓp_two_iff_summable_norm_sq.mp (lp.memℓp x)
    have hle : ∀ k : ℕ, ‖⟪harmonicUpperSemiFrameL2 k, x⟫_ℂ‖ ^ 2 ≤ ‖x k‖ ^ 2 := fun k ↦ by
      have hcoeff : ‖((k : ℂ) + 1)⁻¹‖ ≤ 1 := by
        rw [norm_inv, norm_natCast_add_one_complex, inv_le_one_iff₀]
        exact Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [harmonicUpperSemiFrameL2, inner_smul_single_l2, norm_mul, RCLike.norm_conj, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hcoeff)
    have hsum := hxsum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle
    exact ⟨hsum, (hsum.tsum_le_tsum hle hxsum).trans_eq (by rw [← norm_l2_sq_eq_tsum x, one_mul])⟩
  · ext k; have hk := hbot k; rw [harmonicUpperSemiFrameL2, inner_smul_single_l2] at hk
    exact (mul_eq_zero.mp hk).resolve_left
      (star_ne_zero.mpr (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)))

/-- The harmonic sequence `harmonicUpperSemiFrameL2` is not an `A`-lower semi-frame for any `A`. -/
theorem not_isLowerSemiFrame_harmonicUpperSemiFrameL2 (A : ℝ) :
    ¬ IsLowerSemiFrame ℂ harmonicUpperSemiFrameL2 A := by
  intro hl; obtain ⟨hA, hlow⟩ := isLowerSemiFrame_iff_summable.mp hl
  obtain ⟨N, hN⟩ := exists_nat_gt A⁻¹; let eN : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 N 1
  have hsupp : ∀ k ∉ ({N} : Finset ℕ), ‖⟪harmonicUpperSemiFrameL2 k, eN⟫_ℂ‖ ^ 2 = 0 := fun k hk ↦ by
    simp [harmonicUpperSemiFrameL2, eN, inner_smul_single_l2,
      Pi.single_eq_of_ne (show k ≠ N by simpa using hk)]
  have hineq := hlow eN (summable_of_ne_finset_zero hsupp)
  rw [tsum_eq_sum hsupp, Finset.sum_singleton, show ‖eN‖ = 1 by simp [eN, lp.norm_single],
    harmonicUpperSemiFrameL2, inner_smul_single_l2, show (eN : ℕ → ℂ) N = 1 by simp [eN], mul_one,
    RCLike.norm_conj, norm_inv, norm_natCast_add_one_complex, one_pow, mul_one] at hineq
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hinv_lt : ((N : ℝ) + 1)⁻¹ < A := (inv_lt_comm₀ hN1_pos hA).mpr (by linarith)
  have hle1 : ((N : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [N.cast_nonneg (α := ℝ)])
  nlinarith [inv_nonneg.mpr hN1_pos.le]

/-- The weighted sequence `weightedLowerSemiFrameL2` is a `1`-lower semi-frame on `ℓ²(ℕ, ℂ)`. -/
theorem isLowerSemiFrame_weightedLowerSemiFrameL2 :
    IsLowerSemiFrame ℂ weightedLowerSemiFrameL2 1 := by
  refine isLowerSemiFrame_iff_summable.mpr ⟨zero_lt_one, fun x hx ↦ ?_⟩
  have hxsum : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := memℓp_two_iff_summable_norm_sq.mp (lp.memℓp x)
  rw [one_mul, norm_l2_sq_eq_tsum x]; refine hxsum.tsum_le_tsum (fun k ↦ ?_) hx
  rw [weightedLowerSemiFrameL2, inner_smul_single_l2, norm_mul, RCLike.norm_conj, mul_pow,
    norm_natCast_add_one_complex]
  exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])

/-- The weighted sequence `weightedLowerSemiFrameL2` is not `B`-Bessel for any `B : ℝ`. -/
theorem not_isBesselFamily_weightedLowerSemiFrameL2 (B : ℝ) :
    ¬ IsBesselFamily ℂ weightedLowerSemiFrameL2 B := by
  intro hB; obtain ⟨N, hN⟩ := exists_nat_gt B; let eN : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 N 1
  have htsum := hB.tsum_le eN; have hsingle := (hB.summable eN).le_tsum N fun _ _ ↦ sq_nonneg _
  rw [show ‖eN‖ = 1 by simp [eN, lp.norm_single], one_pow, mul_one] at htsum
  rw [weightedLowerSemiFrameL2, inner_smul_single_l2, show (eN : ℕ → ℂ) N = 1 by simp [eN],
    mul_one, RCLike.norm_conj, norm_natCast_add_one_complex] at hsingle
  nlinarith [Nat.cast_nonneg (α := ℝ) N, hsingle.trans htsum]
end Witnesses
end InnerProductSpace
