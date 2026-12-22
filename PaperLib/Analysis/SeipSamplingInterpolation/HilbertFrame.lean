module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Frame.Basic
public import TauCeti.Analysis.InnerProductSpace.Frame.Examples
public import TauCeti.Analysis.InnerProductSpace.Frame.Function
public import TauCeti.Analysis.InnerProductSpace.Frame.Map
public import TauCeti.Analysis.InnerProductSpace.Frame.Multiplicity
public import TauCeti.Analysis.InnerProductSpace.Frame.RankBound
public import TauCeti.Analysis.InnerProductSpace.Frame.Restriction

/-!
# Infinite-Dimensional Hilbert Frames and Riesz Sequences

Operator theory of Bessel families, Hilbert frames, canonical dual frames, Riesz sequences, and
Riesz bases over `𝕜` (`[RCLike 𝕜]`) without separability or countability hypotheses.

## Main declarations

- Predicates & witnesses (`InnerProductSpace`): `IsBesselFamily`, `IsHilbertFrame`, `IsTightFrame`,
  `IsParsevalFrame`, `IsRieszSequence`, `IsRieszBasis`, `isRieszSequence_iff_finset`,
  `Orthonormal.isBesselFamily`, `Orthonormal.isRieszSequence`, `HilbertBasis.isParsevalFrame`,
  `HilbertBasis.isRieszBasis`, `mercedesBenzFrame`, `isTightFrame_mercedesBenzFrame`,
  `not_isParsevalFrame_mercedesBenzFrame`, `not_isRieszSequence_mercedesBenzFrame`,
  `not_isRieszBasis_mercedesBenzFrame`, `not_isTightFrame_diagTwo`.
- Bessel operators & dual frame (`InnerProductSpace`): `IsBesselFamily.analysisCLM`,
  `IsBesselFamily.synthesisCLM`, `IsBesselFamily.frameCLM`, `IsHilbertFrame.frameEquiv`,
  `IsHilbertFrame.dualFamily`, `IsHilbertFrame.isHilbertFrame_dualFamily`,
  `IsHilbertFrame.synthesisCLM_comp_dualFamily_analysisCLM`,
  `IsHilbertFrame.dualFamily_synthesisCLM_comp_analysisCLM`,
  `IsHilbertFrame.norm_sq_eq_add_norm_sub_dual_sq`, `IsHilbertFrame.norm_dualFamily_analysisCLM_le`,
  `IsHilbertFrame.norm_eq_norm_dualFamily_analysisCLM_iff`.
- Moment duality, projection & Schur (`InnerProductSpace`): `isRieszSequence_iff_bessel_and_moment`,
  `IsRieszBasis.isHilbertFrame`, `IsRieszSequence.norm_starProjection_span_image_sq_le`,
  `isRieszSequence_of_schur_finset`, `isRieszSequence_of_schur`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace InnerProductSpace

/-! ### Bessel families, Hilbert frames, and Riesz sequences -/

section Defs

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- An indexed family `v : ι → H` over `𝕜` is a `B`-Bessel family if `0 ≤ B` and, for all `x : H`,
`(‖⟪v i, x⟫_𝕜‖ ^ 2)` is summable with sum at most `B * ‖x‖ ^ 2`. -/
def IsBesselFamily (v : ι → H) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsBesselFamily`. -/
theorem isBesselFamily_def (v : ι → H) (B : ℝ) : IsBesselFamily 𝕜 v B =
    (0 ≤ B ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
      (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2) := by rfl

/-- Characterization of `InnerProductSpace.IsBesselFamily`. -/
@[simp, grind =] theorem isBesselFamily_iff {v : ι → H} {B : ℝ} : IsBesselFamily 𝕜 v B ↔
    0 ≤ B ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
      (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2 := by rfl

/-- Nonnegativity of the Bessel bound `B` for a `B`-Bessel family. -/
theorem IsBesselFamily.nonneg {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) : 0 ≤ B := hv.1

/-- Summability of squared inner products `i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2` for a Bessel family. -/
theorem IsBesselFamily.summable {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) (x : H) :
    Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) := (hv.2 x).1

/-- Bessel upper bound `(∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2`. -/
theorem IsBesselFamily.tsum_le {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) (x : H) :
    (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2 := (hv.2 x).2

/-- Membership of `i ↦ ⟪v i, x⟫_𝕜` in `ℓ²(ι, 𝕜)` for a Bessel family. -/
theorem IsBesselFamily.memℓp {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) (x : H) :
    Memℓp (fun i ↦ ⟪v i, x⟫_𝕜) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  exact memℓp_gen (by simpa [h2, Real.rpow_two] using hv.summable x)

/-- Monotonicity of the Bessel bound `B`. -/
theorem IsBesselFamily.mono {v : ι → H} {B B' : ℝ} (hv : IsBesselFamily 𝕜 v B) (hBB' : B ≤ B') :
    IsBesselFamily 𝕜 v B' :=
  ⟨hv.nonneg.trans hBB', fun x ↦
    ⟨hv.summable x, (hv.tsum_le x).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖x‖))⟩⟩

variable (𝕜) in
/-- An indexed family `v : ι → H` over `𝕜` is an `(A, B)`-Hilbert frame if `0 < A ≤ B` and, for all
`x : H`, `(‖⟪v i, x⟫_𝕜‖ ^ 2)` is summable with sum in `[A * ‖x‖ ^ 2, B * ‖x‖ ^ 2]`. -/
def IsHilbertFrame (v : ι → H) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
    A * ‖x‖ ^ 2 ≤ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsHilbertFrame`. -/
theorem isHilbertFrame_def (v : ι → H) (A B : ℝ) : IsHilbertFrame 𝕜 v A B =
    (0 < A ∧ A ≤ B ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
      A * ‖x‖ ^ 2 ≤ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2) := by rfl

/-- Characterization of `InnerProductSpace.IsHilbertFrame`. -/
@[simp, grind =] theorem isHilbertFrame_iff {v : ι → H} {A B : ℝ} : IsHilbertFrame 𝕜 v A B ↔
    0 < A ∧ A ≤ B ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
      A * ‖x‖ ^ 2 ≤ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2 := by rfl

/-- Every `(A, B)`-Hilbert frame is a `B`-Bessel family. -/
theorem IsHilbertFrame.isBesselFamily {v : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B) :
    IsBesselFamily 𝕜 v B := ⟨(hf.1.trans_le hf.2.1).le, fun x ↦ ⟨(hf.2.2 x).1, (hf.2.2 x).2.2⟩⟩

/-- A Hilbert frame is total: a vector orthogonal to all frame elements is zero. -/
theorem IsHilbertFrame.eq_zero_of_forall_inner_eq_zero {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) {x : H} (hx : ∀ i, ⟪v i, x⟫_𝕜 = 0) : x = 0 := by
  have hle := (hf.2.2 x).2.1
  simp only [hx, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    tsum_zero] at hle
  exact norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hf.1) (sq_nonneg _)))

variable (𝕜) in
/-- An `A`-tight frame is an `(A, A)`-Hilbert frame. -/
def IsTightFrame (v : ι → H) (A : ℝ) : Prop := IsHilbertFrame 𝕜 v A A

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsTightFrame`. -/
theorem isTightFrame_def (v : ι → H) (A : ℝ) : IsTightFrame 𝕜 v A = IsHilbertFrame 𝕜 v A A := by rfl

/-- Characterization of `InnerProductSpace.IsTightFrame`. -/
@[simp, grind =] theorem isTightFrame_iff {v : ι → H} {A : ℝ} :
    IsTightFrame 𝕜 v A ↔ IsHilbertFrame 𝕜 v A A := by rfl

variable (𝕜) in
/-- A Parseval frame is a `(1, 1)`-Hilbert frame. -/
def IsParsevalFrame (v : ι → H) : Prop := IsHilbertFrame 𝕜 v 1 1

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsParsevalFrame`. -/
theorem isParsevalFrame_def (v : ι → H) : IsParsevalFrame 𝕜 v = IsHilbertFrame 𝕜 v 1 1 := by rfl

/-- Characterization of `InnerProductSpace.IsParsevalFrame`. -/
@[simp, grind =] theorem isParsevalFrame_iff {v : ι → H} :
    IsParsevalFrame 𝕜 v ↔ IsHilbertFrame 𝕜 v 1 1 := by rfl

variable (𝕜) in
/-- An indexed family `v : ι → H` over `𝕜` is an `(A, B)`-Riesz sequence if `0 < A ≤ B` and every
finitely supported `c : ι →₀ 𝕜` satisfies the two-sided `ℓ²` synthesis bounds with `A, B`. -/
def IsRieszSequence (v : ι → H) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ c : ι →₀ 𝕜,
    A * (∑ i ∈ c.support, ‖c i‖ ^ 2) ≤ ‖∑ i ∈ c.support, c i • v i‖ ^ 2 ∧
      ‖∑ i ∈ c.support, c i • v i‖ ^ 2 ≤ B * (∑ i ∈ c.support, ‖c i‖ ^ 2)

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsRieszSequence`. -/
theorem isRieszSequence_def (v : ι → H) (A B : ℝ) : IsRieszSequence 𝕜 v A B =
    (0 < A ∧ A ≤ B ∧ ∀ c : ι →₀ 𝕜,
      A * (∑ i ∈ c.support, ‖c i‖ ^ 2) ≤ ‖∑ i ∈ c.support, c i • v i‖ ^ 2 ∧
        ‖∑ i ∈ c.support, c i • v i‖ ^ 2 ≤ B * (∑ i ∈ c.support, ‖c i‖ ^ 2)) := by rfl

/-- Characterization of `InnerProductSpace.IsRieszSequence`. -/
@[simp, grind =] theorem isRieszSequence_iff {v : ι → H} {A B : ℝ} : IsRieszSequence 𝕜 v A B ↔
    0 < A ∧ A ≤ B ∧ ∀ c : ι →₀ 𝕜,
      A * (∑ i ∈ c.support, ‖c i‖ ^ 2) ≤ ‖∑ i ∈ c.support, c i • v i‖ ^ 2 ∧
        ‖∑ i ∈ c.support, c i • v i‖ ^ 2 ≤ B * (∑ i ∈ c.support, ‖c i‖ ^ 2) := by rfl

/-- Characterization of `(A, B)`-Riesz sequences via arbitrary `Finset` sums. -/
theorem isRieszSequence_iff_finset {v : ι → H} {A B : ℝ} :
    IsRieszSequence 𝕜 v A B ↔ 0 < A ∧ A ≤ B ∧ ∀ (s : Finset ι) (c : ι → 𝕜),
      A * (∑ i ∈ s, ‖c i‖ ^ 2) ≤ ‖∑ i ∈ s, c i • v i‖ ^ 2 ∧
        ‖∑ i ∈ s, c i • v i‖ ^ 2 ≤ B * (∑ i ∈ s, ‖c i‖ ^ 2) := by
  classical
  refine ⟨fun ⟨hA, hAB, hc⟩ ↦ ⟨hA, hAB, fun s c ↦ ?_⟩,
    fun ⟨hA, hAB, hs⟩ ↦ ⟨hA, hAB, fun c ↦ hs c.support c⟩⟩
  let c₀ : ι →₀ 𝕜 := Finsupp.onFinset s (fun i ↦ if i ∈ s then c i else 0)
    fun i hi ↦ by by_contra his; simp [his] at hi
  have hsub : c₀.support ⊆ s := Finsupp.support_onFinset_subset
  have hzero : ∀ i ∈ s, i ∉ c₀.support → c i = 0 := fun i hi hni ↦ by
    simpa [c₀, hi] using Finsupp.notMem_support_iff.mp hni
  have hsum_norm : ∑ i ∈ c₀.support, ‖c₀ i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 :=
    (Finset.sum_congr rfl fun i hi ↦ by simp [c₀, hsub hi]).trans
      (Finset.sum_subset hsub fun i hi hni ↦ by simp [hzero i hi hni])
  have hsum_vec : ∑ i ∈ c₀.support, c₀ i • v i = ∑ i ∈ s, c i • v i :=
    (Finset.sum_congr rfl fun i hi ↦ by simp [c₀, hsub hi]).trans
      (Finset.sum_subset hsub fun i hi hni ↦ by simp [hzero i hi hni])
  simpa [hsum_norm, hsum_vec] using hc c₀

/-- Lower finite-sum synthesis bound `A * ∑ i ∈ s, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ s, c i • v i‖ ^ 2`
for an `(A, B)`-Riesz sequence. -/
theorem IsRieszSequence.le_norm_sum_sq {v : ι → H} {A B : ℝ} (hr : IsRieszSequence 𝕜 v A B)
    (s : Finset ι) (c : ι → 𝕜) : A * (∑ i ∈ s, ‖c i‖ ^ 2) ≤ ‖∑ i ∈ s, c i • v i‖ ^ 2 :=
  ((isRieszSequence_iff_finset.mp hr).2.2 s c).1

/-- Upper finite-sum synthesis bound `‖∑ i ∈ s, c i • v i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2`
for an `(A, B)`-Riesz sequence. -/
theorem IsRieszSequence.norm_sum_sq_le {v : ι → H} {A B : ℝ} (hr : IsRieszSequence 𝕜 v A B)
    (s : Finset ι) (c : ι → 𝕜) : ‖∑ i ∈ s, c i • v i‖ ^ 2 ≤ B * (∑ i ∈ s, ‖c i‖ ^ 2) :=
  ((isRieszSequence_iff_finset.mp hr).2.2 s c).2

variable (𝕜) in
/-- An `(A, B)`-Riesz basis of `H` is an `(A, B)`-Riesz sequence with dense `𝕜`-linear span. -/
def IsRieszBasis (v : ι → H) (A B : ℝ) : Prop :=
  IsRieszSequence 𝕜 v A B ∧ Dense (Submodule.span 𝕜 (Set.range v) : Set H)

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsRieszBasis`. -/
theorem isRieszBasis_def (v : ι → H) (A B : ℝ) : IsRieszBasis 𝕜 v A B =
    (IsRieszSequence 𝕜 v A B ∧ Dense (Submodule.span 𝕜 (Set.range v) : Set H)) := by rfl

/-- Characterization of `InnerProductSpace.IsRieszBasis`. -/
@[simp, grind =] theorem isRieszBasis_iff {v : ι → H} {A B : ℝ} : IsRieszBasis 𝕜 v A B ↔
    IsRieszSequence 𝕜 v A B ∧ Dense (Submodule.span 𝕜 (Set.range v) : Set H) := by rfl

/-! ### Orthonormal, Hilbert-basis, reindexing, and isometric bridges -/

/-- Bessel's inequality packages any orthonormal family as a `1`-Bessel family. -/
theorem _root_.Orthonormal.isBesselFamily {v : ι → H} (hv : Orthonormal 𝕜 v) :
    IsBesselFamily 𝕜 v 1 := by
  refine ⟨zero_le_one, fun x ↦ ?_⟩
  have hbound : ∀ s : Finset ι, ∑ i ∈ s, ‖⟪v i, x⟫_𝕜‖ ^ 2 ≤ 1 * ‖x‖ ^ 2 := fun s ↦ by
    simpa using hv.sum_inner_products_le (s := s) x
  have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbound⟩

/-- Every orthonormal family is a `(1, 1)`-Riesz sequence. -/
theorem _root_.Orthonormal.isRieszSequence {v : ι → H} (hv : Orthonormal 𝕜 v) :
    IsRieszSequence 𝕜 v 1 1 := by
  refine isRieszSequence_iff_finset.mpr ⟨zero_lt_one, le_rfl, fun s c ↦ ?_⟩
  have hpyth : ‖∑ i ∈ s, c i • v i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
    simpa [LinearIsometry.toSpanSingleton_apply] using hv.orthogonalFamily.norm_sum c s
  simp [hpyth]

/-- Every `HilbertBasis` is a Parseval frame (`(1, 1)`-Hilbert frame). -/
theorem _root_.HilbertBasis.isParsevalFrame (b : HilbertBasis ι 𝕜 H) : IsParsevalFrame 𝕜 b := by
  refine ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun i ↦ ‖(b.repr x : ι → 𝕜) i‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp (b.repr x)).summable (by rw [h2]; positivity)
  have htsum : (∑' i, ‖(b.repr x : ι → 𝕜) i‖ ^ 2) = ‖x‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (b.repr x)
    rw [h2] at hn; simpa [Real.rpow_two, b.repr.norm_map] using hn.symm
  simp_rw [b.repr_apply_apply] at hsum htsum; exact ⟨hsum, by simp [htsum], by simp [htsum]⟩

/-- Every `HilbertBasis` is a `(1, 1)`-Riesz basis. -/
theorem _root_.HilbertBasis.isRieszBasis (b : HilbertBasis ι 𝕜 H) : IsRieszBasis 𝕜 b 1 1 :=
  ⟨b.orthonormal.isRieszSequence, Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span⟩

/-- Equivalence of `IsBesselFamily` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isBesselFamily_comp_equiv_iff {ι' : Type*} {v : ι → H} {B : ℝ} (σ : ι' ≃ ι) :
    IsBesselFamily 𝕜 (v ∘ σ) B ↔ IsBesselFamily 𝕜 v B := by
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  have hs := σ.summable_iff (f := fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2)
  dsimp only [Function.comp_def] at hs ⊢; rw [hs, σ.tsum_eq (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2)]

/-- Equivalence of `IsHilbertFrame` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isHilbertFrame_comp_equiv_iff {ι' : Type*} {v : ι → H} {A B : ℝ} (σ : ι' ≃ ι) :
    IsHilbertFrame 𝕜 (v ∘ σ) A B ↔ IsHilbertFrame 𝕜 v A B := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  have hs := σ.summable_iff (f := fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2)
  dsimp only [Function.comp_def] at hs ⊢; rw [hs, σ.tsum_eq (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2)]

/-- Equivalence of `IsRieszSequence` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isRieszSequence_comp_equiv_iff {ι' : Type*} {v : ι → H} {A B : ℝ} (σ : ι' ≃ ι) :
    IsRieszSequence 𝕜 (v ∘ σ) A B ↔ IsRieszSequence 𝕜 v A B := by
  classical
  simp only [isRieszSequence_iff_finset, Function.comp_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h s c ↦ by simpa [Finset.sum_map] using h (s.map σ.symm.toEmbedding) (c ∘ σ),
      fun h s c ↦ by simpa [Finset.sum_map] using h (s.map σ.toEmbedding) (c ∘ σ.symm)⟩

/-- Equivalence of `IsRieszBasis` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isRieszBasis_comp_equiv_iff {ι' : Type*} {v : ι → H} {A B : ℝ} (σ : ι' ≃ ι) :
    IsRieszBasis 𝕜 (v ∘ σ) A B ↔ IsRieszBasis 𝕜 v A B := by
  rw [isRieszBasis_iff, isRieszBasis_iff, isRieszSequence_comp_equiv_iff, σ.surjective.range_comp]

section MapLinearIsometryEquiv

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] {v : ι → H}

private lemma inner_map_eq_inner_symm (e : H ≃ₗᵢ[𝕜] H') (x : H) (y : H') :
    ⟪e x, y⟫_𝕜 = ⟪x, e.symm y⟫_𝕜 := by simpa using e.inner_map_map x (e.symm y)

/-- Invariance of `IsBesselFamily` under a surjective linear isometry `e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isBesselFamily_map_linearIsometryEquiv_iff {B : ℝ} (e : H ≃ₗᵢ[𝕜] H') :
    IsBesselFamily 𝕜 (fun i ↦ e (v i)) B ↔ IsBesselFamily 𝕜 v B :=
  ⟨fun ⟨hB, hx⟩ ↦ ⟨hB, fun x ↦ by simpa [e.inner_map_map, e.norm_map] using hx (e x)⟩,
    fun ⟨hB, hx⟩ ↦ ⟨hB, fun y ↦
      by simpa [inner_map_eq_inner_symm, e.symm.norm_map] using hx (e.symm y)⟩⟩

/-- Invariance of `IsHilbertFrame` under a surjective linear isometry `e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isHilbertFrame_map_linearIsometryEquiv_iff {A B : ℝ} (e : H ≃ₗᵢ[𝕜] H') :
    IsHilbertFrame 𝕜 (fun i ↦ e (v i)) A B ↔ IsHilbertFrame 𝕜 v A B :=
  ⟨fun ⟨hA, hAB, hx⟩ ↦ ⟨hA, hAB, fun x ↦ by simpa [e.inner_map_map, e.norm_map] using hx (e x)⟩,
    fun ⟨hA, hAB, hx⟩ ↦ ⟨hA, hAB, fun y ↦
      by simpa [inner_map_eq_inner_symm, e.symm.norm_map] using hx (e.symm y)⟩⟩

/-- Invariance of `IsRieszSequence` under a surjective linear isometry `e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isRieszSequence_map_linearIsometryEquiv_iff {A B : ℝ} (e : H ≃ₗᵢ[𝕜] H') :
    IsRieszSequence 𝕜 (fun i ↦ e (v i)) A B ↔ IsRieszSequence 𝕜 v A B := by
  simp only [isRieszSequence_iff_finset]
  have hnorm : ∀ (s : Finset ι) (c : ι → 𝕜),
      ‖∑ i ∈ s, c i • e (v i)‖ = ‖∑ i ∈ s, c i • v i‖ := fun s c ↦ by
    rw [← e.norm_map (∑ i ∈ s, c i • v i), map_sum]; simp
  simp_rw [hnorm]

private lemma dense_span_range_map (e : H ≃ₗᵢ[𝕜] H')
    (hd : Dense (Submodule.span 𝕜 (Set.range v) : Set H)) :
    Dense (Submodule.span 𝕜 (Set.range fun i ↦ e (v i)) : Set H') := by
  rw [Metric.dense_iff] at hd ⊢; intro y ε hε
  obtain ⟨x, hdist, hx⟩ := hd (e.symm y) ε hε
  refine ⟨e x, ?_, Submodule.span_induction (fun z ⟨i, hz⟩ ↦ hz ▸ Submodule.subset_span ⟨i, rfl⟩)
    (by simp) (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx⟩
  rw [Metric.mem_ball] at hdist ⊢; rw [← e.apply_symm_apply y, e.isometry.dist_eq]; exact hdist

/-- Invariance of `IsRieszBasis` under a surjective linear isometry `e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isRieszBasis_map_linearIsometryEquiv_iff {A B : ℝ} (e : H ≃ₗᵢ[𝕜] H') :
    IsRieszBasis 𝕜 (fun i ↦ e (v i)) A B ↔ IsRieszBasis 𝕜 v A B := by
  simp only [isRieszBasis_iff, isRieszSequence_map_linearIsometryEquiv_iff]
  exact and_congr_right fun _ ↦ ⟨fun hd ↦ by simpa using dense_span_range_map e.symm hd,
    dense_span_range_map e⟩

end MapLinearIsometryEquiv

end Defs

/-! ### Non-vacuity witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Redundant three-vector Mercedes-Benz `(3 / 2)`-tight frame in `EuclideanSpace ℂ (Fin 2)`. -/
def mercedesBenzFrame : Fin 3 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![-1 / 2, (√3 : ℂ) / 2]
  | 2 => WithLp.toLp 2 ![-1 / 2, -(√3 : ℂ) / 2]

/-- The Mercedes-Benz family is a `(3 / 2)`-tight frame on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isTightFrame_mercedesBenzFrame : IsTightFrame ℂ mercedesBenzFrame (3 / 2) := by
  refine ⟨by norm_num, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
  have hsum : (∑' i : Fin 3, ‖⟪mercedesBenzFrame i, x⟫_ℂ‖ ^ 2) = (3 / 2) * ‖x‖ ^ 2 := by
    rw [tsum_fintype, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ⟪mercedesBenzFrame 0, x⟫_ℂ = x 0 := by
      simp [mercedesBenzFrame, PiLp.inner_apply, Fin.sum_univ_two]
    have h1 : ⟪mercedesBenzFrame 1, x⟫_ℂ = -(1 / 2 : ℂ) * x 0 + ((√3 : ℂ) / 2) * x 1 := by
      simp [mercedesBenzFrame, PiLp.inner_apply, Fin.sum_univ_two, map_ofNat]; ring
    have h2 : ⟪mercedesBenzFrame 2, x⟫_ℂ = -(1 / 2 : ℂ) * x 0 - ((√3 : ℂ) / 2) * x 1 := by
      simp [mercedesBenzFrame, PiLp.inner_apply, Fin.sum_univ_two, map_ofNat]; ring
    rw [h0, h1, h2]; set a : ℂ := -(1 / 2 : ℂ) * x 0; set b : ℂ := ((√3 : ℂ) / 2) * x 1
    have hpara : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]; ring
    have ha : ‖a‖ ^ 2 = (1 / 4) * ‖x 0‖ ^ 2 := by
      simp only [a, norm_mul, norm_neg, norm_div, norm_one, RCLike.norm_ofNat, mul_pow]; ring
    have hs3 : ‖(√3 : ℂ)‖ = √3 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
    have hb : ‖b‖ ^ 2 = (3 / 4) * ‖x 1‖ ^ 2 := by
      simp only [b, norm_mul, norm_div, hs3, RCLike.norm_ofNat, mul_pow]
      rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    linarith
  exact ⟨hsum.ge, hsum.le⟩

/-- The Mercedes-Benz `(3 / 2)`-tight frame is not a Parseval frame. -/
theorem not_isParsevalFrame_mercedesBenzFrame : ¬ IsParsevalFrame ℂ mercedesBenzFrame := by
  intro hp
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h1 : (∑' i : Fin 3, ‖⟪mercedesBenzFrame i, e₀⟫_ℂ‖ ^ 2) ≤ 1 := by
    simpa [he₀] using (hp.2.2 e₀).2.2
  have h32 : (3 / 2 : ℝ) ≤ ∑' i : Fin 3, ‖⟪mercedesBenzFrame i, e₀⟫_ℂ‖ ^ 2 := by
    simpa [he₀] using (isTightFrame_mercedesBenzFrame.2.2 e₀).2.1
  linarith

/-- The Mercedes-Benz tight frame is linearly dependent, hence not a Riesz sequence. -/
theorem not_isRieszSequence_mercedesBenzFrame (A B : ℝ) :
    ¬ IsRieszSequence ℂ mercedesBenzFrame A B := by
  intro hr; have hle := hr.le_norm_sum_sq Finset.univ (fun _ ↦ (1 : ℂ))
  have hzero : ∑ i : Fin 3, (1 : ℂ) • mercedesBenzFrame i = 0 := by
    ext j; fin_cases j <;> · simp [Fin.sum_univ_three, mercedesBenzFrame]; ring
  rw [hzero, norm_zero] at hle
  simp only [Fin.sum_univ_three, norm_one, one_pow] at hle; linarith [hr.1]

/-- The Mercedes-Benz tight frame is not a Riesz basis for any bounds `A, B`. -/
theorem not_isRieszBasis_mercedesBenzFrame (A B : ℝ) :
    ¬ IsRieszBasis ℂ mercedesBenzFrame A B :=
  fun hb ↦ not_isRieszSequence_mercedesBenzFrame A B hb.1

/-- An anisotropic orthogonal frame `(e₀, 2 e₁)` on `EuclideanSpace ℂ (Fin 2)` is not `A`-tight
for any `A : ℝ`. -/
theorem not_isTightFrame_diagTwo (A : ℝ) :
    ¬ IsTightFrame ℂ (fun i : Fin 2 ↦ match i with
      | 0 => WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ)
      | 1 => WithLp.toLp 2 (![0, 2] : Fin 2 → ℂ)) A := by
  intro ht
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hA0 : (∑' i : Fin 2, ‖⟪(match i with
      | 0 => WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ)
      | 1 => WithLp.toLp 2 (![0, 2] : Fin 2 → ℂ)), e₀⟫_ℂ‖ ^ 2) = 1 := by
    rw [tsum_fintype, Fin.sum_univ_two]
    simp only [e₀, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, map_one, map_zero, mul_zero, mul_one, zero_mul,
      add_zero, norm_one, norm_zero, one_pow]
    norm_num
  have hA1 : (∑' i : Fin 2, ‖⟪(match i with
      | 0 => WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ)
      | 1 => WithLp.toLp 2 (![0, 2] : Fin 2 → ℂ)), e₁⟫_ℂ‖ ^ 2) = 4 := by
    rw [tsum_fintype, Fin.sum_univ_two]
    simp only [e₁, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, map_one, map_zero, map_ofNat, mul_zero, mul_one,
      add_zero, zero_add, norm_zero]
    norm_num
  have hle := (ht.2.2 e₀).2.1
  have hge := (ht.2.2 e₁).2.2
  rw [hA0, he₀] at hle; rw [hA1, he₁] at hge; linarith

/-- Constant nonzero family `ℕ → EuclideanSpace ℂ (Fin 2)` is not `B`-Bessel for any `B : ℝ`. -/
theorem not_isBesselFamily_const_nat (B : ℝ) :
    ¬ IsBesselFamily ℂ (fun _ : ℕ ↦ WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ)) B := by
  intro hv; let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hsum : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by simpa [e₀, he₀] using hv.summable e₀
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` separating tight frames from Riesz sequences
and Riesz sequences from Hilbert frames. -/
theorem exists_frame_and_riesz_separation_euclideanFinTwo :
    (∃ w : Fin 3 → EuclideanSpace ℂ (Fin 2),
      IsTightFrame ℂ w (3 / 2) ∧ ∀ A B : ℝ, ¬ IsRieszSequence ℂ w A B) ∧
    (∃ v : Fin 1 → EuclideanSpace ℂ (Fin 2),
      IsRieszSequence ℂ v 1 1 ∧ ∀ A B : ℝ, ¬ IsHilbertFrame ℂ v A B) := by
  refine ⟨⟨mercedesBenzFrame, isTightFrame_mercedesBenzFrame,
    not_isRieszSequence_mercedesBenzFrame⟩, ?_⟩
  let v : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
  refine ⟨v, Orthonormal.isRieszSequence ⟨fun i ↦ ?_,
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩, fun A B hf ↦ ?_⟩
  · fin_cases i; simp [v, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · let y : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hy0 : y = 0 := hf.eq_zero_of_forall_inner_eq_zero fun i ↦ by
      fin_cases i; simp [v, y, PiLp.inner_apply, Fin.sum_univ_two]
    exact zero_ne_one ((congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 1) hy0).symm.trans rfl)

end Witnesses

/-! ### Bessel analysis, synthesis, frame operator, and canonical dual frame -/

section AnalysisOperator

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {v : ι → H} {B : ℝ}

private def IsBesselFamily.analysisLinearMap (hv : IsBesselFamily 𝕜 v B) :
    H →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2 where
  toFun x := ⟨fun i ↦ ⟪v i, x⟫_𝕜, hv.memℓp x⟩
  map_add' x y := by ext i; exact inner_add_right (v i) x y
  map_smul' c x := by ext i; simp [inner_smul_right]

/-- Bounded linear analysis operator `T_v : H →L[𝕜] ℓ²(ι, 𝕜)` of a `B`-Bessel family `v`. -/
def IsBesselFamily.analysisCLM (hv : IsBesselFamily 𝕜 v B) : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
  hv.analysisLinearMap.mkContinuous (√B) fun x ↦ by
    refine lp.norm_le_of_tsum_le (by norm_num) (by positivity) ?_
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    rw [h2]; simp_rw [Real.rpow_two]
    exact (hv.tsum_le x).trans_eq (by rw [mul_pow, Real.sq_sqrt hv.nonneg])

/-- Coordinate evaluation `(hv.analysisCLM x : ι → 𝕜) i = ⟪v i, x⟫_𝕜`. -/
@[simp, grind =] theorem IsBesselFamily.analysisCLM_apply (hv : IsBesselFamily 𝕜 v B) (x : H)
    (i : ι) : (hv.analysisCLM x : ι → 𝕜) i = ⟪v i, x⟫_𝕜 := by rfl

/-- The squared `ℓ²` norm of `hv.analysisCLM x` equals `∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2`. -/
theorem IsBesselFamily.norm_analysisCLM_apply_sq (hv : IsBesselFamily 𝕜 v B) (x : H) :
    ‖hv.analysisCLM x‖ ^ 2 = ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (hv.analysisCLM x)
  rw [h2] at h; simpa [Real.rpow_two] using h

/-- Operator norm bound `‖hv.analysisCLM‖ ≤ √B`. -/
theorem IsBesselFamily.norm_analysisCLM_le (hv : IsBesselFamily 𝕜 v B) : ‖hv.analysisCLM‖ ≤ √B :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg B) _

end AnalysisOperator

section CoerciveAdjointHelper

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private def coerciveGramEquiv (T : E →L[𝕜] F) {A : ℝ} (hA : 0 < A)
    (hlow : ∀ x : E, A * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2) : E ≃L[𝕜] E := by
  have hu : IsUnit (T.adjoint.comp T) :=
    ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (T.adjoint.comp T)
      (c := ⟨A, hA.le⟩) (by exact_mod_cast hA) fun x ↦ by
      calc ‖x‖ ^ 2 * (⟨A, hA.le⟩ : ℝ≥0) = A * ‖x‖ ^ 2 := by simp [mul_comm]
        _ ≤ ‖T x‖ ^ 2 := hlow x
        _ = RCLike.re ⟪(T.adjoint.comp T) x, x⟫_𝕜 := T.apply_norm_sq_eq_inner_adjoint_left x
        _ ≤ ‖⟪(T.adjoint.comp T) x, x⟫_𝕜‖ := RCLike.re_le_norm _
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hu
  exact ContinuousLinearEquiv.ofBijective (T.adjoint.comp T)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

private theorem coe_coerciveGramEquiv (T : E →L[𝕜] F) {A : ℝ} (hA : 0 < A)
    (hlow : ∀ x : E, A * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2) :
    (coerciveGramEquiv T hA hlow : E →L[𝕜] E) = T.adjoint.comp T := by ext x; rfl

private theorem isSelfAdjoint_coerciveGramEquiv_symm (T : E →L[𝕜] F) {A : ℝ} (hA : 0 < A)
    (hlow : ∀ x : E, A * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2) :
    IsSelfAdjoint ((coerciveGramEquiv T hA hlow).symm : E →L[𝕜] E) := by
  let e := coerciveGramEquiv T hA hlow
  have hS := (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSelfAdjoint
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  have hx : (T.adjoint.comp T) (e.symm x) = x := e.apply_symm_apply x
  have hy : (T.adjoint.comp T) (e.symm y) = y := e.apply_symm_apply y
  calc ⟪e.symm x, y⟫_𝕜 = ⟪e.symm x, (T.adjoint.comp T) (e.symm y)⟫_𝕜 := by rw [hy]
    _ = ⟪(T.adjoint.comp T) (e.symm x), e.symm y⟫_𝕜 := (hS.isSymmetric _ _).symm
    _ = ⟪x, e.symm y⟫_𝕜 := by rw [hx]

private theorem norm_coerciveGramEquiv_symm_le (T : E →L[𝕜] F) {A : ℝ} (hA : 0 < A)
    (hlow : ∀ x : E, A * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2) :
    ‖((coerciveGramEquiv T hA hlow).symm : E →L[𝕜] E)‖ ≤ A⁻¹ := by
  let e := coerciveGramEquiv T hA hlow
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hA.le) fun x ↦ ?_
  change ‖e.symm x‖ ≤ A⁻¹ * ‖x‖; set y := e.symm x
  by_cases hy : y = 0
  · rw [hy, norm_zero]; exact mul_nonneg (inv_nonneg.mpr hA.le) (norm_nonneg x)
  have hxy : (T.adjoint.comp T) y = x := e.apply_symm_apply x
  have h1 : A * ‖y‖ * ‖y‖ ≤ ‖x‖ * ‖y‖ := by
    calc A * ‖y‖ * ‖y‖ = A * ‖y‖ ^ 2 := by ring
      _ ≤ ‖T y‖ ^ 2 := hlow y
      _ = RCLike.re ⟪x, y⟫_𝕜 := by rw [T.apply_norm_sq_eq_inner_adjoint_left, hxy]
      _ ≤ ‖x‖ * ‖y‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm x y)
  exact (le_inv_mul_iff₀ hA).mpr (le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hy))

private theorem re_inner_coerciveGramEquiv_symm_bounds (T : E →L[𝕜] F) {A B : ℝ} (hA : 0 < A)
    (hAB : A ≤ B) (hlow : ∀ x : E, A * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2) (hT : ‖T‖ ≤ √B) (x : E) :
    B⁻¹ * ‖x‖ ^ 2 ≤ RCLike.re ⟪(coerciveGramEquiv T hA hlow).symm x, x⟫_𝕜 ∧
      RCLike.re ⟪(coerciveGramEquiv T hA hlow).symm x, x⟫_𝕜 ≤ A⁻¹ * ‖x‖ ^ 2 := by
  let e := coerciveGramEquiv T hA hlow; have hB : 0 < B := hA.trans_le hAB; refine ⟨?_, ?_⟩
  · set y := e.symm x; have hxy : (T.adjoint.comp T) y = x := e.apply_symm_apply x
    have hnorm : ‖x‖ ≤ √B * ‖T y‖ := by
      calc ‖x‖ = ‖T.adjoint (T y)‖ := by rw [← ContinuousLinearMap.comp_apply, hxy]
        _ ≤ ‖T‖ * ‖T y‖ := by simpa [LinearIsometryEquiv.norm_map] using T.adjoint.le_opNorm (T y)
        _ ≤ √B * ‖T y‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
    have hsq : ‖x‖ ^ 2 ≤ B * RCLike.re ⟪e.symm x, x⟫_𝕜 := by
      calc ‖x‖ ^ 2 ≤ (√B * ‖T y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hnorm 2
        _ = B * ‖T y‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB.le]
        _ = B * RCLike.re ⟪y, x⟫_𝕜 := by
          rw [T.apply_norm_sq_eq_inner_adjoint_left, hxy, inner_re_symm]
    exact (inv_mul_le_iff₀ hB).mpr hsq
  · calc RCLike.re ⟪e.symm x, x⟫_𝕜 ≤ ‖(e.symm : E →L[𝕜] E) x‖ * ‖x‖ :=
        (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ (‖(e.symm : E →L[𝕜] E)‖ * ‖x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right ((e.symm : E →L[𝕜] E).le_opNorm x) (norm_nonneg x)
      _ ≤ (A⁻¹ * ‖x‖) * ‖x‖ := by gcongr; exact norm_coerciveGramEquiv_symm_le T hA hlow
      _ = A⁻¹ * ‖x‖ ^ 2 := by ring

end CoerciveAdjointHelper

section SynthesisOperator

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {v : ι → H} {B : ℝ}

/-- Bounded linear synthesis operator `T_v^* : ℓ²(ι, 𝕜) →L[𝕜] H` of a `B`-Bessel family. -/
def IsBesselFamily.synthesisCLM (hv : IsBesselFamily 𝕜 v B) : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H :=
  hv.analysisCLM.adjoint

/-- Definitional equation for `IsBesselFamily.synthesisCLM`. -/
theorem IsBesselFamily.synthesisCLM_def (hv : IsBesselFamily 𝕜 v B) :
    hv.synthesisCLM = hv.analysisCLM.adjoint := by rfl

/-- Adjointness relation `⟪hv.synthesisCLM c, x⟫_𝕜 = ⟪c, hv.analysisCLM x⟫_𝕜`. -/
theorem IsBesselFamily.inner_synthesisCLM_left (hv : IsBesselFamily 𝕜 v B)
    (c : lp (fun _ : ι ↦ 𝕜) 2) (x : H) : ⟪hv.synthesisCLM c, x⟫_𝕜 = ⟪c, hv.analysisCLM x⟫_𝕜 :=
  hv.analysisCLM.adjoint_inner_left x c

/-- The adjoint of `hv.synthesisCLM` is `hv.analysisCLM`. -/
@[simp] theorem IsBesselFamily.adjoint_synthesisCLM (hv : IsBesselFamily 𝕜 v B) :
    hv.synthesisCLM.adjoint = hv.analysisCLM := hv.analysisCLM.adjoint_adjoint

/-- Synthesis of a singleton `lp.single 2 i c` equals `c • v i`. -/
@[simp, grind =] theorem IsBesselFamily.synthesisCLM_single [DecidableEq ι]
    (hv : IsBesselFamily 𝕜 v B) (i : ι) (c : 𝕜) : hv.synthesisCLM (lp.single 2 i c) = c • v i :=
  ext_inner_right 𝕜 fun x ↦ by
    simp [hv.inner_synthesisCLM_left, lp.inner_single_left, inner_smul_left, mul_comm]

/-- Synthesis of a finite sum of `lp.single` vectors equals `∑ i ∈ s, c i • v i`. -/
theorem IsBesselFamily.synthesisCLM_sum_single [DecidableEq ι] (hv : IsBesselFamily 𝕜 v B)
    (s : Finset ι) (c : ι → 𝕜) :
    hv.synthesisCLM (∑ i ∈ s, lp.single 2 i (c i)) = ∑ i ∈ s, c i • v i := by simp

/-- Synthesis of a finitely supported family `c : ι →₀ 𝕜` equals `c.sum fun i a ↦ a • v i`. -/
theorem IsBesselFamily.synthesisCLM_finsuppSum [DecidableEq ι] (hv : IsBesselFamily 𝕜 v B)
    (c : ι →₀ 𝕜) : hv.synthesisCLM (c.sum fun i a ↦ lp.single 2 i a) = c.sum fun i a ↦ a • v i := by
  simp [Finsupp.sum]

/-- Unconditional `HasSum` expansion `∑' i, c i • v i = hv.synthesisCLM c` in `H`. -/
theorem IsBesselFamily.hasSum_synthesisCLM (hv : IsBesselFamily 𝕜 v B)
    (c : lp (fun _ : ι ↦ 𝕜) 2) : HasSum (fun i ↦ c i • v i) (hv.synthesisCLM c) := by
  classical
  simpa using hv.synthesisCLM.hasSum
    (lp.hasSum_single (E := fun _ : ι ↦ 𝕜) (p := 2) (by norm_num) c)

/-- Operator norm bound `‖hv.synthesisCLM‖ ≤ √B`. -/
theorem IsBesselFamily.norm_synthesisCLM_le (hv : IsBesselFamily 𝕜 v B) :
    ‖hv.synthesisCLM‖ ≤ √B := by
  rw [hv.synthesisCLM_def, LinearIsometryEquiv.norm_map]; exact hv.norm_analysisCLM_le

/-- Bounded linear frame operator `S_v := T_v^* ∘ T_v : H →L[𝕜] H` of a Bessel family. -/
def IsBesselFamily.frameCLM (hv : IsBesselFamily 𝕜 v B) : H →L[𝕜] H :=
  hv.synthesisCLM.comp hv.analysisCLM

/-- Definitional equation for `IsBesselFamily.frameCLM`. -/
theorem IsBesselFamily.frameCLM_def (hv : IsBesselFamily 𝕜 v B) :
    hv.frameCLM = hv.synthesisCLM.comp hv.analysisCLM := by rfl

/-- Pointwise application `hv.frameCLM x = hv.synthesisCLM (hv.analysisCLM x)`. -/
theorem IsBesselFamily.frameCLM_apply (hv : IsBesselFamily 𝕜 v B) (x : H) :
    hv.frameCLM x = hv.synthesisCLM (hv.analysisCLM x) := by rfl

/-- Sesquilinear identity `⟪hv.frameCLM x, y⟫_𝕜 = ⟪hv.analysisCLM x, hv.analysisCLM y⟫_𝕜`. -/
theorem IsBesselFamily.inner_frameCLM_left (hv : IsBesselFamily 𝕜 v B) (x y : H) :
    ⟪hv.frameCLM x, y⟫_𝕜 = ⟪hv.analysisCLM x, hv.analysisCLM y⟫_𝕜 :=
  hv.inner_synthesisCLM_left (hv.analysisCLM x) y

/-- Scalar quadratic form identity `⟪hv.frameCLM x, x⟫_𝕜 = ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2`. -/
theorem IsBesselFamily.inner_frameCLM_self (hv : IsBesselFamily 𝕜 v B) (x : H) :
    ⟪hv.frameCLM x, x⟫_𝕜 = ((∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  rw [hv.inner_frameCLM_left, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    hv.norm_analysisCLM_apply_sq]

/-- Real quadratic form identity `RCLike.re ⟪hv.frameCLM x, x⟫_𝕜 = ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2`. -/
theorem IsBesselFamily.re_inner_frameCLM_self (hv : IsBesselFamily 𝕜 v B) (x : H) :
    RCLike.re ⟪hv.frameCLM x, x⟫_𝕜 = ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  rw [hv.inner_frameCLM_self, RCLike.ofReal_re]

/-- Self-adjointness of `hv.frameCLM`. -/
theorem IsBesselFamily.isSelfAdjoint_frameCLM (hv : IsBesselFamily 𝕜 v B) :
    IsSelfAdjoint hv.frameCLM :=
  (ContinuousLinearMap.isPositive_adjoint_comp_self hv.analysisCLM).isSelfAdjoint

/-- Positivity of `hv.frameCLM`. -/
theorem IsBesselFamily.isPositive_frameCLM (hv : IsBesselFamily 𝕜 v B) :
    ContinuousLinearMap.IsPositive hv.frameCLM :=
  ContinuousLinearMap.isPositive_adjoint_comp_self hv.analysisCLM

/-- Operator norm bound `‖hv.frameCLM‖ ≤ B`. -/
theorem IsBesselFamily.norm_frameCLM_le (hv : IsBesselFamily 𝕜 v B) : ‖hv.frameCLM‖ ≤ B := by
  rw [hv.frameCLM_def, hv.synthesisCLM_def, ContinuousLinearMap.norm_adjoint_comp_self]
  exact (mul_le_mul hv.norm_analysisCLM_le hv.norm_analysisCLM_le
    (norm_nonneg _) (Real.sqrt_nonneg B)).trans_eq (Real.mul_self_sqrt hv.nonneg)

/-- On `[Fintype ι]`, `hv.frameCLM` agrees pointwise with `TauCeti.frameOperator`. -/
theorem IsBesselFamily.frameCLM_apply_eq_tauCeti_frameOperator [Fintype ι]
    (hv : IsBesselFamily 𝕜 v B) (x : H) : hv.frameCLM x = TauCeti.frameOperator 𝕜 v x := by
  rw [TauCeti.frameOperator_apply]
  exact (hv.hasSum_synthesisCLM (hv.analysisCLM x)).unique (hasSum_fintype _)

end SynthesisOperator

/-! ### Frame operator isomorphism and canonical dual frame -/

section FrameDual

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {v : ι → H} {A B : ℝ}

/-- Topological linear isomorphism `H ≃L[𝕜] H` induced by an `(A, B)`-Hilbert frame operator. -/
def IsHilbertFrame.frameEquiv (hf : IsHilbertFrame 𝕜 v A B) : H ≃L[𝕜] H :=
  coerciveGramEquiv hf.isBesselFamily.analysisCLM hf.1 fun x ↦ by
    rw [hf.isBesselFamily.norm_analysisCLM_apply_sq]; exact (hf.2.2 x).2.1

/-- Underlying continuous linear map of `hf.frameEquiv` is `hf.isBesselFamily.frameCLM`. -/
@[simp] theorem IsHilbertFrame.coe_frameEquiv (hf : IsHilbertFrame 𝕜 v A B) :
    (hf.frameEquiv : H →L[𝕜] H) = hf.isBesselFamily.frameCLM := coe_coerciveGramEquiv _ _ _

/-- Pointwise application of `hf.frameEquiv` agrees with `hf.isBesselFamily.frameCLM`. -/
@[simp] theorem IsHilbertFrame.frameEquiv_apply (hf : IsHilbertFrame 𝕜 v A B) (x : H) :
    hf.frameEquiv x = hf.isBesselFamily.frameCLM x := by rfl

/-- Left inverse identity `S_v⁻¹ (S_v x) = x`. -/
@[simp] theorem IsHilbertFrame.frameEquiv_symm_frameCLM (hf : IsHilbertFrame 𝕜 v A B) (x : H) :
    hf.frameEquiv.symm (hf.isBesselFamily.frameCLM x) = x := hf.frameEquiv.symm_apply_apply x

/-- Right inverse identity `S_v (S_v⁻¹ x) = x`. -/
@[simp] theorem IsHilbertFrame.frameCLM_frameEquiv_symm (hf : IsHilbertFrame 𝕜 v A B) (x : H) :
    hf.isBesselFamily.frameCLM (hf.frameEquiv.symm x) = x := hf.frameEquiv.apply_symm_apply x

/-- Operator norm bound `‖S_v⁻¹‖ ≤ A⁻¹` for an `(A, B)`-Hilbert frame. -/
theorem IsHilbertFrame.norm_frameEquiv_symm_le (hf : IsHilbertFrame 𝕜 v A B) :
    ‖(hf.frameEquiv.symm : H →L[𝕜] H)‖ ≤ A⁻¹ := norm_coerciveGramEquiv_symm_le _ _ _

/-- Self-adjointness of `S_v⁻¹`. -/
theorem IsHilbertFrame.isSelfAdjoint_frameEquiv_symm (hf : IsHilbertFrame 𝕜 v A B) :
    IsSelfAdjoint (hf.frameEquiv.symm : H →L[𝕜] H) := isSelfAdjoint_coerciveGramEquiv_symm _ _ _

/-- Quadratic bounds `B⁻¹ * ‖x‖ ^ 2 ≤ RCLike.re ⟪S_v⁻¹ x, x⟫_𝕜 ≤ A⁻¹ * ‖x‖ ^ 2`. -/
theorem IsHilbertFrame.re_inner_frameEquiv_symm_bounds (hf : IsHilbertFrame 𝕜 v A B) (x : H) :
    B⁻¹ * ‖x‖ ^ 2 ≤ RCLike.re ⟪hf.frameEquiv.symm x, x⟫_𝕜 ∧
      RCLike.re ⟪hf.frameEquiv.symm x, x⟫_𝕜 ≤ A⁻¹ * ‖x‖ ^ 2 :=
  re_inner_coerciveGramEquiv_symm_bounds hf.isBesselFamily.analysisCLM hf.1 hf.2.1
    (fun y ↦ by rw [hf.isBesselFamily.norm_analysisCLM_apply_sq]; exact (hf.2.2 y).2.1)
    hf.isBesselFamily.norm_analysisCLM_le x

/-- Positivity of `S_v⁻¹`. -/
theorem IsHilbertFrame.isPositive_frameEquiv_symm (hf : IsHilbertFrame 𝕜 v A B) :
    ContinuousLinearMap.IsPositive (hf.frameEquiv.symm : H →L[𝕜] H) :=
  ContinuousLinearMap.isPositive_def'.mpr ⟨hf.isSelfAdjoint_frameEquiv_symm, fun x ↦
    (by positivity [hf.1.trans_le hf.2.1] : 0 ≤ B⁻¹ * ‖x‖ ^ 2).trans
      (hf.re_inner_frameEquiv_symm_bounds x).1⟩

/-- Canonical dual family `i ↦ S_v⁻¹ (v i)` of an `(A, B)`-Hilbert frame. -/
def IsHilbertFrame.dualFamily (hf : IsHilbertFrame 𝕜 v A B) (i : ι) : H := hf.frameEquiv.symm (v i)

/-- Definitional equation for `IsHilbertFrame.dualFamily`. -/
theorem IsHilbertFrame.dualFamily_def (hf : IsHilbertFrame 𝕜 v A B) :
    hf.dualFamily = fun i ↦ hf.frameEquiv.symm (v i) := by rfl

/-- Pointwise evaluation `hf.dualFamily i = hf.frameEquiv.symm (v i)`. -/
@[simp, grind =] theorem IsHilbertFrame.dualFamily_apply (hf : IsHilbertFrame 𝕜 v A B) (i : ι) :
    hf.dualFamily i = hf.frameEquiv.symm (v i) := by rfl

/-- Self-adjointness of `S_v⁻¹` gives `⟪hf.dualFamily i, x⟫_𝕜 = ⟪v i, S_v⁻¹ x⟫_𝕜`. -/
theorem IsHilbertFrame.inner_dualFamily_left (hf : IsHilbertFrame 𝕜 v A B) (i : ι) (x : H) :
    ⟪hf.dualFamily i, x⟫_𝕜 = ⟪v i, hf.frameEquiv.symm x⟫_𝕜 :=
  hf.isSelfAdjoint_frameEquiv_symm.isSymmetric (v i) x

/-- The canonical dual family `hf.dualFamily` of an `(A, B)`-frame is a `(B⁻¹, A⁻¹)`-frame. -/
theorem IsHilbertFrame.isHilbertFrame_dualFamily (hf : IsHilbertFrame 𝕜 v A B) :
    IsHilbertFrame 𝕜 hf.dualFamily B⁻¹ A⁻¹ := by
  refine ⟨inv_pos.mpr (hf.1.trans_le hf.2.1), inv_anti₀ hf.1 hf.2.1, fun x ↦ ?_⟩
  simp_rw [hf.inner_dualFamily_left]; refine ⟨(hf.2.2 (hf.frameEquiv.symm x)).1, ?_⟩
  have htsum : (∑' i, ‖⟪v i, hf.frameEquiv.symm x⟫_𝕜‖ ^ 2) =
      RCLike.re ⟪hf.frameEquiv.symm x, x⟫_𝕜 := by
    rw [← hf.isBesselFamily.re_inner_frameCLM_self, hf.frameCLM_frameEquiv_symm, inner_re_symm]
  rw [htsum]; exact hf.re_inner_frameEquiv_symm_bounds x

/-- Dual analysis operator factorization `T_{\tilde{v}} = T_v ∘ S_v⁻¹`. -/
theorem IsHilbertFrame.analysisCLM_dualFamily (hf : IsHilbertFrame 𝕜 v A B) :
    hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM =
      hf.isBesselFamily.analysisCLM.comp (hf.frameEquiv.symm : H →L[𝕜] H) := by
  ext x i; exact hf.inner_dualFamily_left i x

/-- Pointwise frame reconstruction `T_v^* (T_{\tilde{v}} x) = x`. -/
@[simp] theorem IsHilbertFrame.synthesisCLM_dualFamily_analysisCLM (hf : IsHilbertFrame 𝕜 v A B)
    (x : H) :
    hf.isBesselFamily.synthesisCLM (hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x) =
      x := by
  rw [hf.analysisCLM_dualFamily, ContinuousLinearMap.comp_apply, ← IsBesselFamily.frameCLM_apply,
    ContinuousLinearEquiv.coe_coe, hf.frameCLM_frameEquiv_symm]

/-- Operator reconstruction `T_v^* ∘ T_{\tilde{v}} = id_H`. -/
@[simp] theorem IsHilbertFrame.synthesisCLM_comp_dualFamily_analysisCLM
    (hf : IsHilbertFrame 𝕜 v A B) :
    hf.isBesselFamily.synthesisCLM.comp
      hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM = ContinuousLinearMap.id 𝕜 H := by
  ext x; exact hf.synthesisCLM_dualFamily_analysisCLM x

/-- Operator reconstruction `T_{\tilde{v}}^* ∘ T_v = id_H`. -/
@[simp] theorem IsHilbertFrame.dualFamily_synthesisCLM_comp_analysisCLM
    (hf : IsHilbertFrame 𝕜 v A B) :
    hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM.comp
      hf.isBesselFamily.analysisCLM = ContinuousLinearMap.id 𝕜 H := by
  have hadj := congrArg ContinuousLinearMap.adjoint hf.synthesisCLM_comp_dualFamily_analysisCLM
  simpa only [ContinuousLinearMap.adjoint_comp, IsBesselFamily.adjoint_synthesisCLM,
    ← IsBesselFamily.synthesisCLM_def, ContinuousLinearMap.adjoint_id] using hadj

/-- Pointwise dual frame reconstruction `T_{\tilde{v}}^* (T_v x) = x`. -/
@[simp] theorem IsHilbertFrame.dualFamily_synthesisCLM_analysisCLM (hf : IsHilbertFrame 𝕜 v A B)
    (x : H) :
    hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM (hf.isBesselFamily.analysisCLM x) =
      x := DFunLike.congr_fun hf.dualFamily_synthesisCLM_comp_analysisCLM x

/-- The frame operator of the canonical dual family is `S_v⁻¹`. -/
theorem IsHilbertFrame.frameCLM_dualFamily (hf : IsHilbertFrame 𝕜 v A B) :
    hf.isHilbertFrame_dualFamily.isBesselFamily.frameCLM = (hf.frameEquiv.symm : H →L[𝕜] H) := by
  ext x; rw [IsBesselFamily.frameCLM_apply, hf.analysisCLM_dualFamily,
    ContinuousLinearMap.comp_apply, hf.dualFamily_synthesisCLM_analysisCLM]

/-- Minimal-norm Pythagoras theorem: for every `c : ℓ²(ι, 𝕜)` with `T_v^* c = x`,
`‖c‖ ^ 2 = ‖T_{\tilde{v}} x‖ ^ 2 + ‖c - T_{\tilde{v}} x‖ ^ 2`. -/
theorem IsHilbertFrame.norm_sq_eq_add_norm_sub_dual_sq (hf : IsHilbertFrame 𝕜 v A B) {x : H}
    {c : lp (fun _ : ι ↦ 𝕜) 2} (hc : hf.isBesselFamily.synthesisCLM c = x) :
    ‖c‖ ^ 2 = ‖hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x‖ ^ 2 +
      ‖c - hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x‖ ^ 2 := by
  set d := hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x
  have horth : ⟪d, c - d⟫_𝕜 = 0 := by
    have hd : d = hf.isBesselFamily.analysisCLM (hf.frameEquiv.symm x) := by
      simp [d, hf.analysisCLM_dualFamily]
    have hsub : hf.isBesselFamily.synthesisCLM (c - d) = 0 := by
      rw [map_sub, hc, hf.synthesisCLM_dualFamily_analysisCLM, sub_self]
    nth_rw 1 [hd]
    rw [← inner_conj_symm, ← hf.isBesselFamily.inner_synthesisCLM_left, hsub, inner_zero_left,
      map_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero d (c - d) horth
  rw [add_sub_cancel] at hpyth; simpa only [sq] using hpyth

/-- Canonical dual analysis coefficients have minimal `ℓ²` norm among all `c` with `T_v^* c = x`. -/
theorem IsHilbertFrame.norm_dualFamily_analysisCLM_le (hf : IsHilbertFrame 𝕜 v A B) {x : H}
    {c : lp (fun _ : ι ↦ 𝕜) 2} (hc : hf.isBesselFamily.synthesisCLM c = x) :
    ‖hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x‖ ≤ ‖c‖ := by
  have hsq : ‖hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x‖ ^ 2 ≤ ‖c‖ ^ 2 := by
    rw [hf.norm_sq_eq_add_norm_sub_dual_sq hc]; exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Among all `c : ℓ²(ι, 𝕜)` with `T_v^* c = x`, equality `‖c‖ = ‖T_{\tilde{v}} x‖` holds iff
`c = T_{\tilde{v}} x`. -/
theorem IsHilbertFrame.norm_eq_norm_dualFamily_analysisCLM_iff (hf : IsHilbertFrame 𝕜 v A B)
    {x : H} {c : lp (fun _ : ι ↦ 𝕜) 2} (hc : hf.isBesselFamily.synthesisCLM c = x) :
    ‖c‖ = ‖hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x‖ ↔
      c = hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x := by
  refine ⟨fun hnorm ↦ ?_, fun h ↦ congrArg norm h⟩
  have hpyth := hf.norm_sq_eq_add_norm_sub_dual_sq hc; rw [hnorm] at hpyth
  have hsub : ‖c - hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))

end FrameDual

/-! ### Bari–Seip moment duality, finite-subspace projection bound, and Schur criterion -/

section RieszProjectionAndSchur

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every `(A, B)`-Riesz sequence in an inner product space is a `B`-Bessel family. -/
theorem IsRieszSequence.isBesselFamily {v : ι → H} {A B : ℝ} (hr : IsRieszSequence 𝕜 v A B) :
    IsBesselFamily 𝕜 v B := by
  have hB : 0 < B := hr.1.trans_le hr.2.1; refine ⟨hB.le, fun x ↦ ?_⟩
  have hbound : ∀ F : Finset ι, ∑ i ∈ F, ‖⟪v i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2 := fun F ↦ by
    set S := ∑ i ∈ F, ‖⟪v i, x⟫_𝕜‖ ^ 2
    by_cases hS : S = 0
    · rw [hS]; positivity
    have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS)
    let w := ∑ i ∈ F, ⟪v i, x⟫_𝕜 • v i
    have hwx : RCLike.re ⟪w, x⟫_𝕜 = S := by
      simp only [w, S, sum_inner, inner_smul_left, RCLike.conj_mul, ← RCLike.ofReal_pow, map_sum,
        RCLike.ofReal_re]
    have hle1 : S ≤ ‖w‖ * ‖x‖ := hwx ▸ (RCLike.re_le_norm _).trans (norm_inner_le_norm w x)
    have hle2 : S * S ≤ S * (B * ‖x‖ ^ 2) := by
      calc S * S = S ^ 2 := (sq S).symm
        _ ≤ (‖w‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ hS_pos.le hle1 2
        _ = ‖w‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
        _ ≤ (B * S) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hr.norm_sum_sq_le F fun i ↦ ⟪v i, x⟫_𝕜) (sq_nonneg _)
        _ = S * (B * ‖x‖ ^ 2) := by ring
    exact le_of_mul_le_mul_left hle2 hS_pos
  have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbound⟩

/-- Every Riesz sequence is `𝕜`-linearly independent. -/
theorem IsRieszSequence.linearIndependent {v : ι → H} {A B : ℝ} (hr : IsRieszSequence 𝕜 v A B) :
    LinearIndependent 𝕜 v := by
  rw [linearIndependent_iff]; intro c hc; rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc
  have hle := (hr.2.2 c).1; rw [hc, norm_zero, sq, mul_zero] at hle
  have hsum_zero : ∑ i ∈ c.support, ‖c i‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hr.1) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  ext i; by_contra hi
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hi), Finset.single_le_sum (f := fun j ↦ ‖c j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finsupp.mem_support_iff.mpr hi)]

/-- Restriction of a Riesz sequence to any `F : Finset ι` is `𝕜`-linearly independent. -/
theorem IsRieszSequence.linearIndependent_subtype {v : ι → H} {A B : ℝ}
    (hr : IsRieszSequence 𝕜 v A B) (F : Finset ι) : LinearIndependent 𝕜 (fun i : F ↦ v i) :=
  hr.linearIndependent.comp Subtype.val Subtype.val_injective

/-- For a Riesz sequence `v` and `F : Finset ι`, `span 𝕜 (v '' F)` has `finrank` `F.card`. -/
theorem IsRieszSequence.finrank_span_image_eq_card {v : ι → H} {A B : ℝ}
    (hr : IsRieszSequence 𝕜 v A B) (F : Finset ι) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (v '' (F : Set ι))) = F.card := by
  have hrng : Set.range (fun i : F ↦ v i) = v '' (F : Set ι) := by ext; simp
  rw [← hrng, finrank_span_eq_card (hr.linearIndependent_subtype F), Fintype.card_coe]

/-- Finite-subfamily span `Submodule.span 𝕜 (v '' F)` admits an orthogonal projection. -/
scoped instance instHasOrthogonalProjectionSpanImageFinset (v : ι → H) (F : Finset ι) :
    (Submodule.span 𝕜 (v '' (F : Set ι))).HasOrthogonalProjection := by
  have : FiniteDimensional 𝕜 ↥(Submodule.span 𝕜 (v '' (F : Set ι))) :=
    FiniteDimensional.span_of_finite 𝕜 (F.finite_toSet.image v)
  have : CompleteSpace ↥(Submodule.span 𝕜 (v '' (F : Set ι))) := FiniteDimensional.completeSpace 𝕜 _
  infer_instance

/-- Finite-subspace orthogonal projection bound for an `(A, B)`-Riesz sequence: for
`V = span (v '' F)`, `‖V.starProjection h‖ ^ 2 ≤ A⁻¹ * ∑ i ∈ F, ‖⟪v i, h⟫_𝕜‖ ^ 2`. -/
theorem IsRieszSequence.norm_starProjection_span_image_sq_le {v : ι → H} {A B : ℝ}
    (hr : IsRieszSequence 𝕜 v A B) (F : Finset ι) (h : H) :
    ‖(Submodule.span 𝕜 (v '' (F : Set ι))).starProjection h‖ ^ 2 ≤
      A⁻¹ * ∑ i ∈ F, ‖⟪v i, h⟫_𝕜‖ ^ 2 := by
  classical
  set V : Submodule 𝕜 H := Submodule.span 𝕜 (v '' (F : Set ι)); set w : H := V.starProjection h
  by_cases hw0 : ‖w‖ ^ 2 = 0
  · rw [hw0]; exact mul_nonneg (inv_nonneg.mpr hr.1.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hw_pos : 0 < ‖w‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hw0)
  have hw_mem : w ∈ Submodule.span 𝕜 (Set.range fun i : F ↦ v i) := by
    rw [show Set.range (fun i : F ↦ v i) = v '' (F : Set ι) by ext; simp]
    exact Submodule.starProjection_apply_mem V h
  obtain ⟨c₀, hc₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw_mem
  let c : ι → 𝕜 := fun i ↦ if hi : i ∈ F then c₀ ⟨i, hi⟩ else 0
  have hw_sum : ∑ i ∈ F, c i • v i = w := by
    rw [← hc₀, c₀.sum_fintype (fun i a ↦ a • v i) (fun _ ↦ zero_smul _ _), ← Finset.sum_attach F]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [c, i.property]
  have hinner_eq : ⟪w, h⟫_𝕜 = ⟪w, w⟫_𝕜 := by
    have horth := inner_eq_zero_symm.mp
      (Submodule.starProjection_inner_eq_zero h w (Submodule.starProjection_apply_mem V h))
    rwa [inner_sub_right, sub_eq_zero] at horth
  have hcs1 : ‖w‖ ^ 2 ≤ ∑ i ∈ F, ‖c i‖ * ‖⟪v i, h⟫_𝕜‖ := by
    calc ‖w‖ ^ 2 = RCLike.re ⟪w, h⟫_𝕜 := by rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) w, hinner_eq]
      _ ≤ ‖∑ i ∈ F, conj (c i) * ⟪v i, h⟫_𝕜‖ := by
        simpa [← hw_sum, sum_inner, inner_smul_left] using RCLike.re_le_norm ⟪w, h⟫_𝕜
      _ ≤ ∑ i ∈ F, ‖c i‖ * ‖⟪v i, h⟫_𝕜‖ := by
        simpa [norm_mul] using norm_sum_le F (fun i ↦ conj (c i) * ⟪v i, h⟫_𝕜)
  have hcs2 : (‖w‖ ^ 2) * (‖w‖ ^ 2) ≤ (‖w‖ ^ 2) * (A⁻¹ * ∑ i ∈ F, ‖⟪v i, h⟫_𝕜‖ ^ 2) := by
    calc (‖w‖ ^ 2) * (‖w‖ ^ 2) = (‖w‖ ^ 2) ^ 2 := (sq _).symm
      _ ≤ (∑ i ∈ F, ‖c i‖ * ‖⟪v i, h⟫_𝕜‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      _ ≤ (∑ i ∈ F, ‖c i‖ ^ 2) * (∑ i ∈ F, ‖⟪v i, h⟫_𝕜‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq F _ _
      _ ≤ (A⁻¹ * ‖w‖ ^ 2) * (∑ i ∈ F, ‖⟪v i, h⟫_𝕜‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        rw [le_inv_mul_iff₀ hr.1, ← hw_sum]; exact hr.le_norm_sum_sq F c
      _ = (‖w‖ ^ 2) * (A⁻¹ * ∑ i ∈ F, ‖⟪v i, h⟫_𝕜‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hcs2 hw_pos

/-- Finite-sum Schur–Gershgorin Riesz criterion for unit vectors with off-diagonal sums `≤ θ`. -/
theorem isRieszSequence_of_schur_finset {v : ι → H} {θ : ℝ} (hv : ∀ i : ι, ‖v i‖ = 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hfin : ∀ (i : ι) (F : Finset ι), i ∉ F → ∑ j ∈ F, ‖⟪v i, v j⟫_𝕜‖ ≤ θ) :
    IsRieszSequence 𝕜 v (1 - θ) (1 + θ) := by
  classical
  refine isRieszSequence_iff_finset.mpr ⟨sub_pos.mpr hθ₁, by linarith, fun s c ↦ ?_⟩
  set S := ∑ i ∈ s, ‖c i‖ ^ 2
  set R := ∑ i ∈ s, ∑ j ∈ s.erase i, RCLike.re (conj (c i) * c j * ⟪v i, v j⟫_𝕜)
  have hexp : ‖∑ i ∈ s, c i • v i‖ ^ 2 = S + R := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, ← mul_assoc]; rw [map_sum]
    have hsplit : ∀ i ∈ s, RCLike.re (∑ j ∈ s, conj (c i) * c j * ⟪v i, v j⟫_𝕜) =
        ‖c i‖ ^ 2 + ∑ j ∈ s.erase i, RCLike.re (conj (c i) * c j * ⟪v i, v j⟫_𝕜) := fun i hi ↦ by
      rw [map_sum, ← Finset.add_sum_erase s _ hi]; congr 1
      rw [RCLike.conj_mul, inner_self_eq_norm_sq_to_K, hv i]; norm_cast; simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have habs : |R| ≤ θ * S := by
    have herase : ∀ a ∈ s, ∀ g : ι → ℝ,
        ∑ b ∈ s.erase a, g b = ∑ b ∈ s, if b = a then 0 else g b := fun a ha g ↦ by
      rw [← Finset.add_sum_erase s (fun b ↦ if b = a then 0 else g b) ha]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun b hb ↦ by simp [Finset.ne_of_mem_erase hb]
    have hswap : (∑ i ∈ s, ∑ j ∈ s.erase i, ‖c j‖ ^ 2 * ‖⟪v j, v i⟫_𝕜‖) =
        ∑ j ∈ s, ‖c j‖ ^ 2 * ∑ i ∈ s.erase j, ‖⟪v j, v i⟫_𝕜‖ := by
      calc _ = ∑ i ∈ s, ∑ j ∈ s, if j = i then 0 else ‖c j‖ ^ 2 * ‖⟪v j, v i⟫_𝕜‖ :=
            Finset.sum_congr rfl fun i hi ↦ herase i hi _
        _ = ∑ j ∈ s, ∑ i ∈ s, if i = j then 0 else ‖c j‖ ^ 2 * ‖⟪v j, v i⟫_𝕜‖ := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by simp [eq_comm]
        _ = ∑ j ∈ s, ‖c j‖ ^ 2 * ∑ i ∈ s.erase j, ‖⟪v j, v i⟫_𝕜‖ :=
            Finset.sum_congr rfl fun j hj ↦ by rw [← herase j hj, Finset.mul_sum]
    calc |R| ≤ ∑ i ∈ s, ∑ j ∈ s.erase i, ‖c i‖ * ‖c j‖ * ‖⟪v i, v j⟫_𝕜‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
              (RCLike.abs_re_le_norm _).trans_eq (by simp [norm_mul])))
      _ ≤ ∑ i ∈ s, ∑ j ∈ s.erase i, ((1 / 2) * (‖c i‖ ^ 2 * ‖⟪v i, v j⟫_𝕜‖) +
          (1 / 2) * (‖c j‖ ^ 2 * ‖⟪v j, v i⟫_𝕜‖)) := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ by
          nlinarith [two_mul_le_add_sq ‖c i‖ ‖c j‖, norm_inner_symm (𝕜 := 𝕜) (v i) (v j),
            norm_nonneg ⟪v i, v j⟫_𝕜]
      _ = ∑ i ∈ s, ‖c i‖ ^ 2 * ∑ j ∈ s.erase i, ‖⟪v i, v j⟫_𝕜‖ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hswap]; ring
      _ ≤ ∑ i ∈ s, ‖c i‖ ^ 2 * θ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hfin i (s.erase i) (Finset.notMem_erase i s)) (sq_nonneg _)
      _ = θ * S := by rw [← Finset.sum_mul, mul_comm]
  obtain ⟨hR1, hR2⟩ := abs_le.mp habs; exact ⟨by linarith, by linarith⟩

/-- Schur–Gershgorin Riesz criterion: unit vectors whose off-diagonal inner-product rows are
summable with sum at most `θ ∈ [0, 1)` form a `(1 - θ, 1 + θ)`-Riesz sequence. -/
theorem isRieszSequence_of_schur {v : ι → H} {θ : ℝ} (hv : ∀ i : ι, ‖v i‖ = 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hsum : ∀ i : ι, Summable (fun j : {j : ι // j ≠ i} ↦ ‖⟪v i, v j⟫_𝕜‖) ∧
      (∑' j : {j : ι // j ≠ i}, ‖⟪v i, v j⟫_𝕜‖) ≤ θ) :
    IsRieszSequence 𝕜 v (1 - θ) (1 + θ) := by
  refine isRieszSequence_of_schur_finset hv hθ₀ hθ₁ fun i F hiF ↦ ?_
  let emb : {j // j ∈ F} ↪ {j : ι // j ≠ i} :=
    ⟨fun x ↦ ⟨x.val, fun h ↦ hiF (h ▸ x.property)⟩,
      fun x y h ↦ by injection h with h'; exact Subtype.ext h'⟩
  have hsub : ∑ j ∈ F, ‖⟪v i, v j⟫_𝕜‖ = ∑ j ∈ F.attach.map emb, ‖⟪v i, v j.val⟫_𝕜‖ := by
    rw [Finset.sum_map, ← Finset.sum_attach F]; rfl
  rw [hsub]; exact ((hsum i).1.sum_le_tsum _ fun _ _ ↦ norm_nonneg _).trans (hsum i).2

end RieszProjectionAndSchur

section MomentDuality

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {v : ι → H} {A B : ℝ}

/-- Lower `ℓ²` synthesis bound `A * ‖c‖ ^ 2 ≤ ‖hv.synthesisCLM c‖ ^ 2` for all `c : ℓ²(ι, 𝕜)`. -/
theorem IsRieszSequence.le_norm_synthesisCLM_sq (hr : IsRieszSequence 𝕜 v A B)
    (c : lp (fun _ : ι ↦ 𝕜) 2) : A * ‖c‖ ^ 2 ≤ ‖hr.isBesselFamily.synthesisCLM c‖ ^ 2 := by
  classical
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hs : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, c i • v i) atTop
      (𝓝 (hr.isBesselFamily.synthesisCLM c)) := by
    simpa [Function.comp_def] using (hr.isBesselFamily.synthesisCLM.continuous.tendsto c).comp
      (lp.hasSum_single (E := fun _ : ι ↦ 𝕜) (p := 2) (by norm_num) c)
  have hn : HasSum (fun i ↦ ‖c i‖ ^ 2) (‖c‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using lp.hasSum_norm (p := 2) (by rw [h2]; positivity) c
  exact le_of_tendsto_of_tendsto (hn.const_mul A)
    ((continuous_pow 2).continuousAt.tendsto.comp hs.norm)
    (Eventually.of_forall fun s ↦ hr.le_norm_sum_sq s c)

/-- **Bari–Seip moment surjectivity duality**: for `0 < A ≤ B` in a complete Hilbert space `H`,
`v` is an `(A, B)`-Riesz sequence iff `v` is `B`-Bessel and every `c : ℓ²(ι, 𝕜)` is realized as
`⟪v i, x⟫_𝕜 = c i` with `‖x‖ ^ 2 ≤ A⁻¹ * ‖c‖ ^ 2`. -/
theorem isRieszSequence_iff_bessel_and_moment (hA : 0 < A) (hAB : A ≤ B) :
    IsRieszSequence 𝕜 v A B ↔ IsBesselFamily 𝕜 v B ∧
      ∀ c : lp (fun _ : ι ↦ 𝕜) 2,
        ∃ x : H, (∀ i : ι, ⟪v i, x⟫_𝕜 = c i) ∧ ‖x‖ ^ 2 ≤ A⁻¹ * ‖c‖ ^ 2 := by
  refine ⟨fun hr ↦ ⟨hr.isBesselFamily, fun c ↦ ?_⟩, fun ⟨hv, hmom⟩ ↦ ?_⟩
  · let U := hr.isBesselFamily.synthesisCLM
    let eG := coerciveGramEquiv U hA hr.le_norm_synthesisCLM_sq
    have hUc : (U.adjoint.comp U) (eG.symm c) = c := eG.apply_symm_apply c
    refine ⟨U (eG.symm c), fun i ↦ ?_, ?_⟩
    · rw [hr.isBesselFamily.adjoint_synthesisCLM] at hUc
      simpa using congrArg (fun f : lp (fun _ : ι ↦ 𝕜) 2 ↦ (f : ι → 𝕜) i) hUc
    · rw [U.apply_norm_sq_eq_inner_adjoint_left, hUc, inner_re_symm]
      exact (re_inner_coerciveGramEquiv_symm_bounds U hA hAB hr.le_norm_synthesisCLM_sq
        hr.isBesselFamily.norm_synthesisCLM_le c).2
  · classical
    refine isRieszSequence_iff_finset.mpr ⟨hA, hAB, fun s b ↦ ?_⟩
    let c : lp (fun _ : ι ↦ 𝕜) 2 := ∑ i ∈ s, lp.single 2 i (b i)
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hc_norm : ‖c‖ ^ 2 = ∑ i ∈ s, ‖b i‖ ^ 2 := by
      have hn := lp.norm_sum_single (E := fun _ : ι ↦ 𝕜) (p := 2) (by rw [h2]; positivity) b s
      rw [h2] at hn; simpa [c, Real.rpow_two] using hn
    have hsyn : hv.synthesisCLM c = ∑ i ∈ s, b i • v i := hv.synthesisCLM_sum_single s b
    refine ⟨?_, ?_⟩
    · by_cases hc0 : ‖c‖ ^ 2 = 0
      · rw [← hc_norm, hc0, mul_zero]; exact sq_nonneg _
      have hc_pos : 0 < ‖c‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hc0)
      obtain ⟨x, hx_eq, hx_norm⟩ := hmom c
      have hTx : hv.analysisCLM x = c := by ext i; exact hx_eq i
      have h1 : ‖c‖ ^ 2 ≤ ‖hv.synthesisCLM c‖ * ‖x‖ := by
        calc ‖c‖ ^ 2 = RCLike.re ⟪hv.synthesisCLM c, x⟫_𝕜 := by
              rw [hv.inner_synthesisCLM_left, hTx, inner_self_eq_norm_sq]
          _ ≤ ‖hv.synthesisCLM c‖ * ‖x‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      have h2_ineq : (‖c‖ ^ 2) * (‖c‖ ^ 2) ≤ (‖c‖ ^ 2) * (A⁻¹ * ‖hv.synthesisCLM c‖ ^ 2) := by
        calc (‖c‖ ^ 2) * (‖c‖ ^ 2) = (‖c‖ ^ 2) ^ 2 := (sq _).symm
          _ ≤ (‖hv.synthesisCLM c‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
          _ = ‖hv.synthesisCLM c‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
          _ ≤ ‖hv.synthesisCLM c‖ ^ 2 * (A⁻¹ * ‖c‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hx_norm (sq_nonneg _)
          _ = (‖c‖ ^ 2) * (A⁻¹ * ‖hv.synthesisCLM c‖ ^ 2) := by ring
      rw [← hc_norm, ← hsyn]; exact (le_inv_mul_iff₀ hA).mp (le_of_mul_le_mul_left h2_ineq hc_pos)
    · rw [← hc_norm, ← hsyn]
      calc ‖hv.synthesisCLM c‖ ^ 2 ≤ (‖hv.synthesisCLM‖ * ‖c‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hv.synthesisCLM.le_opNorm c) 2
        _ ≤ (√B * ‖c‖) ^ 2 := by gcongr; exact hv.norm_synthesisCLM_le
        _ = B * ‖c‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hv.nonneg]

/-- Every `(A, B)`-Riesz basis of a complete Hilbert space `H` is an `(A, B)`-Hilbert frame. -/
theorem IsRieszBasis.isHilbertFrame (hb : IsRieszBasis 𝕜 v A B) : IsHilbertFrame 𝕜 v A B := by
  have hv := hb.1.isBesselFamily
  refine ⟨hb.1.1, hb.1.2.1, fun x ↦ ⟨hv.summable x, ?_, hv.tsum_le x⟩⟩
  let U := hv.synthesisCLM; let cA : ℝ≥0 := ⟨√A, Real.sqrt_nonneg A⟩
  have hanti : AntilipschitzWith cA⁻¹ U := U.antilipschitz_of_bound fun c ↦ by
    rw [NNReal.coe_inv]; refine (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hb.1.1)).mpr ?_
    rw [← Real.sqrt_sq (norm_nonneg (U c)), ← Real.sqrt_sq (norm_nonneg c),
      ← Real.sqrt_mul hb.1.1.le]
    exact Real.sqrt_le_sqrt (hb.1.le_norm_synthesisCLM_sq c)
  have hsurj : Function.Surjective U := by
    refine (U.bijective_iff_dense_range_and_antilipschitz.mpr ⟨?_, _, hanti⟩).2
    rw [eq_top_iff, ← Submodule.dense_iff_topologicalClosure_eq_top.mp hb.2]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩; classical exact ⟨lp.single 2 i 1, by simp [U]⟩
  obtain ⟨c, rfl⟩ := hsurj x; rw [← hv.norm_analysisCLM_apply_sq]
  by_cases hUc : ‖U c‖ ^ 2 = 0
  · rw [hUc, mul_zero]; exact sq_nonneg _
  have h1 : ‖U c‖ ^ 2 ≤ ‖c‖ * ‖hv.analysisCLM (U c)‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) (U c), hv.inner_synthesisCLM_left]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h2 : ‖U c‖ ^ 2 * (A * ‖U c‖ ^ 2) ≤ ‖U c‖ ^ 2 * ‖hv.analysisCLM (U c)‖ ^ 2 := by
    calc ‖U c‖ ^ 2 * (A * ‖U c‖ ^ 2) = A * (‖U c‖ ^ 2) ^ 2 := by ring
      _ ≤ A * (‖c‖ * ‖hv.analysisCLM (U c)‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h1 2) hb.1.1.le
      _ = (A * ‖c‖ ^ 2) * ‖hv.analysisCLM (U c)‖ ^ 2 := by ring
      _ ≤ ‖U c‖ ^ 2 * ‖hv.analysisCLM (U c)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hb.1.le_norm_synthesisCLM_sq c) (sq_nonneg _)
  exact le_of_mul_le_mul_left h2 (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hUc))

end MomentDuality

end InnerProductSpace
