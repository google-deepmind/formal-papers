module

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Coordinatewise Hilbert-Space Lindeberg Condition

In a real inner product space `H`, a triangular array `X : (n : ℕ) → ℕ → Ω n → H` with row lengths
`k : ℕ → ℕ` satisfies the coordinatewise Hilbert-space Lindeberg condition
(`ProbabilityTheory.IsHilbertLindebergArray`) along an orthonormal Hilbert basis
`b : HilbertBasis ι ℝ H` if every active entry `X n m` (`m < k n`) belongs to `L²(P n)` and every
scalar coordinate array `(n, m, ω) ↦ ⟪X n m ω, b i⟫_ℝ` satisfies the one-dimensional Lindeberg
tail condition.

## Main declarations

* `ProbabilityTheory.IsHilbertLindebergArray`, `ProbabilityTheory.isHilbertLindebergArray_def`,
  `ProbabilityTheory.isHilbertLindebergArray_iff`: coordinatewise Hilbert-space Lindeberg
  predicate and definitional characterizations.
* `ProbabilityTheory.IsHilbertLindebergArray.memLp`,
  `ProbabilityTheory.IsHilbertLindebergArray.memLp_inner`,
  `ProbabilityTheory.IsHilbertLindebergArray.integrable_norm_sq`,
  `ProbabilityTheory.IsHilbertLindebergArray.tendsto_sum_setIntegral`,
  `ProbabilityTheory.IsHilbertLindebergArray.isLindebergArray_inner`,
  `ProbabilityTheory.isHilbertLindebergArray_iff_isLindebergArray`: projection API connecting
  coordinatewise Hilbert Lindeberg arrays to `ProbabilityTheory.IsLindebergArray`.
* `ProbabilityTheory.IsHilbertLindebergArray.congr`,
  `ProbabilityTheory.isHilbertLindebergArray_congr`,
  `ProbabilityTheory.isHilbertLindebergArray_zero`,
  `ProbabilityTheory.isHilbertLindebergArray_zero_length`: invariance under almost-everywhere
  modification and base cases.
* `ProbabilityTheory.isHilbertLindebergArray_iff_ge`,
  `ProbabilityTheory.IsHilbertLindebergArray.tendsto_sum_setIntegral_ge`,
  `ProbabilityTheory.isHilbertLindebergArray_of_norm`: strict/weak threshold equivalence and
  derivation from the norm Lindeberg condition.

## References

* Bruno Ebner, Daniel Hlubinka, *A goodness-of-fit test for the Zeta distribution with unknown
  parameter*, arXiv:2512.24128 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace RealInnerProductSpace

namespace ProbabilityTheory

section HilbertLindebergCondition

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

private lemma nullMeasurableSet_abs_inner_gt {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {Z : Ω₀ → H} (hZ : AEStronglyMeasurable Z μ) (v : H) (ε : ℝ) :
    NullMeasurableSet {ω | ε < |⟪Z ω, v⟫_ℝ|} μ := by
  have hcont : Continuous fun x : H ↦ |⟪x, v⟫_ℝ| := by fun_prop
  exact (hcont.comp_aestronglyMeasurable hZ).aemeasurable.nullMeasurable measurableSet_Ioi

private lemma memLp_inner_const {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} {Z : Ω₀ → H}
    (hZ : MemLp Z 2 μ) (v : H) : MemLp (fun ω ↦ ⟪Z ω, v⟫_ℝ) 2 μ := by
  have hrew : (fun ω ↦ ⟪Z ω, v⟫_ℝ) = ⇑(innerSL ℝ v) ∘ Z := by
    ext ω; exact real_inner_comm v (Z ω)
  rw [hrew]; exact (innerSL ℝ v).comp_memLp' hZ

/-- A triangular array `X : (n : ℕ) → ℕ → Ω n → H` in a real inner product space `H` with row
lengths `k : ℕ → ℕ` satisfies the **coordinatewise Hilbert-space Lindeberg condition** along
`b : HilbertBasis ι ℝ H` with respect to `P : (n : ℕ) → Measure (Ω n)` if every active entry
`X n m` (`m < k n`) belongs to `L²(P n)` and, for every basis index `i : ι` and threshold
`ε > 0`, the truncated coordinate second-moment row sums
`∑ m ∈ Finset.range (k n), ∫ ω in {ω | ε < |⟪X n m ω, b i⟫_ℝ|}, ⟪X n m ω, b i⟫_ℝ ^ 2 ∂P n`
tend to `0`. -/
def IsHilbertLindebergArray (b : HilbertBasis ι ℝ H) (X : (n : ℕ) → ℕ → Ω n → H)
    (k : ℕ → ℕ) (P : (n : ℕ) → Measure (Ω n)) : Prop :=
  (∀ n, ∀ m < k n, MemLp (X n m) 2 (P n)) ∧
    ∀ i : ι, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
        ∫ ω in {ω | ε < |⟪X n m ω, b i⟫_ℝ|}, ⟪X n m ω, b i⟫_ℝ ^ 2 ∂P n) atTop (𝓝 0)

/-- Definitional unfolding of `ProbabilityTheory.IsHilbertLindebergArray`. -/
theorem isHilbertLindebergArray_def (b : HilbertBasis ι ℝ H) (X : (n : ℕ) → ℕ → Ω n → H)
    (k : ℕ → ℕ) (P : (n : ℕ) → Measure (Ω n)) :
    IsHilbertLindebergArray b X k P =
      ((∀ n, ∀ m < k n, MemLp (X n m) 2 (P n)) ∧
        ∀ i : ι, ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
            ∫ ω in {ω | ε < |⟪X n m ω, b i⟫_ℝ|}, ⟪X n m ω, b i⟫_ℝ ^ 2 ∂P n) atTop (𝓝 0)) := by
  rfl

/-- Equivalence characterization of `ProbabilityTheory.IsHilbertLindebergArray`. -/
@[simp, grind =]
theorem isHilbertLindebergArray_iff {b : HilbertBasis ι ℝ H} {X : (n : ℕ) → ℕ → Ω n → H}
    {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)} :
    IsHilbertLindebergArray b X k P ↔
      (∀ n, ∀ m < k n, MemLp (X n m) 2 (P n)) ∧
        ∀ i : ι, ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
            ∫ ω in {ω | ε < |⟪X n m ω, b i⟫_ℝ|}, ⟪X n m ω, b i⟫_ℝ ^ 2 ∂P n) atTop (𝓝 0) := by
  rfl

/-- Every active entry `X n m` (`m < k n`) of a Hilbert Lindeberg array belongs to `L²(P n)`. -/
theorem IsHilbertLindebergArray.memLp {b : HilbertBasis ι ℝ H} {X : (n : ℕ) → ℕ → Ω n → H}
    {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)} (h : IsHilbertLindebergArray b X k P)
    (n : ℕ) {m : ℕ} (hm : m < k n) : MemLp (X n m) 2 (P n) := h.1 n m hm

/-- Every coordinate projection `ω ↦ ⟪X n m ω, b i⟫_ℝ` (`m < k n`) of a Hilbert Lindeberg array
belongs to `L²(P n)`. -/
theorem IsHilbertLindebergArray.memLp_inner {b : HilbertBasis ι ℝ H} {X : (n : ℕ) → ℕ → Ω n → H}
    {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)} (h : IsHilbertLindebergArray b X k P)
    (i : ι) (n : ℕ) {m : ℕ} (hm : m < k n) : MemLp (fun ω ↦ ⟪X n m ω, b i⟫_ℝ) 2 (P n) :=
  memLp_inner_const (h.memLp n hm) (b i)

/-- Every active entry `X n m` (`m < k n`) of a Hilbert Lindeberg array has an integrable squared
norm. -/
theorem IsHilbertLindebergArray.integrable_norm_sq {b : HilbertBasis ι ℝ H}
    {X : (n : ℕ) → ℕ → Ω n → H} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    (h : IsHilbertLindebergArray b X k P) (n : ℕ) {m : ℕ} (hm : m < k n) :
    Integrable (fun ω ↦ ‖X n m ω‖ ^ 2) (P n) :=
  (memLp_two_iff_integrable_sq_norm (h.memLp n hm).aestronglyMeasurable).mp (h.memLp n hm)

/-- For every basis index `i : ι` and `ε > 0`, the truncated coordinate second-moment row sums
tend to `0`. -/
theorem IsHilbertLindebergArray.tendsto_sum_setIntegral {b : HilbertBasis ι ℝ H}
    {X : (n : ℕ) → ℕ → Ω n → H} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    (h : IsHilbertLindebergArray b X k P) (i : ι) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
      ∫ ω in {ω | ε < |⟪X n m ω, b i⟫_ℝ|}, ⟪X n m ω, b i⟫_ℝ ^ 2 ∂P n) atTop (𝓝 0) :=
  h.2 i ε hε

/-- Each scalar coordinate array `(n, m, ω) ↦ ⟪X n m ω, b i⟫_ℝ` of a Hilbert Lindeberg array
satisfies `ProbabilityTheory.IsLindebergArray`. -/
theorem IsHilbertLindebergArray.isLindebergArray_inner {b : HilbertBasis ι ℝ H}
    {X : (n : ℕ) → ℕ → Ω n → H} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    (h : IsHilbertLindebergArray b X k P) (i : ι) :
    IsLindebergArray (fun n m ω ↦ ⟪X n m ω, b i⟫_ℝ) k P :=
  isLindebergArray_iff.mpr ⟨fun n _ hm ↦ h.memLp_inner i n hm,
    fun _ hε ↦ h.tendsto_sum_setIntegral i hε⟩

/-- `IsHilbertLindebergArray b X k P` holds iff every active entry belongs to `L²(P n)` and every
coordinate projection `ω ↦ ⟪X n m ω, b i⟫_ℝ` satisfies `ProbabilityTheory.IsLindebergArray`. -/
theorem isHilbertLindebergArray_iff_isLindebergArray {b : HilbertBasis ι ℝ H}
    {X : (n : ℕ) → ℕ → Ω n → H} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)} :
    IsHilbertLindebergArray b X k P ↔
      (∀ n, ∀ m < k n, MemLp (X n m) 2 (P n)) ∧
        ∀ i : ι, IsLindebergArray (fun n m ω ↦ ⟪X n m ω, b i⟫_ℝ) k P :=
  ⟨fun h ↦ ⟨h.1, fun i ↦ h.isLindebergArray_inner i⟩,
    fun ⟨hLp, hl⟩ ↦ ⟨hLp, fun i _ hε ↦ (hl i).tendsto_sum_setIntegral hε⟩⟩

/-- The Hilbert Lindeberg condition is invariant under almost everywhere modification of active
entries. -/
theorem IsHilbertLindebergArray.congr {b : HilbertBasis ι ℝ H} {X Y : (n : ℕ) → ℕ → Ω n → H}
    {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)} (h : IsHilbertLindebergArray b X k P)
    (hXY : ∀ n, ∀ m < k n, X n m =ᵐ[P n] Y n m) : IsHilbertLindebergArray b Y k P := by
  refine ⟨fun n m hm ↦ (h.memLp n hm).ae_eq (hXY n m hm), fun i ε hε ↦
    (h.tendsto_sum_setIntegral i hε).congr fun n ↦ Finset.sum_congr rfl fun m hm ↦ ?_⟩
  have hmk : m < k n := Finset.mem_range.mp hm
  have hX_m := (h.memLp n hmk).aestronglyMeasurable
  have hY_m := ((h.memLp n hmk).ae_eq (hXY n m hmk)).aestronglyMeasurable
  rw [← integral_indicator₀ (nullMeasurableSet_abs_inner_gt hX_m (b i) ε),
    ← integral_indicator₀ (nullMeasurableSet_abs_inner_gt hY_m (b i) ε)]
  exact integral_congr_ae ((hXY n m hmk).mono fun _ hω ↦ by simp [Set.indicator_apply, hω])

/-- Arrays agreeing almost everywhere on active entries satisfy `IsHilbertLindebergArray`
together. -/
theorem isHilbertLindebergArray_congr {b : HilbertBasis ι ℝ H} {X Y : (n : ℕ) → ℕ → Ω n → H}
    {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)} (hXY : ∀ n, ∀ m < k n, X n m =ᵐ[P n] Y n m) :
    IsHilbertLindebergArray b X k P ↔ IsHilbertLindebergArray b Y k P :=
  ⟨fun h ↦ h.congr hXY, fun h ↦ h.congr fun n m hm ↦ (hXY n m hm).symm⟩

/-- The identically zero triangular array satisfies `IsHilbertLindebergArray`. -/
theorem isHilbertLindebergArray_zero (b : HilbertBasis ι ℝ H) (k : ℕ → ℕ)
    (P : (n : ℕ) → Measure (Ω n)) : IsHilbertLindebergArray b (fun _ _ _ ↦ 0) k P :=
  ⟨fun _ _ _ ↦ MemLp.zero, fun _ _ _ ↦ by simp⟩

/-- Any triangular array with identically zero row lengths satisfies `IsHilbertLindebergArray`. -/
theorem isHilbertLindebergArray_zero_length (b : HilbertBasis ι ℝ H)
    (X : (n : ℕ) → ℕ → Ω n → H) (P : (n : ℕ) → Measure (Ω n)) :
    IsHilbertLindebergArray b X (fun _ ↦ 0) P :=
  ⟨fun _ _ hm ↦ (Nat.not_lt_zero _ hm).elim, fun _ _ _ ↦ by simp⟩

/-- Strict (`ε < |⟪X n m ω, b i⟫_ℝ|`) and weak (`ε ≤ |⟪X n m ω, b i⟫_ℝ|`) thresholds define the
same Hilbert-space Lindeberg condition. -/
theorem isHilbertLindebergArray_iff_ge {b : HilbertBasis ι ℝ H} {X : (n : ℕ) → ℕ → Ω n → H}
    {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)} :
    IsHilbertLindebergArray b X k P ↔
      (∀ n, ∀ m < k n, MemLp (X n m) 2 (P n)) ∧
        ∀ i : ι, ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
            ∫ ω in {ω | ε ≤ |⟪X n m ω, b i⟫_ℝ|}, ⟪X n m ω, b i⟫_ℝ ^ 2 ∂P n) atTop (𝓝 0) := by
  rw [isHilbertLindebergArray_iff_isLindebergArray]
  refine and_congr_right fun hLp ↦ forall_congr' fun i ↦ ?_
  rw [isLindebergArray_iff_ge]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun n m hm ↦ memLp_inner_const (hLp n m hm) (b i), h⟩⟩

/-- Weak-threshold (`ε ≤ |⟪X n m ω, b i⟫_ℝ|`) truncated coordinate second-moment row sums tend to
`0` for every `ε > 0`. -/
theorem IsHilbertLindebergArray.tendsto_sum_setIntegral_ge {b : HilbertBasis ι ℝ H}
    {X : (n : ℕ) → ℕ → Ω n → H} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    (h : IsHilbertLindebergArray b X k P) (i : ι) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
      ∫ ω in {ω | ε ≤ |⟪X n m ω, b i⟫_ℝ|}, ⟪X n m ω, b i⟫_ℝ ^ 2 ∂P n) atTop (𝓝 0) :=
  (isHilbertLindebergArray_iff_ge.mp h).2 i ε hε

/-- **Norm Lindeberg implies coordinatewise Lindeberg**: if every active entry `X n m` belongs to
`L²(P n)` and satisfies the norm Lindeberg tail condition
`∑ m < k n, ∫ in {ω | ε < ‖X n m ω‖}, ‖X n m ω‖ ^ 2 ∂P n → 0` for all `ε > 0`, then `X`
satisfies `ProbabilityTheory.IsHilbertLindebergArray b X k P` along every Hilbert basis `b`. -/
theorem isHilbertLindebergArray_of_norm (b : HilbertBasis ι ℝ H)
    {X : (n : ℕ) → ℕ → Ω n → H} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    (hLp : ∀ n, ∀ m < k n, MemLp (X n m) 2 (P n))
    (hlind : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
        ∫ ω in {ω | ε < ‖X n m ω‖}, ‖X n m ω‖ ^ 2 ∂P n) atTop (𝓝 0)) :
    IsHilbertLindebergArray b X k P := by
  refine ⟨hLp, fun i ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hlind ε hε) (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    fun n ↦ Finset.sum_le_sum fun m hm ↦ ?_⟩
  have hmk : m < k n := Finset.mem_range.mp hm
  have hnorm_int : Integrable (fun ω ↦ ‖X n m ω‖ ^ 2) (P n) :=
    (memLp_two_iff_integrable_sq_norm (hLp n m hmk).aestronglyMeasurable).mp (hLp n m hmk)
  have hsub : {ω : Ω n | ε < |⟪X n m ω, b i⟫_ℝ|} ⊆ {ω : Ω n | ε < ‖X n m ω‖} := fun ω hω ↦
    (hω : ε < |⟪X n m ω, b i⟫_ℝ|).trans_le
      ((abs_real_inner_le_norm (X n m ω) (b i)).trans_eq (by rw [b.orthonormal.1 i, mul_one]))
  calc ∫ ω in {ω | ε < |⟪X n m ω, b i⟫_ℝ|}, ⟪X n m ω, b i⟫_ℝ ^ 2 ∂P n
      ≤ ∫ ω in {ω | ε < |⟪X n m ω, b i⟫_ℝ|}, ‖X n m ω‖ ^ 2 ∂P n := by
        refine setIntegral_mono (memLp_inner_const (hLp n m hmk) (b i)).integrable_sq.integrableOn
          hnorm_int.integrableOn fun ω ↦ ?_
        have hcs := abs_real_inner_le_norm (X n m ω) (b i)
        rw [b.orthonormal.1 i, mul_one] at hcs
        rw [← sq_abs ⟪X n m ω, b i⟫_ℝ]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ ≤ ∫ ω in {ω | ε < ‖X n m ω‖}, ‖X n m ω‖ ^ 2 ∂P n :=
      setIntegral_mono_set hnorm_int.integrableOn (.of_forall fun _ ↦ sq_nonneg _) (.of_forall hsub)

end HilbertLindebergCondition

end ProbabilityTheory
