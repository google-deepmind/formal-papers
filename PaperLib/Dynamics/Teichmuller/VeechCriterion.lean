module

public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import PaperLib.Dynamics.Teichmuller.RauzyVeech.Aperiodicity

import PaperLib.Dynamics.Teichmuller.IntervalExchange.HilbertMetric
import PaperLib.Dynamics.Teichmuller.RauzyVeech.RokhlinCone

/-!
# Veech's Positive-Matrix Criterion for Unique Ergodicity

Formalizes normalized Lebesgue probability measures on interval exchange domains, exponential total
length contraction along repeated positive Rauzy–Veech cocycle blocks, Veech's positive-matrix
criterion for unique ergodicity of interval exchange transformations via Birkhoff's projective
Hilbert-ratio contraction and Rokhlin-tower cone injectivity, and `[Nontrivial]` separation
witnesses on `Fin 2`.

## Main declarations

* `Dynamics.ietNormalizedVolume`, `Dynamics.ietSubtypeNormalizedVolume`,
  `Dynamics.isProbabilityMeasure_ietNormalizedVolume`,
  `Dynamics.isProbabilityMeasure_ietSubtypeNormalizedVolume`,
  `Dynamics.ietMeasureVec_ietNormalizedVolume`: normalized Lebesgue probability measures on `ℝ` and
  on `ietInterval ℓ`, together with their top-subinterval measure vector `|λ|⁻¹ • ℓ`.
* `Dynamics.tendsto_ietTotalLength_zero_of_pos_cocycle`: exponential decay `|λ^{(n)}| → 0` when an
  entrywise positive integer matrix `M` (`M_{α, β} ≥ 1`) occurs along infinitely many disjoint
  Rauzy–Veech cocycle blocks.
* `Dynamics.eq_ietNormalizedVolume_of_pos_cocycle`,
  `Dynamics.isUniquelyErgodic_ietRestrictedMap_of_pos_cocycle`,
  `Dynamics.uniqueErgodicMeasure_ietRestrictedMap_eq_of_pos_cocycle`: Veech's unique ergodicity
  theorem for `ietRestrictedMap` on `ietInterval ℓ` and ambient `Measure ℝ`, identifying
  `ietSubtypeNormalizedVolume ℓ` as the unique invariant Borel probability measure.
* `Dynamics.exists_fin_two_isUniquelyErgodic_ietRestrictedMap_and_not`: `[Nontrivial]` positive and
  negative witnesses for unique ergodicity of `ietRestrictedMap` on `Fin 2`.

## References

* Przemysław Berk, Frank Trujillo, *On the ergodicity of infinite antisymmetric extensions of
  symmetric IETs*, arXiv:2304.01868 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Matrix ENNReal Topology

namespace Dynamics

/-! ### 1. Normalized Lebesgue Measures and Veech's Positive-Matrix Criterion -/

section VeechCriterion
variable {𝒜 : Type*} [Fintype 𝒜]

/-- Normalized Lebesgue measure `|λ|⁻¹ • volume.restrict (ietInterval ℓ)` on `ℝ`. -/
noncomputable def ietNormalizedVolume (ℓ : 𝒜 → ℝ) : Measure ℝ :=
  (ENNReal.ofReal (ietTotalLength ℓ))⁻¹ • volume.restrict (ietInterval ℓ)

/-- Definitional expansion of `Dynamics.ietNormalizedVolume`. -/
lemma ietNormalizedVolume_def (ℓ : 𝒜 → ℝ) : ietNormalizedVolume ℓ =
      (ENNReal.ofReal (ietTotalLength ℓ))⁻¹ • volume.restrict (ietInterval ℓ) := rfl

/-- Evaluation of `Dynamics.ietNormalizedVolume` on any measurable subset of `ℝ`. -/
@[simp, grind =] lemma ietNormalizedVolume_apply (ℓ : 𝒜 → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ietNormalizedVolume ℓ s =
      (ENNReal.ofReal (ietTotalLength ℓ))⁻¹ * volume (s ∩ ietInterval ℓ) := by
  rw [ietNormalizedVolume_def, smul_apply, Measure.restrict_apply hs, smul_eq_mul]

/-- Normalized Lebesgue measure pulled back via `Subtype.val` to the subtype `ietInterval ℓ`. -/
noncomputable def ietSubtypeNormalizedVolume (ℓ : 𝒜 → ℝ) : Measure (ietInterval ℓ) :=
  Measure.comap Subtype.val (ietNormalizedVolume ℓ)

/-- Definitional expansion of `Dynamics.ietSubtypeNormalizedVolume`. -/
lemma ietSubtypeNormalizedVolume_def (ℓ : 𝒜 → ℝ) :
    ietSubtypeNormalizedVolume ℓ = Measure.comap Subtype.val (ietNormalizedVolume ℓ) := rfl

/-- Evaluation of `Dynamics.ietSubtypeNormalizedVolume` on any measurable subset of
`ietInterval ℓ`. -/
@[simp, grind =] lemma ietSubtypeNormalizedVolume_apply (ℓ : 𝒜 → ℝ) {s : Set (ietInterval ℓ)}
    (hs : MeasurableSet s) : ietSubtypeNormalizedVolume ℓ s =
      (ENNReal.ofReal (ietTotalLength ℓ))⁻¹ * volume (Subtype.val '' s) := by
  have hemb := measurableEmbedding_subtype_ietInterval ℓ
  rw [ietSubtypeNormalizedVolume_def, hemb.comap_apply,
    ietNormalizedVolume_apply ℓ (hemb.measurableSet_image.mpr hs),
    Set.inter_eq_left.mpr (by rintro _ ⟨x, _, rfl⟩; exact x.property)]

/-- `Dynamics.ietNormalizedVolume ℓ` assigns measure zero to the complement of `ietInterval ℓ`. -/
@[simp, grind =] lemma ietNormalizedVolume_compl_eq_zero (ℓ : 𝒜 → ℝ) :
    ietNormalizedVolume ℓ (ietInterval ℓ)ᶜ = 0 := by
  rw [ietNormalizedVolume_apply ℓ (measurableSet_ietInterval ℓ).compl, Set.compl_inter_self,
    measure_empty, mul_zero]

/-- Normalized Lebesgue measure `ietNormalizedVolume ℓ` is preserved by `ietMap π ℓ` for
nonnegative length vectors `ℓ`. -/
theorem measurePreserving_ietNormalizedVolume (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α) :
    MeasurePreserving (ietMap π ℓ) (ietNormalizedVolume ℓ) (ietNormalizedVolume ℓ) :=
  (measurePreserving_ietMap π hℓ).smul_measure _

/-- Pushing `Dynamics.ietSubtypeNormalizedVolume ℓ` forward along `Subtype.val` recovers
`Dynamics.ietNormalizedVolume ℓ`. -/
@[simp, grind =] lemma map_subtype_ietSubtypeNormalizedVolume (ℓ : 𝒜 → ℝ) :
    (ietSubtypeNormalizedVolume ℓ).map Subtype.val = ietNormalizedVolume ℓ := by
  rw [ietSubtypeNormalizedVolume_def, (measurableEmbedding_subtype_ietInterval ℓ).map_comap,
    Subtype.range_coe, ietNormalizedVolume_def, Measure.restrict_smul,
    Measure.restrict_restrict (measurableSet_ietInterval ℓ), Set.inter_self]

/-- Subtype normalized Lebesgue measure `ietSubtypeNormalizedVolume ℓ` is preserved by
`ietRestrictedMap π hℓ`. -/
theorem measurePreserving_ietSubtypeNormalizedVolume (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ : ∀ α, 0 ≤ ℓ α) : MeasurePreserving (ietRestrictedMap π hℓ)
      (ietSubtypeNormalizedVolume ℓ) (ietSubtypeNormalizedVolume ℓ) := by
  have hemb := measurableEmbedding_subtype_ietInterval ℓ
  refine ⟨measurable_ietRestrictedMap π hℓ, hemb.map_injective ?_⟩
  have hconj : Semiconj (Subtype.val : ietInterval ℓ → ℝ) (ietRestrictedMap π hℓ) (ietMap π ℓ) :=
    fun _ ↦ rfl
  rw [Measure.map_map measurable_subtypeVal (measurable_ietRestrictedMap π hℓ),
    show Subtype.val ∘ ietRestrictedMap π hℓ = ietMap π ℓ ∘ Subtype.val from funext hconj,
    ← Measure.map_map (measurable_ietMap π hℓ) measurable_subtypeVal,
    map_subtype_ietSubtypeNormalizedVolume, (measurePreserving_ietNormalizedVolume π hℓ).map_eq]

private lemma two_mul_totalLength_le_pos_matrix_mulVec (hm : 2 ≤ Fintype.card 𝒜)
    {M : Matrix 𝒜 𝒜 ℤ} (hM : ∀ α β, 1 ≤ M α β) {u : 𝒜 → ℝ} (hu : ∀ α, 0 ≤ u α) :
    2 * ietTotalLength u ≤ ietTotalLength (M.map (Int.cast : ℤ → ℝ) *ᵥ u) := by
  have hrow : ∀ α : 𝒜, ietTotalLength u ≤ (M.map (Int.cast : ℤ → ℝ) *ᵥ u) α := fun α ↦ by
    rw [ietTotalLength_apply]; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine Finset.sum_le_sum fun β _ ↦ ?_
    have h1 : (1 : ℝ) ≤ (M α β : ℝ) := by exact_mod_cast hM α β
    nlinarith [hu β]
  have hsum : (Fintype.card 𝒜 : ℝ) * ietTotalLength u ≤
      ietTotalLength (M.map (Int.cast : ℤ → ℝ) *ᵥ u) := by
    rw [ietTotalLength_apply]
    simpa [nsmul_eq_mul] using Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) ↦ hrow α
  have hnn : 0 ≤ ietTotalLength u := Finset.sum_nonneg fun α _ ↦ hu α
  have hm' : (2 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by exact_mod_cast hm
  nlinarith

section NonemptyVeech
variable [Nonempty 𝒜]

/-- For `ℓ ∈ ℝ_{>0}^𝒜`, `ietNormalizedVolume ℓ` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_ietNormalizedVolume {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ) :
    IsProbabilityMeasure (ietNormalizedVolume ℓ) := by
  refine ⟨?_⟩
  rw [ietNormalizedVolume_apply ℓ MeasurableSet.univ, Set.univ_inter, volume_ietInterval]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr hℓ.ietTotalLength_pos).ne' ENNReal.ofReal_ne_top

/-- For `ℓ ∈ ℝ_{>0}^𝒜`, `ietSubtypeNormalizedVolume ℓ` is a Borel probability measure on
`ietInterval ℓ`. -/
theorem isProbabilityMeasure_ietSubtypeNormalizedVolume {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ) :
    IsProbabilityMeasure (ietSubtypeNormalizedVolume ℓ) := by
  have hp := isProbabilityMeasure_ietNormalizedVolume hℓ
  rwa [← Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable,
    map_subtype_ietSubtypeNormalizedVolume]

/-- Top-subinterval measure vector of `ietNormalizedVolume ℓ` equals `|λ|⁻¹ • ℓ`. -/
@[simp, grind =] theorem ietMeasureVec_ietNormalizedVolume (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ : IsPosLengthVec ℓ) : ietMeasureVec π ℓ (ietNormalizedVolume ℓ) =
      (ietTotalLength ℓ)⁻¹ • ℓ := by
  ext α
  rw [ietMeasureVec_apply, ietNormalizedVolume_def, measureReal_ennreal_smul_apply,
    measureReal_restrict_apply (measurableSet_ietTopSubinterval π ℓ α),
    Set.inter_eq_left.mpr (ietTopSubinterval_subset_ietInterval π hℓ.nonneg α),
    volume_real_ietTopSubinterval π hℓ.nonneg α,
    ← ENNReal.ofReal_inv_of_pos hℓ.ietTotalLength_pos,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hℓ.ietTotalLength_pos.le),
    Pi.smul_apply, smul_eq_mul]

private lemma totalLength_le_cocycle_mulVec {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ)
    (a b : ℕ) {u : 𝒜 → ℝ} (hu : ∀ α, 0 ≤ u α) :
    ietTotalLength u ≤
      ietTotalLength ((rauzyVeechCocycleMatrix a b π ℓ).map (Int.cast : ℤ → ℝ) *ᵥ u) := by
  rw [ietTotalLength_apply, ietTotalLength_apply]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  have hdiag : u α ≤ (rauzyVeechCocycleMatrix a b π ℓ α α : ℝ) * u α := by
    have h1 : (1 : ℝ) ≤ (rauzyVeechCocycleMatrix a b π ℓ α α : ℝ) := by
      exact_mod_cast hind.one_le_cocycleMatrix_diag hπ hm a b α
    nlinarith [hu α]
  exact hdiag.trans (Finset.single_le_sum
    (f := fun β ↦ (rauzyVeechCocycleMatrix a b π ℓ α β : ℝ) * u β)
    (fun β _ ↦ mul_nonneg (show (0 : ℝ) ≤ (rauzyVeechCocycleMatrix a b π ℓ α β : ℝ) by
        exact_mod_cast rauzyVeechCocycleMatrix_entry_nonneg a b π ℓ α β) (hu β))
    (Finset.mem_univ α))

/-- **Veech's Criterion — Length Contraction**: if `(π, ℓ)` is infinitely Rauzy–Veech inducible
and a positive integer matrix `M` (`M_{α, β} ≥ 1`) occurs along infinitely many disjoint cocycle
blocks `[n₁ k, n₂ k)`, then `|λ^{(n)}| → 0` as `n → ∞`. -/
theorem tendsto_ietTotalLength_zero_of_pos_cocycle {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) {M : Matrix 𝒜 𝒜 ℤ} (hM : ∀ α β, 1 ≤ M α β)
    {n₁ n₂ : ℕ → ℕ} (hlt : ∀ k, n₁ k < n₂ k) (hstep : ∀ k, n₂ k ≤ n₁ (k + 1))
    (hcoc : ∀ k, rauzyVeechCocycleMatrix (n₁ k) (n₂ k) π ℓ = M) :
    Tendsto (fun n ↦ ietTotalLength (rauzyVeechLenIter n π ℓ)) atTop (𝓝 0) := by
  have hant : Antitone (fun n ↦ ietTotalLength (rauzyVeechLenIter n π ℓ)) := fun a b hab ↦ by
    dsimp only; rw [← hind.cocycle_mulVec_lenIter_of_le hπ hm hab]
    exact totalLength_le_cocycle_mulVec hπ hm hind a b (hind.isPosLengthVec hπ hm b).nonneg
  have hpow : ∀ k : ℕ, (2 : ℝ) ^ (k + 1) * ietTotalLength (rauzyVeechLenIter (n₂ k) π ℓ) ≤
      ietTotalLength ℓ := by
    intro k; induction k with
    | zero =>
      have h1 : 2 * ietTotalLength (rauzyVeechLenIter (n₂ 0) π ℓ) ≤
          ietTotalLength (rauzyVeechLenIter (n₁ 0) π ℓ) := by
        rw [← hind.cocycle_mulVec_lenIter_of_le hπ hm (hlt 0).le, hcoc 0]
        exact two_mul_totalLength_le_pos_matrix_mulVec hm hM
          (hind.isPosLengthVec hπ hm (n₂ 0)).nonneg
      simpa [pow_one] using h1.trans (hant (Nat.zero_le (n₁ 0)))
    | succ k ih =>
      have hmid : ietTotalLength (rauzyVeechLenIter (n₁ (k + 1)) π ℓ) ≤
          ietTotalLength (rauzyVeechLenIter (n₂ k) π ℓ) := hant (hstep k)
      have h2 : 2 * ietTotalLength (rauzyVeechLenIter (n₂ (k + 1)) π ℓ) ≤
          ietTotalLength (rauzyVeechLenIter (n₁ (k + 1)) π ℓ) := by
        rw [← hind.cocycle_mulVec_lenIter_of_le hπ hm (hlt (k + 1)).le, hcoc (k + 1)]
        exact two_mul_totalLength_le_pos_matrix_mulVec hm hM
          (hind.isPosLengthVec hπ hm (n₂ (k + 1))).nonneg
      have hpow_pos : (0 : ℝ) < 2 ^ (k + 1) := by positivity
      calc (2 : ℝ) ^ (k + 2) * ietTotalLength (rauzyVeechLenIter (n₂ (k + 1)) π ℓ)
        _ = (2 : ℝ) ^ (k + 1) * (2 * ietTotalLength (rauzyVeechLenIter (n₂ (k + 1)) π ℓ)) := by
            ring
        _ ≤ (2 : ℝ) ^ (k + 1) * ietTotalLength (rauzyVeechLenIter (n₂ k) π ℓ) :=
            mul_le_mul_of_nonneg_left (h2.trans hmid) hpow_pos.le
        _ ≤ ietTotalLength ℓ := ih
  rw [Metric.tendsto_atTop]; intro ε hε
  have ht0 : Tendsto (fun k : ℕ ↦ ietTotalLength ℓ * ((1 / 2 : ℝ) ^ (k + 1))) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1))
  obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp ht0) ε hε
  refine ⟨n₂ k₀, fun n hn ↦ ?_⟩
  have hnn : 0 ≤ ietTotalLength (rauzyVeechLenIter n π ℓ) :=
    (hind.isPosLengthVec hπ hm n).ietTotalLength_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hle2 : ietTotalLength (rauzyVeechLenIter (n₂ k₀) π ℓ) ≤
      ietTotalLength ℓ * ((1 / 2 : ℝ) ^ (k₀ + 1)) := by
    have hp : (0 : ℝ) < 2 ^ (k₀ + 1) := by positivity
    have hmul := hpow k₀
    have heq : (2 : ℝ) ^ (k₀ + 1) * (ietTotalLength ℓ * ((1 / 2 : ℝ) ^ (k₀ + 1))) =
        ietTotalLength ℓ := by
      calc (2 : ℝ) ^ (k₀ + 1) * (ietTotalLength ℓ * ((1 / 2 : ℝ) ^ (k₀ + 1)))
        _ = ietTotalLength ℓ * ((2 * (1 / 2 : ℝ)) ^ (k₀ + 1)) := by rw [mul_pow]; ring
        _ = ietTotalLength ℓ := by norm_num
    nlinarith
  have hd := hk₀ k₀ le_rfl
  have hnn_rhs : 0 ≤ ietTotalLength ℓ * ((1 / 2 : ℝ) ^ (k₀ + 1)) :=
    mul_nonneg hind.1.ietTotalLength_pos.le (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_rhs] at hd
  exact ((hant hn).trans hle2).trans_lt hd

private lemma cocycle_nonneg_and_row_pos {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) (a b : ℕ) :
    (∀ α β, 0 ≤ ((rauzyVeechCocycleMatrix a b π ℓ).map (Int.cast : ℤ → ℝ)) α β) ∧
      (∀ α, ∃ β, 0 < ((rauzyVeechCocycleMatrix a b π ℓ).map (Int.cast : ℤ → ℝ)) α β) := by
  refine ⟨fun α β ↦ by
    rw [Matrix.map_apply]
    exact show (0 : ℝ) ≤ (rauzyVeechCocycleMatrix a b π ℓ α β : ℝ) by
      exact_mod_cast rauzyVeechCocycleMatrix_entry_nonneg a b π ℓ α β,
    fun α ↦ ⟨α, ?_⟩⟩
  rw [Matrix.map_apply]
  exact zero_lt_one.trans_le (show (1 : ℝ) ≤ (rauzyVeechCocycleMatrix a b π ℓ α α : ℝ) by
      exact_mod_cast hind.one_le_cocycleMatrix_diag hπ hm a b α)

private lemma ietMeasureVec_eq_normalized_of_pos_cocycle {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) {M : Matrix 𝒜 𝒜 ℤ} (hM : ∀ α β, 1 ≤ M α β)
    {n₁ n₂ : ℕ → ℕ} (hlt : ∀ k, n₁ k < n₂ k) (hstep : ∀ k, n₂ k ≤ n₁ (k + 1))
    (hcoc : ∀ k, rauzyVeechCocycleMatrix (n₁ k) (n₂ k) π ℓ = M)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ (ietInterval ℓ)ᶜ = 0)
    (hmp : MeasurePreserving (ietMap π ℓ) μ μ) :
    ietMeasureVec π ℓ μ = ietMeasureVec π ℓ (ietNormalizedVolume ℓ) := by
  let v : ℕ → 𝒜 → ℝ := fun n ↦
    ietMeasureVec (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) μ
  have hv_coc : ∀ a b : ℕ, a ≤ b →
      v a = (rauzyVeechCocycleMatrix a b π ℓ).map (Int.cast : ℤ → ℝ) *ᵥ v b := fun _ _ hab ↦
    rauzyVeechCocycleMatrix_mulVec_ietMeasureVec_of_le hπ hm hind hsupp hmp hab
  have hv_ne : ∀ n : ℕ, v n ≠ 0 := by
    intro n h0
    have hv0 : v 0 = 0 := by rw [hv_coc 0 n (Nat.zero_le n), h0, Matrix.mulVec_zero]
    have hsum := sum_ietMeasureVec π hind.1.nonneg hsupp
    change (∑ α : 𝒜, v 0 α) = 1 at hsum
    rw [hv0] at hsum; simp at hsum
  let MR : Matrix 𝒜 𝒜 ℝ := M.map (Int.cast : ℤ → ℝ)
  let K : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : 𝒜 × 𝒜 ↦ MR p.1 p.2
  have hMR_bd : ∀ α β, 1 ≤ MR α β ∧ MR α β ≤ K := fun α β ↦
    ⟨by
      dsimp only [MR]; rw [Matrix.map_apply]
      exact show (1 : ℝ) ≤ (M α β : ℝ) by exact_mod_cast hM α β,
      Finset.le_sup' (fun p : 𝒜 × 𝒜 ↦ MR p.1 p.2) (Finset.mem_univ (α, β))⟩
  obtain ⟨α₀⟩ := ‹Nonempty 𝒜›
  have hK_ge : 1 ≤ K := (hMR_bd α₀ α₀).1.trans (hMR_bd α₀ α₀).2
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge
  have hfac_nn : 0 ≤ 1 - 1 / K := sub_nonneg.mpr (div_le_one_of_le₀ hK_ge hK_pos.le)
  have hv_pos_n₁ : ∀ k : ℕ, IsPosLengthVec (v (n₁ k)) := fun k ↦ by
    rw [hv_coc (n₁ k) (n₂ k) (hlt k).le, hcoc k]
    exact isPosLengthVec_mulVec_of_one_le (fun α β ↦ (hMR_bd α β).1)
      (fun β ↦ ietMeasureVec_nonneg _ _ μ β) (hv_ne (n₂ k))
  have hv_pos_n₂ : ∀ k : ℕ, IsPosLengthVec (v (n₂ k)) := fun k ↦ by
    rw [hv_coc (n₂ k) (n₁ (k + 1)) (hstep k)]
    obtain ⟨hnn, hrow⟩ := cocycle_nonneg_and_row_pos hπ hm hind (n₂ k) (n₁ (k + 1))
    exact isPosLengthVec_mulVec_of_nonneg_row_pos hnn hrow (hv_pos_n₁ (k + 1))
  have hv_pos_0 : IsPosLengthVec (v 0) := by
    rw [hv_coc 0 (n₁ 0) (Nat.zero_le _)]
    obtain ⟨hnn, hrow⟩ := cocycle_nonneg_and_row_pos hπ hm hind 0 (n₁ 0)
    exact isPosLengthVec_mulVec_of_nonneg_row_pos hnn hrow (hv_pos_n₁ 0)
  have hR_sq : ∀ k : ℕ,
      hilbertProjRatio (v (n₁ k)) (rauzyVeechLenIter (n₁ k) π ℓ) - 1 ≤ K ^ 2 - 1 := fun k ↦ by
    have hlam_eq := hind.cocycle_mulVec_lenIter_of_le hπ hm (hlt k).le
    rw [hv_coc (n₁ k) (n₂ k) (hlt k).le, ← hlam_eq, hcoc k]
    have hlam_pos := hind.isPosLengthVec hπ hm (n₂ k)
    have hle := hilbertProjRatio_mulVec_le_sq hMR_bd
      (fun β ↦ ietMeasureVec_nonneg _ _ μ β) (hv_ne (n₂ k))
      hlam_pos.nonneg (fun hc ↦ (hlam_pos α₀).ne' (congrFun hc α₀))
    linarith
  have hR_step : ∀ j : ℕ,
      hilbertProjRatio (v (n₁ j)) (rauzyVeechLenIter (n₁ j) π ℓ) - 1 ≤
        (1 - 1 / K) *
          (hilbertProjRatio (v (n₁ (j + 1))) (rauzyVeechLenIter (n₁ (j + 1)) π ℓ) - 1) :=
    fun j ↦ by
      have h1 : hilbertProjRatio (v (n₁ j)) (rauzyVeechLenIter (n₁ j) π ℓ) - 1 ≤
          (1 - 1 / K) * (hilbertProjRatio (v (n₂ j)) (rauzyVeechLenIter (n₂ j) π ℓ) - 1) := by
        rw [hv_coc (n₁ j) (n₂ j) (hlt j).le,
          ← hind.cocycle_mulVec_lenIter_of_le hπ hm (hlt j).le, hcoc j]
        exact hilbertProjRatio_mulVec_contraction hMR_bd (hv_pos_n₂ j)
          (hind.isPosLengthVec hπ hm (n₂ j))
      have h2 : hilbertProjRatio (v (n₂ j)) (rauzyVeechLenIter (n₂ j) π ℓ) - 1 ≤
          hilbertProjRatio (v (n₁ (j + 1))) (rauzyVeechLenIter (n₁ (j + 1)) π ℓ) - 1 := by
        rw [hv_coc (n₂ j) (n₁ (j + 1)) (hstep j),
          ← hind.cocycle_mulVec_lenIter_of_le hπ hm (hstep j)]
        obtain ⟨hnn, hrow⟩ := cocycle_nonneg_and_row_pos hπ hm hind (n₂ j) (n₁ (j + 1))
        exact hilbertProjRatio_mulVec_sub_one_le hnn hrow (hv_pos_n₁ (j + 1))
          (hind.isPosLengthVec hπ hm (n₁ (j + 1)))
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hfac_nn)
  have hR_iter : ∀ m k : ℕ,
      hilbertProjRatio (v (n₁ m)) (rauzyVeechLenIter (n₁ m) π ℓ) - 1 ≤
        (1 - 1 / K) ^ k *
          (hilbertProjRatio (v (n₁ (m + k))) (rauzyVeechLenIter (n₁ (m + k)) π ℓ) - 1) := by
    intro m k; induction k generalizing m with
    | zero => simp
    | succ k ih =>
      calc hilbertProjRatio (v (n₁ m)) (rauzyVeechLenIter (n₁ m) π ℓ) - 1
        _ ≤ (1 - 1 / K) *
              (hilbertProjRatio (v (n₁ (m + 1))) (rauzyVeechLenIter (n₁ (m + 1)) π ℓ) - 1) :=
            hR_step m
        _ ≤ (1 - 1 / K) * ((1 - 1 / K) ^ k *
              (hilbertProjRatio (v (n₁ (m + 1 + k)))
                (rauzyVeechLenIter (n₁ (m + 1 + k)) π ℓ) - 1)) :=
            mul_le_mul_of_nonneg_left (ih (m + 1)) hfac_nn
        _ = (1 - 1 / K) ^ (k + 1) *
              (hilbertProjRatio (v (n₁ (m + (k + 1))))
                (rauzyVeechLenIter (n₁ (m + (k + 1))) π ℓ) - 1) := by
            rw [show m + 1 + k = m + (k + 1) by omega]; ring
  have hR0_le : ∀ k : ℕ,
      hilbertProjRatio (v 0) (rauzyVeechLenIter 0 π ℓ) - 1 ≤ (1 - 1 / K) ^ k * (K ^ 2 - 1) := by
    intro k
    have h0 : hilbertProjRatio (v 0) (rauzyVeechLenIter 0 π ℓ) - 1 ≤
        hilbertProjRatio (v (n₁ 0)) (rauzyVeechLenIter (n₁ 0) π ℓ) - 1 := by
      rw [hv_coc 0 (n₁ 0) (Nat.zero_le _),
        ← hind.cocycle_mulVec_lenIter_of_le hπ hm (Nat.zero_le (n₁ 0))]
      obtain ⟨hnn, hrow⟩ := cocycle_nonneg_and_row_pos hπ hm hind 0 (n₁ 0)
      exact hilbertProjRatio_mulVec_sub_one_le hnn hrow (hv_pos_n₁ 0)
        (hind.isPosLengthVec hπ hm (n₁ 0))
    have hi := hR_iter 0 k; rw [Nat.zero_add] at hi
    exact (h0.trans hi).trans (mul_le_mul_of_nonneg_left (hR_sq k) (pow_nonneg hfac_nn k))
  have hR0_eq : hilbertProjRatio (v 0) ℓ = 1 := by
    have hge : 0 ≤ hilbertProjRatio (v 0) ℓ - 1 :=
      sub_nonneg.mpr (one_le_hilbertProjRatio hv_pos_0 hind.1)
    have htend0 : Tendsto (fun k : ℕ ↦ (1 - 1 / K) ^ k * (K ^ 2 - 1)) atTop (𝓝 0) := by
      simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hfac_nn
        (sub_lt_self 1 (div_pos zero_lt_one hK_pos))).mul tendsto_const_nhds
    have hle : hilbertProjRatio (v 0) ℓ - 1 ≤ 0 :=
      ge_of_tendsto htend0 (Eventually.of_forall hR0_le)
    linarith
  obtain ⟨c, _, hc⟩ := (hilbertProjRatio_eq_one_iff hv_pos_0 hind.1).mp hR0_eq
  have hsum_v : (∑ α : 𝒜, v 0 α) = 1 := sum_ietMeasureVec π hind.1.nonneg hsupp
  have hc_eq : c = (ietTotalLength ℓ)⁻¹ := by
    have hs : (∑ α : 𝒜, (c • ℓ) α) = c * ietTotalLength ℓ := by
      rw [ietTotalLength_apply, Finset.mul_sum]; rfl
    rw [hc, hs] at hsum_v; exact eq_inv_of_mul_eq_one_left hsum_v
  rw [ietMeasureVec_ietNormalizedVolume π hind.1, ← hc_eq]; exact hc

/-- **Veech's Unique Ergodicity Criterion on `Measure ℝ`**: if `(π, ℓ)` is infinitely Rauzy–Veech
inducible and a positive integer matrix `M` (`M_{α, β} ≥ 1`) occurs along infinitely many disjoint
cocycle blocks `[n₁ k, n₂ k)`, then any `ietMap π ℓ`-invariant Borel probability measure `μ` on `ℝ`
supported on `ietInterval ℓ` equals `ietNormalizedVolume ℓ`. -/
theorem eq_ietNormalizedVolume_of_pos_cocycle {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) {M : Matrix 𝒜 𝒜 ℤ} (hM : ∀ α β, 1 ≤ M α β)
    {n₁ n₂ : ℕ → ℕ} (hlt : ∀ k, n₁ k < n₂ k) (hstep : ∀ k, n₂ k ≤ n₁ (k + 1))
    (hcoc : ∀ k, rauzyVeechCocycleMatrix (n₁ k) (n₂ k) π ℓ = M)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ (ietInterval ℓ)ᶜ = 0)
    (hmp : MeasurePreserving (ietMap π ℓ) μ μ) :
    μ = ietNormalizedVolume ℓ := by
  have hp_norm := isProbabilityMeasure_ietNormalizedVolume hind.1
  have htend := tendsto_ietTotalLength_zero_of_pos_cocycle hπ hm hind hM hlt hstep hcoc
  have hveq := ietMeasureVec_eq_normalized_of_pos_cocycle hπ hm hind hM hlt hstep hcoc hsupp hmp
  exact eq_of_ietMeasureVec_eq hπ hm hind htend hsupp
    (ietNormalizedVolume_compl_eq_zero ℓ) hmp
    (measurePreserving_ietNormalizedVolume π hind.1.nonneg) hveq

/-- **Veech's Unique Ergodicity Theorem**: under infinite Rauzy–Veech inducibility and infinitely
many disjoint occurrences of an entrywise positive cocycle matrix `M` (`M_{α, β} ≥ 1`), the
restricted interval exchange transformation `ietRestrictedMap π` on `ietInterval ℓ` is uniquely
ergodic. -/
theorem isUniquelyErgodic_ietRestrictedMap_of_pos_cocycle {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) {M : Matrix 𝒜 𝒜 ℤ} (hM : ∀ α β, 1 ≤ M α β)
    {n₁ n₂ : ℕ → ℕ} (hlt : ∀ k, n₁ k < n₂ k) (hstep : ∀ k, n₂ k ≤ n₁ (k + 1))
    (hcoc : ∀ k, rauzyVeechCocycleMatrix (n₁ k) (n₂ k) π ℓ = M) :
    MeasureTheory.IsUniquelyErgodic (ietRestrictedMap π hind.1.nonneg) := by
  rw [MeasureTheory.isUniquelyErgodic_iff]
  refine ⟨ietSubtypeNormalizedVolume ℓ,
    ⟨measurePreserving_ietSubtypeNormalizedVolume π hind.1.nonneg,
      isProbabilityMeasure_ietSubtypeNormalizedVolume hind.1⟩, ?_⟩
  rintro ν ⟨hmp_ν, hprob_ν⟩
  have hp_map : IsProbabilityMeasure (ν.map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mpr hprob_ν
  have hmap_eq : ν.map Subtype.val = (ietSubtypeNormalizedVolume ℓ).map Subtype.val := by
    rw [map_subtype_ietSubtypeNormalizedVolume]
    exact eq_ietNormalizedVolume_of_pos_cocycle hπ hm hind hM hlt hstep hcoc
      (map_subtype_compl_eq_zero ℓ ν) (map_subtype_measurePreserving hind.1.nonneg hmp_ν)
  exact (measurableEmbedding_subtype_ietInterval ℓ).map_injective hmap_eq

/-- Under the hypotheses of Veech's unique ergodicity criterion, the unique invariant probability
measure of `ietRestrictedMap π` on `ietInterval ℓ` is `ietSubtypeNormalizedVolume ℓ`. -/
theorem uniqueErgodicMeasure_ietRestrictedMap_eq_of_pos_cocycle {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) {M : Matrix 𝒜 𝒜 ℤ} (hM : ∀ α β, 1 ≤ M α β)
    {n₁ n₂ : ℕ → ℕ} (hlt : ∀ k, n₁ k < n₂ k) (hstep : ∀ k, n₂ k ≤ n₁ (k + 1))
    (hcoc : ∀ k, rauzyVeechCocycleMatrix (n₁ k) (n₂ k) π ℓ = M) :
    (isUniquelyErgodic_ietRestrictedMap_of_pos_cocycle hπ hm hind hM hlt hstep
      hcoc).uniqueErgodicMeasure = ietSubtypeNormalizedVolume ℓ :=
  ((isUniquelyErgodic_ietRestrictedMap_of_pos_cocycle hπ hm hind hM hlt hstep
    hcoc).eq_uniqueErgodicMeasure
    (measurePreserving_ietSubtypeNormalizedVolume π hind.1.nonneg)
    (isProbabilityMeasure_ietSubtypeNormalizedVolume hind.1)).symm

end NonemptyVeech
end VeechCriterion

/-! ### 2. Nontrivial Separation Witnesses on `Fin 2` -/

section Witnesses

/-- Nontrivial positive and negative witnesses for unique ergodicity of `ietRestrictedMap` on
`Fin 2`: the golden-mean exchange is uniquely ergodic (and periodic-point-free), whereas the
equal-length `(1, 1)` swap exchange has period-`2` orbits and is not uniquely ergodic. -/
theorem exists_fin_two_isUniquelyErgodic_ietRestrictedMap_and_not :
    (∃ (π : PermPair (Fin 2)) (ℓ : Fin 2 → ℝ) (hℓ : ∀ α, 0 ≤ ℓ α),
      IsIrreduciblePermPair π ∧ IsPosLengthVec ℓ ∧
        MeasureTheory.IsUniquelyErgodic (ietRestrictedMap π hℓ)) ∧
    (∃ (π : PermPair (Fin 2)) (ℓ : Fin 2 → ℝ) (hℓ : ∀ α, 0 ≤ ℓ α),
      IsIrreduciblePermPair π ∧ IsPosLengthVec ℓ ∧
        ¬ MeasureTheory.IsUniquelyErgodic (ietRestrictedMap π hℓ)) := by
  obtain ⟨πg, ℓg, Mg, hπg, hindg, hMg, hcocg⟩ := exists_fin_two_golden_pos_cocycle
  have hpos : MeasureTheory.IsUniquelyErgodic (ietRestrictedMap πg hindg.1.nonneg) :=
    isUniquelyErgodic_ietRestrictedMap_of_pos_cocycle hπg (by decide) hindg hMg
      (n₁ := fun k ↦ 2 * k) (n₂ := fun k ↦ 2 * k + 2) (fun k ↦ by omega) (fun k ↦ by omega) hcocg
  refine ⟨⟨πg, ℓg, hindg.1.nonneg, hπg, hindg.1, hpos⟩, ?_⟩
  let ℓ_eq : Fin 2 → ℝ := fun _ ↦ 1
  have hℓ_pos : IsPosLengthVec ℓ_eq := fun _ ↦ zero_lt_one
  refine ⟨finTwoSwapPerm, ℓ_eq, hℓ_pos.nonneg, isIrreduciblePermPair_finTwoSwapPerm, hℓ_pos,
    fun hue ↦ ?_⟩
  have htot : ietTotalLength ℓ_eq = 2 := by
    rw [ietTotalLength_apply, Fin.sum_univ_two]; norm_num [ℓ_eq]
  have hsub_eq_Ico : ∀ α : Fin 2, ietTopSubinterval finTwoSwapPerm ℓ_eq α =
      Set.Ico (ietTopLeft finTwoSwapPerm ℓ_eq α) (ietTopLeft finTwoSwapPerm ℓ_eq α + ℓ_eq α) :=
    fun α ↦ by rw [ietTopSubinterval_def, ← ietTopLeft_def, ← ietTopRight_def, ietTopRight_eq_add]
  have hl0 : ietTopLeft finTwoSwapPerm ℓ_eq 0 = 0 := by
    rw [ietTopLeft_def]; refine Finset.sum_eq_zero fun β hβ ↦ ?_
    simp [Fin.lt_def] at hβ
  have hl1 : ietTopLeft finTwoSwapPerm ℓ_eq 1 = 1 := by
    rw [← topRightLabel_finTwoSwapPerm, ietTopLeft_topRightLabel, htot,
      topRightLabel_finTwoSwapPerm]
    norm_num [ℓ_eq]
  have hsub0 : ietTopSubinterval finTwoSwapPerm ℓ_eq 0 = Set.Ico 0 1 := by
    rw [hsub_eq_Ico, hl0]; norm_num [ℓ_eq]
  have hsub1 : ietTopSubinterval finTwoSwapPerm ℓ_eq 1 = Set.Ico 1 2 := by
    rw [hsub_eq_Ico, hl1]; norm_num [ℓ_eq]
  have hw0 : ietTranslationVec finTwoSwapPerm ℓ_eq 0 = 1 := by
    have hbs0 : ietTopLeft finTwoSwapPerm.swap ℓ_eq 0 = 1 := by
      rw [← botRightLabel_finTwoSwapPerm, ietTopLeft_swap_botRightLabel, htot,
        botRightLabel_finTwoSwapPerm]
      norm_num [ℓ_eq]
    rw [ietTranslationVec_apply, hbs0, hl0]; norm_num
  have hw1 : ietTranslationVec finTwoSwapPerm ℓ_eq 1 = -1 := by
    have hbs1 : ietTopLeft finTwoSwapPerm.swap ℓ_eq 1 = 0 := by
      rw [ietTopLeft_def, PermPair.swap_top]; refine Finset.sum_eq_zero fun β hβ ↦ ?_
      fin_cases β <;> simp [Fin.lt_def] at hβ
    rw [ietTranslationVec_apply, hbs1, hl1]; norm_num
  let p₀ : ietInterval ℓ_eq := ⟨0, by rw [mem_ietInterval_iff, htot]; norm_num⟩
  let p₁ : ietInterval ℓ_eq := ⟨1, by rw [mem_ietInterval_iff, htot]; norm_num⟩
  let q₀ : ietInterval ℓ_eq := ⟨1 / 2, by rw [mem_ietInterval_iff, htot]; norm_num⟩
  let q₁ : ietInterval ℓ_eq := ⟨3 / 2, by rw [mem_ietInterval_iff, htot]; norm_num⟩
  let f := ietRestrictedMap finTwoSwapPerm hℓ_pos.nonneg
  have hfp₀ : f p₀ = p₁ := Subtype.ext <| by
    rw [coe_ietRestrictedMap_apply, ietMap_of_mem_ietTopSubinterval hℓ_pos.nonneg
      (by rw [hsub0]; norm_num : (0 : ℝ) ∈ ietTopSubinterval finTwoSwapPerm ℓ_eq 0), hw0]
    norm_num [p₀, p₁]
  have hfp₁ : f p₁ = p₀ := Subtype.ext <| by
    rw [coe_ietRestrictedMap_apply, ietMap_of_mem_ietTopSubinterval hℓ_pos.nonneg
      (by rw [hsub1]; norm_num : (1 : ℝ) ∈ ietTopSubinterval finTwoSwapPerm ℓ_eq 1), hw1]
    norm_num [p₀, p₁]
  have hfq₀ : f q₀ = q₁ := Subtype.ext <| by
    rw [coe_ietRestrictedMap_apply, ietMap_of_mem_ietTopSubinterval hℓ_pos.nonneg
      (by rw [hsub0]; norm_num : (1 / 2 : ℝ) ∈ ietTopSubinterval finTwoSwapPerm ℓ_eq 0), hw0]
    norm_num [q₀, q₁]
  have hfq₁ : f q₁ = q₀ := Subtype.ext <| by
    rw [coe_ietRestrictedMap_apply, ietMap_of_mem_ietTopSubinterval hℓ_pos.nonneg
      (by rw [hsub1]; norm_num : (3 / 2 : ℝ) ∈ ietTopSubinterval finTwoSwapPerm ℓ_eq 1), hw1]
    norm_num [q₀, q₁]
  have hpair_mp : ∀ (a b : ietInterval ℓ_eq), f a = b → f b = a →
      MeasurePreserving f ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b))
        ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b)) ∧
      IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b)) := by
    intro a b hab hba
    have hm : Measurable f := measurable_ietRestrictedMap finTwoSwapPerm hℓ_pos.nonneg
    refine ⟨(MeasurePreserving.mk hm ?_).smul_measure _, ⟨?_⟩⟩
    · rw [Measure.map_add _ _ hm, Measure.map_dirac (f := f) a, Measure.map_dirac (f := f) b,
        hab, hba, add_comm]
    · simp only [smul_apply, add_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul]
      norm_num
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  obtain ⟨hmp_p, hpr_p⟩ := hpair_mp p₀ p₁ hfp₀ hfp₁
  obtain ⟨hmp_q, hpr_q⟩ := hpair_mp q₀ q₁ hfq₀ hfq₁
  have happ := congrArg (fun ν : Measure (ietInterval ℓ_eq) ↦ ν {p₀})
    (hue.measure_eq hmp_p hpr_p hmp_q hpr_q)
  have hdirac_zero : ∀ z : ietInterval ℓ_eq, z.val ≠ 0 →
      Measure.dirac z ({p₀} : Set (ietInterval ℓ_eq)) = 0 := fun z hz ↦ by
    have hnot : p₀ ∉ ({z} : Set (ietInterval ℓ_eq)) := fun h ↦
      hz (congrArg Subtype.val (mem_singleton_iff.mp h).symm)
    rw [Measure.dirac_apply' _ (measurableSet_singleton p₀),
      Set.indicator_of_notMem (by simpa [eq_comm] using hnot)]
  have hdp₀ : Measure.dirac p₀ ({p₀} : Set (ietInterval ℓ_eq)) = 1 :=
    Measure.dirac_apply_of_mem (mem_singleton p₀)
  have hdp₁ := hdirac_zero p₁ (by norm_num [p₁])
  have hdq₀ := hdirac_zero q₀ (by norm_num [q₀])
  have hdq₁ := hdirac_zero q₁ (by norm_num [q₁])
  simp only [smul_apply, add_apply, hdp₀, hdp₁, hdq₀, hdq₁, add_zero, smul_eq_mul, mul_one,
    mul_zero] at happ
  exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top happ

end Witnesses

end Dynamics
