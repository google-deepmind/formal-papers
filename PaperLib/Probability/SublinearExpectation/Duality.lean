module

public import PaperLib.Probability.SublinearExpectation.Basic
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Peng's Algebraic Hahn–Banach Envelope Representation and Dual Credal Convexity

This module develops the algebraic credal dual `dominatingExpectations u ε` and the upper and lower
linear envelopes `upperLinearEnvelope` and `lowerLinearEnvelope` on partially ordered real vector
spaces, proving automatic normalization, monotonicity, and convexity of the dominating linear
expectation set alongside Peng's Hahn–Banach pointwise attainment theorem, the converse linear
envelope theorem, and the four-way `TFAE` characterization of sublinear expectations without
topological or vector-lattice hypotheses.

## Main declarations

* `ProbabilityTheory.dominatingExpectations`, `ProbabilityTheory.upperLinearEnvelope`,
  `ProbabilityTheory.lowerLinearEnvelope`, `ProbabilityTheory.convexCombPositiveLinearMap`:
  algebraic credal dual set, upper and lower linear envelopes, and convex combinations of positive
  linear functionals.
* `ProbabilityTheory.convex_image_toLinearMap_dominatingExpectations`,
  `ProbabilityTheory.convexCombPositiveLinearMap_mem_dominatingExpectations`,
  `ProbabilityTheory.IsSublinearExpectation.toDominatingExpectation`: automatic normalization,
  positivity, and convexity of `dominatingExpectations u ε`.
* `ProbabilityTheory.IsSublinearExpectation.exists_mem_dominatingExpectations_apply_eq`,
  `ProbabilityTheory.IsSublinearExpectation.eq_upperLinearEnvelope_dominatingExpectations`,
  `IsSublinearExpectation.lowerExpectation_eq_lowerLinearEnvelope_dominatingExpectations`,
  `ProbabilityTheory.isSublinearExpectation_upperLinearEnvelope`,
  `ProbabilityTheory.tfae_isSublinearExpectation`: Peng's algebraic Hahn–Banach envelope duality and
  converse envelope characterization.
* `ProbabilityTheory.not_mem_dominatingExpectations_zero`,
  `ProbabilityTheory.exists_two_mem_dominatingExpectations_max_fin2`,
  `ProbabilityTheory.exists_not_mem_dominatingExpectations_fin2`: concrete positive and negative
  credal dual witnesses for `dominatingExpectations`.

## References

* Mingshang Hu, Xiaojuan Li, Xinpeng Li, *A note on the convergence rate of Peng's law of large
  numbers under sublinear expectations*, arXiv:2107.02465 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Set

namespace ProbabilityTheory

/-! ### 1. Dominating linear expectation set and upper and lower linear envelopes -/

section EnvelopeDefs
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [PartialOrder E]

/-- Positive linear functionals `φ : E →ₚ[ℝ] ℝ` normalized by `φ u = 1` with `∀ x, φ x ≤ ε x`. -/
def dominatingExpectations (u : E) (ε : E → ℝ) : Set (E →ₚ[ℝ] ℝ) :=
  {φ : E →ₚ[ℝ] ℝ | φ u = 1 ∧ ∀ x : E, φ x ≤ ε x}

/-- Definitional unfolding of `dominatingExpectations u ε`. -/
theorem dominatingExpectations_def (u : E) (ε : E → ℝ) :
    dominatingExpectations u ε = {φ : E →ₚ[ℝ] ℝ | φ u = 1 ∧ ∀ x : E, φ x ≤ ε x} := by rfl

/-- Membership criterion for `dominatingExpectations u ε`. -/
@[simp, grind =] theorem mem_dominatingExpectations_iff {u : E} {ε : E → ℝ} {φ : E →ₚ[ℝ] ℝ} :
    φ ∈ dominatingExpectations u ε ↔ φ u = 1 ∧ ∀ x : E, φ x ≤ ε x := by rfl

/-- **Upper linear envelope** `sup_{φ ∈ 𝓜} φ(x)` of `𝓜 : Set (E →ₚ[ℝ] ℝ)`. -/
noncomputable def upperLinearEnvelope (𝓜 : Set (E →ₚ[ℝ] ℝ)) (x : E) : ℝ :=
  sSup ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' 𝓜)

/-- Function-level unfolding of `upperLinearEnvelope 𝓜`. -/
theorem upperLinearEnvelope_def (𝓜 : Set (E →ₚ[ℝ] ℝ)) :
    upperLinearEnvelope 𝓜 = fun x ↦ sSup ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' 𝓜) := by rfl

/-- Pointwise evaluation of `upperLinearEnvelope 𝓜` at `x : E`. -/
@[simp, grind =] theorem upperLinearEnvelope_apply (𝓜 : Set (E →ₚ[ℝ] ℝ)) (x : E) :
    upperLinearEnvelope 𝓜 x = sSup ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' 𝓜) := by rfl

/-- **Lower linear envelope** `inf_{φ ∈ 𝓜} φ(x)` of `𝓜 : Set (E →ₚ[ℝ] ℝ)`. -/
noncomputable def lowerLinearEnvelope (𝓜 : Set (E →ₚ[ℝ] ℝ)) (x : E) : ℝ :=
  sInf ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' 𝓜)

/-- Function-level unfolding of `lowerLinearEnvelope 𝓜`. -/
theorem lowerLinearEnvelope_def (𝓜 : Set (E →ₚ[ℝ] ℝ)) :
    lowerLinearEnvelope 𝓜 = fun x ↦ sInf ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' 𝓜) := by rfl

/-- Pointwise evaluation of `lowerLinearEnvelope 𝓜` at `x : E`. -/
@[simp, grind =] theorem lowerLinearEnvelope_apply (𝓜 : Set (E →ₚ[ℝ] ℝ)) (x : E) :
    lowerLinearEnvelope 𝓜 x = sInf ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' 𝓜) := by rfl

end EnvelopeDefs

/-! ### 2. Automatic normalization, dual convexity, and Peng's Hahn–Banach representation -/

section DominatedLinearMapBasic

/-- Any `ℓ : E →ₗ[ℝ] ℝ` with `∀ x, ℓ x ≤ ε x` satisfies `∀ x, lowerExpectation ε x ≤ ℓ x`. -/
theorem lowerExpectation_le_of_le {E : Type*} [AddCommGroup E] [Module ℝ E] {ε : E → ℝ}
    {ℓ : E →ₗ[ℝ] ℝ} (hℓ : ∀ x : E, ℓ x ≤ ε x) (x : E) : lowerExpectation ε x ≤ ℓ x := by
  have hneg : ℓ (-x) ≤ ε (-x) := hℓ (-x)
  rw [map_neg] at hneg; rw [lowerExpectation_apply]; linarith

/-- Any `ℓ : E →ₗ[ℝ] ℝ` dominated by a sublinear expectation `ε` satisfies `ℓ u = 1`. -/
theorem IsSublinearExpectation.apply_unit_of_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Preorder E] {u : E} {ε : E → ℝ} (hε : IsSublinearExpectation u ε) {ℓ : E →ₗ[ℝ] ℝ}
    (hℓ : ∀ x : E, ℓ x ≤ ε x) : ℓ u = 1 := by
  apply le_antisymm ((hℓ u).trans_eq hε.map_unit)
  have hneg : ℓ (-u) ≤ ε (-u) := hℓ (-u)
  rw [map_neg, hε.map_neg_unit] at hneg; linarith

/-- For any `x : E`, `{φ x | φ ∈ dominatingExpectations u ε}` is bounded above by `ε x`. -/
theorem bddAbove_image_dominatingExpectations {E : Type*} [AddCommGroup E] [Module ℝ E]
    [PartialOrder E] (u : E) (ε : E → ℝ) (x : E) :
    BddAbove ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' dominatingExpectations u ε) :=
  ⟨ε x, by rintro _ ⟨φ, hφ, rfl⟩; exact hφ.2 x⟩

/-- Evaluation set `{φ x | φ ∈ dominatingExpectations u ε}` is bounded below at every `x : E`. -/
theorem bddBelow_image_dominatingExpectations {E : Type*} [AddCommGroup E] [Module ℝ E]
    [PartialOrder E] (u : E) (ε : E → ℝ) (x : E) :
    BddBelow ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' dominatingExpectations u ε) :=
  ⟨lowerExpectation ε x, by
    rintro _ ⟨φ, hφ, rfl⟩; exact lowerExpectation_le_of_le (ℓ := φ.toLinearMap) hφ.2 x⟩

end DominatedLinearMapBasic

section DominatingConvexity
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [PartialOrder E]

/-- Convex combination `(1 - t) • φ₁ + t • φ₂` (`t ∈ Set.Icc 0 1`) of two positive linear
functionals bundled as a `PositiveLinearMap`. -/
def convexCombPositiveLinearMap (φ₁ φ₂ : E →ₚ[ℝ] ℝ) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    E →ₚ[ℝ] ℝ where
  toLinearMap := (1 - t) • φ₁.toLinearMap + t • φ₂.toLinearMap
  monotone' _ _ hxy := add_le_add
    (mul_le_mul_of_nonneg_left (OrderHomClass.mono φ₁ hxy) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (OrderHomClass.mono φ₂ hxy) ht.1)

/-- Underlying function unfolding of `convexCombPositiveLinearMap φ₁ φ₂ t ht`. -/
theorem convexCombPositiveLinearMap_def (φ₁ φ₂ : E →ₚ[ℝ] ℝ) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    (convexCombPositiveLinearMap φ₁ φ₂ t ht : E → ℝ) = fun x ↦ (1 - t) * φ₁ x + t * φ₂ x := by rfl

/-- Pointwise evaluation of `convexCombPositiveLinearMap φ₁ φ₂ t ht`. -/
@[simp, grind =] theorem convexCombPositiveLinearMap_apply (φ₁ φ₂ : E →ₚ[ℝ] ℝ) (t : ℝ)
    (ht : t ∈ Set.Icc 0 1) (x : E) :
    convexCombPositiveLinearMap φ₁ φ₂ t ht x = (1 - t) * φ₁ x + t * φ₂ x := by rfl

/-- Underlying `LinearMap` of `convexCombPositiveLinearMap φ₁ φ₂ t ht`. -/
@[simp] theorem convexCombPositiveLinearMap_toLinearMap (φ₁ φ₂ : E →ₚ[ℝ] ℝ) (t : ℝ)
    (ht : t ∈ Set.Icc 0 1) :
    (convexCombPositiveLinearMap φ₁ φ₂ t ht).toLinearMap =
      (1 - t) • φ₁.toLinearMap + t • φ₂.toLinearMap := by rfl

/-- `dominatingExpectations u ε` is closed under `convexCombPositiveLinearMap`. -/
theorem convexCombPositiveLinearMap_mem_dominatingExpectations {u : E} {ε : E → ℝ}
    {φ₁ φ₂ : E →ₚ[ℝ] ℝ} (hφ₁ : φ₁ ∈ dominatingExpectations u ε)
    (hφ₂ : φ₂ ∈ dominatingExpectations u ε) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    convexCombPositiveLinearMap φ₁ φ₂ t ht ∈ dominatingExpectations u ε := by
  rw [mem_dominatingExpectations_iff] at hφ₁ hφ₂ ⊢
  refine ⟨by rw [convexCombPositiveLinearMap_apply, hφ₁.1, hφ₂.1]; ring, fun x ↦ ?_⟩
  rw [convexCombPositiveLinearMap_apply]
  linarith [mul_le_mul_of_nonneg_left (hφ₁.2 x) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (hφ₂.2 x) ht.1]

/-- **Convexity of the algebraic credal dual**: the image of `dominatingExpectations u ε` in the
algebraic dual `E →ₗ[ℝ] ℝ` is convex over `ℝ`. -/
theorem convex_image_toLinearMap_dominatingExpectations (u : E) (ε : E → ℝ) :
    Convex ℝ
      ((PositiveLinearMap.toLinearMap : (E →ₚ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ)) ''
        dominatingExpectations u ε) := by
  rintro _ ⟨φ₁, hφ₁, rfl⟩ _ ⟨φ₂, hφ₂, rfl⟩ a b ha hb hab
  have hb1 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have ha1 : a = 1 - b := by linarith
  refine ⟨convexCombPositiveLinearMap φ₁ φ₂ b hb1,
    convexCombPositiveLinearMap_mem_dominatingExpectations hφ₁ hφ₂ hb1, ?_⟩
  rw [convexCombPositiveLinearMap_toLinearMap, ha1]

end DominatingConvexity

section HahnBanachRepresentation
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [PartialOrder E] [IsOrderedAddMonoid E]

/-- Any `ℓ : E →ₗ[ℝ] ℝ` dominated by a sublinear expectation `ε` maps `0 ≤ x` into `[0, ∞)`. -/
theorem IsSublinearExpectation.apply_nonneg_of_le {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) {ℓ : E →ₗ[ℝ] ℝ} (hℓ : ∀ x : E, ℓ x ≤ ε x)
    {x : E} (hx : 0 ≤ x) : 0 ≤ ℓ x := by
  have hneg : ℓ (-x) ≤ ε (-x) := hℓ (-x)
  have hle : ε (-x) ≤ 0 := (hε.monotone (neg_nonpos.mpr hx)).trans_eq hε.map_zero
  rw [map_neg] at hneg; linarith

/-- Any `ℓ : E →ₗ[ℝ] ℝ` dominated by a sublinear expectation `ε` is monotone. -/
theorem IsSublinearExpectation.monotone_of_le {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) {ℓ : E →ₗ[ℝ] ℝ} (hℓ : ∀ x : E, ℓ x ≤ ε x) : Monotone ℓ :=
  OrderHomClass.mono (PositiveLinearMap.mk₀ ℓ fun _ hx ↦ hε.apply_nonneg_of_le hℓ hx)

/-- Bundle a linear functional `ℓ : E →ₗ[ℝ] ℝ` dominated by `ε` as a `PositiveLinearMap`. -/
def IsSublinearExpectation.toDominatingExpectation {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ∀ x : E, ℓ x ≤ ε x) : E →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ ℓ fun _ hx ↦ hε.apply_nonneg_of_le hℓ hx

/-- Underlying function unfolding of `hε.toDominatingExpectation ℓ hℓ`. -/
theorem IsSublinearExpectation.toDominatingExpectation_def {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ∀ x : E, ℓ x ≤ ε x) :
    (hε.toDominatingExpectation ℓ hℓ : E → ℝ) = ℓ := by rfl

/-- Pointwise evaluation of `hε.toDominatingExpectation ℓ hℓ`. -/
@[simp, grind =] theorem IsSublinearExpectation.toDominatingExpectation_apply {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ∀ x : E, ℓ x ≤ ε x) (x : E) :
    hε.toDominatingExpectation ℓ hℓ x = ℓ x := by rfl

/-- `hε.toDominatingExpectation ℓ hℓ` belongs to `dominatingExpectations u ε`. -/
theorem IsSublinearExpectation.toDominatingExpectation_mem {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ∀ x : E, ℓ x ≤ ε x) :
    hε.toDominatingExpectation ℓ hℓ ∈ dominatingExpectations u ε :=
  ⟨by rw [toDominatingExpectation_apply]; exact hε.apply_unit_of_le hℓ,
   fun x ↦ by rw [toDominatingExpectation_apply]; exact hℓ x⟩

/-- **Peng's Hahn–Banach attainment**: `∃ φ ∈ dominatingExpectations u ε, φ x₀ = ε x₀`. -/
theorem IsSublinearExpectation.exists_mem_dominatingExpectations_apply_eq {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x₀ : E) :
    ∃ φ ∈ dominatingExpectations u ε, φ x₀ = ε x₀ := by
  have hspan : ∀ c : ℝ, c • x₀ = 0 → (RingHom.id ℝ) c • ε x₀ = 0 := fun c hc ↦ by
    have h1 : c * ε x₀ ≤ 0 := (hε.mul_le_map_smul c x₀).trans_eq (by rw [hc, hε.map_zero])
    have h2 : (-c) * ε x₀ ≤ 0 :=
      (hε.mul_le_map_smul (-c) x₀).trans_eq (by rw [neg_smul, hc, neg_zero, hε.map_zero])
    simp only [RingHom.id_apply, smul_eq_mul]; linarith
  let f : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' x₀ (ε x₀) hspan
  have hf_le : ∀ z : f.domain, f z ≤ ε z := by
    rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hfz : f ⟨c • x₀, hz⟩ = c * ε x₀ := by
      simpa [f] using LinearPMap.mkSpanSingleton'_apply x₀ (ε x₀) hspan c hz
    rw [hfz]; exact hε.mul_le_map_smul c x₀
  obtain ⟨ℓ, hℓ_ext, hℓ_le⟩ := exists_extension_of_le_sublinear f ε
    (fun _ hc x ↦ hε.map_smul_of_nonneg hc.le x) hε.map_add_le hf_le
  have hx₀_mem : x₀ ∈ f.domain := Submodule.mem_span_singleton_self x₀
  refine ⟨hε.toDominatingExpectation ℓ hℓ_le, hε.toDominatingExpectation_mem ℓ hℓ_le, ?_⟩
  rw [toDominatingExpectation_apply, hℓ_ext ⟨x₀, hx₀_mem⟩]
  exact LinearPMap.mkSpanSingleton'_apply_self x₀ (ε x₀) hspan hx₀_mem

/-- Every sublinear expectation admits at least one dominating normalized positive linear map. -/
theorem IsSublinearExpectation.nonempty_dominatingExpectations {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) : (dominatingExpectations u ε).Nonempty :=
  let ⟨φ, hφ, _⟩ := hε.exists_mem_dominatingExpectations_apply_eq 0; ⟨φ, hφ⟩

/-- `ε x` is the greatest element of `{φ x | φ ∈ dominatingExpectations u ε}`. -/
theorem IsSublinearExpectation.isGreatest_image_dominatingExpectations {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x : E) :
    IsGreatest ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' dominatingExpectations u ε) (ε x) := by
  obtain ⟨φ, hφ, hφx⟩ := hε.exists_mem_dominatingExpectations_apply_eq x
  exact ⟨⟨φ, hφ, hφx⟩, by rintro _ ⟨ψ, hψ, rfl⟩; exact hψ.2 x⟩

/-- Pointwise upper-envelope identity `ε x = upperLinearEnvelope (dominatingExpectations u ε) x`. -/
theorem IsSublinearExpectation.apply_eq_upperLinearEnvelope_dominatingExpectations
    {u : E} {ε : E → ℝ} (hε : IsSublinearExpectation u ε) (x : E) :
    ε x = upperLinearEnvelope (dominatingExpectations u ε) x :=
  (hε.isGreatest_image_dominatingExpectations x).csSup_eq.symm

/-- **Peng's upper linear envelope duality**: `ε` equals `upperLinearEnvelope` on its dual set. -/
theorem IsSublinearExpectation.eq_upperLinearEnvelope_dominatingExpectations
    {u : E} {ε : E → ℝ} (hε : IsSublinearExpectation u ε) :
    ε = upperLinearEnvelope (dominatingExpectations u ε) :=
  funext hε.apply_eq_upperLinearEnvelope_dominatingExpectations

/-- Exact attainment of `lowerExpectation ε x₀` by some `φ ∈ dominatingExpectations u ε`. -/
theorem IsSublinearExpectation.exists_mem_dominatingExpectations_apply_eq_lowerExpectation
    {u : E} {ε : E → ℝ} (hε : IsSublinearExpectation u ε) (x₀ : E) :
    ∃ φ ∈ dominatingExpectations u ε, φ x₀ = lowerExpectation ε x₀ := by
  obtain ⟨φ, hφ, hφneg⟩ := hε.exists_mem_dominatingExpectations_apply_eq (-x₀)
  exact ⟨φ, hφ, by rw [lowerExpectation_apply, ← hφneg, map_neg, neg_neg]⟩

/-- `lowerExpectation ε x` is the least element of `{φ x | φ ∈ dominatingExpectations u ε}`. -/
theorem IsSublinearExpectation.isLeast_image_dominatingExpectations {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x : E) :
    IsLeast ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' dominatingExpectations u ε) (lowerExpectation ε x) := by
  obtain ⟨φ, hφ, hφx⟩ := hε.exists_mem_dominatingExpectations_apply_eq_lowerExpectation x
  exact ⟨⟨φ, hφ, hφx⟩, by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact lowerExpectation_le_of_le (ℓ := ψ.toLinearMap) hψ.2 x⟩

/-- **Conjugate lower linear envelope duality** for `lowerExpectation ε`. -/
theorem IsSublinearExpectation.lowerExpectation_eq_lowerLinearEnvelope_dominatingExpectations
    {u : E} {ε : E → ℝ} (hε : IsSublinearExpectation u ε) :
    lowerExpectation ε = lowerLinearEnvelope (dominatingExpectations u ε) :=
  funext fun x ↦ (hε.isLeast_image_dominatingExpectations x).csInf_eq.symm

/-- **Dual characterization of mean-certainty**: `ε (-x) = -ε x ↔ ∀ φ ∈ ..., φ x = ε x`. -/
theorem IsSublinearExpectation.map_neg_eq_neg_iff_forall_dominatingExpectations
    {u : E} {ε : E → ℝ} (hε : IsSublinearExpectation u ε) {x : E} :
    ε (-x) = -ε x ↔ ∀ φ ∈ dominatingExpectations u ε, φ x = ε x := by
  rw [map_neg_eq_neg_iff_lowerExpectation_eq]
  refine ⟨fun hx φ hφ ↦ le_antisymm (hφ.2 x) ?_, fun h ↦ ?_⟩
  · rw [← hx]; exact lowerExpectation_le_of_le (ℓ := φ.toLinearMap) hφ.2 x
  · obtain ⟨φ, hφ, hφx⟩ := hε.exists_mem_dominatingExpectations_apply_eq_lowerExpectation x
    rw [← hφx, h φ hφ]

end HahnBanachRepresentation

/-! ### 3. Converse linear envelope theorem and four-way characterization -/

section ConverseEnvelope
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [PartialOrder E]

/-- Pointwise `BddAbove` of `{φ (-x) | φ ∈ 𝓜}` implies `BddBelow` of `{φ x | φ ∈ 𝓜}`. -/
theorem bddBelow_image_of_bddAbove_upperLinearEnvelope {𝓜 : Set (E →ₚ[ℝ] ℝ)}
    (hbdd : ∀ x : E, BddAbove ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' 𝓜)) (x : E) :
    BddBelow ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' 𝓜) := by
  obtain ⟨B, hB⟩ := hbdd (-x)
  refine ⟨-B, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  have hneg : φ (-x) ≤ B := hB ⟨φ, hφ, rfl⟩
  rw [map_neg] at hneg; linarith

/-- Under pointwise upper-boundedness, `lowerLinearEnvelope 𝓜 x ≤ φ x` for every `φ ∈ 𝓜`. -/
theorem lowerLinearEnvelope_le_apply {𝓜 : Set (E →ₚ[ℝ] ℝ)}
    (hbdd : ∀ x : E, BddAbove ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' 𝓜))
    {φ : E →ₚ[ℝ] ℝ} (hφ : φ ∈ 𝓜) (x : E) : lowerLinearEnvelope 𝓜 x ≤ φ x :=
  csInf_le (bddBelow_image_of_bddAbove_upperLinearEnvelope hbdd x) ⟨φ, hφ, rfl⟩

/-- Under pointwise upper-boundedness, `φ x ≤ upperLinearEnvelope 𝓜 x` for every `φ ∈ 𝓜`. -/
theorem apply_le_upperLinearEnvelope {𝓜 : Set (E →ₚ[ℝ] ℝ)}
    (hbdd : ∀ x : E, BddAbove ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' 𝓜))
    {φ : E →ₚ[ℝ] ℝ} (hφ : φ ∈ 𝓜) (x : E) : φ x ≤ upperLinearEnvelope 𝓜 x :=
  le_csSup (hbdd x) ⟨φ, hφ, rfl⟩

/-- Sandwich `lowerLinearEnvelope 𝓜 x ≤ upperLinearEnvelope 𝓜 x` under `Nonempty` and `BddAbove`. -/
theorem lowerLinearEnvelope_le_upperLinearEnvelope {𝓜 : Set (E →ₚ[ℝ] ℝ)} (hne : 𝓜.Nonempty)
    (hbdd : ∀ x : E, BddAbove ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' 𝓜)) (x : E) :
    lowerLinearEnvelope 𝓜 x ≤ upperLinearEnvelope 𝓜 x :=
  let ⟨_, hφ⟩ := hne
  (lowerLinearEnvelope_le_apply hbdd hφ x).trans (apply_le_upperLinearEnvelope hbdd hφ x)

/-- **Converse linear envelope theorem**: `upperLinearEnvelope 𝓜` is a sublinear expectation for
nonempty normalized pointwise-bounded-above `𝓜`. -/
theorem isSublinearExpectation_upperLinearEnvelope {u : E} {𝓜 : Set (E →ₚ[ℝ] ℝ)}
    (hne : 𝓜.Nonempty) (hunit : ∀ φ ∈ 𝓜, φ u = 1)
    (hbdd : ∀ x : E, BddAbove ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' 𝓜)) :
    IsSublinearExpectation u (upperLinearEnvelope 𝓜) := by
  refine isSublinearExpectation_iff.mpr
    ⟨isNonlinearExpectation_iff.mpr ⟨fun x y hxy ↦ ?_, fun c ↦ ?_⟩,
     Subadditive.isSublinear_iff.mpr ⟨fun x y ↦ ?_, fun c x hc ↦ ?_⟩⟩
  · rw [upperLinearEnvelope_apply]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    exact (OrderHomClass.mono φ hxy).trans (apply_le_upperLinearEnvelope hbdd hφ y)
  · apply le_antisymm
    · rw [upperLinearEnvelope_apply]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨φ, hφ, rfl⟩; simp [hunit φ hφ]
    · obtain ⟨φ, hφ⟩ := hne
      calc c = φ (c • u) := by simp [hunit φ hφ]
        _ ≤ upperLinearEnvelope 𝓜 (c • u) := apply_le_upperLinearEnvelope hbdd hφ (c • u)
  · rw [upperLinearEnvelope_apply]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨φ, hφ, rfl⟩; dsimp only; rw [map_add]
    exact add_le_add (apply_le_upperLinearEnvelope hbdd hφ x)
      (apply_le_upperLinearEnvelope hbdd hφ y)
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · obtain ⟨φ, hφ⟩ := hne
      simp only [zero_smul, zero_mul]
      apply le_antisymm
      · rw [upperLinearEnvelope_apply]
        refine csSup_le ⟨0, φ, hφ, map_zero φ⟩ ?_
        rintro _ ⟨ψ, _, rfl⟩; simp
      · simpa using apply_le_upperLinearEnvelope hbdd hφ 0
    · apply le_antisymm
      · rw [upperLinearEnvelope_apply]
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨φ, hφ, rfl⟩; dsimp only; rw [map_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (apply_le_upperLinearEnvelope hbdd hφ x) hc
      · have hmul : upperLinearEnvelope 𝓜 x ≤ c⁻¹ * upperLinearEnvelope 𝓜 (c • x) := by
          rw [upperLinearEnvelope_apply]
          refine csSup_le (hne.image _) ?_
          rintro _ ⟨φ, hφ, rfl⟩; dsimp only
          have hφcx : c * φ x ≤ upperLinearEnvelope 𝓜 (c • x) := by
            simpa [map_smul, smul_eq_mul] using apply_le_upperLinearEnvelope hbdd hφ (c • x)
          exact (le_inv_mul_iff₀ hc_pos).mpr hφcx
        exact (le_inv_mul_iff₀ hc_pos).mp hmul

/-- Pointwise conjugacy `lowerExpectation (upperLinearEnvelope 𝓜) x = lowerLinearEnvelope 𝓜 x`. -/
theorem lowerExpectation_upperLinearEnvelope_apply {𝓜 : Set (E →ₚ[ℝ] ℝ)}
    (hne : 𝓜.Nonempty) (hbdd : ∀ x : E, BddAbove ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' 𝓜)) (x : E) :
    lowerExpectation (upperLinearEnvelope 𝓜) x = lowerLinearEnvelope 𝓜 x := by
  rw [lowerExpectation_apply, upperLinearEnvelope_apply, lowerLinearEnvelope_apply]
  apply le_antisymm
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    have hle : φ (-x) ≤ sSup ((fun ψ : E →ₚ[ℝ] ℝ ↦ ψ (-x)) '' 𝓜) :=
      le_csSup (hbdd (-x)) ⟨φ, hφ, rfl⟩
    rw [map_neg] at hle; linarith
  · have hsup : sSup ((fun ψ : E →ₚ[ℝ] ℝ ↦ ψ (-x)) '' 𝓜) ≤
        -sInf ((fun ψ : E →ₚ[ℝ] ℝ ↦ ψ x) '' 𝓜) := by
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨φ, hφ, rfl⟩; dsimp only
      have hle : sInf ((fun ψ : E →ₚ[ℝ] ℝ ↦ ψ x) '' 𝓜) ≤ φ x :=
        csInf_le (bddBelow_image_of_bddAbove_upperLinearEnvelope hbdd x) ⟨φ, hφ, rfl⟩
      rw [map_neg]; linarith
    linarith

/-- Function-level conjugacy `lowerExpectation (upperLinearEnvelope 𝓜) = lowerLinearEnvelope 𝓜`. -/
theorem lowerExpectation_upperLinearEnvelope {𝓜 : Set (E →ₚ[ℝ] ℝ)}
    (hne : 𝓜.Nonempty) (hbdd : ∀ x : E, BddAbove ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' 𝓜)) :
    lowerExpectation (upperLinearEnvelope 𝓜) = lowerLinearEnvelope 𝓜 :=
  funext (lowerExpectation_upperLinearEnvelope_apply hne hbdd)

/-- Inclusion `𝓜 ⊆ dominatingExpectations u (upperLinearEnvelope 𝓜)` for normalized `𝓜`. -/
theorem subset_dominatingExpectations_upperLinearEnvelope {u : E} {𝓜 : Set (E →ₚ[ℝ] ℝ)}
    (hunit : ∀ φ ∈ 𝓜, φ u = 1)
    (hbdd : ∀ x : E, BddAbove ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' 𝓜)) :
    𝓜 ⊆ dominatingExpectations u (upperLinearEnvelope 𝓜) :=
  fun φ hφ ↦ mem_dominatingExpectations_iff.mpr ⟨hunit φ hφ, apply_le_upperLinearEnvelope hbdd hφ⟩

end ConverseEnvelope

section TFAECharacterization
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [PartialOrder E] [IsOrderedAddMonoid E]

/-- **Four-way `TFAE` characterization** of `IsSublinearExpectation u ε`: coherence, two-point
normalization, and upper linear envelope representation. -/
theorem tfae_isSublinearExpectation (u : E) (ε : E → ℝ) :
    List.TFAE
      [IsSublinearExpectation u ε,
       IsCoherentRiskMeasure u ε,
       Monotone ε ∧ Subadditive.IsSublinear ε ∧ ε u = 1 ∧ ε (-u) = -1,
       ∃ 𝓜 : Set (E →ₚ[ℝ] ℝ), 𝓜.Nonempty ∧ (∀ φ ∈ 𝓜, φ u = 1) ∧
         (∀ x : E, BddAbove ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' 𝓜)) ∧
         ε = upperLinearEnvelope 𝓜] := by
  tfae_have 1 ↔ 2 := isSublinearExpectation_iff_isCoherentRiskMeasure
  tfae_have 1 ↔ 3 := isSublinearExpectation_iff_unit_neg_unit
  tfae_have 1 → 4 := fun hε ↦
    ⟨dominatingExpectations u ε, hε.nonempty_dominatingExpectations,
      fun _ hφ ↦ (mem_dominatingExpectations_iff.mp hφ).1,
      bddAbove_image_dominatingExpectations u ε,
      hε.eq_upperLinearEnvelope_dominatingExpectations⟩
  tfae_have 4 → 1 := by
    rintro ⟨𝓜, hne, hunit, hbdd, rfl⟩
    exact isSublinearExpectation_upperLinearEnvelope hne hunit hbdd
  tfae_finish

end TFAECharacterization

section CredalDualWitnesses

/-- The zero positive linear functional never lies in `dominatingExpectations u ε`. -/
theorem not_mem_dominatingExpectations_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [PartialOrder E] (u : E) (ε : E → ℝ) :
    (0 : E →ₚ[ℝ] ℝ) ∉ dominatingExpectations u ε := by
  intro h0
  have hu : (0 : E →ₚ[ℝ] ℝ) u = 1 := (mem_dominatingExpectations_iff.mp h0).1
  simp at hu

/-- **Non-degenerate credal dual witness on `Fin 2 → ℝ`**: `max (x 0) (x 1)` admits two distinct
dominating positive linear expectations (coordinate evaluations at `0` and `1`). -/
theorem exists_two_mem_dominatingExpectations_max_fin2 :
    ∃ φ₀ φ₁ : (Fin 2 → ℝ) →ₚ[ℝ] ℝ,
      φ₀ ∈ dominatingExpectations (1 : Fin 2 → ℝ) (fun x ↦ max (x 0) (x 1)) ∧
      φ₁ ∈ dominatingExpectations (1 : Fin 2 → ℝ) (fun x ↦ max (x 0) (x 1)) ∧
      φ₀ ≠ φ₁ := by
  let coord (i : Fin 2) : (Fin 2 → ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ (LinearMap.proj i) fun _ hx ↦ hx i
  refine ⟨coord 0, coord 1, ?_, ?_, ?_⟩
  · exact mem_dominatingExpectations_iff.mpr ⟨rfl, fun x ↦ le_max_left (x 0) (x 1)⟩
  · exact mem_dominatingExpectations_iff.mpr ⟨rfl, fun x ↦ le_max_right (x 0) (x 1)⟩
  · intro h
    have h01 : (![1, 0] : Fin 2 → ℝ) 0 = (![1, 0] : Fin 2 → ℝ) 1 := DFunLike.congr_fun h ![1, 0]
    norm_num at h01

/-- **Negative credal dual witness on `Fin 2 → ℝ`**: normalization `φ 1 = 1` does not force
membership in `dominatingExpectations 1 (fun x ↦ x 0)`. -/
theorem exists_not_mem_dominatingExpectations_fin2 :
    ∃ φ : (Fin 2 → ℝ) →ₚ[ℝ] ℝ,
      φ (1 : Fin 2 → ℝ) = 1 ∧ φ ∉ dominatingExpectations (1 : Fin 2 → ℝ) (fun x ↦ x 0) := by
  let φ : (Fin 2 → ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ (LinearMap.proj (1 : Fin 2)) fun _ hx ↦ hx 1
  refine ⟨φ, rfl, fun hmem ↦ ?_⟩
  have hle : (![0, 1] : Fin 2 → ℝ) 1 ≤ (![0, 1] : Fin 2 → ℝ) 0 :=
    (mem_dominatingExpectations_iff.mp hmem).2 ![0, 1]
  norm_num at hle

end CredalDualWitnesses

end ProbabilityTheory
