module

public import PaperLib.Probability.SublinearExpectation.Choquet
public import PaperLib.Probability.SublinearExpectation.PengCredal
public import Mathlib.Data.PNat.Interval
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Peng Identical Distribution and Extended Negative Dependence

This module develops Peng's identical-distribution relation on locally Lipschitz test functions
with polynomial growth (`HasPengSameDist`) and Extended Negative Dependence (`IsUpperENDWith`,
`IsLowerENDWith`, `IsENDWith`) on Peng sublinear expectation spaces, building on
`PaperLib.Probability.SublinearExpectation.Choquet` and
`PaperLib.Probability.SublinearExpectation.PengCredal`, together with non-degenerate
infinite-product credal witnesses and finite sharpness counterexamples:

1. **Peng identical distribution (`HasPengSameDist`)**: equivalence relation on observables across
   possibly distinct sample spaces via finite-expectation equality on `IsPengLocalLip` test
   functions, invariance under `IsPengLocalLip` composition, evaluation on bounded and
   `IsPengBoundedLip` functions, conjugate lower expectations, and `|X|^p` moments (`1 ≤ p`).
2. **Extended Negative Dependence (`IsUpperENDWith`, `IsLowerENDWith`, `IsENDWith`)**: upper, lower,
   and two-sided extended negative dependence with domination constant `K ≥ 1` against nonnegative
   monotone/antitone `IsPengBoundedLip` test functions, constant-monotonicity and injective
   reindexing, equivalence between arbitrary `Finset ℕ+` and initial segments `Finset.Icc 1 n`,
   closure under `Monotone` + `LipschitzWith` transforms (centering, nonnegative scaling, clamping),
   and negation duality.
3. **Non-degenerate END witnesses and counterexamples**:
   - An infinite product credal witness on `ℕ+ → ℝ` over symmetric `{±1}` / `{±2}` laws
     exhibiting `IsENDWith Eh X 1`, identical Peng distributions `HasPengSameDist`, mean certainty
     `0`, and strict variance ambiguity `1 < 4`.
   - A `Bool` sharpness witness (`X 1 = X 2 = Rademacher`, `X k = 0` for `k ≥ 3`) satisfying
     `IsENDWith Eh X 2` while failing `IsUpperENDWith Eh X 1`.
   - A `Bool` positive-correlation counterexample (`X n = Rademacher` identically) failing
     `IsUpperENDWith Eh X K` for every `K : ℝ`.

## Main declarations

* `ProbabilityTheory.HasPengSameDist`: Peng identical distribution across sublinear expectation
  spaces via `IsPengLocalLip` test functions.
* `ProbabilityTheory.IsUpperENDWith`, `ProbabilityTheory.IsLowerENDWith`,
  `ProbabilityTheory.IsENDWith`, `ProbabilityTheory.isENDWith_pnat_iff_Icc`,
  `ProbabilityTheory.IsENDWith.comp_monotone_lipschitz`, `ProbabilityTheory.IsENDWith.neg`,
  `ProbabilityTheory.isUpperENDWith_neg_iff`, `ProbabilityTheory.isLowerENDWith_neg_iff`,
  `ProbabilityTheory.isENDWith_neg_iff`: extended negative dependence, `ℕ+` initial-segment
  reduction, monotone Lipschitz closure, and negation duality.
* `ProbabilityTheory.exists_isENDWith_infinitePi_credal`,
  `ProbabilityTheory.exists_isENDWith_two_not_isUpperENDWith_one`,
  `ProbabilityTheory.exists_not_isUpperENDWith`: infinite-product credal END witness, `K = 2`
  sharpness witness, and positive-correlation counterexample.

## References

* Yi Wu, Xuejun Wang, *The von Bahr-Esseen type inequality under sub-linear expectations and
  applications*, arXiv:2312.08781 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Peng identical distribution (`HasPengSameDist`) -/

section PengSameDist

/-- **Peng identical distribution**: two real-valued observables `X₁` (under `Eh₁`) and `X₂`
(under `Eh₂`) are identically distributed in Peng's sense if `Eh₁ (φ ∘ X₁) = Eh₂ (φ ∘ X₂)` for
every `IsPengLocalLip` test function `φ : ℝ → ℝ` for which either side is finite. -/
def HasPengSameDist {Ω₁ Ω₂ : Type*} (Eh₁ : (Ω₁ → ℝ) → EReal) (X₁ : Ω₁ → ℝ)
    (Eh₂ : (Ω₂ → ℝ) → EReal) (X₂ : Ω₂ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, IsPengLocalLip φ →
    ((Eh₁ (fun ω ↦ φ (X₁ ω)) ≠ ⊤ ∧ Eh₁ (fun ω ↦ φ (X₁ ω)) ≠ ⊥) ∨
     (Eh₂ (fun ω ↦ φ (X₂ ω)) ≠ ⊤ ∧ Eh₂ (fun ω ↦ φ (X₂ ω)) ≠ ⊥)) →
    Eh₁ (fun ω ↦ φ (X₁ ω)) = Eh₂ (fun ω ↦ φ (X₂ ω))

/-- Definitional unfolding of `HasPengSameDist`. -/
theorem hasPengSameDist_def {Ω₁ Ω₂ : Type*} (Eh₁ : (Ω₁ → ℝ) → EReal) (X₁ : Ω₁ → ℝ)
    (Eh₂ : (Ω₂ → ℝ) → EReal) (X₂ : Ω₂ → ℝ) :
    HasPengSameDist Eh₁ X₁ Eh₂ X₂ =
      (∀ φ : ℝ → ℝ, IsPengLocalLip φ →
        ((Eh₁ (fun ω ↦ φ (X₁ ω)) ≠ ⊤ ∧ Eh₁ (fun ω ↦ φ (X₁ ω)) ≠ ⊥) ∨
         (Eh₂ (fun ω ↦ φ (X₂ ω)) ≠ ⊤ ∧ Eh₂ (fun ω ↦ φ (X₂ ω)) ≠ ⊥)) →
        Eh₁ (fun ω ↦ φ (X₁ ω)) = Eh₂ (fun ω ↦ φ (X₂ ω))) := by rfl

/-- Characterization of `HasPengSameDist`. -/
@[simp, grind =] theorem hasPengSameDist_iff {Ω₁ Ω₂ : Type*} {Eh₁ : (Ω₁ → ℝ) → EReal}
    {X₁ : Ω₁ → ℝ} {Eh₂ : (Ω₂ → ℝ) → EReal} {X₂ : Ω₂ → ℝ} :
    HasPengSameDist Eh₁ X₁ Eh₂ X₂ ↔
      ∀ φ : ℝ → ℝ, IsPengLocalLip φ →
        ((Eh₁ (fun ω ↦ φ (X₁ ω)) ≠ ⊤ ∧ Eh₁ (fun ω ↦ φ (X₁ ω)) ≠ ⊥) ∨
         (Eh₂ (fun ω ↦ φ (X₂ ω)) ≠ ⊤ ∧ Eh₂ (fun ω ↦ φ (X₂ ω)) ≠ ⊥)) →
        Eh₁ (fun ω ↦ φ (X₁ ω)) = Eh₂ (fun ω ↦ φ (X₂ ω)) := by rfl

/-- Reflexivity of `HasPengSameDist`. -/
protected theorem HasPengSameDist.refl {Ω : Type*} (Eh : (Ω → ℝ) → EReal) (X : Ω → ℝ) :
    HasPengSameDist Eh X Eh X := fun _ _ _ ↦ rfl

/-- Symmetry of `HasPengSameDist`. -/
theorem HasPengSameDist.symm {Ω₁ Ω₂ : Type*} {Eh₁ : (Ω₁ → ℝ) → EReal} {X₁ : Ω₁ → ℝ}
    {Eh₂ : (Ω₂ → ℝ) → EReal} {X₂ : Ω₂ → ℝ} (h : HasPengSameDist Eh₁ X₁ Eh₂ X₂) :
    HasPengSameDist Eh₂ X₂ Eh₁ X₁ := fun φ hφ hfin ↦ (h φ hφ hfin.symm).symm

/-- Transitivity of `HasPengSameDist`. -/
theorem HasPengSameDist.trans {Ω₁ Ω₂ Ω₃ : Type*} {Eh₁ : (Ω₁ → ℝ) → EReal} {X₁ : Ω₁ → ℝ}
    {Eh₂ : (Ω₂ → ℝ) → EReal} {X₂ : Ω₂ → ℝ} {Eh₃ : (Ω₃ → ℝ) → EReal} {X₃ : Ω₃ → ℝ}
    (h₁₂ : HasPengSameDist Eh₁ X₁ Eh₂ X₂) (h₂₃ : HasPengSameDist Eh₂ X₂ Eh₃ X₃) :
    HasPengSameDist Eh₁ X₁ Eh₃ X₃ := fun φ hφ hfin ↦ by
  rcases hfin with h1 | h3
  · have h12eq := h₁₂ φ hφ (Or.inl h1)
    exact h12eq.trans (h₂₃ φ hφ (Or.inl (h12eq ▸ h1)))
  · have h23eq := h₂₃ φ hφ (Or.inr h3)
    exact (h₁₂ φ hφ (Or.inr (h23eq.symm ▸ h3))).trans h23eq

/-- Pushforward invariance of `HasPengSameDist` along any `IsPengLocalLip` function `ψ`. -/
theorem HasPengSameDist.comp {Ω₁ Ω₂ : Type*} {Eh₁ : (Ω₁ → ℝ) → EReal} {X₁ : Ω₁ → ℝ}
    {Eh₂ : (Ω₂ → ℝ) → EReal} {X₂ : Ω₂ → ℝ} (h : HasPengSameDist Eh₁ X₁ Eh₂ X₂)
    {ψ : ℝ → ℝ} (hψ : IsPengLocalLip ψ) :
    HasPengSameDist Eh₁ (fun ω ↦ ψ (X₁ ω)) Eh₂ (fun ω ↦ ψ (X₂ ω)) :=
  fun φ hφ hfin ↦ h (fun x ↦ φ (ψ x)) (hφ.comp hψ) hfin

/-- Equality of test-function expectations for `HasPengSameDist` when `φ` is `IsPengLocalLip`
and `ω ↦ φ (X₁ ω)` is uniformly bounded on a Peng sublinear expectation space `(𝓗₁, Eh₁)`. -/
theorem HasPengSameDist.apply_eq_of_bounded {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    {𝓗₁ : Set (Ω₁ → ℝ)} {Eh₁ : (Ω₁ → ℝ) → EReal} {X₁ : Ω₁ → ℝ}
    {Eh₂ : (Ω₂ → ℝ) → EReal} {X₂ : Ω₂ → ℝ} (h : HasPengSameDist Eh₁ X₁ Eh₂ X₂)
    (hEh₁ : IsPengSublinearExpectation 𝓗₁ Eh₁) (hX₁ : X₁ ∈ 𝓗₁)
    {φ : ℝ → ℝ} (hφ : IsPengLocalLip φ) {M : ℝ} (hM : ∀ ω, |φ (X₁ ω)| ≤ M) :
    Eh₁ (fun ω ↦ φ (X₁ ω)) = Eh₂ (fun ω ↦ φ (X₂ ω)) := by
  have hmem : (fun ω ↦ φ (X₁ ω)) ∈ 𝓗₁ := hEh₁.isPengObservableSpace.comp_one hX₁ hφ
  exact h φ hφ (Or.inl ⟨(hEh₁.ne_top_of_bounded hmem fun ω ↦ (abs_le.mp (hM ω)).2).2,
    (hEh₁.ne_bot_of_bounded hmem fun ω ↦ (abs_le.mp (hM ω)).1).2⟩)

/-- Equality of test-function expectations for `HasPengSameDist` on any `IsPengBoundedLip`
test function `φ` whenever `X₁ ∈ 𝓗₁` for a Peng sublinear expectation space `(𝓗₁, Eh₁)`. -/
theorem HasPengSameDist.apply_eq_of_boundedLip {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    {𝓗₁ : Set (Ω₁ → ℝ)} {Eh₁ : (Ω₁ → ℝ) → EReal} {X₁ : Ω₁ → ℝ}
    {Eh₂ : (Ω₂ → ℝ) → EReal} {X₂ : Ω₂ → ℝ} (h : HasPengSameDist Eh₁ X₁ Eh₂ X₂)
    (hEh₁ : IsPengSublinearExpectation 𝓗₁ Eh₁) (hX₁ : X₁ ∈ 𝓗₁)
    {φ : ℝ → ℝ} (hφ : IsPengBoundedLip φ) :
    Eh₁ (fun ω ↦ φ (X₁ ω)) = Eh₂ (fun ω ↦ φ (X₂ ω)) := by
  rcases isPengBoundedLip_iff.mp hφ with ⟨C, hC, hbdd, hlip⟩
  exact h.apply_eq_of_bounded hEh₁ hX₁
    (IsPengBoundedLip.isPengLocalLip (isPengBoundedLip_iff.mpr ⟨C, hC, hbdd, hlip⟩))
    fun ω ↦ hbdd (X₁ ω)

/-- Equality of raw expectations `Eh₁ X₁ = Eh₂ X₂` under `HasPengSameDist` when either side is
finite. -/
theorem HasPengSameDist.apply_eq {Ω₁ Ω₂ : Type*} {Eh₁ : (Ω₁ → ℝ) → EReal} {X₁ : Ω₁ → ℝ}
    {Eh₂ : (Ω₂ → ℝ) → EReal} {X₂ : Ω₂ → ℝ} (h : HasPengSameDist Eh₁ X₁ Eh₂ X₂)
    (hfin : (Eh₁ X₁ ≠ ⊤ ∧ Eh₁ X₁ ≠ ⊥) ∨ (Eh₂ X₂ ≠ ⊤ ∧ Eh₂ X₂ ≠ ⊥)) :
    Eh₁ X₁ = Eh₂ X₂ := h id isPengLocalLip_id hfin

/-- Equality of conjugate lower expectations `pengLowerExpectation Eh₁ X₁ =
pengLowerExpectation Eh₂ X₂` under `HasPengSameDist` when either lower expectation is finite. -/
theorem HasPengSameDist.pengLowerExpectation_eq {Ω₁ Ω₂ : Type*} {Eh₁ : (Ω₁ → ℝ) → EReal}
    {X₁ : Ω₁ → ℝ} {Eh₂ : (Ω₂ → ℝ) → EReal} {X₂ : Ω₂ → ℝ}
    (h : HasPengSameDist Eh₁ X₁ Eh₂ X₂)
    (hfin : (pengLowerExpectation Eh₁ X₁ ≠ ⊤ ∧ pengLowerExpectation Eh₁ X₁ ≠ ⊥) ∨
      (pengLowerExpectation Eh₂ X₂ ≠ ⊤ ∧ pengLowerExpectation Eh₂ X₂ ≠ ⊥)) :
    pengLowerExpectation Eh₁ X₁ = pengLowerExpectation Eh₂ X₂ := by
  have hfin' : (Eh₁ (-X₁) ≠ ⊤ ∧ Eh₁ (-X₁) ≠ ⊥) ∨ (Eh₂ (-X₂) ≠ ⊤ ∧ Eh₂ (-X₂) ≠ ⊥) := by
    rcases hfin with ⟨ht, hb⟩ | ⟨ht, hb⟩
    · exact Or.inl ⟨by simpa [pengLowerExpectation_apply, EReal.neg_eq_bot_iff] using hb,
        by simpa [pengLowerExpectation_apply, EReal.neg_eq_top_iff] using ht⟩
    · exact Or.inr ⟨by simpa [pengLowerExpectation_apply, EReal.neg_eq_bot_iff] using hb,
        by simpa [pengLowerExpectation_apply, EReal.neg_eq_top_iff] using ht⟩
  rw [pengLowerExpectation_apply, pengLowerExpectation_apply]
  exact congrArg Neg.neg (h (fun x ↦ -x) isPengLocalLip_id.neg hfin')

/-- Equality of absolute `p`-th moments (`1 ≤ p`) under `HasPengSameDist` whenever either
`Eh₁ |X₁|^p ≠ ⊤` or `Eh₂ |X₂|^p ≠ ⊤`. -/
theorem HasPengSameDist.apply_abs_rpow_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {𝓗₁ : Set (Ω₁ → ℝ)} {Eh₁ : (Ω₁ → ℝ) → EReal} {X₁ : Ω₁ → ℝ}
    {𝓗₂ : Set (Ω₂ → ℝ)} {Eh₂ : (Ω₂ → ℝ) → EReal} {X₂ : Ω₂ → ℝ}
    (h : HasPengSameDist Eh₁ X₁ Eh₂ X₂)
    (hEh₁ : IsPengSublinearExpectation 𝓗₁ Eh₁) (hX₁ : X₁ ∈ 𝓗₁)
    (hEh₂ : IsPengSublinearExpectation 𝓗₂ Eh₂) (hX₂ : X₂ ∈ 𝓗₂)
    {p : ℝ} (hp : 1 ≤ p)
    (hfin : Eh₁ (fun ω ↦ |X₁ ω| ^ p) ≠ ⊤ ∨ Eh₂ (fun ω ↦ |X₂ ω| ^ p) ≠ ⊤) :
    Eh₁ (fun ω ↦ |X₁ ω| ^ p) = Eh₂ (fun ω ↦ |X₂ ω| ^ p) := by
  have hb₁ : Eh₁ (fun ω ↦ |X₁ ω| ^ p) ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le (hEh₁.nonneg_of_nonneg
    (hEh₁.isPengObservableSpace.abs_rpow_mem hX₁ hp)
    fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)).ne'
  have hb₂ : Eh₂ (fun ω ↦ |X₂ ω| ^ p) ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le (hEh₂.nonneg_of_nonneg
    (hEh₂.isPengObservableSpace.abs_rpow_mem hX₂ hp)
    fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)).ne'
  exact h (fun x ↦ |x| ^ p) (isPengLocalLip_abs_rpow hp)
    (hfin.imp (fun ht ↦ ⟨ht, hb₁⟩) (fun ht ↦ ⟨ht, hb₂⟩))

private lemma extendedIntegral_comp_eq_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ} (hX : Measurable X) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    extendedIntegral P (fun ω ↦ (φ (X ω) : EReal)) =
      extendedIntegral (P.map X) (fun x ↦ (φ x : EReal)) := by
  rw [extendedIntegral_apply, extendedIntegral_apply]
  simp_rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
  rw [lintegral_map (by fun_prop) hX, lintegral_map (by fun_prop) hX]

private lemma iSup_extendedIntegral_le_of_image_subset {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {𝓟₁ : Set (Measure Ω₁)} {𝓟₂ : Set (Measure Ω₂)}
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hsub : (fun P : Measure Ω₁ ↦ P.map X₁) '' 𝓟₁ ⊆ (fun Q : Measure Ω₂ ↦ Q.map X₂) '' 𝓟₂) :
    (⨆ P ∈ 𝓟₁, extendedIntegral P (fun ω ↦ (φ (X₁ ω) : EReal))) ≤
      ⨆ Q ∈ 𝓟₂, extendedIntegral Q (fun ω ↦ (φ (X₂ ω) : EReal)) := by
  refine iSup₂_le fun P hP ↦ ?_
  rcases hsub ⟨P, hP, rfl⟩ with ⟨Q, hQ, hPQ⟩
  dsimp only at hPQ
  have heq : extendedIntegral P (fun ω ↦ (φ (X₁ ω) : EReal)) =
      extendedIntegral Q (fun ω ↦ (φ (X₂ ω) : EReal)) := by
    rw [extendedIntegral_comp_eq_map P hX₁ hφ, ← hPQ, ← extendedIntegral_comp_eq_map Q hX₂ hφ]
  rw [heq]; exact le_iSup₂ (f := fun Q' _ ↦ extendedIntegral Q' (fun ω ↦ (φ (X₂ ω) : EReal))) Q hQ

/-- Credal bridge: if `X₁` and `X₂` have the same pushforward measure image under credal families
`𝓟₁` and `𝓟₂`, then `HasPengSameDist` holds between their credal Peng upper expectations. -/
theorem hasPengSameDist_credalPengUpperExpectation_of_image_map_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {𝓟₁ : Set (Measure Ω₁)} {𝓟₂ : Set (Measure Ω₂)}
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hmap : (fun P : Measure Ω₁ ↦ P.map X₁) '' 𝓟₁ = (fun Q : Measure Ω₂ ↦ Q.map X₂) '' 𝓟₂) :
    HasPengSameDist (credalPengUpperExpectation 𝓟₁) X₁ (credalPengUpperExpectation 𝓟₂) X₂ := by
  intro φ hφ _
  rw [credalPengUpperExpectation_apply, credalPengUpperExpectation_apply,
    credalExtendedUpperExpectation_apply, credalExtendedUpperExpectation_apply]
  exact le_antisymm
    (iSup_extendedIntegral_le_of_image_subset hX₁ hX₂ hφ.measurable hmap.subset)
    (iSup_extendedIntegral_le_of_image_subset hX₂ hX₁ hφ.measurable hmap.symm.subset)

end PengSameDist

/-! ### 2. Extended Negative Dependence (`IsUpperENDWith`, `IsLowerENDWith`, `IsENDWith`) -/

section ExtendedNegativeDependence

/-- **Upper Extended Negative Dependence (UEND)** with dominating constant `K ≥ 1`: for every
finite index set `s : Finset ι` and family `f i` of nonnegative monotone `IsPengBoundedLip`
functions, `Eh (∏ i ∈ s, f i (X i)) ≤ (K : EReal) * ∏ i ∈ s, Eh (f i (X i))`. -/
def IsUpperENDWith {Ω ι : Type*} (Eh : (Ω → ℝ) → EReal) (X : ι → Ω → ℝ) (K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ (s : Finset ι) (f : ι → ℝ → ℝ),
    (∀ i ∈ s, IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ Monotone (f i)) →
    Eh (fun ω ↦ ∏ i ∈ s, f i (X i ω)) ≤ (K : EReal) * ∏ i ∈ s, Eh (fun ω ↦ f i (X i ω))

/-- Definitional unfolding of `IsUpperENDWith Eh X K`. -/
theorem isUpperENDWith_def {Ω ι : Type*} (Eh : (Ω → ℝ) → EReal) (X : ι → Ω → ℝ) (K : ℝ) :
    IsUpperENDWith Eh X K = (1 ≤ K ∧ ∀ (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ Monotone (f i)) →
      Eh (fun ω ↦ ∏ i ∈ s, f i (X i ω)) ≤ (K : EReal) * ∏ i ∈ s, Eh (fun ω ↦ f i (X i ω))) := by
  rfl

/-- Characterization of `IsUpperENDWith Eh X K`. -/
@[simp, grind =] theorem isUpperENDWith_iff {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} :
    IsUpperENDWith Eh X K ↔ (1 ≤ K ∧ ∀ (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ Monotone (f i)) →
      Eh (fun ω ↦ ∏ i ∈ s, f i (X i ω)) ≤ (K : EReal) * ∏ i ∈ s, Eh (fun ω ↦ f i (X i ω))) := by
  rfl

/-- **Lower Extended Negative Dependence (LEND)** with dominating constant `K ≥ 1`: for every
finite index set `s : Finset ι` and family `f i` of nonnegative antitone `IsPengBoundedLip`
functions, `Eh (∏ i ∈ s, f i (X i)) ≤ (K : EReal) * ∏ i ∈ s, Eh (f i (X i))`. -/
def IsLowerENDWith {Ω ι : Type*} (Eh : (Ω → ℝ) → EReal) (X : ι → Ω → ℝ) (K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ (s : Finset ι) (f : ι → ℝ → ℝ),
    (∀ i ∈ s, IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ Antitone (f i)) →
    Eh (fun ω ↦ ∏ i ∈ s, f i (X i ω)) ≤ (K : EReal) * ∏ i ∈ s, Eh (fun ω ↦ f i (X i ω))

/-- Definitional unfolding of `IsLowerENDWith Eh X K`. -/
theorem isLowerENDWith_def {Ω ι : Type*} (Eh : (Ω → ℝ) → EReal) (X : ι → Ω → ℝ) (K : ℝ) :
    IsLowerENDWith Eh X K = (1 ≤ K ∧ ∀ (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ Antitone (f i)) →
      Eh (fun ω ↦ ∏ i ∈ s, f i (X i ω)) ≤ (K : EReal) * ∏ i ∈ s, Eh (fun ω ↦ f i (X i ω))) := by
  rfl

/-- Characterization of `IsLowerENDWith Eh X K`. -/
@[simp, grind =] theorem isLowerENDWith_iff {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} :
    IsLowerENDWith Eh X K ↔ (1 ≤ K ∧ ∀ (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ Antitone (f i)) →
      Eh (fun ω ↦ ∏ i ∈ s, f i (X i ω)) ≤ (K : EReal) * ∏ i ∈ s, Eh (fun ω ↦ f i (X i ω))) := by
  rfl

/-- **Two-sided Extended Negative Dependence (END)** with dominating constant `K ≥ 1`: both upper
and lower extended negative dependence hold with constant `K`. -/
def IsENDWith {Ω ι : Type*} (Eh : (Ω → ℝ) → EReal) (X : ι → Ω → ℝ) (K : ℝ) : Prop :=
  IsUpperENDWith Eh X K ∧ IsLowerENDWith Eh X K

/-- Definitional unfolding of `IsENDWith Eh X K`. -/
theorem isENDWith_def {Ω ι : Type*} (Eh : (Ω → ℝ) → EReal) (X : ι → Ω → ℝ) (K : ℝ) :
    IsENDWith Eh X K = (IsUpperENDWith Eh X K ∧ IsLowerENDWith Eh X K) := by rfl

/-- Characterization of `IsENDWith Eh X K`. -/
@[simp, grind =] theorem isENDWith_iff {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} :
    IsENDWith Eh X K ↔ IsUpperENDWith Eh X K ∧ IsLowerENDWith Eh X K := by rfl

/-- Dominating constant lower bound `1 ≤ K` for `IsUpperENDWith`. -/
theorem IsUpperENDWith.one_le {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal} {X : ι → Ω → ℝ} {K : ℝ}
    (h : IsUpperENDWith Eh X K) : 1 ≤ K := h.1

/-- Dominating constant lower bound `1 ≤ K` for `IsLowerENDWith`. -/
theorem IsLowerENDWith.one_le {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal} {X : ι → Ω → ℝ} {K : ℝ}
    (h : IsLowerENDWith Eh X K) : 1 ≤ K := h.1

/-- Dominating constant lower bound `1 ≤ K` for `IsENDWith`. -/
theorem IsENDWith.one_le {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal} {X : ι → Ω → ℝ} {K : ℝ}
    (h : IsENDWith Eh X K) : 1 ≤ K := h.1.1

/-- Upper END component of `IsENDWith`. -/
theorem IsENDWith.isUpperENDWith {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal} {X : ι → Ω → ℝ} {K : ℝ}
    (h : IsENDWith Eh X K) : IsUpperENDWith Eh X K := h.1

/-- Lower END component of `IsENDWith`. -/
theorem IsENDWith.isLowerENDWith {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal} {X : ι → Ω → ℝ} {K : ℝ}
    (h : IsENDWith Eh X K) : IsLowerENDWith Eh X K := h.2

private lemma ereal_prod_nonneg {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (ha : ∀ i ∈ s, 0 ≤ a i) : 0 ≤ ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi]
    exact EReal.mul_nonneg (ha i (Finset.mem_insert_self i t))
      (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))

private lemma ereal_coe_mul_le_of_le_of_nonneg {K K' : ℝ} (hK0 : 0 < K) (hKK' : K ≤ K')
    {z : EReal} (hz : 0 ≤ z) : (K : EReal) * z ≤ (K' : EReal) * z := by
  induction z with
  | bot => exact absurd hz (by simp)
  | top => rw [EReal.coe_mul_top_of_pos hK0, EReal.coe_mul_top_of_pos (hK0.trans_le hKK')]
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_right hKK' (EReal.coe_nonneg.mp hz)

private lemma mono_const_end_aux {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K K' : ℝ} {P : (ℝ → ℝ) → Prop} (h1 : 1 ≤ K)
    (h : ∀ (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ P (f i)) →
      Eh (fun ω ↦ ∏ i ∈ s, f i (X i ω)) ≤ (K : EReal) * ∏ i ∈ s, Eh (fun ω ↦ f i (X i ω)))
    (hnn : ∀ i (φ : ℝ → ℝ), IsPengBoundedLip φ → (∀ x, 0 ≤ φ x) → 0 ≤ Eh (fun ω ↦ φ (X i ω)))
    (hKK' : K ≤ K') :
    1 ≤ K' ∧ ∀ (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ P (f i)) →
      Eh (fun ω ↦ ∏ i ∈ s, f i (X i ω)) ≤ (K' : EReal) * ∏ i ∈ s, Eh (fun ω ↦ f i (X i ω)) :=
  ⟨h1.trans hKK', fun s f hf ↦ (h s f hf).trans
    (ereal_coe_mul_le_of_le_of_nonneg (zero_lt_one.trans_le h1) hKK'
      (ereal_prod_nonneg s fun i hi ↦ hnn i (f i) (hf i hi).1 (hf i hi).2.1))⟩

private lemma nonneg_of_comp_one_end {Ω ι : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} {X : ι → Ω → ℝ}
    (hEh : IsPengSublinearExpectation 𝓗 Eh) (hX : ∀ i, X i ∈ 𝓗) :
    ∀ i (φ : ℝ → ℝ), IsPengBoundedLip φ → (∀ x, 0 ≤ φ x) → 0 ≤ Eh (fun ω ↦ φ (X i ω)) :=
  fun i _φ hφ hφ_nn ↦
    hEh.nonneg_of_nonneg (hEh.isPengObservableSpace.comp_one (hX i) hφ.isPengLocalLip)
      fun ω ↦ hφ_nn (X i ω)

/-- Monotonicity of `IsUpperENDWith` in `K ≤ K'` under nonnegativity. -/
theorem IsUpperENDWith.mono_const_of_nonneg {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K K' : ℝ} (h : IsUpperENDWith Eh X K)
    (hnn : ∀ i (φ : ℝ → ℝ), IsPengBoundedLip φ → (∀ x, 0 ≤ φ x) →
      0 ≤ Eh (fun ω ↦ φ (X i ω))) (hKK' : K ≤ K') : IsUpperENDWith Eh X K' :=
  mono_const_end_aux h.1 h.2 hnn hKK'

/-- Monotonicity of `IsUpperENDWith` in `K ≤ K'` on a Peng sublinear expectation space. -/
theorem IsUpperENDWith.mono_const {Ω ι : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} {X : ι → Ω → ℝ} {K K' : ℝ}
    (hEh : IsPengSublinearExpectation 𝓗 Eh) (hX : ∀ i, X i ∈ 𝓗)
    (h : IsUpperENDWith Eh X K) (hKK' : K ≤ K') : IsUpperENDWith Eh X K' :=
  h.mono_const_of_nonneg (nonneg_of_comp_one_end hEh hX) hKK'

/-- Monotonicity of `IsLowerENDWith` in `K ≤ K'` under nonnegativity. -/
theorem IsLowerENDWith.mono_const_of_nonneg {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K K' : ℝ} (h : IsLowerENDWith Eh X K)
    (hnn : ∀ i (φ : ℝ → ℝ), IsPengBoundedLip φ → (∀ x, 0 ≤ φ x) →
      0 ≤ Eh (fun ω ↦ φ (X i ω))) (hKK' : K ≤ K') : IsLowerENDWith Eh X K' :=
  mono_const_end_aux h.1 h.2 hnn hKK'

/-- Monotonicity of `IsLowerENDWith` in `K ≤ K'` on a Peng sublinear expectation space. -/
theorem IsLowerENDWith.mono_const {Ω ι : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} {X : ι → Ω → ℝ} {K K' : ℝ}
    (hEh : IsPengSublinearExpectation 𝓗 Eh) (hX : ∀ i, X i ∈ 𝓗)
    (h : IsLowerENDWith Eh X K) (hKK' : K ≤ K') : IsLowerENDWith Eh X K' :=
  h.mono_const_of_nonneg (nonneg_of_comp_one_end hEh hX) hKK'

/-- Monotonicity of `IsENDWith` in `K ≤ K'` under nonnegativity. -/
theorem IsENDWith.mono_const_of_nonneg {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K K' : ℝ} (h : IsENDWith Eh X K)
    (hnn : ∀ i (φ : ℝ → ℝ), IsPengBoundedLip φ → (∀ x, 0 ≤ φ x) →
      0 ≤ Eh (fun ω ↦ φ (X i ω))) (hKK' : K ≤ K') : IsENDWith Eh X K' :=
  ⟨h.1.mono_const_of_nonneg hnn hKK', h.2.mono_const_of_nonneg hnn hKK'⟩

/-- Monotonicity of `IsENDWith` in `K ≤ K'` on a Peng sublinear expectation space. -/
theorem IsENDWith.mono_const {Ω ι : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} {X : ι → Ω → ℝ} {K K' : ℝ}
    (hEh : IsPengSublinearExpectation 𝓗 Eh) (hX : ∀ i, X i ∈ 𝓗)
    (h : IsENDWith Eh X K) (hKK' : K ≤ K') : IsENDWith Eh X K' :=
  ⟨h.1.mono_const hEh hX hKK', h.2.mono_const hEh hX hKK'⟩

private lemma precomp_end_aux {Ω ι ι' : Type*} {Eh : (Ω → ℝ) → EReal} {X : ι → Ω → ℝ}
    {K : ℝ} {P : (ℝ → ℝ) → Prop}
    (h : ∀ (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ P (f i)) →
      Eh (fun ω ↦ ∏ i ∈ s, f i (X i ω)) ≤ (K : EReal) * ∏ i ∈ s, Eh (fun ω ↦ f i (X i ω)))
    {e : ι' → ι} (he : Function.Injective e) :
    ∀ (s : Finset ι') (f : ι' → ℝ → ℝ),
      (∀ j ∈ s, IsPengBoundedLip (f j) ∧ (∀ x, 0 ≤ f j x) ∧ P (f j)) →
      Eh (fun ω ↦ ∏ j ∈ s, f j (X (e j) ω)) ≤
        (K : EReal) * ∏ j ∈ s, Eh (fun ω ↦ f j (X (e j) ω)) := by
  classical
  intro s f hf
  let g : ι → ℝ → ℝ := fun i ↦ if hex : ∃ j ∈ s, e j = i then f hex.choose else fun _ ↦ 1
  have hg_at : ∀ j ∈ s, g (e j) = f j := fun j hj ↦ by
    have hex : ∃ j' ∈ s, e j' = e j := ⟨j, hj, rfl⟩
    dsimp only [g]; rw [dite_eq_left hex, he hex.choose_spec.2]
  have hprod_lhs : (fun ω ↦ ∏ j ∈ s, f j (X (e j) ω)) = fun ω ↦ ∏ i ∈ s.image e, g i (X i ω) := by
    ext ω; rw [Finset.prod_image (fun _ _ _ _ h₁₂ ↦ he h₁₂)]
    exact Finset.prod_congr rfl fun j hj ↦ by rw [hg_at j hj]
  have hprod_rhs : ∏ j ∈ s, Eh (fun ω ↦ f j (X (e j) ω)) =
      ∏ i ∈ s.image e, Eh (fun ω ↦ g i (X i ω)) := by
    rw [Finset.prod_image (fun _ _ _ _ h₁₂ ↦ he h₁₂)]
    exact Finset.prod_congr rfl fun j hj ↦ by rw [hg_at j hj]
  rw [hprod_lhs, hprod_rhs]
  refine h (s.image e) g fun i hi ↦ ?_
  rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩; rw [hg_at j hj]; exact hf j hj

/-- Reindexing invariance of `IsUpperENDWith` along any injective map `e : ι' → ι`. -/
theorem IsUpperENDWith.precomp {Ω ι ι' : Type*} {Eh : (Ω → ℝ) → EReal} {X : ι → Ω → ℝ}
    {K : ℝ} (h : IsUpperENDWith Eh X K) {e : ι' → ι} (he : Function.Injective e) :
    IsUpperENDWith Eh (fun j ↦ X (e j)) K :=
  ⟨h.1, precomp_end_aux (P := Monotone) h.2 he⟩

/-- Reindexing invariance of `IsLowerENDWith` along any injective map `e : ι' → ι`. -/
theorem IsLowerENDWith.precomp {Ω ι ι' : Type*} {Eh : (Ω → ℝ) → EReal} {X : ι → Ω → ℝ}
    {K : ℝ} (h : IsLowerENDWith Eh X K) {e : ι' → ι} (he : Function.Injective e) :
    IsLowerENDWith Eh (fun j ↦ X (e j)) K :=
  ⟨h.1, precomp_end_aux (P := Antitone) h.2 he⟩

/-- Reindexing invariance of `IsENDWith` along any injective map `e : ι' → ι`. -/
theorem IsENDWith.precomp {Ω ι ι' : Type*} {Eh : (Ω → ℝ) → EReal} {X : ι → Ω → ℝ}
    {K : ℝ} (h : IsENDWith Eh X K) {e : ι' → ι} (he : Function.Injective e) :
    IsENDWith Eh (fun j ↦ X (e j)) K :=
  ⟨h.1.precomp he, h.2.precomp he⟩

private lemma pnat_iff_Icc_aux {Ω : Type*} {Eh : (Ω → ℝ) → EReal}
    (h1 : Eh (1 : Ω → ℝ) = 1) {X : ℕ+ → Ω → ℝ} {K : ℝ} {P : (ℝ → ℝ) → Prop}
    (hP1 : P (fun _ : ℝ ↦ (1 : ℝ))) :
    (1 ≤ K ∧ ∀ (s : Finset ℕ+) (f : ℕ+ → ℝ → ℝ),
      (∀ i ∈ s, IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ P (f i)) →
      Eh (fun ω ↦ ∏ i ∈ s, f i (X i ω)) ≤ (K : EReal) * ∏ i ∈ s, Eh (fun ω ↦ f i (X i ω))) ↔
      1 ≤ K ∧ ∀ (n : ℕ+) (f : ℕ+ → ℝ → ℝ),
        (∀ i ∈ Finset.Icc (1 : ℕ+) n, IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ P (f i)) →
        Eh (fun ω ↦ ∏ i ∈ Finset.Icc (1 : ℕ+) n, f i (X i ω)) ≤
          (K : EReal) * ∏ i ∈ Finset.Icc (1 : ℕ+) n, Eh (fun ω ↦ f i (X i ω)) := by
  refine ⟨fun ⟨hK, h⟩ ↦ ⟨hK, fun n f hf ↦ h (Finset.Icc 1 n) f hf⟩, fun ⟨hK, hIcc⟩ ↦ ⟨hK, ?_⟩⟩
  intro s f hf
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.prod_empty, mul_one]; change Eh (1 : Ω → ℝ) ≤ (K : EReal)
    rw [h1, ← EReal.coe_one, EReal.coe_le_coe_iff]; exact hK
  · let n : ℕ+ := s.sup' hs id
    have hsub : s ⊆ Finset.Icc (1 : ℕ+) n := fun i hi ↦
      Finset.mem_Icc.mpr ⟨one_le, Finset.le_sup' id hi⟩
    let g : ℕ+ → ℝ → ℝ := fun i x ↦ if i ∈ s then f i x else 1
    have hg_prop : ∀ i ∈ Finset.Icc (1 : ℕ+) n,
        IsPengBoundedLip (g i) ∧ (∀ x, 0 ≤ g i x) ∧ P (g i) := fun i _ ↦ by
      by_cases hi : i ∈ s
      · rw [show g i = f i from funext fun _ ↦ ite_eq_left hi]; exact hf i hi
      · rw [show g i = fun _ ↦ 1 from funext fun _ ↦ ite_eq_right hi]
        exact ⟨isPengBoundedLip_const 1, fun _ ↦ zero_le_one, hP1⟩
    have hprod_lhs : (fun ω ↦ ∏ i ∈ s, f i (X i ω)) =
        fun ω ↦ ∏ i ∈ Finset.Icc (1 : ℕ+) n, g i (X i ω) := by
      ext ω; exact (Finset.prod_congr rfl fun i hi ↦ by dsimp only [g]; rw [ite_eq_left hi]).trans
        (Finset.prod_subset hsub fun i _ hi ↦ by dsimp only [g]; rw [ite_eq_right hi])
    have hprod_rhs : ∏ i ∈ s, Eh (fun ω ↦ f i (X i ω)) =
        ∏ i ∈ Finset.Icc (1 : ℕ+) n, Eh (fun ω ↦ g i (X i ω)) := by
      refine (Finset.prod_congr rfl fun i hi ↦ ?_).trans
        (Finset.prod_subset hsub fun i _ hi ↦ ?_)
      · congr 1; ext ω; dsimp only [g]; rw [ite_eq_left hi]
      · rw [show (fun ω ↦ g i (X i ω)) = (1 : Ω → ℝ) by
          ext ω; dsimp only [g]; rw [ite_eq_right hi]; rfl, h1]
    rw [hprod_lhs, hprod_rhs]; exact hIcc n g hg_prop

/-- On `ℕ+`, `IsUpperENDWith Eh X K` is equivalent to testing initial segments
`Finset.Icc (1 : ℕ+) n` whenever `Eh 1 = 1`. -/
theorem isUpperENDWith_pnat_iff_Icc {Ω : Type*} {Eh : (Ω → ℝ) → EReal}
    (h1 : Eh (1 : Ω → ℝ) = 1) {X : ℕ+ → Ω → ℝ} {K : ℝ} :
    IsUpperENDWith Eh X K ↔
      1 ≤ K ∧ ∀ (n : ℕ+) (f : ℕ+ → ℝ → ℝ),
        (∀ i ∈ Finset.Icc (1 : ℕ+) n,
          IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ Monotone (f i)) →
        Eh (fun ω ↦ ∏ i ∈ Finset.Icc (1 : ℕ+) n, f i (X i ω)) ≤
          (K : EReal) * ∏ i ∈ Finset.Icc (1 : ℕ+) n, Eh (fun ω ↦ f i (X i ω)) :=
  pnat_iff_Icc_aux h1 monotone_const

/-- On `ℕ+`, `IsLowerENDWith Eh X K` is equivalent to testing initial segments
`Finset.Icc (1 : ℕ+) n` whenever `Eh 1 = 1`. -/
theorem isLowerENDWith_pnat_iff_Icc {Ω : Type*} {Eh : (Ω → ℝ) → EReal}
    (h1 : Eh (1 : Ω → ℝ) = 1) {X : ℕ+ → Ω → ℝ} {K : ℝ} :
    IsLowerENDWith Eh X K ↔
      1 ≤ K ∧ ∀ (n : ℕ+) (f : ℕ+ → ℝ → ℝ),
        (∀ i ∈ Finset.Icc (1 : ℕ+) n,
          IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ Antitone (f i)) →
        Eh (fun ω ↦ ∏ i ∈ Finset.Icc (1 : ℕ+) n, f i (X i ω)) ≤
          (K : EReal) * ∏ i ∈ Finset.Icc (1 : ℕ+) n, Eh (fun ω ↦ f i (X i ω)) :=
  pnat_iff_Icc_aux h1 antitone_const

/-- On `ℕ+`, `IsENDWith Eh X K` is equivalent to testing initial segments
`Finset.Icc (1 : ℕ+) n` whenever `Eh 1 = 1`. -/
theorem isENDWith_pnat_iff_Icc {Ω : Type*} {Eh : (Ω → ℝ) → EReal}
    (h1 : Eh (1 : Ω → ℝ) = 1) {X : ℕ+ → Ω → ℝ} {K : ℝ} :
    IsENDWith Eh X K ↔ (1 ≤ K ∧
      (∀ (n : ℕ+) (f : ℕ+ → ℝ → ℝ),
        (∀ i ∈ Finset.Icc (1 : ℕ+) n,
          IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ Monotone (f i)) →
        Eh (fun ω ↦ ∏ i ∈ Finset.Icc (1 : ℕ+) n, f i (X i ω)) ≤
          (K : EReal) * ∏ i ∈ Finset.Icc (1 : ℕ+) n, Eh (fun ω ↦ f i (X i ω))) ∧
      (∀ (n : ℕ+) (f : ℕ+ → ℝ → ℝ),
        (∀ i ∈ Finset.Icc (1 : ℕ+) n,
          IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ Antitone (f i)) →
        Eh (fun ω ↦ ∏ i ∈ Finset.Icc (1 : ℕ+) n, f i (X i ω)) ≤
          (K : EReal) * ∏ i ∈ Finset.Icc (1 : ℕ+) n, Eh (fun ω ↦ f i (X i ω)))) := by
  rw [isENDWith_iff, isUpperENDWith_pnat_iff_Icc h1, isLowerENDWith_pnat_iff_Icc h1]; tauto

private lemma comp_monotone_lipschitz_end_aux {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} {P : (ℝ → ℝ) → Prop}
    (h : ∀ (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ P (f i)) →
      Eh (fun ω ↦ ∏ i ∈ s, f i (X i ω)) ≤ (K : EReal) * ∏ i ∈ s, Eh (fun ω ↦ f i (X i ω)))
    {g : ι → ℝ → ℝ} (hg_lip : ∀ i, ∃ L : ℝ≥0, LipschitzWith L (g i))
    (hP_comp : ∀ i (φ : ℝ → ℝ), P φ → P (fun x ↦ φ (g i x))) :
    ∀ (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ P (f i)) →
      Eh (fun ω ↦ ∏ i ∈ s, f i (g i (X i ω))) ≤
        (K : EReal) * ∏ i ∈ s, Eh (fun ω ↦ f i (g i (X i ω))) := fun s f hf ↦ by
  refine h s (fun i x ↦ f i (g i x)) fun i hi ↦ ?_
  obtain ⟨L, hL⟩ := hg_lip i
  exact ⟨(hf i hi).1.comp_lipschitzWith hL, fun x ↦ (hf i hi).2.1 (g i x),
    hP_comp i (f i) (hf i hi).2.2⟩

/-- Preservation of `IsUpperENDWith` under coordinatewise `Monotone` and `LipschitzWith`
postcomposition. -/
theorem IsUpperENDWith.comp_monotone_lipschitz {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} (h : IsUpperENDWith Eh X K) {g : ι → ℝ → ℝ}
    (hg_mono : ∀ i, Monotone (g i)) (hg_lip : ∀ i, ∃ L : ℝ≥0, LipschitzWith L (g i)) :
    IsUpperENDWith Eh (fun i ω ↦ g i (X i ω)) K :=
  ⟨h.1, comp_monotone_lipschitz_end_aux h.2 hg_lip fun i _ hφ ↦ hφ.comp (hg_mono i)⟩

/-- Preservation of `IsLowerENDWith` under coordinatewise `Monotone` and `LipschitzWith`
postcomposition. -/
theorem IsLowerENDWith.comp_monotone_lipschitz {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} (h : IsLowerENDWith Eh X K) {g : ι → ℝ → ℝ}
    (hg_mono : ∀ i, Monotone (g i)) (hg_lip : ∀ i, ∃ L : ℝ≥0, LipschitzWith L (g i)) :
    IsLowerENDWith Eh (fun i ω ↦ g i (X i ω)) K :=
  ⟨h.1, comp_monotone_lipschitz_end_aux h.2 hg_lip fun i _ hφ ↦ hφ.comp_monotone (hg_mono i)⟩

/-- Preservation of `IsENDWith` under coordinatewise `Monotone` and `LipschitzWith`
postcomposition. -/
theorem IsENDWith.comp_monotone_lipschitz {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} (h : IsENDWith Eh X K) {g : ι → ℝ → ℝ}
    (hg_mono : ∀ i, Monotone (g i)) (hg_lip : ∀ i, ∃ L : ℝ≥0, LipschitzWith L (g i)) :
    IsENDWith Eh (fun i ω ↦ g i (X i ω)) K :=
  ⟨h.1.comp_monotone_lipschitz hg_mono hg_lip, h.2.comp_monotone_lipschitz hg_mono hg_lip⟩

/-- Preservation of `IsUpperENDWith` under coordinatewise constant shift `X i ω - c i`. -/
theorem IsUpperENDWith.sub_const {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} (h : IsUpperENDWith Eh X K) (c : ι → ℝ) :
    IsUpperENDWith Eh (fun i ω ↦ X i ω - c i) K :=
  h.comp_monotone_lipschitz (fun i _ _ hxy ↦ sub_le_sub_right hxy (c i))
    fun i ↦ ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Real.dist_eq]⟩

/-- Preservation of `IsLowerENDWith` under coordinatewise constant shift `X i ω - c i`. -/
theorem IsLowerENDWith.sub_const {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} (h : IsLowerENDWith Eh X K) (c : ι → ℝ) :
    IsLowerENDWith Eh (fun i ω ↦ X i ω - c i) K :=
  h.comp_monotone_lipschitz (fun i _ _ hxy ↦ sub_le_sub_right hxy (c i))
    fun i ↦ ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Real.dist_eq]⟩

/-- Preservation of `IsENDWith` under coordinatewise constant shift `X i ω - c i`. -/
theorem IsENDWith.sub_const {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} (h : IsENDWith Eh X K) (c : ι → ℝ) :
    IsENDWith Eh (fun i ω ↦ X i ω - c i) K :=
  ⟨h.1.sub_const c, h.2.sub_const c⟩

private lemma lipschitz_mul_nonneg_real {c : ℝ} (hc : 0 ≤ c) :
    ∃ L : ℝ≥0, LipschitzWith L (fun x : ℝ ↦ c * x) :=
  ⟨Real.toNNReal c, LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hc, Real.coe_toNNReal c hc]⟩

/-- Preservation of `IsUpperENDWith` under coordinatewise nonnegative scaling `c i * X i ω`. -/
theorem IsUpperENDWith.smul_nonneg {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} (h : IsUpperENDWith Eh X K) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    IsUpperENDWith Eh (fun i ω ↦ c i * X i ω) K :=
  h.comp_monotone_lipschitz (fun i _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy (hc i))
    fun i ↦ lipschitz_mul_nonneg_real (hc i)

/-- Preservation of `IsLowerENDWith` under coordinatewise nonnegative scaling `c i * X i ω`. -/
theorem IsLowerENDWith.smul_nonneg {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} (h : IsLowerENDWith Eh X K) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    IsLowerENDWith Eh (fun i ω ↦ c i * X i ω) K :=
  h.comp_monotone_lipschitz (fun i _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy (hc i))
    fun i ↦ lipschitz_mul_nonneg_real (hc i)

/-- Preservation of `IsENDWith` under coordinatewise nonnegative scaling `c i * X i ω`. -/
theorem IsENDWith.smul_nonneg {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} (h : IsENDWith Eh X K) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    IsENDWith Eh (fun i ω ↦ c i * X i ω) K :=
  ⟨h.1.smul_nonneg hc, h.2.smul_nonneg hc⟩

private lemma monotone_clamp_real (c : ℝ) : Monotone (fun x : ℝ ↦ max (-c) (min x c)) :=
  fun _ _ hxy ↦ max_le_max le_rfl (min_le_min hxy le_rfl)

private lemma lipschitzWith_clamp_real (c : ℝ) :
    LipschitzWith 1 (fun x : ℝ ↦ max (-c) (min x c)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  have h1 : |min x c - min y c| ≤ |x - y| := by
    rw [min_def, min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  have h2 : |max (-c) (min x c) - max (-c) (min y c)| ≤ |min x c - min y c| := by
    rw [max_def, max_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (min x c - min y c), neg_le_abs (min x c - min y c)]
  exact h2.trans h1

/-- Preservation of `IsUpperENDWith` under coordinatewise symmetric clamping
`max (-(c i)) (min (X i ω) (c i))`. -/
theorem IsUpperENDWith.clamp {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} (h : IsUpperENDWith Eh X K) (c : ι → ℝ) :
    IsUpperENDWith Eh (fun i ω ↦ max (-(c i)) (min (X i ω) (c i))) K :=
  h.comp_monotone_lipschitz (fun i ↦ monotone_clamp_real (c i))
    fun i ↦ ⟨1, lipschitzWith_clamp_real (c i)⟩

/-- Preservation of `IsLowerENDWith` under coordinatewise symmetric clamping
`max (-(c i)) (min (X i ω) (c i))`. -/
theorem IsLowerENDWith.clamp {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} (h : IsLowerENDWith Eh X K) (c : ι → ℝ) :
    IsLowerENDWith Eh (fun i ω ↦ max (-(c i)) (min (X i ω) (c i))) K :=
  h.comp_monotone_lipschitz (fun i ↦ monotone_clamp_real (c i))
    fun i ↦ ⟨1, lipschitzWith_clamp_real (c i)⟩

/-- Preservation of `IsENDWith` under coordinatewise symmetric clamping
`max (-(c i)) (min (X i ω) (c i))`. -/
theorem IsENDWith.clamp {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} (h : IsENDWith Eh X K) (c : ι → ℝ) :
    IsENDWith Eh (fun i ω ↦ max (-(c i)) (min (X i ω) (c i))) K :=
  ⟨h.1.clamp c, h.2.clamp c⟩

private lemma neg_end_aux {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal} {X : ι → Ω → ℝ} {K : ℝ}
    {P Q : (ℝ → ℝ) → Prop}
    (h : ∀ (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ P (f i)) →
      Eh (fun ω ↦ ∏ i ∈ s, f i (X i ω)) ≤ (K : EReal) * ∏ i ∈ s, Eh (fun ω ↦ f i (X i ω)))
    (hQP : ∀ φ : ℝ → ℝ, Q φ → P (fun x ↦ φ (-x))) :
    ∀ (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x) ∧ Q (f i)) →
      Eh (fun ω ↦ ∏ i ∈ s, f i (-X i ω)) ≤
        (K : EReal) * ∏ i ∈ s, Eh (fun ω ↦ f i (-X i ω)) := fun s f hf ↦ by
  have hneg_lip : LipschitzWith 1 (Neg.neg : ℝ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Real.dist_eq]
  exact h s (fun i x ↦ f i (-x)) fun i hi ↦
    ⟨(hf i hi).1.comp_lipschitzWith hneg_lip, fun x ↦ (hf i hi).2.1 (-x), hQP (f i) (hf i hi).2.2⟩

/-- Negation duality: `IsUpperENDWith` for `X` implies `IsLowerENDWith` for `-X`. -/
theorem IsUpperENDWith.neg {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} (h : IsUpperENDWith Eh X K) :
    IsLowerENDWith Eh (fun i ω ↦ -X i ω) K :=
  ⟨h.1, neg_end_aux h.2 fun _ hφ _ _ hxy ↦ hφ (neg_le_neg hxy)⟩

/-- Negation duality: `IsLowerENDWith` for `X` implies `IsUpperENDWith` for `-X`. -/
theorem IsLowerENDWith.neg {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} (h : IsLowerENDWith Eh X K) :
    IsUpperENDWith Eh (fun i ω ↦ -X i ω) K :=
  ⟨h.1, neg_end_aux h.2 fun _ hφ _ _ hxy ↦ hφ (neg_le_neg hxy)⟩

/-- Negation duality: `IsENDWith` for `X` implies `IsENDWith` for `-X`. -/
theorem IsENDWith.neg {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} (h : IsENDWith Eh X K) :
    IsENDWith Eh (fun i ω ↦ -X i ω) K :=
  ⟨h.2.neg, h.1.neg⟩

/-- Negation duality equivalence: `-X` satisfies `IsUpperENDWith` iff `X` satisfies
`IsLowerENDWith`. -/
theorem isUpperENDWith_neg_iff {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} :
    IsUpperENDWith Eh (fun i ω ↦ -X i ω) K ↔ IsLowerENDWith Eh X K :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Negation duality equivalence: `-X` satisfies `IsLowerENDWith` iff `X` satisfies
`IsUpperENDWith`. -/
theorem isLowerENDWith_neg_iff {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} :
    IsLowerENDWith Eh (fun i ω ↦ -X i ω) K ↔ IsUpperENDWith Eh X K :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Negation duality equivalence: `-X` satisfies `IsENDWith` iff `X` satisfies `IsENDWith`. -/
theorem isENDWith_neg_iff {Ω ι : Type*} {Eh : (Ω → ℝ) → EReal}
    {X : ι → Ω → ℝ} {K : ℝ} :
    IsENDWith Eh (fun i ω ↦ -X i ω) K ↔ IsENDWith Eh X K :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

end ExtendedNegativeDependence

/-! ### 3. Non-degenerate END witnesses and counterexamples -/

section ENDWitnesses

/-- Symmetric two-point probability measure `(1/2) • δ_{-a} + (1/2) • δ_a` on `ℝ`. -/
noncomputable def twoPointSymmMeasure (a : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-a) + (1 / 2 : ℝ≥0∞) • Measure.dirac a

/-- Definitional unfolding of `twoPointSymmMeasure a`. -/
theorem twoPointSymmMeasure_def (a : ℝ) : twoPointSymmMeasure a =
    (1 / 2 : ℝ≥0∞) • Measure.dirac (-a) + (1 / 2 : ℝ≥0∞) • Measure.dirac a := by rfl

/-- Pointwise evaluation of `twoPointSymmMeasure a` on a set `s : Set ℝ`. -/
@[simp, grind =] theorem twoPointSymmMeasure_apply (a : ℝ) (s : Set ℝ) :
    twoPointSymmMeasure a s =
      (1 / 2 : ℝ≥0∞) * Measure.dirac (-a) s + (1 / 2 : ℝ≥0∞) * Measure.dirac a s := by rfl

/-- `twoPointSymmMeasure a` is a probability measure on `ℝ` for every `a : ℝ`. -/
instance isProbabilityMeasure_twoPointSymmMeasure (a : ℝ) :
    IsProbabilityMeasure (twoPointSymmMeasure a) := by
  refine ⟨?_⟩; rw [twoPointSymmMeasure_apply, measure_univ, measure_univ, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

/-- Every real function is `twoPointSymmMeasure a`-integrable. -/
theorem integrable_twoPointSymmMeasure (a : ℝ) (g : ℝ → ℝ) :
    Integrable g (twoPointSymmMeasure a) :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

/-- Integral formula `∫ x, g x ∂(twoPointSymmMeasure a) = (1 / 2) * g (-a) + (1 / 2) * g a`. -/
theorem integral_twoPointSymmMeasure (a : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(twoPointSymmMeasure a) = (1 / 2 : ℝ) * g (-a) + (1 / 2 : ℝ) * g a := by
  have h1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (-a)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [twoPointSymmMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]; simp [smul_eq_mul]

/-- Infinite-product credal family on `ℕ+ → ℝ` generated by the two symmetric laws
`twoPointSymmMeasure 1` (`±1`) and `twoPointSymmMeasure 2` (`±2`). -/
noncomputable def infinitePiSymmetricCredal : Set (Measure (ℕ+ → ℝ)) :=
  {Measure.infinitePi (fun _ : ℕ+ ↦ Q) |
    Q ∈ ({twoPointSymmMeasure 1, twoPointSymmMeasure 2} : Set (Measure ℝ))}

/-- Definitional unfolding of `infinitePiSymmetricCredal`. -/
theorem infinitePiSymmetricCredal_def : infinitePiSymmetricCredal =
    {Measure.infinitePi (fun _ : ℕ+ ↦ Q) |
      Q ∈ ({twoPointSymmMeasure 1, twoPointSymmMeasure 2} : Set (Measure ℝ))} := by rfl

/-- Membership characterization for `infinitePiSymmetricCredal`. -/
@[simp, grind =] theorem mem_infinitePiSymmetricCredal_iff {P : Measure (ℕ+ → ℝ)} :
    P ∈ infinitePiSymmetricCredal ↔
      P = Measure.infinitePi (fun _ : ℕ+ ↦ twoPointSymmMeasure 1) ∨
        P = Measure.infinitePi (fun _ : ℕ+ ↦ twoPointSymmMeasure 2) := by
  simp only [infinitePiSymmetricCredal_def, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨Q, rfl | rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
  · rintro (rfl | rfl) <;> [exact ⟨_, Or.inl rfl, rfl⟩; exact ⟨_, Or.inr rfl, rfl⟩]

/-- `infinitePiSymmetricCredal` is nonempty. -/
theorem nonempty_infinitePiSymmetricCredal : infinitePiSymmetricCredal.Nonempty :=
  ⟨_, mem_infinitePiSymmetricCredal_iff.mpr (Or.inl rfl)⟩

/-- Every measure in `infinitePiSymmetricCredal` is a probability measure on `ℕ+ → ℝ`. -/
theorem isProbabilityMeasure_of_mem_infinitePiSymmetricCredal {P : Measure (ℕ+ → ℝ)}
    (hP : P ∈ infinitePiSymmetricCredal) : IsProbabilityMeasure P := by
  rcases mem_infinitePiSymmetricCredal_iff.mp hP with rfl | rfl <;> infer_instance

/-- `(credalMomentPengDomain infinitePiSymmetricCredal,
credalPengUpperExpectation infinitePiSymmetricCredal)` is a Peng sublinear expectation space. -/
theorem isPengSublinearExpectation_infinitePiSymmetricCredal :
    IsPengSublinearExpectation (credalMomentPengDomain infinitePiSymmetricCredal)
      (credalPengUpperExpectation infinitePiSymmetricCredal) :=
  isPengSublinearExpectation_credalMomentPengDomain nonempty_infinitePiSymmetricCredal
    fun _ hP ↦ isProbabilityMeasure_of_mem_infinitePiSymmetricCredal hP

/-- Coordinate projection `pnatCoord n ω := ω n` on `ℕ+ → ℝ`. -/
def pnatCoord (n : ℕ+) (ω : ℕ+ → ℝ) : ℝ := ω n

/-- Function-level unfolding of `pnatCoord n`. -/
theorem pnatCoord_def (n : ℕ+) : pnatCoord n = fun ω : ℕ+ → ℝ ↦ ω n := by rfl

/-- Pointwise evaluation `pnatCoord n ω = ω n`. -/
@[simp, grind =] theorem pnatCoord_apply (n : ℕ+) (ω : ℕ+ → ℝ) : pnatCoord n ω = ω n := by rfl

private lemma infinitePi_symm_map_eval (a : ℝ) (n : ℕ+) :
    (Measure.infinitePi (fun _ : ℕ+ ↦ twoPointSymmMeasure a)).map (pnatCoord n) =
      twoPointSymmMeasure a :=
  Measure.infinitePi_map_eval (fun _ : ℕ+ ↦ twoPointSymmMeasure a) n

private lemma integrable_comp_pnatCoord_infinitePi (a : ℝ) (n : ℕ+) {g : ℝ → ℝ}
    (hg : Measurable g) :
    Integrable (fun ω : ℕ+ → ℝ ↦ g (pnatCoord n ω))
      (Measure.infinitePi (fun _ : ℕ+ ↦ twoPointSymmMeasure a)) := by
  refine (integrable_map_measure hg.aestronglyMeasurable (measurable_pi_apply n).aemeasurable).mp ?_
  rw [infinitePi_symm_map_eval]; exact integrable_twoPointSymmMeasure a g

private lemma integral_comp_pnatCoord_infinitePi (a : ℝ) (n : ℕ+) {g : ℝ → ℝ}
    (hg : Measurable g) :
    ∫ ω : ℕ+ → ℝ, g (pnatCoord n ω) ∂(Measure.infinitePi (fun _ : ℕ+ ↦ twoPointSymmMeasure a)) =
      (1 / 2 : ℝ) * g (-a) + (1 / 2 : ℝ) * g a := by
  change ∫ ω, g (ω n) ∂(Measure.infinitePi (fun _ : ℕ+ ↦ twoPointSymmMeasure a)) = _
  rw [← integral_map (measurable_pi_apply n).aemeasurable hg.aestronglyMeasurable,
    Measure.infinitePi_map_eval, integral_twoPointSymmMeasure]

/-- Every coordinate observable `pnatCoord n` belongs to
`credalMomentPengDomain infinitePiSymmetricCredal`. -/
theorem pnatCoord_mem_credalMomentPengDomain_infinitePiSymmetricCredal (n : ℕ+) :
    pnatCoord n ∈ credalMomentPengDomain infinitePiSymmetricCredal := by
  refine mem_credalMomentPengDomain_iff.mpr ⟨measurable_pi_apply n, fun k P hP ↦ ?_⟩
  rcases mem_infinitePiSymmetricCredal_iff.mp hP with rfl | rfl <;>
    exact integrable_comp_pnatCoord_infinitePi _ n (continuous_abs.pow k).measurable

private lemma ereal_prod_le_prod {ι : Type*} (s : Finset ι) {a b : ι → EReal}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) : ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have ha_i := ha i (Finset.mem_insert_self i t)
    have hab_i := hab i (Finset.mem_insert_self i t)
    exact (mul_le_mul_of_nonneg_right hab_i
      (ereal_prod_nonneg t fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))).trans
      (mul_le_mul_of_nonneg_left (ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hab j (Finset.mem_insert_of_mem hj))) (ha_i.trans hab_i))

private lemma ereal_coe_prod {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    ((∏ i ∈ s, r i : ℝ) : EReal) = ∏ i ∈ s, (r i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, EReal.coe_mul, ih]

private lemma extendedIntegral_infinitePi_prod (a : ℝ) (s : Finset ℕ+) (f : ℕ+ → ℝ → ℝ)
    (hf : ∀ i ∈ s, IsPengBoundedLip (f i)) :
    extendedIntegral (Measure.infinitePi (fun _ : ℕ+ ↦ twoPointSymmMeasure a))
        (fun ω ↦ ((∏ i ∈ s, f i (pnatCoord i ω) : ℝ) : EReal)) =
      ∏ i ∈ s, extendedIntegral (Measure.infinitePi (fun _ : ℕ+ ↦ twoPointSymmMeasure a))
        (fun ω ↦ (f i (pnatCoord i ω) : EReal)) := by
  let μ := Measure.infinitePi (fun _ : ℕ+ ↦ twoPointSymmMeasure a)
  have hint_prod : Integrable (fun ω ↦ ∏ i ∈ s, f i (pnatCoord i ω)) μ := by
    have hmeas : Measurable (fun ω : ℕ+ → ℝ ↦ ∏ i ∈ s, f i (pnatCoord i ω)) :=
      Finset.measurable_prod s fun i hi ↦
        (hf i hi).continuous.measurable.comp (measurable_pi_apply i)
    choose C _ hbdd _ using fun i : s ↦ isPengBoundedLip_iff.mp (hf i.val i.property)
    refine (integrable_const (∏ i : s, C i)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.prod_coe_sort s fun i ↦ |f i (pnatCoord i ω)|]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hbdd i (pnatCoord i.val ω)
  rw [extendedIntegral_coe_of_integrable hint_prod]
  have hind : iIndepFun (fun (i : s) (ω : ℕ+ → ℝ) ↦ ω i.val) μ :=
    (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id).precomp Subtype.val_injective
  have hfactor : ∫ ω, (∏ i ∈ s, f i (pnatCoord i ω)) ∂μ = ∏ i ∈ s, ∫ ω, f i (pnatCoord i ω) ∂μ := by
    have h1 : (fun ω : ℕ+ → ℝ ↦ ∏ i ∈ s, f i (pnatCoord i ω)) =
        fun ω ↦ ∏ i : s, f i.val (ω i.val) := by
      ext ω; exact (Finset.prod_coe_sort s (fun i ↦ f i (ω i))).symm
    rw [h1, hind.integral_fun_prod_comp (fun i ↦ (measurable_pi_apply i.val).aemeasurable)
      (fun i ↦ (hf i.val i.property).continuous.aestronglyMeasurable),
      Finset.prod_coe_sort s (fun i ↦ ∫ ω, f i (ω i) ∂μ)]; rfl
  rw [hfactor, ereal_coe_prod]
  exact Finset.prod_congr rfl fun i hi ↦
    (extendedIntegral_coe_of_integrable
      (integrable_comp_pnatCoord_infinitePi a i (hf i hi).measurable)).symm

/-- Under `infinitePiSymmetricCredal`, the coordinate process `pnatCoord` satisfies `IsENDWith`
with constant `K = 1`. -/
theorem isENDWith_pnatCoord_infinitePiSymmetricCredal :
    IsENDWith (credalPengUpperExpectation infinitePiSymmetricCredal) pnatCoord 1 := by
  have hprod : ∀ (s : Finset ℕ+) (f : ℕ+ → ℝ → ℝ),
      (∀ i ∈ s, IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x)) →
      credalPengUpperExpectation infinitePiSymmetricCredal (fun ω ↦ ∏ i ∈ s, f i (pnatCoord i ω)) ≤
        (1 : EReal) * ∏ i ∈ s,
          credalPengUpperExpectation infinitePiSymmetricCredal (fun ω ↦ f i (pnatCoord i ω)) := by
    intro s f hf
    rw [one_mul, credalPengUpperExpectation_apply, credalExtendedUpperExpectation_apply]
    refine iSup₂_le fun P hP ↦ ?_
    have hP_eq : extendedIntegral P (fun ω ↦ ((∏ i ∈ s, f i (pnatCoord i ω) : ℝ) : EReal)) =
        ∏ i ∈ s, extendedIntegral P (fun ω ↦ (f i (pnatCoord i ω) : EReal)) := by
      rcases mem_infinitePiSymmetricCredal_iff.mp hP with rfl | rfl
      · exact extendedIntegral_infinitePi_prod 1 s f fun i hi ↦ (hf i hi).1
      · exact extendedIntegral_infinitePi_prod 2 s f fun i hi ↦ (hf i hi).1
    rw [hP_eq]
    refine ereal_prod_le_prod s (fun i hi ↦ ?_) (fun i _ ↦ ?_)
    · rw [extendedIntegral_of_nonneg fun ω ↦ EReal.coe_nonneg.mpr ((hf i hi).2 (pnatCoord i ω))]
      exact EReal.coe_ennreal_nonneg _
    · rw [credalPengUpperExpectation_apply, credalExtendedUpperExpectation_apply]
      exact le_iSup₂ (f := fun Q _ ↦ extendedIntegral Q (fun ω ↦ (f i (pnatCoord i ω) : EReal)))
        P hP
  exact ⟨⟨le_rfl, fun s f hf ↦ hprod s f fun i hi ↦ ⟨(hf i hi).1, (hf i hi).2.1⟩⟩,
    ⟨le_rfl, fun s f hf ↦ hprod s f fun i hi ↦ ⟨(hf i hi).1, (hf i hi).2.1⟩⟩⟩

/-- All coordinates `pnatCoord m` and `pnatCoord n` are identically distributed in Peng's sense
under `credalPengUpperExpectation infinitePiSymmetricCredal`. -/
theorem hasPengSameDist_pnatCoord_infinitePiSymmetricCredal (m n : ℕ+) :
    HasPengSameDist (credalPengUpperExpectation infinitePiSymmetricCredal) (pnatCoord m)
      (credalPengUpperExpectation infinitePiSymmetricCredal) (pnatCoord n) := by
  refine hasPengSameDist_credalPengUpperExpectation_of_image_map_eq
    (measurable_pi_apply m) (measurable_pi_apply n) ?_
  ext Q; simp only [Set.mem_image, mem_infinitePiSymmetricCredal_iff]; constructor
  · rintro ⟨P, rfl | rfl, rfl⟩
    · exact ⟨_, Or.inl rfl, by rw [infinitePi_symm_map_eval 1 n, infinitePi_symm_map_eval 1 m]⟩
    · exact ⟨_, Or.inr rfl, by rw [infinitePi_symm_map_eval 2 n, infinitePi_symm_map_eval 2 m]⟩
  · rintro ⟨P, rfl | rfl, rfl⟩
    · exact ⟨_, Or.inl rfl, by rw [infinitePi_symm_map_eval 1 m, infinitePi_symm_map_eval 1 n]⟩
    · exact ⟨_, Or.inr rfl, by rw [infinitePi_symm_map_eval 2 m, infinitePi_symm_map_eval 2 n]⟩

private lemma credal_infinitePi_eval (n : ℕ+) {g : ℝ → ℝ} (hg : Measurable g) :
    credalPengUpperExpectation infinitePiSymmetricCredal (fun ω ↦ g (pnatCoord n ω)) =
      ((max ((1 / 2 : ℝ) * g (-1) + (1 / 2 : ℝ) * g 1)
        ((1 / 2 : ℝ) * g (-2) + (1 / 2 : ℝ) * g 2) : ℝ) : EReal) := by
  have hQ : ∀ a : ℝ, extendedIntegral (Measure.infinitePi (fun _ : ℕ+ ↦ twoPointSymmMeasure a))
      (fun ω ↦ (g (pnatCoord n ω) : EReal)) =
      (((1 / 2 : ℝ) * g (-a) + (1 / 2 : ℝ) * g a : ℝ) : EReal) := fun a ↦ by
    rw [extendedIntegral_coe_of_integrable (integrable_comp_pnatCoord_infinitePi a n hg),
      integral_comp_pnatCoord_infinitePi a n hg]
  rw [credalPengUpperExpectation_apply, credalExtendedUpperExpectation_apply]
  apply le_antisymm
  · refine iSup₂_le fun P hP ↦ ?_
    rcases mem_infinitePiSymmetricCredal_iff.mp hP with rfl | rfl
    · rw [hQ 1, EReal.coe_le_coe_iff]; exact le_max_left _ _
    · rw [hQ 2, EReal.coe_le_coe_iff]; exact le_max_right _ _
  · rcases le_total ((1 / 2 : ℝ) * g (-1) + (1 / 2 : ℝ) * g 1)
      ((1 / 2 : ℝ) * g (-2) + (1 / 2 : ℝ) * g 2) with hle | hle
    · rw [max_eq_right hle, ← hQ 2]
      exact le_iSup₂ (f := fun Q _ ↦ extendedIntegral Q (fun ω ↦ (g (pnatCoord n ω) : EReal)))
        _ (mem_infinitePiSymmetricCredal_iff.mpr (Or.inr rfl))
    · rw [max_eq_left hle, ← hQ 1]
      exact le_iSup₂ (f := fun Q _ ↦ extendedIntegral Q (fun ω ↦ (g (pnatCoord n ω) : EReal)))
        _ (mem_infinitePiSymmetricCredal_iff.mpr (Or.inl rfl))

/-- Every coordinate `pnatCoord n` has upper expectation `0` under `infinitePiSymmetricCredal`. -/
theorem credalPengUpperExpectation_pnatCoord_infinitePiSymmetricCredal (n : ℕ+) :
    credalPengUpperExpectation infinitePiSymmetricCredal (pnatCoord n) = 0 := by
  simpa using credal_infinitePi_eval n (g := id) measurable_id

/-- Every coordinate `pnatCoord n` has lower expectation `0` under `infinitePiSymmetricCredal`. -/
theorem pengLowerExpectation_pnatCoord_infinitePiSymmetricCredal (n : ℕ+) :
    pengLowerExpectation (credalPengUpperExpectation infinitePiSymmetricCredal)
      (pnatCoord n) = 0 := by
  have heq : -(pnatCoord n) = fun ω ↦ -(pnatCoord n ω) := by ext ω; rfl
  rw [pengLowerExpectation_apply, heq, credal_infinitePi_eval n (g := fun x ↦ -x) measurable_neg]
  norm_num

/-- Every squared coordinate `ω ↦ pnatCoord n ω ^ 2` has lower expectation `1` under
`infinitePiSymmetricCredal`. -/
theorem pengLowerExpectation_pnatCoord_sq_infinitePiSymmetricCredal (n : ℕ+) :
    pengLowerExpectation (credalPengUpperExpectation infinitePiSymmetricCredal)
      (fun ω ↦ pnatCoord n ω ^ 2) = 1 := by
  have heq : -(fun ω ↦ pnatCoord n ω ^ 2) = fun ω ↦ -(pnatCoord n ω ^ 2) := by ext ω; rfl
  rw [pengLowerExpectation_apply, heq,
    credal_infinitePi_eval n (g := fun x ↦ -(x ^ 2)) (measurable_id.pow_const 2).neg]; norm_num

/-- Every squared coordinate `ω ↦ pnatCoord n ω ^ 2` has upper expectation `4` under
`infinitePiSymmetricCredal`. -/
theorem credalPengUpperExpectation_pnatCoord_sq_infinitePiSymmetricCredal (n : ℕ+) :
    credalPengUpperExpectation infinitePiSymmetricCredal (fun ω ↦ pnatCoord n ω ^ 2) = 4 := by
  rw [credal_infinitePi_eval n (g := fun x ↦ x ^ 2) (measurable_id.pow_const 2)]; norm_num; rfl

/-- **Infinite-product credal END witness (`K = 1`)**: on `ℕ+ → ℝ`, there exists a Peng
sublinear expectation space `(𝓗, Eh)` and identically distributed observables
`X : ℕ+ → (ℕ+ → ℝ) → ℝ` with `X n ∈ 𝓗`, `IsENDWith Eh X 1`,
`HasPengSameDist Eh (X m) Eh (X n)`, mean certainty
`Eh (X n) = 0 = pengLowerExpectation Eh (X n)`, and strict second-moment Knightian ambiguity
`pengLowerExpectation Eh (X n ^ 2) = 1 < 4 = Eh (X n ^ 2)`. -/
theorem exists_isENDWith_infinitePi_credal :
    ∃ (𝓗 : Set ((ℕ+ → ℝ) → ℝ)) (Eh : ((ℕ+ → ℝ) → ℝ) → EReal) (X : ℕ+ → (ℕ+ → ℝ) → ℝ),
      IsPengSublinearExpectation 𝓗 Eh ∧ (∀ n, X n ∈ 𝓗) ∧ IsENDWith Eh X 1 ∧
        (∀ m n, HasPengSameDist Eh (X m) Eh (X n)) ∧
        (∀ n, Eh (X n) = 0 ∧ pengLowerExpectation Eh (X n) = 0) ∧
        (∀ n, pengLowerExpectation Eh (fun ω ↦ X n ω ^ 2) = 1 ∧
          Eh (fun ω ↦ X n ω ^ 2) = 4) :=
  ⟨credalMomentPengDomain infinitePiSymmetricCredal,
    credalPengUpperExpectation infinitePiSymmetricCredal, pnatCoord,
    isPengSublinearExpectation_infinitePiSymmetricCredal,
    pnatCoord_mem_credalMomentPengDomain_infinitePiSymmetricCredal,
    isENDWith_pnatCoord_infinitePiSymmetricCredal,
    hasPengSameDist_pnatCoord_infinitePiSymmetricCredal,
    fun n ↦ ⟨credalPengUpperExpectation_pnatCoord_infinitePiSymmetricCredal n,
      pengLowerExpectation_pnatCoord_infinitePiSymmetricCredal n⟩,
    fun n ↦ ⟨pengLowerExpectation_pnatCoord_sq_infinitePiSymmetricCredal n,
      credalPengUpperExpectation_pnatCoord_sq_infinitePiSymmetricCredal n⟩⟩

/-- Fair Bernoulli probability measure `(1/2) • δ_false + (1/2) • δ_true` on `Bool`. -/
noncomputable def boolFairMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

/-- Definitional unfolding of `boolFairMeasure`. -/
theorem boolFairMeasure_def : boolFairMeasure =
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true := by rfl

/-- `boolFairMeasure` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_boolFairMeasure : IsProbabilityMeasure boolFairMeasure := by
  refine ⟨?_⟩
  simp only [boolFairMeasure_def, add_apply, smul_apply, smul_eq_mul, measure_univ,
    mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma integral_boolFairMeasure (g : Bool → ℝ) :
    ∫ b, g b ∂boolFairMeasure = (1 / 2 : ℝ) * g false + (1 / 2 : ℝ) * g true := by
  have h1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [boolFairMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]; simp [smul_eq_mul]

private lemma credal_boolFair_eval (g : Bool → ℝ) :
    credalPengUpperExpectation ({boolFairMeasure} : Set (Measure Bool)) g =
      (((1 / 2 : ℝ) * g false + (1 / 2 : ℝ) * g true : ℝ) : EReal) := by
  have hg : g ∈ boundedMeasurablePengDomain Bool :=
    mem_boundedMeasurablePengDomain_iff.mpr ⟨measurable_of_finite g, max |g false| |g true|,
      fun b ↦ by cases b <;> [exact le_max_left _ _; exact le_max_right _ _]⟩
  rw [credalPengUpperExpectation_eq_upperExpectation_of_bounded (Set.singleton_nonempty _)
    (fun _ hQ ↦ by rcases Set.mem_singleton_iff.mp hQ with rfl; infer_instance) hg,
    upperExpectation_singleton, integral_boolFairMeasure]

private lemma isPengSublinearExpectation_boolFair :
    IsPengSublinearExpectation (boundedMeasurablePengDomain Bool)
      (credalPengUpperExpectation ({boolFairMeasure} : Set (Measure Bool))) :=
  isPengSublinearExpectation_boundedMeasurablePengDomain (Set.singleton_nonempty _)
    fun _ hP ↦ by rcases Set.mem_singleton_iff.mp hP with rfl; infer_instance

/-- Symmetric `±1` Rademacher observable on `Bool` (`false ↦ -1`, `true ↦ 1`). -/
def boolRademacher (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional unfolding of `boolRademacher`. -/
theorem boolRademacher_def : boolRademacher = fun b : Bool ↦ if b then (1 : ℝ) else -1 := by rfl

/-- Pointwise evaluation of `boolRademacher b`. -/
@[simp, grind =] theorem boolRademacher_apply (b : Bool) :
    boolRademacher b = if b then 1 else -1 := by rfl

private lemma unitRamp_boundedLip_mono :
    IsPengBoundedLip (fun x : ℝ ↦ max 0 (min 1 x)) ∧
      (∀ x : ℝ, 0 ≤ max 0 (min 1 x)) ∧ Monotone (fun x : ℝ ↦ max 0 (min 1 x)) := by
  refine ⟨isPengBoundedLip_iff.mpr ⟨1, zero_lt_one, fun x ↦ ?_, fun x y ↦ ?_⟩,
    fun _ ↦ le_max_left 0 _, fun _ _ hxy ↦ max_le_max le_rfl (min_le_min le_rfl hxy)⟩
  · rw [abs_of_nonneg (le_max_left 0 _)]; exact max_le zero_le_one (min_le_left 1 x)
  · rw [Real.norm_eq_abs, one_mul]
    have h1 : |min 1 x - min 1 y| ≤ |x - y| := by
      rw [min_def, min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    have h2 : |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |min 1 x - min 1 y| := by
      rw [max_def, max_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (min 1 x - min 1 y), neg_le_abs (min 1 x - min 1 y)]
    exact h2.trans h1

private lemma unitRamp_boolRademacher (b : Bool) :
    max 0 (min 1 (boolRademacher b)) = if b then (1 : ℝ) else 0 := by
  cases b <;> simp [boolRademacher_apply]

private lemma credal_boolFair_unitRamp_rademacher :
    credalPengUpperExpectation ({boolFairMeasure} : Set (Measure Bool))
      (fun b ↦ max 0 (min 1 (boolRademacher b))) = ((1 / 2 : ℝ) : EReal) := by
  simp_rw [unitRamp_boolRademacher]; rw [credal_boolFair_eval]; norm_num

private lemma finset_prod_pnat_split {α : Type*} [CommMonoid α] (s : Finset ℕ+) (u : ℕ+ → α) :
    ∏ i ∈ s, u i = (if (1 : ℕ+) ∈ s then u 1 else 1) *
      ((if (2 : ℕ+) ∈ s then u 2 else 1) * ∏ i ∈ (s.erase 1).erase 2, u i) := by
  have h12 : (1 : ℕ+) ≠ 2 := by decide
  by_cases h1 : (1 : ℕ+) ∈ s <;> by_cases h2 : (2 : ℕ+) ∈ s
  · rw [ite_eq_left h1, ite_eq_left h2, ← Finset.mul_prod_erase s u h1,
      ← Finset.mul_prod_erase (s.erase 1) u (Finset.mem_erase.mpr ⟨h12.symm, h2⟩)]
  · rw [ite_eq_left h1, ite_eq_right h2, one_mul, Finset.erase_eq_of_notMem
      fun h ↦ h2 (Finset.mem_of_mem_erase h), ← Finset.mul_prod_erase s u h1]
  · rw [ite_eq_right h1, ite_eq_left h2, one_mul, Finset.erase_eq_of_notMem h1,
      ← Finset.mul_prod_erase s u h2]
  · rw [ite_eq_right h1, ite_eq_right h2, one_mul, one_mul, Finset.erase_eq_of_notMem h1,
      Finset.erase_eq_of_notMem h2]

private lemma boolRademacher_one_two_END_bound (s : Finset ℕ+) (f : ℕ+ → ℝ → ℝ)
    (hf_nn : ∀ i ∈ s, ∀ x, 0 ≤ f i x) :
    credalPengUpperExpectation ({boolFairMeasure} : Set (Measure Bool))
        (fun b ↦ ∏ i ∈ s, f i (if i = 1 ∨ i = 2 then boolRademacher b else 0)) ≤
      (2 : EReal) * ∏ i ∈ s, credalPengUpperExpectation ({boolFairMeasure} : Set (Measure Bool))
        (fun b ↦ f i (if i = 1 ∨ i = 2 then boolRademacher b else 0)) := by
  let X : ℕ+ → Bool → ℝ := fun n b ↦ if n = 1 ∨ n = 2 then boolRademacher b else 0
  let g₁ : ℝ → ℝ := if (1 : ℕ+) ∈ s then f 1 else fun _ ↦ 1
  let g₂ : ℝ → ℝ := if (2 : ℕ+) ∈ s then f 2 else fun _ ↦ 1
  let C : ℝ := ∏ i ∈ (s.erase 1).erase 2, f i 0
  have ht_ne : ∀ i ∈ (s.erase 1).erase 2, i ≠ 1 ∧ i ≠ 2 := fun i hi ↦ by
    simp only [Finset.mem_erase] at hi; exact ⟨hi.2.1, hi.1⟩
  have hprod_b : ∀ b : Bool,
      ∏ i ∈ s, f i (X i b) = g₁ (boolRademacher b) * (g₂ (boolRademacher b) * C) := fun b ↦ by
    rw [finset_prod_pnat_split s fun i ↦ f i (X i b),
      show (if (1 : ℕ+) ∈ s then f 1 (X 1 b) else 1) = g₁ (boolRademacher b) by
        dsimp only [g₁]; split_ifs <;> simp [X],
      show (if (2 : ℕ+) ∈ s then f 2 (X 2 b) else 1) = g₂ (boolRademacher b) by
        dsimp only [g₂]; split_ifs <;> simp [X],
      show ∏ i ∈ (s.erase 1).erase 2, f i (X i b) = C from
        Finset.prod_congr rfl fun i hi ↦ by have h := ht_ne i hi; simp [X, h.1, h.2]]
  have hEh_g : ∀ k : ℕ+, (k = 1 ∨ k = 2) → ∀ g : ℝ → ℝ, (g = if k ∈ s then f k else fun _ ↦ 1) →
      (if k ∈ s then credalPengUpperExpectation ({boolFairMeasure} : Set (Measure Bool))
        (fun b ↦ f k (X k b)) else 1) =
        (((1 / 2 : ℝ) * g (-1) + (1 / 2 : ℝ) * g 1 : ℝ) : EReal) := fun k hk g hg ↦ by
    subst hg; split_ifs with hks
    · rw [show (fun b ↦ f k (X k b)) = fun b ↦ f k (boolRademacher b) by ext b; simp [X, hk],
        credal_boolFair_eval]; simp [boolRademacher_apply]
    · norm_num
  have hEh_t : ∏ i ∈ (s.erase 1).erase 2,
      credalPengUpperExpectation ({boolFairMeasure} : Set (Measure Bool)) (fun b ↦ f i (X i b)) =
      (C : EReal) := by
    dsimp only [C]; rw [ereal_coe_prod]; refine Finset.prod_congr rfl fun i hi ↦ ?_
    have h := ht_ne i hi
    rw [show (fun b ↦ f i (X i b)) = fun _ ↦ f i 0 by ext b; simp [X, h.1, h.2],
      credal_boolFair_eval]; congr 1; ring
  have hg₁_nn : ∀ x, 0 ≤ g₁ x := fun x ↦ by
    dsimp only [g₁]; split_ifs with h1 <;> [exact hf_nn 1 h1 x; exact zero_le_one]
  have hg₂_nn : ∀ x, 0 ≤ g₂ x := fun x ↦ by
    dsimp only [g₂]; split_ifs with h2 <;> [exact hf_nn 2 h2 x; exact zero_le_one]
  have hC : 0 ≤ C := Finset.prod_nonneg fun i hi ↦
    hf_nn i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)) 0
  simp_rw [show (fun b ↦ ∏ i ∈ s, f i (if i = 1 ∨ i = 2 then boolRademacher b else 0)) =
    fun b ↦ ∏ i ∈ s, f i (X i b) from rfl, hprod_b]
  rw [credal_boolFair_eval, finset_prod_pnat_split s fun i ↦
    credalPengUpperExpectation ({boolFairMeasure} : Set (Measure Bool)) (fun b ↦ f i (X i b)),
    hEh_g 1 (Or.inl rfl) g₁ rfl, hEh_g 2 (Or.inr rfl) g₂ rfl, hEh_t,
    show (2 : EReal) = ((2 : ℝ) : EReal) from rfl,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  simp only [boolRademacher_apply, Bool.false_eq_true, ↓reduceIte]
  nlinarith [mul_nonneg (hg₁_nn (-1)) (hg₂_nn 1), mul_nonneg (hg₁_nn 1) (hg₂_nn (-1))]

/-- **`K = 2` END sharpness witness on `Bool`**: setting `X 1 = X 2 = boolRademacher` and
`X k = 0` for `k ≥ 3` under `boolFairMeasure` satisfies `IsENDWith Eh X 2` while failing
`IsUpperENDWith Eh X 1`. -/
theorem exists_isENDWith_two_not_isUpperENDWith_one :
    ∃ (𝓗 : Set (Bool → ℝ)) (Eh : (Bool → ℝ) → EReal) (X : ℕ+ → Bool → ℝ),
      IsPengSublinearExpectation 𝓗 Eh ∧ (∀ n, X n ∈ 𝓗) ∧
        IsENDWith Eh X 2 ∧ ¬ IsUpperENDWith Eh X 1 := by
  let Eh := credalPengUpperExpectation ({boolFairMeasure} : Set (Measure Bool))
  let X : ℕ+ → Bool → ℝ := fun n b ↦ if n = 1 ∨ n = 2 then boolRademacher b else 0
  have hXmem : ∀ n, X n ∈ boundedMeasurablePengDomain Bool := fun n ↦
    mem_boundedMeasurablePengDomain_iff.mpr ⟨measurable_of_finite _, 1, fun b ↦ by
      by_cases hn : n = 1 ∨ n = 2 <;>
        [cases b <;> simp [X, hn, boolRademacher_apply]; simp [X, hn]]⟩
  have hEND : IsENDWith Eh X 2 :=
    ⟨⟨by norm_num, fun s f hf ↦ boolRademacher_one_two_END_bound s f fun i hi ↦ (hf i hi).2.1⟩,
      ⟨by norm_num, fun s f hf ↦ boolRademacher_one_two_END_bound s f fun i hi ↦ (hf i hi).2.1⟩⟩
  refine ⟨boundedMeasurablePengDomain Bool, Eh, X,
    isPengSublinearExpectation_boolFair, hXmem, hEND, fun hU1 ↦ ?_⟩
  let g : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hcontra := hU1.2 ({1, 2} : Finset ℕ+) (fun _ ↦ g) fun _ _ ↦ unitRamp_boundedLip_mono
  have h12 : (1 : ℕ+) ≠ 2 := by decide
  have hlhs : Eh (fun b ↦ ∏ i ∈ ({1, 2} : Finset ℕ+), g (X i b)) = ((1 / 2 : ℝ) : EReal) := by
    rw [show (fun b ↦ ∏ i ∈ ({1, 2} : Finset ℕ+), g (X i b)) =
        fun b ↦ max 0 (min 1 (boolRademacher b)) by
      ext b; rw [Finset.prod_pair h12]; cases b <;> simp [X, g, boolRademacher_apply],
      show Eh = credalPengUpperExpectation {boolFairMeasure} from rfl,
      credal_boolFair_unitRamp_rademacher]
  have hE12 : ∀ k ∈ ({1, 2} : Finset ℕ+), Eh (fun b ↦ g (X k b)) = ((1 / 2 : ℝ) : EReal) :=
    fun k hk ↦ by
    have hkn : k = 1 ∨ k = 2 := by simpa using hk
    rw [show (fun b ↦ g (X k b)) = fun b ↦ max 0 (min 1 (boolRademacher b)) by
      ext b; simp [X, g, hkn], show Eh = credalPengUpperExpectation {boolFairMeasure} from rfl,
      credal_boolFair_unitRamp_rademacher]
  rw [hlhs, Finset.prod_pair h12, hE12 1 (by simp), hE12 2 (by simp),
    ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hcontra; norm_num at hcontra

/-- **Positive-correlation counterexample on `Bool`**: the constant sequence `X n := boolRademacher`
under `boolFairMeasure` fails `IsUpperENDWith Eh X K` for every `K : ℝ`. -/
theorem exists_not_isUpperENDWith :
    ∃ (𝓗 : Set (Bool → ℝ)) (Eh : (Bool → ℝ) → EReal) (X : ℕ+ → Bool → ℝ),
      IsPengSublinearExpectation 𝓗 Eh ∧ (∀ n, X n ∈ 𝓗) ∧
        ∀ K : ℝ, ¬ IsUpperENDWith Eh X K := by
  let Eh := credalPengUpperExpectation ({boolFairMeasure} : Set (Measure Bool))
  let X : ℕ+ → Bool → ℝ := fun _ b ↦ boolRademacher b
  have hXmem : ∀ n, X n ∈ boundedMeasurablePengDomain Bool := fun _ ↦
    mem_boundedMeasurablePengDomain_iff.mpr
      ⟨measurable_of_finite _, 1, fun b ↦ by cases b <;> simp [X, boolRademacher_apply]⟩
  refine ⟨boundedMeasurablePengDomain Bool, Eh, X,
    isPengSublinearExpectation_boolFair, hXmem, fun K hU ↦ ?_⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt K one_lt_two
  let n : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
  let s : Finset ℕ+ := Finset.Icc (1 : ℕ+) n
  let g : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hcontra := hU.2 s (fun _ ↦ g) fun _ _ ↦ unitRamp_boundedLip_mono
  have hlhs : Eh (fun b ↦ ∏ i ∈ s, g (X i b)) = ((1 / 2 : ℝ) : EReal) := by
    have hprod : (fun b ↦ ∏ i ∈ s, g (X i b)) = fun b ↦ max 0 (min 1 (boolRademacher b)) := by
      ext b; cases b
      · rw [Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, one_le⟩)
          (by simp [X, g, boolRademacher_apply]), unitRamp_boolRademacher]; simp
      · rw [Finset.prod_eq_one (fun i _ ↦ by simp [X, g, boolRademacher_apply]),
          unitRamp_boolRademacher]; simp
    dsimp only [Eh]; rw [hprod, credal_boolFair_unitRamp_rademacher]
  have hcoe_pow : ∀ k : ℕ, (((1 / 2 : ℝ) : EReal) ^ k) = (((1 / 2 : ℝ) ^ k : ℝ) : EReal) :=
    fun k ↦ by
    induction k with | zero => simp | succ k ih => rw [pow_succ, pow_succ, ih, EReal.coe_mul]
  have hrhs : ∏ i ∈ s, Eh (fun b ↦ g (X i b)) = (((1 / 2 : ℝ) ^ (m + 1) : ℝ) : EReal) := by
    rw [Finset.prod_congr rfl fun _ _ ↦ credal_boolFair_unitRamp_rademacher, Finset.prod_const,
      PNat.card_Icc, show (n : ℕ) + 1 - (1 : ℕ+) = m + 1 by simp [n], hcoe_pow]
  rw [hlhs, hrhs, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hcontra
  have h2pow : (2 : ℝ) ^ m ≤ K := by
    have hmul := mul_le_mul_of_nonneg_right hcontra (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1)).le
    have h1 : (1 / 2 : ℝ) * (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m := by rw [pow_succ]; ring
    have h2 : (K * (1 / 2 : ℝ) ^ (m + 1)) * (2 : ℝ) ^ (m + 1) = K := by
      rw [mul_assoc, ← mul_pow]; norm_num
    linarith
  linarith

end ENDWitnesses

end ProbabilityTheory
