module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Vector Quantization Distortion, Optimal Codebooks, and Zador Integrability

Foundational definitions and analytic tools for `L^r` vector quantization on measurable spaces,
finite-dimensional normed spaces, and inner product spaces:

1. Extended `[0, ∞]`-valued quantization distortion `quantizationDistortion`, quantization error
   `quantizationError`, and optimal `n`-point quantization distortion/error
   (`optQuantizationDistortion`, `optQuantizationError`) over an admissible codebook set `S`,
   together with real-valued projections and Bochner integral bridges under integrability.
   Using Lebesgue `lintegral` (`∫⁻`) avoids any integrability side-conditions or zero-defaulting on
   heavy-tailed distributions.
2. Monotonicity in codebook size and set inclusion, cost scaling, pushforward under measurable
   maps and equivalences, and support restriction to closed convex sets (via Hilbert projection)
   and closures (via dominated convergence).
3. Positive-definite seminorm equivalence on finite-dimensional real normed spaces and affine
   scaling laws for Euclidean `edist`.
4. Zador's `L^{d/(d+r)}` integrability lemma for the Radon-Nikodym derivative `P.rnDeriv μ`
   with respect to an additive Haar measure `μ` under a finite `(r + δ)`-th moment.

## Main declarations

- `InformationTheory.quantizationDistortion`, `InformationTheory.quantizationError`,
  `InformationTheory.optQuantizationDistortion`, `InformationTheory.optQuantizationError`
- `InformationTheory.realQuantizationDistortion`, `InformationTheory.realQuantizationError`,
  `InformationTheory.realOptQuantizationDistortion`, `InformationTheory.realOptQuantizationError`
- `InformationTheory.seminormDist`, `InformationTheory.Seminorm.exists_pos_le_norm_le`
- `InformationTheory.optQuantizationDistortion_edist_subset_closedConvex_eq`,
  `InformationTheory.optQuantizationDistortion_edist_closure_eq`,
  `InformationTheory.optQuantizationDistortion_edist_convex_eq`
- `InformationTheory.lintegral_rnDeriv_rpow_lt_top_of_moment`,
  `InformationTheory.integrable_rnDeriv_toReal_rpow_of_moment`

## References

- P. L. Zador, *Asymptotic quantization error of continuous signals and the quantization dimension*,
  IEEE Trans. Inform. Theory **28** (1982), 139–149.
- S. Graf and H. Luschgy, *Foundations of Quantization for Probability Distributions*,
  Lecture Notes in Math. **1730**, Springer, 2000.
* Guillaume Boutoille, Gilles Pagès, *Zador Theorem for optimal quantization with respect to
  Bregman divergences*, arXiv:2604.02354 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Module Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

namespace InformationTheory

section GeneralDistortion

variable {E : Type*} [MeasurableSpace E]

/-- Extended `r`-th power quantization distortion `∫⁻ ξ, (min_{a ∈ Γ} d ξ a) ^ r ∂P` in `ℝ≥0∞`,
returning `⊤` when the codebook `Γ` is empty. -/
def quantizationDistortion (d : E → E → ℝ≥0∞) (P : Measure E) (r : ℝ) (Γ : Finset E) :
    ℝ≥0∞ :=
  if hΓ : Γ.Nonempty then ∫⁻ ξ, (Γ.inf' hΓ fun a ↦ d ξ a) ^ r ∂P else ⊤

/-- Definitional unfolding of `InformationTheory.quantizationDistortion`. -/
theorem quantizationDistortion_def (d : E → E → ℝ≥0∞) (P : Measure E) (r : ℝ) (Γ : Finset E) :
    quantizationDistortion d P r Γ =
      if hΓ : Γ.Nonempty then ∫⁻ ξ, (Γ.inf' hΓ fun a ↦ d ξ a) ^ r ∂P else ⊤ := rfl

@[simp, grind =]
theorem quantizationDistortion_empty (d : E → E → ℝ≥0∞) (P : Measure E) (r : ℝ) :
    quantizationDistortion d P r ∅ = ⊤ :=
  dite_eq_right fun h ↦ absurd h Finset.not_nonempty_empty

theorem quantizationDistortion_of_nonempty (d : E → E → ℝ≥0∞) (P : Measure E) (r : ℝ)
    {Γ : Finset E} (hΓ : Γ.Nonempty) :
    quantizationDistortion d P r Γ = ∫⁻ ξ, (Γ.inf' hΓ fun a ↦ d ξ a) ^ r ∂P :=
  dite_eq_left hΓ

@[simp]
theorem quantizationDistortion_singleton (d : E → E → ℝ≥0∞) (P : Measure E) (r : ℝ) (a : E) :
    quantizationDistortion d P r {a} = ∫⁻ ξ, (d ξ a) ^ r ∂P := by
  simp [quantizationDistortion]

/-- Extended `L^r` quantization error `(quantizationDistortion d P r Γ) ^ (1 / r)` in `ℝ≥0∞`. -/
def quantizationError (d : E → E → ℝ≥0∞) (P : Measure E) (r : ℝ) (Γ : Finset E) : ℝ≥0∞ :=
  (quantizationDistortion d P r Γ) ^ (1 / r)

/-- Definitional unfolding of `InformationTheory.quantizationError`. -/
theorem quantizationError_def (d : E → E → ℝ≥0∞) (P : Measure E) (r : ℝ) (Γ : Finset E) :
    quantizationError d P r Γ = (quantizationDistortion d P r Γ) ^ (1 / r) := rfl

@[simp]
theorem quantizationError_empty (d : E → E → ℝ≥0∞) (P : Measure E) {r : ℝ} (hr : 0 < r) :
    quantizationError d P r ∅ = ⊤ := by
  rw [quantizationError, quantizationDistortion_empty, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr)]

theorem quantizationError_rpow (d : E → E → ℝ≥0∞) (P : Measure E) {r : ℝ} (hr : r ≠ 0)
    (Γ : Finset E) : (quantizationError d P r Γ) ^ r = quantizationDistortion d P r Γ := by
  rw [quantizationError, one_div, ENNReal.rpow_inv_rpow hr]

/-- Extended optimal `n`-point `r`-th power quantization distortion over codebooks `Γ ⊆ S`. -/
def optQuantizationDistortion (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E) (r : ℝ)
    (n : ℕ) : ℝ≥0∞ :=
  ⨅ (Γ : Finset E) (_ : (Γ : Set E) ⊆ S) (_ : Γ.Nonempty) (_ : Γ.card ≤ n),
    quantizationDistortion d P r Γ

/-- Definitional unfolding of `InformationTheory.optQuantizationDistortion`. -/
theorem optQuantizationDistortion_def (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E) (r : ℝ)
    (n : ℕ) :
    optQuantizationDistortion d P S r n =
      ⨅ (Γ : Finset E) (_ : (Γ : Set E) ⊆ S) (_ : Γ.Nonempty) (_ : Γ.card ≤ n),
        quantizationDistortion d P r Γ := rfl

@[simp]
theorem optQuantizationDistortion_zero_card (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E)
    (r : ℝ) : optQuantizationDistortion d P S r 0 = ⊤ := by
  simp only [optQuantizationDistortion, Nat.le_zero, Finset.card_eq_zero, iInf_eq_top]
  intro Γ _ hΓ h0
  exact absurd h0 hΓ.ne_empty

@[simp]
theorem optQuantizationDistortion_empty_set (d : E → E → ℝ≥0∞) (P : Measure E) (r : ℝ)
    (n : ℕ) : optQuantizationDistortion d P ∅ r n = ⊤ := by
  simp only [optQuantizationDistortion, Set.subset_empty_iff, Finset.coe_eq_empty, iInf_eq_top]
  intro Γ hΓ hne
  exact absurd hΓ hne.ne_empty

/-- Extended optimal `n`-point `L^r` quantization error over codebooks `Γ ⊆ S`. -/
def optQuantizationError (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E) (r : ℝ)
    (n : ℕ) : ℝ≥0∞ :=
  (optQuantizationDistortion d P S r n) ^ (1 / r)

/-- Definitional unfolding of `InformationTheory.optQuantizationError`. -/
theorem optQuantizationError_def (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E) (r : ℝ)
    (n : ℕ) :
    optQuantizationError d P S r n = (optQuantizationDistortion d P S r n) ^ (1 / r) := rfl

theorem optQuantizationError_rpow (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E) {r : ℝ}
    (hr : r ≠ 0) (n : ℕ) :
    (optQuantizationError d P S r n) ^ r = optQuantizationDistortion d P S r n := by
  rw [optQuantizationError, one_div, ENNReal.rpow_inv_rpow hr]

theorem optQuantizationError_eq_iInf (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E) {r : ℝ}
    (hr : 0 < r) (n : ℕ) :
    optQuantizationError d P S r n =
      ⨅ (Γ : Finset E) (_ : (Γ : Set E) ⊆ S) (_ : Γ.Nonempty) (_ : Γ.card ≤ n),
        quantizationError d P r Γ := by
  have hr' : 0 < 1 / r := one_div_pos.mpr hr
  simp_rw [optQuantizationError, optQuantizationDistortion, ENNReal.iInf_rpow_of_pos hr',
    quantizationError]

@[simp]
theorem optQuantizationError_zero_card (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E) {r : ℝ}
    (hr : 0 < r) : optQuantizationError d P S r 0 = ⊤ := by
  rw [optQuantizationError, optQuantizationDistortion_zero_card,
    ENNReal.top_rpow_of_pos (one_div_pos.mpr hr)]

@[simp]
theorem optQuantizationError_empty_set (d : E → E → ℝ≥0∞) (P : Measure E) {r : ℝ}
    (hr : 0 < r) (n : ℕ) : optQuantizationError d P ∅ r n = ⊤ := by
  rw [optQuantizationError, optQuantizationDistortion_empty_set,
    ENNReal.top_rpow_of_pos (one_div_pos.mpr hr)]

/-- Real-valued `r`-th power quantization distortion. -/
def realQuantizationDistortion (d : E → E → ℝ≥0∞) (P : Measure E) (r : ℝ) (Γ : Finset E) : ℝ :=
  (quantizationDistortion d P r Γ).toReal

/-- Definitional unfolding of `InformationTheory.realQuantizationDistortion`. -/
theorem realQuantizationDistortion_def (d : E → E → ℝ≥0∞) (P : Measure E) (r : ℝ)
    (Γ : Finset E) :
    realQuantizationDistortion d P r Γ = (quantizationDistortion d P r Γ).toReal := rfl

theorem realQuantizationDistortion_nonneg (d : E → E → ℝ≥0∞) (P : Measure E) (r : ℝ)
    (Γ : Finset E) : 0 ≤ realQuantizationDistortion d P r Γ :=
  ENNReal.toReal_nonneg

/-- Real-valued `L^r` quantization error. -/
def realQuantizationError (d : E → E → ℝ≥0∞) (P : Measure E) (r : ℝ) (Γ : Finset E) : ℝ :=
  (quantizationError d P r Γ).toReal

/-- Definitional unfolding of `InformationTheory.realQuantizationError`. -/
theorem realQuantizationError_def (d : E → E → ℝ≥0∞) (P : Measure E) (r : ℝ) (Γ : Finset E) :
    realQuantizationError d P r Γ = (quantizationError d P r Γ).toReal := rfl

theorem realQuantizationError_nonneg (d : E → E → ℝ≥0∞) (P : Measure E) (r : ℝ) (Γ : Finset E) :
    0 ≤ realQuantizationError d P r Γ :=
  ENNReal.toReal_nonneg

/-- Real-valued optimal `n`-point `r`-th power quantization distortion. -/
def realOptQuantizationDistortion (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E) (r : ℝ)
    (n : ℕ) : ℝ :=
  (optQuantizationDistortion d P S r n).toReal

/-- Definitional unfolding of `InformationTheory.realOptQuantizationDistortion`. -/
theorem realOptQuantizationDistortion_def (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E)
    (r : ℝ) (n : ℕ) :
    realOptQuantizationDistortion d P S r n = (optQuantizationDistortion d P S r n).toReal := rfl

theorem realOptQuantizationDistortion_nonneg (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E)
    (r : ℝ) (n : ℕ) : 0 ≤ realOptQuantizationDistortion d P S r n :=
  ENNReal.toReal_nonneg

/-- Real-valued optimal `n`-point `L^r` quantization error. -/
def realOptQuantizationError (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E) (r : ℝ)
    (n : ℕ) : ℝ :=
  (optQuantizationError d P S r n).toReal

/-- Definitional unfolding of `InformationTheory.realOptQuantizationError`. -/
theorem realOptQuantizationError_def (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E) (r : ℝ)
    (n : ℕ) : realOptQuantizationError d P S r n = (optQuantizationError d P S r n).toReal := rfl

theorem realOptQuantizationError_nonneg (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E) (r : ℝ)
    (n : ℕ) : 0 ≤ realOptQuantizationError d P S r n :=
  ENNReal.toReal_nonneg

private lemma finset_inf'_ofReal {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    s.inf' hs (fun a ↦ ENNReal.ofReal (f a)) = ENNReal.ofReal (s.inf' hs f) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih =>
    rw [Finset.inf'_cons ht, ih, Finset.inf'_cons ht]
    exact (ENNReal.ofReal_min (f a) (t.inf' ht f)).symm

/-- Bridge between extended `quantizationDistortion` and the Bochner integral of
`(min_{a ∈ Γ} c ξ a) ^ r` when the cost is nonnegative and integrable. -/
theorem quantizationDistortion_eq_ofReal_integral {c : E → E → ℝ} (P : Measure E) {r : ℝ}
    (hr : 0 ≤ r) {Γ : Finset E} (hΓ : Γ.Nonempty) (hc : ∀ ξ, ∀ a ∈ Γ, 0 ≤ c ξ a)
    (hint : Integrable (fun ξ ↦ (Γ.inf' hΓ fun a ↦ c ξ a) ^ r) P) :
    quantizationDistortion (fun ξ a ↦ ENNReal.ofReal (c ξ a)) P r Γ =
      ENNReal.ofReal (∫ ξ, (Γ.inf' hΓ fun a ↦ c ξ a) ^ r ∂P) := by
  rw [quantizationDistortion_of_nonempty _ _ _ hΓ]
  have hnn : ∀ ξ, 0 ≤ Γ.inf' hΓ fun a ↦ c ξ a := fun ξ ↦
    (Finset.le_inf' hΓ _) fun a ha ↦ hc ξ a ha
  have hfun : (fun ξ ↦ (Γ.inf' hΓ fun a ↦ ENNReal.ofReal (c ξ a)) ^ r) =
      fun ξ ↦ ENNReal.ofReal ((Γ.inf' hΓ fun a ↦ c ξ a) ^ r) := by
    ext ξ
    rw [finset_inf'_ofReal, ← ENNReal.ofReal_rpow_of_nonneg (hnn ξ) hr]
  rw [hfun, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun ξ ↦ Real.rpow_nonneg (hnn ξ) r)]

/-- Bridge between `realQuantizationDistortion` and the Bochner integral under integrability. -/
theorem realQuantizationDistortion_eq_integral {c : E → E → ℝ} (P : Measure E) {r : ℝ}
    (hr : 0 ≤ r) {Γ : Finset E} (hΓ : Γ.Nonempty) (hc : ∀ ξ, ∀ a ∈ Γ, 0 ≤ c ξ a)
    (hint : Integrable (fun ξ ↦ (Γ.inf' hΓ fun a ↦ c ξ a) ^ r) P) :
    realQuantizationDistortion (fun ξ a ↦ ENNReal.ofReal (c ξ a)) P r Γ =
      ∫ ξ, (Γ.inf' hΓ fun a ↦ c ξ a) ^ r ∂P := by
  have hnn : 0 ≤ ∫ ξ, (Γ.inf' hΓ fun a ↦ c ξ a) ^ r ∂P := integral_nonneg fun ξ ↦
    Real.rpow_nonneg ((Finset.le_inf' hΓ _) fun a ha ↦ hc ξ a ha) r
  rw [realQuantizationDistortion, quantizationDistortion_eq_ofReal_integral P hr hΓ hc hint,
    ENNReal.toReal_ofReal hnn]

/-- Bridge between `realQuantizationError` and `(∫ ξ, (min_{a ∈ Γ} c ξ a) ^ r ∂P) ^ (1 / r)`
under integrability. -/
theorem realQuantizationError_eq_rpow_integral {c : E → E → ℝ} (P : Measure E) {r : ℝ}
    (hr : 0 ≤ r) {Γ : Finset E} (hΓ : Γ.Nonempty) (hc : ∀ ξ, ∀ a ∈ Γ, 0 ≤ c ξ a)
    (hint : Integrable (fun ξ ↦ (Γ.inf' hΓ fun a ↦ c ξ a) ^ r) P) :
    realQuantizationError (fun ξ a ↦ ENNReal.ofReal (c ξ a)) P r Γ =
      (∫ ξ, (Γ.inf' hΓ fun a ↦ c ξ a) ^ r ∂P) ^ (1 / r) := by
  rw [realQuantizationError, quantizationError, ← ENNReal.toReal_rpow,
    ← realQuantizationDistortion_def, realQuantizationDistortion_eq_integral P hr hΓ hc hint]

end GeneralDistortion

section Monotonicity

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

theorem quantizationDistortion_mono_finset (d : E → E → ℝ≥0∞) (P : Measure E) {r : ℝ}
    (hr : 0 ≤ r) {Γ₁ Γ₂ : Finset E} (hΓ₁ : Γ₁.Nonempty) (hsub : Γ₁ ⊆ Γ₂) :
    quantizationDistortion d P r Γ₂ ≤ quantizationDistortion d P r Γ₁ := by
  have hΓ₂ : Γ₂.Nonempty := hΓ₁.mono hsub
  rw [quantizationDistortion_of_nonempty _ _ _ hΓ₁,
    quantizationDistortion_of_nonempty _ _ _ hΓ₂]
  refine lintegral_mono fun ξ ↦ ENNReal.rpow_le_rpow ?_ hr
  exact Finset.inf'_mono (fun a ↦ d ξ a) hsub hΓ₁

theorem quantizationError_mono_finset (d : E → E → ℝ≥0∞) (P : Measure E) {r : ℝ}
    (hr : 0 < r) {Γ₁ Γ₂ : Finset E} (hΓ₁ : Γ₁.Nonempty) (hsub : Γ₁ ⊆ Γ₂) :
    quantizationError d P r Γ₂ ≤ quantizationError d P r Γ₁ :=
  ENNReal.rpow_le_rpow (quantizationDistortion_mono_finset d P hr.le hΓ₁ hsub)
    (one_div_nonneg.mpr hr.le)

theorem optQuantizationDistortion_le_of_subset (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E)
    (r : ℝ) {n : ℕ} {Γ : Finset E} (hΓS : (Γ : Set E) ⊆ S) (hΓne : Γ.Nonempty)
    (hΓcard : Γ.card ≤ n) :
    optQuantizationDistortion d P S r n ≤ quantizationDistortion d P r Γ :=
  iInf₂_le_of_le Γ hΓS (iInf₂_le_of_le hΓne hΓcard le_rfl)

theorem optQuantizationError_le_of_subset (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E)
    {r : ℝ} (hr : 0 < r) {n : ℕ} {Γ : Finset E} (hΓS : (Γ : Set E) ⊆ S) (hΓne : Γ.Nonempty)
    (hΓcard : Γ.card ≤ n) :
    optQuantizationError d P S r n ≤ quantizationError d P r Γ :=
  ENNReal.rpow_le_rpow (optQuantizationDistortion_le_of_subset d P S r hΓS hΓne hΓcard)
    (one_div_nonneg.mpr hr.le)

theorem optQuantizationDistortion_antitone_card (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E)
    (r : ℝ) {n m : ℕ} (hnm : n ≤ m) :
    optQuantizationDistortion d P S r m ≤ optQuantizationDistortion d P S r n := by
  refine iInf₂_mono fun Γ _ ↦ iInf_mono fun _ ↦ ?_
  exact le_iInf fun hle ↦ iInf_le _ (hle.trans hnm)

theorem optQuantizationError_antitone_card (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E)
    {r : ℝ} (hr : 0 ≤ r) {n m : ℕ} (hnm : n ≤ m) :
    optQuantizationError d P S r m ≤ optQuantizationError d P S r n :=
  ENNReal.rpow_le_rpow (optQuantizationDistortion_antitone_card d P S r hnm)
    (one_div_nonneg.mpr hr)

theorem optQuantizationDistortion_antitone_set (d : E → E → ℝ≥0∞) (P : Measure E) (r : ℝ)
    (n : ℕ) {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) :
    optQuantizationDistortion d P S₂ r n ≤ optQuantizationDistortion d P S₁ r n :=
  iInf_mono fun _ ↦ le_iInf fun hΓS ↦ iInf_le _ (hΓS.trans hS)

theorem optQuantizationError_antitone_set (d : E → E → ℝ≥0∞) (P : Measure E) {r : ℝ}
    (hr : 0 ≤ r) (n : ℕ) {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) :
    optQuantizationError d P S₂ r n ≤ optQuantizationError d P S₁ r n :=
  ENNReal.rpow_le_rpow (optQuantizationDistortion_antitone_set d P r n hS)
    (one_div_nonneg.mpr hr)

theorem quantizationDistortion_mono_cost {d₁ d₂ : E → E → ℝ≥0∞}
    (hd : ∀ ξ a, d₁ ξ a ≤ d₂ ξ a) (P : Measure E) {r : ℝ} (hr : 0 ≤ r) (Γ : Finset E) :
    quantizationDistortion d₁ P r Γ ≤ quantizationDistortion d₂ P r Γ := by
  by_cases hΓ : Γ.Nonempty
  · rw [quantizationDistortion_of_nonempty _ _ _ hΓ,
      quantizationDistortion_of_nonempty _ _ _ hΓ]
    refine lintegral_mono fun ξ ↦ ENNReal.rpow_le_rpow ?_ hr
    exact Finset.le_inf' hΓ _ fun a ha ↦ (Finset.inf'_le (fun b ↦ d₁ ξ b) ha).trans (hd ξ a)
  · simp [quantizationDistortion, hΓ]

theorem optQuantizationDistortion_mono_cost {d₁ d₂ : E → E → ℝ≥0∞}
    (hd : ∀ ξ a, d₁ ξ a ≤ d₂ ξ a) (P : Measure E) (S : Set E) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    optQuantizationDistortion d₁ P S r n ≤ optQuantizationDistortion d₂ P S r n :=
  iInf₂_mono fun Γ _ ↦ iInf₂_mono fun _ _ ↦ quantizationDistortion_mono_cost hd P hr Γ

theorem optQuantizationError_mono_cost {d₁ d₂ : E → E → ℝ≥0∞} (hd : ∀ ξ a, d₁ ξ a ≤ d₂ ξ a)
    (P : Measure E) (S : Set E) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    optQuantizationError d₁ P S r n ≤ optQuantizationError d₂ P S r n :=
  ENNReal.rpow_le_rpow (optQuantizationDistortion_mono_cost hd P S hr n)
    (one_div_nonneg.mpr hr)

theorem quantizationDistortion_smul_cost (d : E → E → ℝ≥0∞) (P : Measure E) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) {Γ : Finset E} (hΓ : Γ.Nonempty) :
    quantizationDistortion (fun ξ a ↦ c * d ξ a) P r Γ =
      c ^ r * quantizationDistortion d P r Γ := by
  have _ := hc0
  have hcrtop : c ^ r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr hctop
  rw [quantizationDistortion_of_nonempty _ _ _ hΓ,
    quantizationDistortion_of_nonempty _ _ _ hΓ]
  have hfn : (fun ξ ↦ (Γ.inf' hΓ fun a ↦ c * d ξ a) ^ r) =
      fun ξ ↦ c ^ r * (Γ.inf' hΓ fun a ↦ d ξ a) ^ r := by
    ext ξ
    have hinf : (Γ.inf' hΓ fun a ↦ c * d ξ a) = c * Γ.inf' hΓ fun a ↦ d ξ a := by
      induction hΓ using Finset.Nonempty.cons_induction with
      | singleton a => simp
      | cons a t ha ht ih =>
        rw [Finset.inf'_cons (H := ht) (hb := ha), Finset.inf'_cons (H := ht) (hb := ha), ih,
          mul_min]
    rw [hinf, ENNReal.mul_rpow_of_nonneg _ _ hr]
  rw [hfn]
  exact lintegral_const_mul' (c ^ r) (fun ξ ↦ (Γ.inf' hΓ fun a ↦ d ξ a) ^ r) hcrtop

theorem quantizationError_smul_cost (d : E → E → ℝ≥0∞) (P : Measure E) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) {r : ℝ} (hr : 0 < r) {Γ : Finset E} (hΓ : Γ.Nonempty) :
    quantizationError (fun ξ a ↦ c * d ξ a) P r Γ = c * quantizationError d P r Γ := by
  rw [quantizationError, quantizationDistortion_smul_cost d P hc0 hctop hr.le hΓ,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le), one_div,
    ENNReal.rpow_rpow_inv hr.ne', quantizationError, one_div]

theorem optQuantizationDistortion_smul_cost (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    optQuantizationDistortion (fun ξ a ↦ c * d ξ a) P S r n =
      c ^ r * optQuantizationDistortion d P S r n := by
  have hcr0 : c ^ r ≠ 0 := by simp [hc0, hr]
  have hcrtop : c ^ r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr hctop
  simp only [optQuantizationDistortion]
  rw [ENNReal.mul_iInf_of_ne hcr0 hcrtop]
  refine iInf_congr fun Γ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hcr0 hcrtop]
  refine iInf_congr fun _ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hcr0 hcrtop]
  refine iInf_congr fun hΓne ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hcr0 hcrtop]
  refine iInf_congr fun _ ↦ ?_
  exact quantizationDistortion_smul_cost d P hc0 hctop hr hΓne

theorem optQuantizationError_smul_cost (d : E → E → ℝ≥0∞) (P : Measure E) (S : Set E)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    optQuantizationError (fun ξ a ↦ c * d ξ a) P S r n =
      c * optQuantizationError d P S r n := by
  rw [optQuantizationError, optQuantizationDistortion_smul_cost d P S hc0 hctop hr.le n,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le), one_div,
    ENNReal.rpow_rpow_inv hr.ne', optQuantizationError, one_div]

omit [MeasurableSpace F] in
private lemma measurable_finset_inf' {f : E → F → ℝ≥0∞} (hf : ∀ a, Measurable (fun x ↦ f x a))
    {Γ : Finset F} (hΓ : Γ.Nonempty) :
    Measurable fun x ↦ Γ.inf' hΓ fun a ↦ f x a := by
  induction hΓ using Finset.Nonempty.cons_induction with
  | singleton a =>
    change Measurable fun x ↦ ({a} : Finset F).inf' (Finset.singleton_nonempty a) (fun b ↦ f x b)
    simpa [Finset.inf'_singleton] using hf a
  | cons a t ha ht ih =>
    have hcons : ∀ x : E,
        (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) (fun b ↦ f x b) =
          min (f x a) (t.inf' ht fun b ↦ f x b) := fun x ↦
      Finset.inf'_cons (H := ht) (hb := ha) (f := fun b ↦ f x b)
    simp_rw [hcons]
    exact (hf a).min ih

theorem quantizationDistortion_map (d : F → F → ℝ≥0∞) (P : Measure E) {f : E → F}
    (hf : Measurable f) (hd : ∀ a, Measurable (fun y ↦ d y a)) (r : ℝ) (Γ : Finset F) :
    quantizationDistortion d (P.map f) r Γ =
      if hΓ : Γ.Nonempty then ∫⁻ x, (Γ.inf' hΓ fun b ↦ d (f x) b) ^ r ∂P else ⊤ := by
  by_cases hΓ : Γ.Nonempty
  · rw [quantizationDistortion_of_nonempty _ _ _ hΓ, dite_eq_left hΓ]
    exact lintegral_map ((measurable_finset_inf' hd hΓ).pow_const r) hf
  · simp [quantizationDistortion, hΓ]

theorem quantizationDistortion_map_equiv (d : F → F → ℝ≥0∞) (P : Measure E) (e : E ≃ᵐ F)
    (r : ℝ) (Γ : Finset E) :
    quantizationDistortion d (P.map e) r (Γ.map e.toEquiv.toEmbedding) =
      quantizationDistortion (fun x y ↦ d (e x) (e y)) P r Γ := by
  by_cases hΓ : Γ.Nonempty
  · have hΓ' : (Γ.map e.toEquiv.toEmbedding).Nonempty := hΓ.map (f := e.toEquiv.toEmbedding)
    rw [quantizationDistortion_of_nonempty _ _ _ hΓ',
      quantizationDistortion_of_nonempty _ _ _ hΓ, lintegral_map_equiv]
    refine lintegral_congr fun ξ ↦ ?_
    congr 1
    exact Finset.inf'_map (fun b ↦ d (e ξ) b) hΓ'
  · have hΓ' : ¬ (Γ.map e.toEquiv.toEmbedding).Nonempty := by simpa using hΓ
    simp [quantizationDistortion, hΓ, hΓ']

theorem optQuantizationDistortion_map_equiv (d : F → F → ℝ≥0∞) (P : Measure E) (e : E ≃ᵐ F)
    (S : Set E) (r : ℝ) (n : ℕ) :
    optQuantizationDistortion d (P.map e) (e '' S) r n =
      optQuantizationDistortion (fun x y ↦ d (e x) (e y)) P S r n := by
  apply le_antisymm
  · refine le_iInf fun Γ ↦ le_iInf fun hΓS ↦ le_iInf fun hΓne ↦ le_iInf fun hΓcard ↦ ?_
    have hsub : ((Γ.map e.toEquiv.toEmbedding : Finset F) : Set F) ⊆ e '' S := by
      rw [Finset.coe_map]
      exact Set.image_mono hΓS
    exact (optQuantizationDistortion_le_of_subset d (P.map e) (e '' S) r hsub
      (hΓne.map (f := e.toEquiv.toEmbedding)) (by simpa using hΓcard)).trans_eq
      (quantizationDistortion_map_equiv d P e r Γ)
  · refine le_iInf fun Γ ↦ le_iInf fun hΓS ↦ le_iInf fun hΓne ↦ le_iInf fun hΓcard ↦ ?_
    let Γ₀ : Finset E := Γ.map e.symm.toEquiv.toEmbedding
    have hΓ₀S : (Γ₀ : Set E) ⊆ S := by
      intro x hx
      simp only [Γ₀, Finset.coe_map, Equiv.coe_toEmbedding, MeasurableEquiv.coe_toEquiv,
        Set.mem_image, Finset.mem_coe] at hx
      rcases hx with ⟨y, hy, rfl⟩
      rcases hΓS hy with ⟨x₀, hx₀, rfl⟩
      simpa using hx₀
    have hΓ₀map : Γ₀.map e.toEquiv.toEmbedding = Γ := by
      ext y
      simp [Γ₀]
    calc optQuantizationDistortion (fun x y ↦ d (e x) (e y)) P S r n
      _ ≤ quantizationDistortion (fun x y ↦ d (e x) (e y)) P r Γ₀ :=
        optQuantizationDistortion_le_of_subset _ P S r hΓ₀S
          (hΓne.map (f := e.symm.toEquiv.toEmbedding)) (by simpa [Γ₀] using hΓcard)
      _ = quantizationDistortion d (P.map e) r Γ := by
        rw [← quantizationDistortion_map_equiv d P e r Γ₀, hΓ₀map]

theorem optQuantizationError_map_equiv (d : F → F → ℝ≥0∞) (P : Measure E) (e : E ≃ᵐ F)
    (S : Set E) (r : ℝ) (n : ℕ) :
    optQuantizationError d (P.map e) (e '' S) r n =
      optQuantizationError (fun x y ↦ d (e x) (e y)) P S r n := by
  simp_rw [optQuantizationError, optQuantizationDistortion_map_equiv]

end Monotonicity

section SeminormAndNorm

/-- Extended distance induced by a real seminorm `N` via `ENNReal.ofReal (N (ξ - a))`. -/
def seminormDist {E : Type*} [AddCommGroup E] [SMul ℝ E] (N : Seminorm ℝ E) (ξ a : E) :
    ℝ≥0∞ :=
  ENNReal.ofReal (N (ξ - a))

/-- Definitional unfolding of `InformationTheory.seminormDist`. -/
theorem seminormDist_def {E : Type*} [AddCommGroup E] [SMul ℝ E] (N : Seminorm ℝ E)
    (ξ a : E) : seminormDist N ξ a = ENNReal.ofReal (N (ξ - a)) := rfl

@[simp, grind =]
theorem seminormDist_apply {E : Type*} [AddCommGroup E] [SMul ℝ E] (N : Seminorm ℝ E)
    (ξ a : E) : seminormDist N ξ a = ENNReal.ofReal (N (ξ - a)) := rfl

@[simp]
theorem seminormDist_normSeminorm_eq_edist {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] : seminormDist (normSeminorm ℝ E) = (edist : E → E → ℝ≥0∞) := by
  ext ξ a
  simp [seminormDist, edist_dist, dist_eq_norm]

private lemma seminorm_sum_le {E : Type*} [AddCommGroup E] [SMul ℝ E] (N : Seminorm ℝ E)
    {ι : Type*} (s : Finset ι) (f : ι → E) : N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add N _ _).trans (add_le_add_right ih (N (f a)))

/-- Every real seminorm on a finite-dimensional real normed space is bounded above by a constant
multiple of the ambient norm. -/
theorem Seminorm.exists_le_norm_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (N : Seminorm ℝ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, N x ≤ C * ‖x‖ := by
  let b := Module.finBasis ℝ E
  let L : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := b.equivFunL
  let C : ℝ := ∑ i, ‖L‖ * N (b i)
  refine ⟨C, Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg N _), fun x ↦ ?_⟩
  have hx : x = ∑ i, b.equivFun x i • b i := (b.sum_equivFun x).symm
  calc N x
    _ = N (∑ i, b.equivFun x i • b i) := by conv_lhs => rw [hx]
    _ ≤ ∑ i, N (b.equivFun x i • b i) := seminorm_sum_le N _ _
    _ = ∑ i, |b.equivFun x i| * N (b i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i, (‖L‖ * ‖x‖) * N (b i) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (apply_nonneg N _)
      have hcoord : |b.equivFun x i| ≤ ‖L x‖ := norm_le_pi_norm (L x) i
      exact hcoord.trans (ContinuousLinearMap.le_opNorm L x)
    _ = C * ‖x‖ := by
      simp only [C, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring

/-- Every real seminorm on a finite-dimensional real normed space is continuous. -/
theorem Seminorm.continuous_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (N : Seminorm ℝ E) : Continuous N := by
  obtain ⟨C, hC, hN⟩ := Seminorm.exists_le_norm_of_finiteDimensional N
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun {y} hy ↦ ?_⟩
  have hsub : |N y - N x| ≤ N (y - x) := by
    rw [abs_sub_le_iff]
    constructor
    · have h1 : N y ≤ N (y - x) + N x := by
        simpa [sub_add_cancel] using map_add_le_add N (y - x) x
      linarith
    · have h2 : N x ≤ N (x - y) + N y := by
        simpa [sub_add_cancel] using map_add_le_add N (x - y) y
      rw [← map_neg_eq_map N (y - x), neg_sub]
      linarith
  calc dist (N y) (N x) = |N y - N x| := Real.dist_eq _ _
    _ ≤ N (y - x) := hsub
    _ ≤ C * ‖y - x‖ := hN (y - x)
    _ ≤ (C + 1) * dist y x := by
      rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := by gcongr
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Equivalence between any positive-definite real seminorm and the ambient norm on a
finite-dimensional real normed space. -/
theorem Seminorm.exists_pos_le_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (N : Seminorm ℝ E) (hN : ∀ x : E, N x = 0 → x = 0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x : E, c₁ * ‖x‖ ≤ N x ∧ N x ≤ c₂ * ‖x‖ := by
  obtain ⟨C, _, hNle⟩ := Seminorm.exists_le_norm_of_finiteDimensional N
  by_cases hE : Subsingleton E
  · refine ⟨1, max C 1, zero_lt_one, le_max_right _ _, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0, norm_zero, map_zero, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  · rw [not_subsingleton_iff_nontrivial] at hE
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    have hSne : (Metric.sphere (0 : E) 1).Nonempty :=
      ⟨‖u‖⁻¹ • u, by simp [norm_smul, hu]⟩
    have hcont : ContinuousOn N (Metric.sphere (0 : E) 1) :=
      (Seminorm.continuous_of_finiteDimensional N).continuousOn
    obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hSne hcont
    have hx₀norm : ‖x₀‖ = 1 := by simpa using hx₀
    have hx₀ne : x₀ ≠ 0 := fun h ↦ by simp [h] at hx₀norm
    have hc₁pos : 0 < N x₀ :=
      lt_of_le_of_ne (apply_nonneg N x₀) (fun h ↦ hx₀ne (hN x₀ h.symm))
    have hc₁le : N x₀ ≤ max C (N x₀) := le_max_right _ _
    refine ⟨N x₀, max C (N x₀), hc₁pos, hc₁le, fun x ↦ ⟨?_, ?_⟩⟩
    · by_cases hx : x = 0
      · simp [hx]
      · have hxs : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by simp [norm_smul, hx]
        have hle : N x₀ ≤ N (‖x‖⁻¹ • x) := hmin hxs
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
          at hle
        have hmul : N x₀ * ‖x‖ ≤ (‖x‖⁻¹ * N x) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg x)
        calc N x₀ * ‖x‖
          _ ≤ (‖x‖⁻¹ * N x) * ‖x‖ := hmul
          _ = ‖x‖⁻¹ * ‖x‖ * N x := by ring
          _ = N x := by rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]
    · exact (hNle x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))

theorem quantizationError_seminormDist_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] (N : Seminorm ℝ E)
    (hN : ∀ x : E, N x = 0 → x = 0) (P : Measure E) {r : ℝ} (hr : 0 < r)
    {Γ : Finset E} (hΓ : Γ.Nonempty) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ENNReal.ofReal c₁ * quantizationError edist P r Γ ≤
        quantizationError (seminormDist N) P r Γ ∧
      quantizationError (seminormDist N) P r Γ ≤
        ENNReal.ofReal c₂ * quantizationError edist P r Γ := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := Seminorm.exists_pos_le_norm_le N hN
  refine ⟨c₁, c₂, hc₁, hc₁₂, ?_, ?_⟩
  · have hle : ∀ ξ a : E, ENNReal.ofReal c₁ * edist ξ a ≤ seminormDist N ξ a := by
      intro ξ a
      rw [seminormDist, edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul hc₁.le]
      exact ENNReal.ofReal_le_ofReal (hbd (ξ - a)).1
    calc ENNReal.ofReal c₁ * quantizationError edist P r Γ
      _ = quantizationError (fun ξ a ↦ ENNReal.ofReal c₁ * edist ξ a) P r Γ :=
        (quantizationError_smul_cost edist P (ENNReal.ofReal_pos.mpr hc₁).ne'
          ENNReal.ofReal_ne_top hr hΓ).symm
      _ ≤ quantizationError (seminormDist N) P r Γ :=
        ENNReal.rpow_le_rpow (quantizationDistortion_mono_cost hle P hr.le Γ)
          (one_div_nonneg.mpr hr.le)
  · have hle : ∀ ξ a : E, seminormDist N ξ a ≤ ENNReal.ofReal c₂ * edist ξ a := by
      intro ξ a
      rw [seminormDist, edist_dist, dist_eq_norm,
        ← ENNReal.ofReal_mul (hc₁.le.trans hc₁₂)]
      exact ENNReal.ofReal_le_ofReal (hbd (ξ - a)).2
    calc quantizationError (seminormDist N) P r Γ
      _ ≤ quantizationError (fun ξ a ↦ ENNReal.ofReal c₂ * edist ξ a) P r Γ :=
        ENNReal.rpow_le_rpow (quantizationDistortion_mono_cost hle P hr.le Γ)
          (one_div_nonneg.mpr hr.le)
      _ = ENNReal.ofReal c₂ * quantizationError edist P r Γ :=
        quantizationError_smul_cost edist P
          (ENNReal.ofReal_pos.mpr (hc₁.trans_le hc₁₂)).ne' ENNReal.ofReal_ne_top hr hΓ

theorem optQuantizationError_seminormDist_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] (N : Seminorm ℝ E)
    (hN : ∀ x : E, N x = 0 → x = 0) (P : Measure E) (S : Set E) {r : ℝ} (hr : 0 < r)
    (n : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ENNReal.ofReal c₁ * optQuantizationError edist P S r n ≤
        optQuantizationError (seminormDist N) P S r n ∧
      optQuantizationError (seminormDist N) P S r n ≤
        ENNReal.ofReal c₂ * optQuantizationError edist P S r n := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := Seminorm.exists_pos_le_norm_le N hN
  refine ⟨c₁, c₂, hc₁, hc₁₂, ?_, ?_⟩
  · have hle : ∀ ξ a : E, ENNReal.ofReal c₁ * edist ξ a ≤ seminormDist N ξ a := by
      intro ξ a
      rw [seminormDist, edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul hc₁.le]
      exact ENNReal.ofReal_le_ofReal (hbd (ξ - a)).1
    calc ENNReal.ofReal c₁ * optQuantizationError edist P S r n
      _ = optQuantizationError (fun ξ a ↦ ENNReal.ofReal c₁ * edist ξ a) P S r n :=
        (optQuantizationError_smul_cost edist P S
          (ENNReal.ofReal_pos.mpr hc₁).ne' ENNReal.ofReal_ne_top hr n).symm
      _ ≤ optQuantizationError (seminormDist N) P S r n :=
        optQuantizationError_mono_cost hle P S hr.le n
  · have hle : ∀ ξ a : E, seminormDist N ξ a ≤ ENNReal.ofReal c₂ * edist ξ a := by
      intro ξ a
      rw [seminormDist, edist_dist, dist_eq_norm,
        ← ENNReal.ofReal_mul (hc₁.le.trans hc₁₂)]
      exact ENNReal.ofReal_le_ofReal (hbd (ξ - a)).2
    calc optQuantizationError (seminormDist N) P S r n
      _ ≤ optQuantizationError (fun ξ a ↦ ENNReal.ofReal c₂ * edist ξ a) P S r n :=
        optQuantizationError_mono_cost hle P S hr.le n
      _ = ENNReal.ofReal c₂ * optQuantizationError edist P S r n :=
        optQuantizationError_smul_cost edist P S
          (ENNReal.ofReal_pos.mpr (hc₁.trans_le hc₁₂)).ne' ENNReal.ofReal_ne_top hr n

/-- Affine scaling law for optimal `r`-th power distortion under `x ↦ c • x + b`. -/
theorem optQuantizationDistortion_edist_map_smul_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (P : Measure E) {c : ℝ}
    (hc : c ≠ 0) (b : E) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    optQuantizationDistortion edist (P.map fun x ↦ c • x + b) Set.univ r n =
      ENNReal.ofReal |c| ^ r * optQuantizationDistortion edist P Set.univ r n := by
  let h : E ≃ₜ E := (Homeomorph.smul (Units.mk0 c hc)).trans (Homeomorph.addRight b)
  let e : E ≃ᵐ E := h.toMeasurableEquiv
  have he_img : e '' Set.univ = Set.univ := by simp [Set.image_univ]
  have he_apply : ∀ x : E, e x = c • x + b := fun _ ↦ rfl
  have he_dist : (fun x y : E ↦ edist (e x) (e y)) =
      fun x y : E ↦ ENNReal.ofReal |c| * edist x y := by
    ext x y
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, he_apply, he_apply,
      add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      ENNReal.ofReal_mul (abs_nonneg c)]
  have hmap : P.map (fun x ↦ c • x + b) = P.map e := rfl
  rw [hmap, ← he_img, optQuantizationDistortion_map_equiv edist P e Set.univ r n, he_dist,
    he_img]
  exact optQuantizationDistortion_smul_cost edist P Set.univ
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr hc)).ne' ENNReal.ofReal_ne_top hr n

/-- Affine scaling law for optimal `L^r` quantization error under `x ↦ c • x + b`. -/
theorem optQuantizationError_edist_map_smul_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (P : Measure E) {c : ℝ}
    (hc : c ≠ 0) (b : E) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    optQuantizationError edist (P.map fun x ↦ c • x + b) Set.univ r n =
      ENNReal.ofReal |c| * optQuantizationError edist P Set.univ r n := by
  rw [optQuantizationError, optQuantizationDistortion_edist_map_smul_add P hc b hr.le n,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le), one_div,
    ENNReal.rpow_rpow_inv hr.ne', optQuantizationError, one_div]

end SeminormAndNorm

section ConvexSupport

/-- Metric projection onto a nonempty closed convex subset `C` of a complete inner product space
strictly or weakly reduces Euclidean distance to every point `ξ ∈ C`. -/
theorem exists_proj_closed_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {C : Set E} (hCne : C.Nonempty) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) (a : E) : ∃ v ∈ C, ∀ ξ ∈ C, ‖ξ - v‖ ≤ ‖ξ - a‖ := by
  obtain ⟨v, hvC, hvmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hCne hCclosed.isComplete hCconv a
  have hinner : ∀ ξ ∈ C, ⟪a - v, ξ - v⟫ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hCconv hvC).mp hvmin
  refine ⟨v, hvC, fun ξ hξ ↦ ?_⟩
  refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_
  have hsub : ξ - a = (ξ - v) - (a - v) := by abel
  have hsq : ‖ξ - a‖ ^ 2 = ‖ξ - v‖ ^ 2 - 2 * ⟪ξ - v, a - v⟫ + ‖a - v‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real]
  have hle0 : ⟪ξ - v, a - v⟫ ≤ 0 := by
    rw [real_inner_comm]
    exact hinner ξ hξ
  nlinarith [sq_nonneg ‖a - v‖, sq_nonneg ‖ξ - v‖, sq_nonneg ‖ξ - a‖]

/-- If `P` is supported on a nonempty closed convex set `C` (`P Cᶜ = 0`) in a complete inner
product space, restricting codebooks to `C` does not change optimal quantization distortion. -/
theorem optQuantizationDistortion_edist_subset_closedConvex_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (P : Measure E) {C : Set E}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C) (hP : P Cᶜ = 0)
    {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    optQuantizationDistortion edist P C r n =
      optQuantizationDistortion edist P Set.univ r n := by
  classical
  refine le_antisymm ?_ (optQuantizationDistortion_antitone_set edist P r n (Set.subset_univ C))
  refine le_iInf fun Γ ↦ le_iInf fun _ ↦ le_iInf fun hΓne ↦ le_iInf fun hΓcard ↦ ?_
  let proj : E → E := fun a ↦ Classical.choose (exists_proj_closed_convex hCne hCclosed hCconv a)
  have hproj_mem : ∀ a : E, proj a ∈ C := fun a ↦
    (Classical.choose_spec (exists_proj_closed_convex hCne hCclosed hCconv a)).1
  have hproj_le : ∀ a : E, ∀ ξ ∈ C, ‖ξ - proj a‖ ≤ ‖ξ - a‖ := fun a ↦
    (Classical.choose_spec (exists_proj_closed_convex hCne hCclosed hCconv a)).2
  let Γ' : Finset E := Γ.image proj
  have hΓ'C : (Γ' : Set E) ⊆ C := by
    intro v hv
    simp only [Γ', Finset.coe_image, Set.mem_image, Finset.mem_coe] at hv
    rcases hv with ⟨a, _, rfl⟩
    exact hproj_mem a
  have hΓ'ne : Γ'.Nonempty := hΓne.image proj
  have hΓ'card : Γ'.card ≤ n := (Finset.card_image_le).trans hΓcard
  refine (optQuantizationDistortion_le_of_subset edist P C r hΓ'C hΓ'ne hΓ'card).trans ?_
  rw [quantizationDistortion_of_nonempty _ _ _ hΓ'ne,
    quantizationDistortion_of_nonempty _ _ _ hΓne]
  refine lintegral_mono_ae ?_
  have hCae : ∀ᵐ ξ ∂P, ξ ∈ C := ae_iff.mpr hP
  filter_upwards [hCae] with ξ hξ
  refine ENNReal.rpow_le_rpow ?_ hr
  refine Finset.le_inf' hΓne _ fun a ha ↦ ?_
  have hpa : proj a ∈ Γ' := Finset.mem_image_of_mem proj ha
  refine (Finset.inf'_le (fun b ↦ edist ξ b) hpa).trans ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (hproj_le a ξ hξ)

theorem optQuantizationError_edist_subset_closedConvex_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (P : Measure E) {C : Set E}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C) (hP : P Cᶜ = 0)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    optQuantizationError edist P C r n = optQuantizationError edist P Set.univ r n := by
  simp_rw [optQuantizationError,
    optQuantizationDistortion_edist_subset_closedConvex_eq P hCne hCclosed hCconv hP hr.le n]

private lemma finset_inf'_dist_abs_sub_le {E : Type*} {Γ : Finset E}
    (hΓ : Γ.Nonempty) (f g : E → ℝ) (ε : ℝ) (hfg : ∀ a ∈ Γ, |f a - g a| ≤ ε) :
    |Γ.inf' hΓ f - Γ.inf' hΓ g| ≤ ε := by
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨a, ha, hga⟩ := Finset.exists_mem_eq_inf' hΓ g
    rw [hga]
    have h1 : Γ.inf' hΓ f ≤ f a := Finset.inf'_le f ha
    have h2 : f a - g a ≤ ε := (abs_sub_le_iff.mp (hfg a ha)).1
    linarith
  · obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_inf' hΓ f
    rw [hfa]
    have h1 : Γ.inf' hΓ g ≤ g a := Finset.inf'_le g ha
    have h2 : g a - f a ≤ ε := (abs_sub_le_iff.mp (hfg a ha)).2
    linarith

/-- Taking codebooks in `closure S` gives the same optimal `L^r` distortion as taking codebooks
in `S` whenever `P` is a finite measure and `0 < r`. -/
theorem optQuantizationDistortion_edist_closure_eq {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (P : Measure E) [IsFiniteMeasure P]
    (S : Set E) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    optQuantizationDistortion edist P (closure S) r n =
      optQuantizationDistortion edist P S r n := by
  classical
  refine le_antisymm (optQuantizationDistortion_antitone_set edist P r n subset_closure) ?_
  refine le_iInf fun Γ ↦ le_iInf fun hΓS ↦ le_iInf fun hΓne ↦ le_iInf fun hΓcard ↦ ?_
  by_cases htop : quantizationDistortion edist P r Γ = ⊤
  · simp [htop]
  have hfin : (∫⁻ ξ, (Γ.inf' hΓne fun a ↦ edist ξ a) ^ r ∂P) ≠ ⊤ := by
    rwa [quantizationDistortion_of_nonempty _ _ _ hΓne] at htop
  have hex : ∀ (k : ℕ) (a : E), a ∈ closure S → ∃ b ∈ S, dist a b < 1 / ((k : ℝ) + 1) :=
    fun k a ha ↦ Metric.mem_closure_iff.mp ha (1 / ((k : ℝ) + 1)) (by positivity)
  let approx : ℕ → E → E := fun k a ↦
    if ha : a ∈ closure S then Classical.choose (hex k a ha) else a
  have happrox_mem : ∀ (k : ℕ) {a : E}, a ∈ Γ → approx k a ∈ S := by
    intro k a ha
    have haS : a ∈ closure S := hΓS ha
    change (if ha : a ∈ closure S then Classical.choose (hex k a ha) else a) ∈ S
    rw [dite_eq_left haS]
    exact (Classical.choose_spec (hex k a haS)).1
  have happrox_dist : ∀ (k : ℕ) {a : E}, a ∈ Γ → dist a (approx k a) < 1 / ((k : ℝ) + 1) := by
    intro k a ha
    have haS : a ∈ closure S := hΓS ha
    change dist a (if ha : a ∈ closure S then Classical.choose (hex k a ha) else a) < _
    rw [dite_eq_left haS]
    exact (Classical.choose_spec (hex k a haS)).2
  let Γk : ℕ → Finset E := fun k ↦ Γ.image (approx k)
  have hΓk_ne : ∀ k, (Γk k).Nonempty := fun k ↦ hΓne.image (approx k)
  have hΓk_sub : ∀ k, ((Γk k : Finset E) : Set E) ⊆ S := by
    intro k b hb
    simp only [Γk, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hb
    rcases hb with ⟨a, ha, rfl⟩
    exact happrox_mem k ha
  have hΓk_card : ∀ k, (Γk k).card ≤ n := fun k ↦ (Finset.card_image_le).trans hΓcard
  let F : ℕ → E → ℝ≥0∞ := fun k ξ ↦ ((Γk k).inf' (hΓk_ne k) fun b ↦ edist ξ b) ^ r
  let F₀ : E → ℝ≥0∞ := fun ξ ↦ (Γ.inf' hΓne fun a ↦ edist ξ a) ^ r
  let bound : E → ℝ≥0∞ := fun ξ ↦ 2 ^ r * (F₀ ξ + 1)
  have hmeas_edist : ∀ b : E, Measurable (fun ξ : E ↦ edist ξ b) := fun b ↦
    (continuous_id.edist continuous_const).measurable
  have hmeas : ∀ k, Measurable (F k) := fun k ↦
    (measurable_finset_inf' hmeas_edist (hΓk_ne k)).pow_const r
  have hbound : ∀ k, ∀ᵐ ξ ∂P, F k ξ ≤ bound ξ := by
    intro k
    refine Eventually.of_forall fun ξ ↦ ?_
    have hinf_le : (Γk k).inf' (hΓk_ne k) (fun b ↦ edist ξ b) ≤
        (Γ.inf' hΓne fun a ↦ edist ξ a) + 1 := by
      obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_inf' hΓne (fun a ↦ edist ξ a)
      rw [hfa]
      have hmem : approx k a ∈ Γk k := Finset.mem_image_of_mem (approx k) ha
      refine (Finset.inf'_le (fun b ↦ edist ξ b) hmem).trans ?_
      refine (edist_triangle ξ a (approx k a)).trans (add_le_add_right ?_ (edist ξ a))
      rw [edist_dist]
      refine ENNReal.ofReal_le_one.mpr ?_
      exact (happrox_dist k ha).le.trans (div_le_one_of_le₀ (by linarith) (by positivity))
    calc F k ξ
      _ ≤ ((Γ.inf' hΓne fun a ↦ edist ξ a) + 1) ^ r := ENNReal.rpow_le_rpow hinf_le hr.le
      _ ≤ 2 ^ r * ((Γ.inf' hΓne fun a ↦ edist ξ a) ^ r + (1 : ℝ≥0∞) ^ r) :=
        ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hr.le
      _ = bound ξ := by simp [bound, F₀]
  have hbound_int : (∫⁻ ξ, bound ξ ∂P) ≠ ⊤ := by
    have hmeas₀ : Measurable F₀ :=
      (measurable_finset_inf' hmeas_edist hΓne).pow_const r
    have h2r : (2 : ℝ≥0∞) ^ r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr.le (by norm_num)
    calc ∫⁻ ξ, bound ξ ∂P
      _ = 2 ^ r * ∫⁻ ξ, (F₀ ξ + 1) ∂P := lintegral_const_mul' _ _ h2r
      _ = 2 ^ r * ((∫⁻ ξ, F₀ ξ ∂P) + P Set.univ) := by
        rw [lintegral_add_right _ measurable_const, lintegral_one]
      _ ≠ ⊤ := ENNReal.mul_ne_top h2r (ENNReal.add_ne_top.mpr ⟨hfin, measure_ne_top P Set.univ⟩)
  have htend : ∀ᵐ ξ ∂P, Tendsto (fun k ↦ F k ξ) atTop (𝓝 (F₀ ξ)) := by
    refine Eventually.of_forall fun ξ ↦ ?_
    have hinf_eq : ∀ k, (Γk k).inf' (hΓk_ne k) (fun b ↦ edist ξ b) =
        ENNReal.ofReal (Γ.inf' hΓne fun a ↦ dist ξ (approx k a)) := by
      intro k
      have h1 : (Γ.image (approx k)).inf' (hΓk_ne k) (fun b ↦ edist ξ b) =
          Γ.inf' hΓne (fun a ↦ edist ξ (approx k a)) :=
        Finset.inf'_image (hΓk_ne k) (fun b ↦ edist ξ b)
      change (Γ.image (approx k)).inf' (hΓk_ne k) (fun b ↦ edist ξ b) = _
      rw [h1]
      simp_rw [edist_dist]
      exact finset_inf'_ofReal hΓne _
    have h0_eq : Γ.inf' hΓne (fun a ↦ edist ξ a) =
        ENNReal.ofReal (Γ.inf' hΓne fun a ↦ dist ξ a) := by
      simp_rw [edist_dist]
      exact finset_inf'_ofReal hΓne _
    have hreal : Tendsto (fun k ↦ Γ.inf' hΓne fun a ↦ dist ξ (approx k a)) atTop
        (𝓝 (Γ.inf' hΓne fun a ↦ dist ξ a)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have hdiff : ∀ a ∈ Γ, |dist ξ (approx k a) - dist ξ a| ≤ 1 / ((k : ℝ) + 1) := by
        intro a ha
        have htri := abs_dist_sub_le (approx k a) a ξ
        rw [dist_comm (approx k a) ξ, dist_comm a ξ, dist_comm (approx k a) a] at htri
        exact htri.trans (happrox_dist k ha).le
      have hinf_diff := finset_inf'_dist_abs_sub_le hΓne
        (fun a ↦ dist ξ (approx k a)) (fun a ↦ dist ξ a) (1 / ((k : ℝ) + 1)) hdiff
      have hkn : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      exact (Real.dist_eq _ _).trans_lt (hinf_diff.trans_lt (hkn.trans_lt hN))
    have hcont : Tendsto (fun k ↦ ENNReal.ofReal (Γ.inf' hΓne fun a ↦ dist ξ (approx k a)) ^ r)
        atTop (𝓝 (ENNReal.ofReal (Γ.inf' hΓne fun a ↦ dist ξ a) ^ r)) :=
      (ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).continuousAt.tendsto.comp
        hreal
    simpa [F, F₀, hinf_eq, h0_eq] using hcont
  have hlim : Tendsto (fun k ↦ ∫⁻ ξ, F k ξ ∂P) atTop (𝓝 (∫⁻ ξ, F₀ ξ ∂P)) :=
    tendsto_lintegral_of_dominated_convergence bound hmeas hbound hbound_int htend
  have hle : ∀ k, optQuantizationDistortion edist P S r n ≤ ∫⁻ ξ, F k ξ ∂P := fun k ↦
    (optQuantizationDistortion_le_of_subset edist P S r
      (hΓk_sub k) (hΓk_ne k) (hΓk_card k)).trans_eq
      (quantizationDistortion_of_nonempty _ _ _ (hΓk_ne k))
  rw [quantizationDistortion_of_nonempty _ _ _ hΓne]
  exact ge_of_tendsto hlim (Eventually.of_forall hle)

theorem optQuantizationError_edist_closure_eq {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (P : Measure E) [IsFiniteMeasure P]
    (S : Set E) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    optQuantizationError edist P (closure S) r n = optQuantizationError edist P S r n := by
  simp_rw [optQuantizationError, optQuantizationDistortion_edist_closure_eq P S hr n]

/-- If `P` is a finite measure supported on the closure of a nonempty convex set `U` in a
complete inner product space (`P (closure U)ᶜ = 0`, in particular if `P Uᶜ = 0`), then restricting
codebooks to `U` does not change optimal `L^r` quantization distortion (`0 < r`). -/
theorem optQuantizationDistortion_edist_convex_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure E) [IsFiniteMeasure P] {U : Set E} (hUne : U.Nonempty) (hUconv : Convex ℝ U)
    (hP : P (closure U)ᶜ = 0) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    optQuantizationDistortion edist P U r n =
      optQuantizationDistortion edist P Set.univ r n := by
  rw [← optQuantizationDistortion_edist_closure_eq P U hr n]
  exact optQuantizationDistortion_edist_subset_closedConvex_eq P
    (hUne.mono subset_closure) isClosed_closure hUconv.closure hP hr.le n

theorem optQuantizationError_edist_convex_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure E) [IsFiniteMeasure P] {U : Set E} (hUne : U.Nonempty) (hUconv : Convex ℝ U)
    (hP : P (closure U)ᶜ = 0) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    optQuantizationError edist P U r n = optQuantizationError edist P Set.univ r n := by
  simp_rw [optQuantizationError,
    optQuantizationDistortion_edist_convex_eq P hUne hUconv hP hr n]

end ConvexSupport

section ZadorIntegrability

/-- Finite `s`-th moment (`s ≥ 0`) of a finite measure `P` implies finiteness of
`∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ s) ∂P`. -/
theorem lintegral_one_add_norm_rpow_lt_top {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (P : Measure E) [IsFiniteMeasure P] {s : ℝ} (hs : 0 ≤ s)
    (hmom : ∫⁻ x, ‖x‖ₑ ^ s ∂P < ⊤) :
    ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ s) ∂P < ⊤ := by
  have hpt : ∀ x : E, ENNReal.ofReal ((1 + ‖x‖) ^ s) ≤ 2 ^ s * (1 + ‖x‖ₑ ^ s) := by
    intro x
    calc ENNReal.ofReal ((1 + ‖x‖) ^ s)
      _ = (1 + ‖x‖ₑ) ^ s := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hs, ENNReal.ofReal_add zero_le_one
          (norm_nonneg x), ENNReal.ofReal_one, ofReal_norm]
      _ ≤ 2 ^ s * (1 ^ s + ‖x‖ₑ ^ s) :=
        ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow 1 ‖x‖ₑ hs
      _ = 2 ^ s * (1 + ‖x‖ₑ ^ s) := by simp
  calc ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ s) ∂P
    _ ≤ ∫⁻ x, 2 ^ s * (1 + ‖x‖ₑ ^ s) ∂P := lintegral_mono hpt
    _ = 2 ^ s * (P Set.univ + ∫⁻ x, ‖x‖ₑ ^ s ∂P) := by
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hs (by norm_num)),
        lintegral_add_left measurable_const, lintegral_one]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs (by norm_num))
      (ENNReal.add_lt_top.mpr ⟨measure_lt_top P Set.univ, hmom⟩)

/-- **Zador's `L^{d/(d+r)}` integrability lemma** (extended `ℝ≥0∞` form): if `P` is a finite
measure on a finite-dimensional real normed space `E` of dimension `d` with finite `(r + δ)`-th
moment (`r > 0`, `δ > 0`) and `μ` is an additive Haar measure on `E`, then
`∫⁻ x, (P.rnDeriv μ x) ^ (d / (d + r)) ∂μ < ⊤`. -/
theorem lintegral_rnDeriv_rpow_lt_top_of_moment {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P μ : Measure E) [IsFiniteMeasure P] [μ.IsAddHaarMeasure] {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hmom : ∫⁻ x, ‖x‖ₑ ^ (r + δ) ∂P < ⊤) :
    ∫⁻ x, (P.rnDeriv μ x) ^
      ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + r)) ∂μ < ⊤ := by
  set d : ℕ := Module.finrank ℝ E
  by_cases hd : d = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    have hfin : μ Set.univ < ⊤ := isCompact_univ.measure_lt_top
    simp [hd, hfin]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  set p : ℝ := (d : ℝ) / ((d : ℝ) + r)
  set q : ℝ := r / ((d : ℝ) + r)
  have hp : 0 ≤ p := by positivity
  have hq : 0 ≤ q := by positivity
  have hpq : p + q = 1 := by
    simp only [p, q, ← add_div]
    exact div_self (by positivity)
  set f : E → ℝ≥0∞ := fun x ↦ P.rnDeriv μ x * ENNReal.ofReal ((1 + ‖x‖) ^ (r + δ))
  set g : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((1 + ‖x‖) ^ (-((r + δ) * (d : ℝ) / r)))
  have hf_meas : AEMeasurable f μ :=
    ((Measure.measurable_rnDeriv P μ).mul (by fun_prop)).aemeasurable
  have hg_meas : AEMeasurable g μ := Measurable.aemeasurable (by fun_prop)
  have hsplit : ∀ x : E, P.rnDeriv μ x ^ p = f x ^ p * g x ^ q := by
    intro x
    set A : ℝ≥0∞ := ENNReal.ofReal (1 + ‖x‖)
    have hA_pos : 0 < A := ENNReal.ofReal_pos.mpr (by positivity)
    have hA_top : A ≠ ⊤ := ENNReal.ofReal_ne_top
    have hf_eq : f x = P.rnDeriv μ x * A ^ (r + δ) := by
      simp only [f, A]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (add_pos hr hδ).le]
    have hg_eq : g x = A ^ (-((r + δ) * (d : ℝ) / r)) := by
      have hexp : 0 < (r + δ) * (d : ℝ) / r := by positivity
      simp only [g, A]
      rw [Real.rpow_neg (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hexp.le, ENNReal.rpow_neg]
    rw [hf_eq, hg_eq, ENNReal.mul_rpow_of_nonneg _ _ hp, mul_assoc, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hA_pos.ne' hA_top]
    have hzero : (r + δ) * p + -((r + δ) * (d : ℝ) / r) * q = 0 := by
      simp only [p, q]
      field_simp [hr.ne', (add_pos hd_pos hr).ne']
      ring
    rw [hzero, ENNReal.rpow_zero, mul_one]
  have hholder : ∫⁻ x, P.rnDeriv μ x ^ p ∂μ ≤ (∫⁻ x, f x ∂μ) ^ p * (∫⁻ x, g x ∂μ) ^ q := by
    simpa only [hsplit] using ENNReal.lintegral_mul_norm_pow_le hf_meas hg_meas hp hq hpq
  have hf_lt : ∫⁻ x, f x ∂μ < ⊤ := by
    have hf_eq : ∫⁻ x, f x ∂μ =
        ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ (r + δ)) ∂(μ.withDensity (P.rnDeriv μ)) := by
      refine (lintegral_withDensity_eq_lintegral_mul μ (Measure.measurable_rnDeriv P μ)
        (by fun_prop)).symm
    have hleP : ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ (r + δ)) ∂(μ.withDensity (P.rnDeriv μ)) ≤
        ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ (r + δ)) ∂P :=
      lintegral_mono' (Measure.withDensity_rnDeriv_le P μ) le_rfl
    exact (hf_eq.trans_le hleP).trans_lt
      (lintegral_one_add_norm_rpow_lt_top P (add_pos hr hδ).le hmom)
  have hg_lt : ∫⁻ x, g x ∂μ < ⊤ := by
    have hdim : (d : ℝ) < (r + δ) * (d : ℝ) / r := by
      rw [lt_div_iff₀ hr]
      nlinarith [hd_pos, hδ]
    exact finite_integral_one_add_norm hdim
  exact hholder.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hp hf_lt.ne) (ENNReal.rpow_lt_top_of_nonneg hq hg_lt.ne))

/-- **Zador's `L^{d/(d+r)}` integrability lemma** (`ℝ`-valued `Integrable` form): under the
hypotheses of `lintegral_rnDeriv_rpow_lt_top_of_moment`, the real-valued function
`x ↦ (P.rnDeriv μ x).toReal ^ (d / (d + r))` is `μ`-integrable. -/
theorem integrable_rnDeriv_toReal_rpow_of_moment {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P μ : Measure E) [IsFiniteMeasure P] [μ.IsAddHaarMeasure] {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hmom : ∫⁻ x, ‖x‖ₑ ^ (r + δ) ∂P < ⊤) :
    Integrable (fun x ↦ (P.rnDeriv μ x).toReal ^
      ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + r))) μ := by
  set p : ℝ := (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + r)
  have hp : 0 ≤ p := by positivity
  refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : ∀ x : E, ‖(P.rnDeriv μ x).toReal ^ p‖ₑ ≤ P.rnDeriv μ x ^ p := by
    intro x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg p),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp
  exact (lintegral_mono hle).trans_lt (lintegral_rnDeriv_rpow_lt_top_of_moment P μ hr hδ hmom)

end ZadorIntegrability

end InformationTheory

end
