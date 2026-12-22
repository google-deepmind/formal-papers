module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proper Scoring Rules, the Hyvärinen Score, and Fisher Divergence

This module develops general proper and strictly proper scoring rules, the Euclidean Hyvärinen
score for unnormalized densities, the Fisher divergence, Hyvärinen's integration-by-parts
score-matching identity, and strict properness on `EuclideanSpace ℝ (Fin m)`.

## Main declarations

- `InformationTheory.IsMeasureProperScoringRule`,
  `InformationTheory.IsStrictlyProperMeasureScoringRule`:
  general proper and strictly proper scoring rules for families of probability measures.
- `InformationTheory.coordVec`, `InformationTheory.gradLogDensity`,
  `InformationTheory.laplacianLogDensity`, `InformationTheory.hyvarinenScore`: Euclidean
  log-density gradient, coordinate Laplacian, and Hyvärinen score, with exact scale invariance
  `hyvarinenScore_const_mul` for unnormalized densities.
- `InformationTheory.fisherDivergence`, `InformationTheory.fisherDivergence_nonneg`,
  `InformationTheory.fisherDivergence_self`, `InformationTheory.fisherDivergence_const_mul_right`,
  `InformationTheory.fisherDivergence_const_mul_left`: Fisher divergence between smooth positive
  densities.
- `InformationTheory.HasHyvarinenRegularity`: regularity conditions for integration by parts.
- `InformationTheory.HasHyvarinenRegularity.fisherDivergence_eq_integral_hyvarinenScore`,
  `InformationTheory.HasHyvarinenRegularity.integral_hyvarinenScore_sub`,
  `InformationTheory.HasHyvarinenRegularity.integral_hyvarinenScore_le`,
  `InformationTheory.HasHyvarinenRegularity.integral_hyvarinenScore_lt`,
  `InformationTheory.integral_hyvarinenScore_diff`: Hyvärinen's score-matching identity,
  properness, and signed score-difference drift identity.

## References

* Wuxia Chen, Sean Moushegian, Vahid Tarokh, Taposh Banerjee, *Score-Based Quickest Change
  Detection and Fault Identification for Multi-Stream Signals*, arXiv:2511.03967 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace Topology

namespace InformationTheory

/-! ### Proper and Strictly Proper Scoring Rules -/

section ProperScoringRule

variable {X : Type*}

/-- A scoring rule `S : X → Measure X → ℝ` is *proper* relative to a family `𝒜` of measures on
`X` if for every true distribution `P ∈ 𝒜` and postulated distribution `Q ∈ 𝒜`, the expected
score `∫ x, S x P ∂P` under `P` is minimized at `Q = P`. -/
def IsMeasureProperScoringRule [MeasurableSpace X] (S : X → Measure X → ℝ)
    (𝒜 : Set (Measure X)) : Prop :=
  ∀ P ∈ 𝒜, ∀ Q ∈ 𝒜, ∫ x, S x P ∂P ≤ ∫ x, S x Q ∂P

/-- Definitional unfolding of `IsMeasureProperScoringRule`. -/
lemma isMeasureProperScoringRule_def [MeasurableSpace X] (S : X → Measure X → ℝ)
    (𝒜 : Set (Measure X)) :
    IsMeasureProperScoringRule S 𝒜 = ∀ P ∈ 𝒜, ∀ Q ∈ 𝒜, ∫ x, S x P ∂P ≤ ∫ x, S x Q ∂P := by
  rfl

/-- Characterization of `IsMeasureProperScoringRule`. -/
@[simp]
theorem isMeasureProperScoringRule_iff [MeasurableSpace X] (S : X → Measure X → ℝ)
    (𝒜 : Set (Measure X)) :
    IsMeasureProperScoringRule S 𝒜 ↔ ∀ P ∈ 𝒜, ∀ Q ∈ 𝒜, ∫ x, S x P ∂P ≤ ∫ x, S x Q ∂P := by
  rfl

/-- A scoring rule `S : X → Measure X → ℝ` is *strictly proper* relative to `𝒜` if it is
proper relative to `𝒜` and every `Q ∈ 𝒜` with `Q ≠ P` incurs a strictly larger expected score
`∫ x, S x P ∂P < ∫ x, S x Q ∂P` under `P`. -/
def IsStrictlyProperMeasureScoringRule [MeasurableSpace X] (S : X → Measure X → ℝ)
    (𝒜 : Set (Measure X)) : Prop :=
  IsMeasureProperScoringRule S 𝒜 ∧
    ∀ P ∈ 𝒜, ∀ Q ∈ 𝒜, P ≠ Q → ∫ x, S x P ∂P < ∫ x, S x Q ∂P

/-- Definitional unfolding of `IsStrictlyProperMeasureScoringRule`. -/
lemma isStrictlyProperMeasureScoringRule_def [MeasurableSpace X] (S : X → Measure X → ℝ)
    (𝒜 : Set (Measure X)) :
    IsStrictlyProperMeasureScoringRule S 𝒜 =
      (IsMeasureProperScoringRule S 𝒜 ∧
        ∀ P ∈ 𝒜, ∀ Q ∈ 𝒜, P ≠ Q → ∫ x, S x P ∂P < ∫ x, S x Q ∂P) := by
  rfl

/-- Characterization of `IsStrictlyProperMeasureScoringRule`. -/
@[simp]
theorem isStrictlyProperMeasureScoringRule_iff [MeasurableSpace X] (S : X → Measure X → ℝ)
    (𝒜 : Set (Measure X)) :
    IsStrictlyProperMeasureScoringRule S 𝒜 ↔
      (∀ P ∈ 𝒜, ∀ Q ∈ 𝒜, ∫ x, S x P ∂P ≤ ∫ x, S x Q ∂P) ∧
        (∀ P ∈ 𝒜, ∀ Q ∈ 𝒜, P ≠ Q → ∫ x, S x P ∂P < ∫ x, S x Q ∂P) := by
  rfl

end ProperScoringRule

/-! ### Euclidean Log-Density Gradient, Laplacian, and Hyvärinen Score -/

section EuclideanDifferential

variable {m : ℕ}

/-- The `k`-th standard orthonormal basis vector of `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def coordVec (k : Fin m) : EuclideanSpace ℝ (Fin m) :=
  EuclideanSpace.single k (1 : ℝ)

/-- Definitional unfolding of `coordVec`. -/
lemma coordVec_def (k : Fin m) :
    (coordVec k : EuclideanSpace ℝ (Fin m)) = EuclideanSpace.single k (1 : ℝ) := by
  rfl

/-- Coordinate evaluation of `coordVec`. -/
@[simp]
theorem coordVec_apply (k j : Fin m) :
    (coordVec k : EuclideanSpace ℝ (Fin m)) j = if j = k then 1 else 0 := by
  simp [coordVec]

/-- Unit Euclidean norm of `coordVec k`. -/
@[simp]
theorem norm_coordVec (k : Fin m) : ‖(coordVec k : EuclideanSpace ℝ (Fin m))‖ = 1 := by
  simp [coordVec]

/-- Inner product with `coordVec k` extracts the `k`-th coordinate in
`EuclideanSpace ℝ (Fin m)`. -/
@[simp]
theorem inner_coordVec_right (u : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    ⟪u, coordVec k⟫_ℝ = u k := by
  simp [coordVec, EuclideanSpace.inner_single_right]

/-- Orthonormal coordinate expansion of the Euclidean inner product on
`EuclideanSpace ℝ (Fin m)`. -/
theorem inner_eq_sum_coordVec (u v : EuclideanSpace ℝ (Fin m)) :
    ⟪u, v⟫_ℝ = ∑ k : Fin m, ⟪u, coordVec k⟫_ℝ * ⟪v, coordVec k⟫_ℝ := by
  simp_rw [inner_coordVec_right]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

/-- The score function (gradient of the log-density) `∇ₓ log q(x)` of a density
`q : EuclideanSpace ℝ (Fin m) → ℝ`. -/
noncomputable def gradLogDensity (q : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  gradient (fun y ↦ Real.log (q y)) x

/-- Definitional unfolding of `gradLogDensity`. -/
lemma gradLogDensity_def (q : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    gradLogDensity q x = gradient (fun y ↦ Real.log (q y)) x := by
  rfl

/-- The `k`-th coordinate of `gradLogDensity q x` equals the Fréchet derivative of
`y ↦ log (q y)` along `coordVec k`. -/
@[simp]
theorem gradLogDensity_apply (q : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    gradLogDensity q x k = fderiv ℝ (fun y ↦ Real.log (q y)) x (coordVec k) := by
  rw [← inner_coordVec_right, gradLogDensity_def]
  exact InnerProductSpace.toDual_symm_apply

/-- The Laplacian `Δₓ log q(x) = ∑ k, D²(log q)(x)(e_k, e_k)` of `log q` on
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def laplacianLogDensity (q : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ k : Fin m,
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ Real.log (q z)) y (coordVec k)) x (coordVec k)

/-- Definitional unfolding of `laplacianLogDensity`. -/
lemma laplacianLogDensity_def (q : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    laplacianLogDensity q x = ∑ k : Fin m,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ Real.log (q z)) y (coordVec k)) x (coordVec k) := by
  rfl

/-- The **Hyvärinen score**
`S_H(x, q) = (1 / 2) * ‖∇ₓ log q(x)‖² + Δₓ log q(x)` for a density
`q : EuclideanSpace ℝ (Fin m) → ℝ` at `x : EuclideanSpace ℝ (Fin m)`. -/
noncomputable def hyvarinenScore (q : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2 + laplacianLogDensity q x

/-- Definitional unfolding of `hyvarinenScore`. -/
lemma hyvarinenScore_def (q : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    hyvarinenScore q x = (1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2 + laplacianLogDensity q x := by
  rfl

/-- **Scale invariance of the score function**: scaling a strictly positive density `q` by any
constant `c > 0` leaves `∇ₓ log (c * q x) = ∇ₓ log (q x)` unchanged, eliminating intractable
normalizing constants. -/
theorem gradLogDensity_const_mul {q : EuclideanSpace ℝ (Fin m) → ℝ} {c : ℝ} (hc : 0 < c)
    (hq : ∀ y, 0 < q y) (x : EuclideanSpace ℝ (Fin m)) :
    gradLogDensity (fun y ↦ c * q y) x = gradLogDensity q x := by
  ext k
  have hlog : (fun y ↦ Real.log (c * q y)) = fun y ↦ Real.log c + Real.log (q y) := by
    ext y; exact Real.log_mul hc.ne' (hq y).ne'
  rw [gradLogDensity_apply, gradLogDensity_apply, hlog, fderiv_const_add]

/-- **Scale invariance of the log-density Laplacian**: scaling a strictly positive density `q`
by any constant `c > 0` leaves `Δₓ log (c * q x) = Δₓ log (q x)` unchanged. -/
theorem laplacianLogDensity_const_mul {q : EuclideanSpace ℝ (Fin m) → ℝ} {c : ℝ} (hc : 0 < c)
    (hq : ∀ y, 0 < q y) (x : EuclideanSpace ℝ (Fin m)) :
    laplacianLogDensity (fun y ↦ c * q y) x = laplacianLogDensity q x := by
  rw [laplacianLogDensity_def, laplacianLogDensity_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfn : (fun y ↦ fderiv ℝ (fun z ↦ Real.log (c * q z)) y (coordVec k)) =
      fun y ↦ fderiv ℝ (fun z ↦ Real.log (q z)) y (coordVec k) := by
    ext y
    have hlog : (fun z ↦ Real.log (c * q z)) = fun z ↦ Real.log c + Real.log (q z) := by
      ext z; exact Real.log_mul hc.ne' (hq z).ne'
    rw [hlog, fderiv_const_add]
  rw [hfn]

/-- **Scale invariance of the Hyvärinen score**: scaling a strictly positive density `q` by any
constant `c > 0` leaves `S_H(x, c * q) = S_H(x, q)` unchanged, so unnormalized densities yield
the exact same Hyvärinen score as normalized densities. -/
@[simp]
theorem hyvarinenScore_const_mul {q : EuclideanSpace ℝ (Fin m) → ℝ} {c : ℝ} (hc : 0 < c)
    (hq : ∀ y, 0 < q y) (x : EuclideanSpace ℝ (Fin m)) :
    hyvarinenScore (fun y ↦ c * q y) x = hyvarinenScore q x := by
  rw [hyvarinenScore_def, gradLogDensity_const_mul hc hq, laplacianLogDensity_const_mul hc hq,
    hyvarinenScore_def]

/-! ### Fisher Divergence -/

/-- The **Fisher divergence** from density `p` to density `q` on `EuclideanSpace ℝ (Fin m)`:
`D_F(p ‖ q) = ∫ x, (1 / 2) * ‖∇ₓ log p(x) - ∇ₓ log q(x)‖² * p(x) dx`. -/
noncomputable def fisherDivergence (p q : EuclideanSpace ℝ (Fin m) → ℝ) : ℝ :=
  ∫ x, (1 / 2 : ℝ) * ‖gradLogDensity p x - gradLogDensity q x‖ ^ 2 * p x

/-- Definitional unfolding of `fisherDivergence`. -/
lemma fisherDivergence_def (p q : EuclideanSpace ℝ (Fin m) → ℝ) :
    fisherDivergence p q =
      ∫ x, (1 / 2 : ℝ) * ‖gradLogDensity p x - gradLogDensity q x‖ ^ 2 * p x := by
  rfl

/-- Self-divergence vanishes: `D_F(p ‖ p) = 0`. -/
@[simp]
theorem fisherDivergence_self (p : EuclideanSpace ℝ (Fin m) → ℝ) :
    fisherDivergence p p = 0 := by
  simp [fisherDivergence_def]

/-- Nonnegativity of Fisher divergence: `0 ≤ D_F(p ‖ q)` for every nonnegative density `p`. -/
theorem fisherDivergence_nonneg {p : EuclideanSpace ℝ (Fin m) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (q : EuclideanSpace ℝ (Fin m) → ℝ) :
    0 ≤ fisherDivergence p q := by
  rw [fisherDivergence_def]
  exact integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (hp x)

/-- Scale invariance of Fisher divergence in its second argument. -/
theorem fisherDivergence_const_mul_right (p : EuclideanSpace ℝ (Fin m) → ℝ)
    {q : EuclideanSpace ℝ (Fin m) → ℝ} {c : ℝ} (hc : 0 < c) (hq : ∀ y, 0 < q y) :
    fisherDivergence p (fun y ↦ c * q y) = fisherDivergence p q := by
  rw [fisherDivergence_def, fisherDivergence_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [gradLogDensity_const_mul hc hq]

/-- Positive homogeneity of Fisher divergence in its first argument. -/
theorem fisherDivergence_const_mul_left {p q : EuclideanSpace ℝ (Fin m) → ℝ} {c : ℝ}
    (hc : 0 < c) (hp : ∀ y, 0 < p y) :
    fisherDivergence (fun y ↦ c * p y) q = c * fisherDivergence p q := by
  rw [fisherDivergence_def, fisherDivergence_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [gradLogDensity_const_mul hc hp]
  ring

end EuclideanDifferential

/-! ### Hyvärinen's Regularity Conditions and Score-Matching Identity -/

section ScoreMatching

variable {m : ℕ}

/-- Hyvärinen's regularity conditions for densities `p` and `q` on `EuclideanSpace ℝ (Fin m)`:
strict positivity of `p` and `q`, twice continuous differentiability of `p`, everywhere
differentiability of `q` and `∇ log q`, finite second moments of `∇ log p` and `∇ log q` under
`p`, integrability of `p * Δ log q` and coordinate boundary-flux derivatives, and vanishing boundary
flux `p(x) • ∇ log q(x) → 0` as `‖x‖ → ∞`. -/
structure HasHyvarinenRegularity (p q : EuclideanSpace ℝ (Fin m) → ℝ) : Prop where
  /-- Strict positivity of the density `p`. -/
  pos_p : ∀ x, 0 < p x
  /-- Strict positivity of the density `q`. -/
  pos_q : ∀ x, 0 < q x
  /-- `p` is twice continuously differentiable. -/
  contDiff_p : ContDiff ℝ 2 p
  /-- `q` is differentiable everywhere. -/
  differentiable_q : Differentiable ℝ q
  /-- The model score function `∇ log q` is everywhere differentiable. -/
  differentiable_gradLog_q : Differentiable ℝ (gradLogDensity q)
  /-- Finite second moment `∫ p(x) ‖∇ log p(x)‖² dx`. -/
  integrable_sqNorm_gradLog_p : Integrable (fun x ↦ ‖gradLogDensity p x‖ ^ 2 * p x)
  /-- Finite second moment `∫ p(x) ‖∇ log q(x)‖² dx`. -/
  integrable_sqNorm_gradLog_q : Integrable (fun x ↦ ‖gradLogDensity q x‖ ^ 2 * p x)
  /-- Integrability of `p(x) * Δ log q(x)`. -/
  integrable_laplacianLog_q : Integrable (fun x ↦ laplacianLogDensity q x * p x)
  /-- Integrability of each coordinate flux derivative for multidimensional integration by
  parts. -/
  integrable_fluxDeriv : ∀ k : Fin m, Integrable
    (fun x ↦ fderiv ℝ (fun y ↦ p y * fderiv ℝ (fun z ↦ Real.log (q z)) y (coordVec k)) x
      (coordVec k))
  /-- Vanishing boundary flux `p(x) • ∇ log q(x) → 0` along the cocompact filter as `‖x‖ → ∞`. -/
  tendsto_boundaryFlux : Tendsto (fun x ↦ p x • gradLogDensity q x) (cocompact _) (𝓝 0)

/-- Vanishing integral of a coordinate directional derivative under global differentiability,
integrability of the directional derivative, and cocompact vanishing at infinity. -/
private lemma integral_coordDeriv_eq_zero {F : EuclideanSpace ℝ (Fin m) → ℝ}
    (hdiff : Differentiable ℝ F) (k : Fin m)
    (hint : Integrable (fun x ↦ fderiv ℝ F x (coordVec k)))
    (htend : Tendsto F (cocompact _) (𝓝 0)) :
    ∫ x : EuclideanSpace ℝ (Fin m), fderiv ℝ F x (coordVec k) = 0 := by
  cases m with
  | zero => exact Fin.elim0 k
  | succ n =>
    let e₁ : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ (Fin (n + 1) → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm
    let e₂ : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
    let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) := e₁.trans e₂
    have he₁ : MeasurePreserving e₁ volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))
    have he₂ : MeasurePreserving e₂ volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
    have he : MeasurePreserving e volume volume := he₂.comp he₁
    let D : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ fderiv ℝ F x (coordVec k)
    change ∫ x, D x = 0
    have hint_prod : Integrable (fun z : ℝ × (Fin n → ℝ) ↦ D (e.symm z)) :=
      (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
    have hslice_int : ∀ᵐ y : Fin n → ℝ ∂volume, Integrable (fun t : ℝ ↦ D (e.symm (t, y))) :=
      hint_prod.prod_left_ae
    have hesymm_add : ∀ (t : ℝ) (y : Fin n → ℝ),
        e.symm (t, y) = e.symm (0, y) + t • coordVec k := by
      intro t y
      ext j
      simp only [e, e₁, e₂, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
        MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
        MeasurableEquiv.piFinSuccAbove_symm_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, coordVec_apply, Fin.insertNthEquiv_apply]
      refine Fin.succAboveCases k ?_ ?_ j
      · simp
      · intro i; simp [Fin.succAbove_ne k i]
    have hline_zero : ∀ y : Fin n → ℝ,
        Integrable (fun t : ℝ ↦ D (e.symm (t, y))) →
        ∫ t : ℝ, D (e.symm (t, y)) = 0 := by
      intro y hyint
      let x₀ : EuclideanSpace ℝ (Fin (n + 1)) := e.symm (0, y)
      let g : ℝ → ℝ := fun t ↦ F (e.symm (t, y))
      have hline_tend : Tendsto (fun t : ℝ ↦ x₀ + t • coordVec k) (cocompact ℝ)
          (cocompact (EuclideanSpace ℝ (Fin (n + 1)))) := by
        refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
        have hge : ∀ t : ℝ, ‖t‖ - ‖x₀‖ ≤ dist (x₀ + t • coordVec k) 0 := by
          intro t
          rw [dist_zero_right]
          have h1 : ‖t • coordVec k‖ - ‖x₀‖ ≤ ‖x₀ + t • coordVec k‖ := by
            simpa [add_comm] using norm_sub_norm_le (t • coordVec k) (-x₀)
          simpa [norm_smul, norm_coordVec] using h1
        exact tendsto_atTop_mono hge
          (tendsto_norm_cocompact_atTop.atTop_add tendsto_const_nhds)
      have hgcocomp : Tendsto g (cocompact ℝ) (𝓝 0) := by
        have hg_eq : g = fun t ↦ F (x₀ + t • coordVec k) := by
          funext t
          exact congrArg F (hesymm_add t y)
        rw [hg_eq]
        exact htend.comp hline_tend
      have htop : Tendsto g atTop (𝓝 0) := hgcocomp.comp atTop_le_cocompact
      have hbot : Tendsto g atBot (𝓝 0) := hgcocomp.comp atBot_le_cocompact
      have hgderiv : ∀ t : ℝ, HasDerivAt g (D (e.symm (t, y))) t := by
        intro t
        have hline : HasDerivAt (fun s : ℝ ↦ e.symm (s, y)) (coordVec k) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ x₀ + s • coordVec k)
              ((0 : EuclideanSpace ℝ (Fin (n + 1))) + (1 : ℝ) • coordVec k) t :=
            (hasDerivAt_const t x₀).add ((hasDerivAt_id t).smul_const (coordVec k))
          have heq : (fun s : ℝ ↦ e.symm (s, y)) = fun s : ℝ ↦ x₀ + s • coordVec k :=
            funext fun s ↦ hesymm_add s y
          rw [heq]
          simpa using h1
        exact (hdiff (e.symm (t, y))).hasFDerivAt.comp_hasDerivAt t hline
      simpa [g] using integral_of_hasDerivAt_of_tendsto hgderiv hyint hbot htop
    have hcomp : ∫ x : EuclideanSpace ℝ (Fin (n + 1)), D x =
        ∫ z : ℝ × (Fin n → ℝ), D (e.symm z) ∂(volume.prod volume) := by
      simpa [Measure.volume_eq_prod] using (he.symm.integral_comp' (g := D)).symm
    rw [hcomp, integral_prod_symm _ hint_prod]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hslice_int] with y hy
    exact hline_zero y hy

/-- Pointwise inner product decomposition for Hyvärinen's identity on
`EuclideanSpace ℝ (Fin m)`:
`p(x) * (⟪∇ log p(x), ∇ log q(x)⟫ + Δ log q(x)) = ∑ k, ∂_k (p · ∂_k log q)(x)`. -/
private lemma inner_gradLog_add_laplacian_eq {p q : EuclideanSpace ℝ (Fin m) → ℝ}
    (hp : ∀ x, 0 < p x)
    (hp_diff : Differentiable ℝ p)
    (hq_grad_diff : Differentiable ℝ (gradLogDensity q))
    (x : EuclideanSpace ℝ (Fin m)) :
    p x * (⟪gradLogDensity p x, gradLogDensity q x⟫_ℝ + laplacianLogDensity q x) =
      ∑ k : Fin m,
        fderiv ℝ (fun y ↦ p y * fderiv ℝ (fun z ↦ Real.log (q z)) y (coordVec k)) x
          (coordVec k) := by
  have hdlogq_diff : ∀ k : Fin m,
      Differentiable ℝ (fun y ↦ fderiv ℝ (fun z ↦ Real.log (q z)) y (coordVec k)) := by
    intro k
    have hcoord_eq : (fun y ↦ fderiv ℝ (fun z ↦ Real.log (q z)) y (coordVec k)) =
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ∘ gradLogDensity q := by
      ext y; exact (gradLogDensity_apply q y k).symm
    rw [hcoord_eq]
    exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).differentiable.comp
      hq_grad_diff
  have hterm : ∀ k : Fin m,
      fderiv ℝ (fun y ↦ p y * fderiv ℝ (fun z ↦ Real.log (q z)) y (coordVec k)) x (coordVec k) =
        p x * (⟪gradLogDensity p x, coordVec k⟫_ℝ * ⟪gradLogDensity q x, coordVec k⟫_ℝ +
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ Real.log (q z)) y (coordVec k)) x (coordVec k)) := by
    intro k
    let d_k : EuclideanSpace ℝ (Fin m) → ℝ :=
      fun y ↦ fderiv ℝ (fun z ↦ Real.log (q z)) y (coordVec k)
    have hmul : HasFDerivAt (fun y ↦ p y * d_k y)
        (p x • fderiv ℝ d_k x + d_k x • fderiv ℝ p x) x :=
      (hp_diff x).hasFDerivAt.mul (hdlogq_diff k x).hasFDerivAt
    change fderiv ℝ (fun y ↦ p y * d_k y) x (coordVec k) = _
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, inner_coordVec_right, gradLogDensity_apply, d_k]
    have hp_deriv : fderiv ℝ p x (coordVec k) =
        p x * fderiv ℝ (fun y ↦ Real.log (p y)) x (coordVec k) := by
      have hlogp : HasFDerivAt (fun y ↦ Real.log (p y)) ((p x)⁻¹ • fderiv ℝ p x) x :=
        (hp_diff x).hasFDerivAt.log (hp x).ne'
      rw [hlogp.fderiv, smul_apply, smul_eq_mul]
      field_simp [(hp x).ne']
    rw [hp_deriv]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← inner_eq_sum_coordVec,
    ← laplacianLogDensity_def]

/-- **Hyvärinen's score-matching integration-by-parts identity** (`eq:DF_score`):
Under Hyvärinen's regularity conditions for densities `p` and `q` on `EuclideanSpace ℝ (Fin m)`,
the Fisher divergence equals
`D_F(p ‖ q) = ∫ x, ((1 / 2) * ‖∇ₓ log p(x)‖² + S_H(x, q)) * p(x) dx`. -/
theorem HasHyvarinenRegularity.fisherDivergence_eq_integral_hyvarinenScore
    {p q : EuclideanSpace ℝ (Fin m) → ℝ} (hreg : HasHyvarinenRegularity p q) :
    fisherDivergence p q =
      ∫ x, ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2 + hyvarinenScore q x) * p x := by
  have hp_diff : Differentiable ℝ p :=
    hreg.contDiff_p.differentiable (by decide)
  have hp_nonneg : ∀ x, 0 ≤ p x := fun x ↦ (hreg.pos_p x).le
  have hlogp_cont : Continuous (gradLogDensity p) := by
    have hp1 : ContDiff ℝ 1 p := hreg.contDiff_p.of_le (by decide)
    have hp' : Continuous (fderiv ℝ p) := hp1.continuous_fderiv (by decide)
    have hlogp_fderiv : Continuous (fderiv ℝ (fun y ↦ Real.log (p y))) := by
      have heq : fderiv ℝ (fun y ↦ Real.log (p y)) = fun y ↦ (p y)⁻¹ • fderiv ℝ p y := by
        ext y
        rw [((hp_diff y).hasFDerivAt.log (hreg.pos_p y).ne').fderiv]
      rw [heq]
      exact (hp_diff.continuous.inv₀ fun y ↦ (hreg.pos_p y).ne').smul hp'
    have hgrad_eq : gradLogDensity p = fun y ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
          (fderiv ℝ (fun z ↦ Real.log (p z)) y) := rfl
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.continuous.comp
      hlogp_fderiv
  have hA : Integrable (fun x ↦ ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2) * p x) := by
    have heq : (fun x ↦ ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2) * p x) =
        fun x ↦ (1 / 2 : ℝ) * (‖gradLogDensity p x‖ ^ 2 * p x) := by ext x; ring
    rw [heq]; exact hreg.integrable_sqNorm_gradLog_p.const_mul (1 / 2)
  have hC : Integrable (fun x ↦ ((1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2) * p x) := by
    have heq : (fun x ↦ ((1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2) * p x) =
        fun x ↦ (1 / 2 : ℝ) * (‖gradLogDensity q x‖ ^ 2 * p x) := by ext x; ring
    rw [heq]; exact hreg.integrable_sqNorm_gradLog_q.const_mul (1 / 2)
  have hD : Integrable (fun x ↦ laplacianLogDensity q x * p x) :=
    hreg.integrable_laplacianLog_q
  have hinner_int : Integrable (fun x ↦ ⟪gradLogDensity p x, gradLogDensity q x⟫_ℝ * p x) := by
    have hcont : Continuous (fun x ↦ ⟪gradLogDensity p x, gradLogDensity q x⟫_ℝ * p x) :=
      (hlogp_cont.inner hreg.differentiable_gradLog_q.continuous).mul hp_diff.continuous
    refine (hA.add hC).mono hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hcs : |⟪gradLogDensity p x, gradLogDensity q x⟫_ℝ| ≤
        ‖gradLogDensity p x‖ * ‖gradLogDensity q x‖ :=
      abs_real_inner_le_norm (gradLogDensity p x) (gradLogDensity q x)
    have hsq : ‖gradLogDensity p x‖ * ‖gradLogDensity q x‖ ≤
        (1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2 + (1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2 := by
      have h0 : 0 ≤ (‖gradLogDensity p x‖ - ‖gradLogDensity q x‖) ^ 2 := sq_nonneg _
      linarith
    have hle : |⟪gradLogDensity p x, gradLogDensity q x⟫_ℝ * p x| ≤
        ‖((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2) * p x +
          ((1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2) * p x‖ := by
      have hnonneg : 0 ≤ ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2) * p x +
          ((1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2) * p x :=
        add_nonneg (mul_nonneg (by positivity) (hp_nonneg x))
          (mul_nonneg (by positivity) (hp_nonneg x))
      rw [Real.norm_of_nonneg hnonneg, abs_mul, abs_of_pos (hreg.pos_p x)]
      calc |⟪gradLogDensity p x, gradLogDensity q x⟫_ℝ| * p x
          ≤ (‖gradLogDensity p x‖ * ‖gradLogDensity q x‖) * p x :=
              mul_le_mul_of_nonneg_right hcs (hp_nonneg x)
        _ ≤ ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2 +
              (1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2) * p x :=
              mul_le_mul_of_nonneg_right hsq (hp_nonneg x)
        _ = ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2) * p x +
              ((1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2) * p x := by ring
    exact hle
  have hflux_zero : ∀ k : Fin m,
      ∫ x, fderiv ℝ (fun y ↦ p y * fderiv ℝ (fun z ↦ Real.log (q z)) y (coordVec k)) x
        (coordVec k) = 0 := by
    intro k
    let proj_k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj k
    let F : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ p y * proj_k (gradLogDensity q y)
    have hFeq : (fun y ↦ p y * fderiv ℝ (fun z ↦ Real.log (q z)) y (coordVec k)) = F := by
      ext y; exact congrArg (p y * ·) (gradLogDensity_apply q y k).symm
    rw [hFeq]
    have hFdiff : Differentiable ℝ F :=
      hp_diff.mul (proj_k.differentiable.comp hreg.differentiable_gradLog_q)
    have hFint : Integrable (fun x ↦ fderiv ℝ F x (coordVec k)) := by
      rw [← hFeq]; exact hreg.integrable_fluxDeriv k
    have hFtend : Tendsto F (cocompact _) (𝓝 0) := by
      have hcomp := proj_k.continuous.continuousAt.tendsto.comp hreg.tendsto_boundaryFlux
      have h0 : proj_k 0 = 0 := map_zero proj_k
      have hFn : proj_k ∘ (fun x ↦ p x • gradLogDensity q x) = F := by
        ext x; simp [F, map_smul, smul_eq_mul]
      rwa [hFn, h0] at hcomp
    exact integral_coordDeriv_eq_zero hFdiff k hFint hFtend
  have hibp_sum : ∫ x, (⟪gradLogDensity p x, gradLogDensity q x⟫_ℝ +
      laplacianLogDensity q x) * p x = 0 := by
    have hcongr : (fun x ↦ (⟪gradLogDensity p x, gradLogDensity q x⟫_ℝ +
        laplacianLogDensity q x) * p x) =
        fun x ↦ ∑ k : Fin m,
          fderiv ℝ (fun y ↦ p y * fderiv ℝ (fun z ↦ Real.log (q z)) y (coordVec k)) x
            (coordVec k) := by
      ext x
      rw [mul_comm]
      exact inner_gradLog_add_laplacian_eq hreg.pos_p hp_diff hreg.differentiable_gradLog_q x
    rw [hcongr, integral_finsetSum Finset.univ fun k _ ↦ hreg.integrable_fluxDeriv k]
    simp [hflux_zero]
  have hibp_eq : ∫ x, ⟪gradLogDensity p x, gradLogDensity q x⟫_ℝ * p x =
      - ∫ x, laplacianLogDensity q x * p x := by
    have hadd_zero :
        (∫ x, ⟪gradLogDensity p x, gradLogDensity q x⟫_ℝ * p x) +
          ∫ x, laplacianLogDensity q x * p x = 0 := by
      rw [← integral_add hinner_int hreg.integrable_laplacianLog_q]
      simpa [add_mul] using hibp_sum
    linarith
  have hL : Integrable (fun x ↦
      ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2 - ⟪gradLogDensity p x, gradLogDensity q x⟫_ℝ) *
        p x) := by
    have heq : (fun x ↦
        ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2 - ⟪gradLogDensity p x, gradLogDensity q x⟫_ℝ) *
          p x) =
        fun x ↦ ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2) * p x -
          ⟪gradLogDensity p x, gradLogDensity q x⟫_ℝ * p x := by ext x; ring
    rw [heq]; exact hA.sub hinner_int
  have hR : Integrable (fun x ↦
      ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2 + (1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2) * p x) := by
    have heq : (fun x ↦
        ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2 + (1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2) * p x) =
        fun x ↦ ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2) * p x +
          ((1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2) * p x := by ext x; ring
    rw [heq]; exact hA.add hC
  have hptL : ∀ x,
      (1 / 2 : ℝ) * ‖gradLogDensity p x - gradLogDensity q x‖ ^ 2 * p x =
        ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2 - ⟪gradLogDensity p x, gradLogDensity q x⟫_ℝ) *
          p x + ((1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2) * p x := by
    intro x
    rw [norm_sub_sq_real]
    ring
  have hptR : ∀ x,
      ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2 + hyvarinenScore q x) * p x =
        ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2 + (1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2) * p x +
          laplacianLogDensity q x * p x := by
    intro x
    rw [hyvarinenScore_def]
    ring
  rw [fisherDivergence_def]
  simp_rw [hptL, hptR]
  rw [integral_add hL hC, integral_add hR hD]
  have hL_eq :
      (∫ x, ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2 -
        ⟪gradLogDensity p x, gradLogDensity q x⟫_ℝ) * p x) =
      (∫ x, ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2) * p x) -
        ∫ x, ⟪gradLogDensity p x, gradLogDensity q x⟫_ℝ * p x := by
    have heq : (fun x ↦
        ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2 - ⟪gradLogDensity p x, gradLogDensity q x⟫_ℝ) *
          p x) =
        fun x ↦ ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2) * p x -
          ⟪gradLogDensity p x, gradLogDensity q x⟫_ℝ * p x := by ext x; ring
    rw [heq]
    exact integral_sub hA hinner_int
  have hR_eq :
      (∫ x, ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2 +
        (1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2) * p x) =
      (∫ x, ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2) * p x) +
        ∫ x, ((1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2) * p x := by
    have heq : (fun x ↦
        ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2 + (1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2) * p x) =
        fun x ↦ ((1 / 2 : ℝ) * ‖gradLogDensity p x‖ ^ 2) * p x +
          ((1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2) * p x := by ext x; ring
    rw [heq]
    exact integral_add hA hC
  linarith [hL_eq, hR_eq, hibp_eq]

/-- Integrability of `x ↦ hyvarinenScore q x * p x` under `HasHyvarinenRegularity p q`. -/
theorem HasHyvarinenRegularity.integrable_hyvarinenScore_mul
    {p q : EuclideanSpace ℝ (Fin m) → ℝ} (hreg : HasHyvarinenRegularity p q) :
    Integrable (fun x ↦ hyvarinenScore q x * p x) := by
  have hC : Integrable (fun x ↦ ((1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2) * p x) := by
    have heq : (fun x ↦ ((1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2) * p x) =
        fun x ↦ (1 / 2 : ℝ) * (‖gradLogDensity q x‖ ^ 2 * p x) := by ext x; ring
    rw [heq]; exact hreg.integrable_sqNorm_gradLog_q.const_mul (1 / 2)
  have heq : (fun x ↦ hyvarinenScore q x * p x) =
      fun x ↦ ((1 / 2 : ℝ) * ‖gradLogDensity q x‖ ^ 2) * p x + laplacianLogDensity q x * p x := by
    ext x; rw [hyvarinenScore_def]; ring
  rw [heq]
  exact hC.add hreg.integrable_laplacianLog_q

/-- **Expected Hyvärinen score difference as Fisher divergence**:
Under `HasHyvarinenRegularity r p` and `HasHyvarinenRegularity r q`, the expected difference of
Hyvärinen scores under density `r` equals the difference of Fisher divergences:
`∫ x, (hyvarinenScore p x - hyvarinenScore q x) * r x = D_F(r ‖ p) - D_F(r ‖ q)`. -/
theorem integral_hyvarinenScore_diff {r p q : EuclideanSpace ℝ (Fin m) → ℝ}
    (hrp : HasHyvarinenRegularity r p) (hrq : HasHyvarinenRegularity r q) :
    ∫ x, (hyvarinenScore p x - hyvarinenScore q x) * r x =
      fisherDivergence r p - fisherDivergence r q := by
  have hFp := hrp.fisherDivergence_eq_integral_hyvarinenScore
  have hFq := hrq.fisherDivergence_eq_integral_hyvarinenScore
  have hA : Integrable (fun x ↦ ((1 / 2 : ℝ) * ‖gradLogDensity r x‖ ^ 2) * r x) := by
    have heq : (fun x ↦ ((1 / 2 : ℝ) * ‖gradLogDensity r x‖ ^ 2) * r x) =
        fun x ↦ (1 / 2 : ℝ) * (‖gradLogDensity r x‖ ^ 2 * r x) := by ext x; ring
    rw [heq]; exact hrp.integrable_sqNorm_gradLog_p.const_mul (1 / 2)
  have hSp := hrp.integrable_hyvarinenScore_mul
  have hSq := hrq.integrable_hyvarinenScore_mul
  have hptp : (fun x ↦ ((1 / 2 : ℝ) * ‖gradLogDensity r x‖ ^ 2 + hyvarinenScore p x) * r x) =
      fun x ↦ ((1 / 2 : ℝ) * ‖gradLogDensity r x‖ ^ 2) * r x + hyvarinenScore p x * r x := by
    ext x; ring
  have hptq : (fun x ↦ ((1 / 2 : ℝ) * ‖gradLogDensity r x‖ ^ 2 + hyvarinenScore q x) * r x) =
      fun x ↦ ((1 / 2 : ℝ) * ‖gradLogDensity r x‖ ^ 2) * r x + hyvarinenScore q x * r x := by
    ext x; ring
  rw [hptp, integral_add hA hSp] at hFp
  rw [hptq, integral_add hA hSq] at hFq
  have hptdiff : (fun x ↦ (hyvarinenScore p x - hyvarinenScore q x) * r x) =
      fun x ↦ hyvarinenScore p x * r x - hyvarinenScore q x * r x := by
    ext x; ring
  rw [hptdiff, integral_sub hSp hSq]
  linarith

/-- **Expected Hyvärinen score excess equals Fisher divergence**:
Under `HasHyvarinenRegularity p p` and `HasHyvarinenRegularity p q`,
`∫ x, (hyvarinenScore q x - hyvarinenScore p x) * p x = D_F(p ‖ q)`. -/
theorem HasHyvarinenRegularity.integral_hyvarinenScore_sub
    {p q : EuclideanSpace ℝ (Fin m) → ℝ}
    (hpp : HasHyvarinenRegularity p p) (hpq : HasHyvarinenRegularity p q) :
    ∫ x, (hyvarinenScore q x - hyvarinenScore p x) * p x = fisherDivergence p q := by
  have hdiff := integral_hyvarinenScore_diff hpq hpp
  rwa [fisherDivergence_self, sub_zero] at hdiff

/-- **Properness of the Hyvärinen score**: under `HasHyvarinenRegularity p p` and
`HasHyvarinenRegularity p q`, the true density `p` achieves expected Hyvärinen score at most
that of any postulated density `q`. -/
theorem HasHyvarinenRegularity.integral_hyvarinenScore_le
    {p q : EuclideanSpace ℝ (Fin m) → ℝ}
    (hpp : HasHyvarinenRegularity p p) (hpq : HasHyvarinenRegularity p q) :
    ∫ x, hyvarinenScore p x * p x ≤ ∫ x, hyvarinenScore q x * p x := by
  have hsub := hpp.integral_hyvarinenScore_sub hpq
  have hnonneg : 0 ≤ fisherDivergence p q :=
    fisherDivergence_nonneg (fun x ↦ (hpp.pos_p x).le) q
  have hpt : (fun x ↦ (hyvarinenScore q x - hyvarinenScore p x) * p x) =
      fun x ↦ hyvarinenScore q x * p x - hyvarinenScore p x * p x := by
    ext x; ring
  rw [hpt, integral_sub hpq.integrable_hyvarinenScore_mul hpp.integrable_hyvarinenScore_mul]
    at hsub
  linarith

/-- **Strict properness of the Hyvärinen score**: whenever `D_F(p ‖ q) > 0`,
`∫ x, hyvarinenScore p x * p x < ∫ x, hyvarinenScore q x * p x`. -/
theorem HasHyvarinenRegularity.integral_hyvarinenScore_lt
    {p q : EuclideanSpace ℝ (Fin m) → ℝ}
    (hpp : HasHyvarinenRegularity p p) (hpq : HasHyvarinenRegularity p q)
    (hDF_pos : 0 < fisherDivergence p q) :
    ∫ x, hyvarinenScore p x * p x < ∫ x, hyvarinenScore q x * p x := by
  have hsub := hpp.integral_hyvarinenScore_sub hpq
  have hpt : (fun x ↦ (hyvarinenScore q x - hyvarinenScore p x) * p x) =
      fun x ↦ hyvarinenScore q x * p x - hyvarinenScore p x * p x := by
    ext x; ring
  rw [hpt, integral_sub hpq.integrable_hyvarinenScore_mul hpp.integrable_hyvarinenScore_mul]
    at hsub
  linarith

end ScoreMatching

end InformationTheory
