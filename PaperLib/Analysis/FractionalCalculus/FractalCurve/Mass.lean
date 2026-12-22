module

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Self-Similar Planar Fractal Curves, Fractal Mass, and $\gamma$-Dimension

This module develops the foundational definitions and basic theory of Parvate–Gangal
$F^\alpha$-calculus on fractal curves in $\mathbb{R}^n$: planar similarity maps and
self-similar curve parameterizations, the subdivision $\alpha$-mass
$\sigma^\alpha[\mathfrak{F}, P]$, coarse-grained mass $\gamma_\delta^\alpha(\mathfrak{F}, a, b)$,
fractal mass $\gamma^\alpha(\mathfrak{F}, a, b)$, the rise function $S_{\mathfrak{F}}^\alpha(v)$,
the staircase function $J(\theta)$, and the $\gamma$-dimension $\dim_\gamma(\mathfrak{F})$
with its critical threshold theorem, unit-segment computation ($\dim_\gamma = 1$), and
an abstract non-threshold mass-profile separation counterexample.

## Main declarations

- `PaperLib.FractalCurveCalculus.similarityMatrix2D`,
  `PaperLib.FractalCurveCalculus.similarityMap2D`,
  `PaperLib.FractalCurveCalculus.IsSelfSimilarGenerator2D`,
  `PaperLib.FractalCurveCalculus.isSelfSimilarGenerator2D_uniform`,
  `PaperLib.FractalCurveCalculus.selfSimilarStep2D`,
  `PaperLib.FractalCurveCalculus.selfSimilarParamRHS2D`,
  `PaperLib.FractalCurveCalculus.IsSelfSimilarParam2D`,
  `PaperLib.FractalCurveCalculus.isSelfSimilarParam2D_linear`:
  planar scaling-rotation maps, self-similar generator families, iterative affine step maps,
  and self-similar curve parameterizations on $[0, 1]$ with norm identities and positive/negative
  witnesses.
- `PaperLib.FractalCurveCalculus.sigmaAlpha`,
  `PaperLib.FractalCurveCalculus.exists_subdivision_mesh_le`,
  `PaperLib.FractalCurveCalculus.gammaDelta`,
  `PaperLib.FractalCurveCalculus.HasFractalMass`,
  `PaperLib.FractalCurveCalculus.fractalMass`,
  `PaperLib.FractalCurveCalculus.riseFunction`,
  `PaperLib.FractalCurveCalculus.staircaseFunction`:
  subdivision $\alpha$-mass on `IntervalSubdivision`, coarse-grained mass $\gamma_\delta^\alpha$,
  fractal mass limit $\gamma^\alpha$, signed rise function, and inverse-parameterized staircase
  function.
- `PaperLib.FractalCurveCalculus.HasInfiniteFractalMass`,
  `PaperLib.FractalCurveCalculus.gammaDimInf`,
  `PaperLib.FractalCurveCalculus.gammaDimSup`,
  `PaperLib.FractalCurveCalculus.IsCriticalGammaDim`,
  `PaperLib.FractalCurveCalculus.isCriticalGammaDim_smul_unit`,
  `PaperLib.FractalCurveCalculus.gammaDimInf_eq_gammaDimSup`,
  `PaperLib.FractalCurveCalculus.gammaDimInfProfile`,
  `PaperLib.FractalCurveCalculus.gammaDimSupProfile`,
  `PaperLib.FractalCurveCalculus.nonThresholdMassProfile`,
  `PaperLib.FractalCurveCalculus.exists_gammaDimInfProfile_ne_gammaDimSupProfile`:
  infinite fractal mass, lower/upper $\gamma$-dimensions, critical threshold equality, the
  unit-speed segment witness $\dim_\gamma = 1$, and a sharp separation counterexample for
  antitone mass profiles lacking a single critical threshold.

## References

- A. Parvate, S. Satin, A. D. Gangal, *Calculus on fractal curves in $\mathbb{R}^n$*, Fractals
  19 (2011), 15–27, doi:10.1142/s0218348x1100518x.
- A. Parvate, A. D. Gangal, *Calculus on fractal subsets of real line — I: Formulation*, Fractals
  17 (2009), 53–81, doi:10.1142/s0218348x09004181.
* Alireza Khalili Golmankhaneh, Palle E. T. Jørgensen, Dimiter Prodanov, *Fractal Calculus to
  Derive Fractal Frenet Equations for Fractal Curves*, arXiv:2404.07996 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.FractalCurveCalculus

/-! ### Planar similarity maps and self-similar curves -/

section SelfSimilar

/-- The `2 × 2` planar similarity matrix with scaling factor `s` and rotation angle `θ`. -/
noncomputable def similarityMatrix2D (s θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => s * Real.cos θ
    | ⟨0, _⟩, ⟨1, _⟩ => -(s * Real.sin θ)
    | ⟨1, _⟩, ⟨0, _⟩ => s * Real.sin θ
    | ⟨1, _⟩, ⟨1, _⟩ => s * Real.cos θ

/-- Explicit unfolding of `similarityMatrix2D`. -/
theorem similarityMatrix2D_def (s θ : ℝ) :
    similarityMatrix2D s θ =
      Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => s * Real.cos θ
        | ⟨0, _⟩, ⟨1, _⟩ => -(s * Real.sin θ)
        | ⟨1, _⟩, ⟨0, _⟩ => s * Real.sin θ
        | ⟨1, _⟩, ⟨1, _⟩ => s * Real.cos θ := by rfl

/-- Top-left entry of `similarityMatrix2D s θ`. -/
@[simp, grind =]
theorem similarityMatrix2D_apply_zero_zero (s θ : ℝ) :
    similarityMatrix2D s θ 0 0 = s * Real.cos θ := by rfl

/-- Top-right entry of `similarityMatrix2D s θ`. -/
@[simp, grind =]
theorem similarityMatrix2D_apply_zero_one (s θ : ℝ) :
    similarityMatrix2D s θ 0 1 = -(s * Real.sin θ) := by rfl

/-- Bottom-left entry of `similarityMatrix2D s θ`. -/
@[simp, grind =]
theorem similarityMatrix2D_apply_one_zero (s θ : ℝ) :
    similarityMatrix2D s θ 1 0 = s * Real.sin θ := by rfl

/-- Bottom-right entry of `similarityMatrix2D s θ`. -/
@[simp, grind =]
theorem similarityMatrix2D_apply_one_one (s θ : ℝ) :
    similarityMatrix2D s θ 1 1 = s * Real.cos θ := by rfl

/-- Planar similarity transformation `r ↦ Q(s, θ) r` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def similarityMap2D (s θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (Matrix.mulVec (similarityMatrix2D s θ) r.ofLp)

/-- Explicit unfolding of `similarityMap2D`. -/
theorem similarityMap2D_def (s θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    similarityMap2D s θ r =
      WithLp.toLp 2 (Matrix.mulVec (similarityMatrix2D s θ) r.ofLp) := by rfl

/-- First coordinate of `similarityMap2D s θ r`. -/
@[simp, grind =]
theorem similarityMap2D_apply_zero (s θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    similarityMap2D s θ r 0 = s * (Real.cos θ * r 0 - Real.sin θ * r 1) := by
  rw [similarityMap2D_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    similarityMatrix2D_apply_zero_zero, similarityMatrix2D_apply_zero_one]
  change s * Real.cos θ * r 0 + -(s * Real.sin θ) * r 1 =
    s * (Real.cos θ * r 0 - Real.sin θ * r 1)
  ring

/-- Second coordinate of `similarityMap2D s θ r`. -/
@[simp, grind =]
theorem similarityMap2D_apply_one (s θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    similarityMap2D s θ r 1 = s * (Real.sin θ * r 0 + Real.cos θ * r 1) := by
  rw [similarityMap2D_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    similarityMatrix2D_apply_one_zero, similarityMatrix2D_apply_one_one]
  change s * Real.sin θ * r 0 + s * Real.cos θ * r 1 =
    s * (Real.sin θ * r 0 + Real.cos θ * r 1)
  ring

/-- `similarityMap2D s θ` maps `0` to `0`. -/
@[simp]
theorem similarityMap2D_zero (s θ : ℝ) : similarityMap2D s θ 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- `similarityMap2D s θ` is additive. -/
theorem similarityMap2D_add (s θ : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    similarityMap2D s θ (r₁ + r₂) = similarityMap2D s θ r₁ + similarityMap2D s θ r₂ := by
  ext i; fin_cases i <;> simp <;> ring

/-- `similarityMap2D s θ` commutes with scalar multiplication. -/
theorem similarityMap2D_smul (s θ c : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    similarityMap2D s θ (c • r) = c • similarityMap2D s θ r := by
  ext i; fin_cases i <;> simp <;> ring

/-- Squared Euclidean norm under `similarityMap2D s θ`: `‖Q r‖^2 = s^2 * ‖r‖^2`. -/
theorem norm_sq_similarityMap2D (s θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    ‖similarityMap2D s θ r‖ ^ 2 = s ^ 2 * ‖r‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    similarityMap2D_apply_zero, similarityMap2D_apply_one]
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    (s * (Real.cos θ * r 0 - Real.sin θ * r 1)) ^ 2 +
        (s * (Real.sin θ * r 0 + Real.cos θ * r 1)) ^ 2
      = s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (r 0 ^ 2 + r 1 ^ 2) := by ring
    _ = s ^ 2 * (r 0 ^ 2 + r 1 ^ 2) := by rw [htrig, mul_one]

/-- Euclidean norm under `similarityMap2D s θ`: `‖Q r‖ = |s| * ‖r‖`. -/
theorem norm_similarityMap2D (s θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    ‖similarityMap2D s θ r‖ = |s| * ‖r‖ := by
  have hsq : ‖similarityMap2D s θ r‖ ^ 2 = (|s| * ‖r‖) ^ 2 := by
    rw [norm_sq_similarityMap2D, mul_pow, sq_abs]
  nlinarith [norm_nonneg (similarityMap2D s θ r), mul_nonneg (abs_nonneg s) (norm_nonneg r)]

private lemma similarityMap2D_zero_angle (s : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    similarityMap2D s 0 r = s • r := by
  ext i; fin_cases i <;> simp

/-- Predicate asserting that `n` planar similarities `(s i, θ i)` form a contractive
self-similar generator family whose sum is the identity on `EuclideanSpace ℝ (Fin 2)`. -/
def IsSelfSimilarGenerator2D (n : ℕ) (s θ : ℕ → ℝ) : Prop :=
  (∀ i < n, 0 < s i ∧ s i < 1) ∧
    ∀ r : EuclideanSpace ℝ (Fin 2), ∑ i ∈ Finset.range n, similarityMap2D (s i) (θ i) r = r

/-- Explicit unfolding of `IsSelfSimilarGenerator2D`. -/
theorem isSelfSimilarGenerator2D_def (n : ℕ) (s θ : ℕ → ℝ) :
    IsSelfSimilarGenerator2D n s θ =
      ((∀ i < n, 0 < s i ∧ s i < 1) ∧
        ∀ r : EuclideanSpace ℝ (Fin 2),
          ∑ i ∈ Finset.range n, similarityMap2D (s i) (θ i) r = r) := by rfl

/-- Characterization of `IsSelfSimilarGenerator2D`. -/
@[grind =]
theorem isSelfSimilarGenerator2D_iff (n : ℕ) (s θ : ℕ → ℝ) :
    IsSelfSimilarGenerator2D n s θ ↔
      (∀ i < n, 0 < s i ∧ s i < 1) ∧
        ∀ r : EuclideanSpace ℝ (Fin 2),
          ∑ i ∈ Finset.range n, similarityMap2D (s i) (θ i) r = r := by rfl

/-- Positive witness: for any `n ≥ 2`, `n` copies of scaling by `(n : ℝ)⁻¹` with angle `0` form
a self-similar generator family. -/
theorem isSelfSimilarGenerator2D_uniform {n : ℕ} (hn : 2 ≤ n) :
    IsSelfSimilarGenerator2D n (fun _ ↦ (n : ℝ)⁻¹) (fun _ ↦ 0) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hmul : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn_pos.ne'
  refine ⟨fun _ _ ↦ ⟨inv_pos.mpr hn_pos, by nlinarith⟩, fun r ↦ ?_⟩
  simp only [similarityMap2D_zero_angle, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hmul, one_smul]

/-- Positive witness: two copies of scaling by `1 / 2` with angle `0` form a self-similar
generator family. -/
theorem isSelfSimilarGenerator2D_two_half :
    IsSelfSimilarGenerator2D 2 (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 0) := by
  refine ⟨fun _ _ ↦ by norm_num, fun r ↦ ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [similarityMap2D_zero_angle]
  rw [← add_smul]
  norm_num

/-- Negative witness: the identically zero scaling sequence never forms a self-similar
generator family. -/
theorem not_isSelfSimilarGenerator2D_zero (n : ℕ) (θ : ℕ → ℝ) :
    ¬ IsSelfSimilarGenerator2D n (fun _ ↦ 0) θ := by
  rintro ⟨hs, hsum⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (hsum e₀)
    simp [e₀] at h0
  · exact lt_irrefl (0 : ℝ) (hs 0 hn).1

/-- The `j`-th affine similarity step `S_j(r) = ∑_{i < j} Q_i(r₀) + Q_j(r)`. -/
noncomputable def selfSimilarStep2D (s θ : ℕ → ℝ) (r₀ : EuclideanSpace ℝ (Fin 2)) (j : ℕ)
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (∑ i ∈ Finset.range j, similarityMap2D (s i) (θ i) r₀) + similarityMap2D (s j) (θ j) r

/-- Explicit unfolding of `selfSimilarStep2D`. -/
theorem selfSimilarStep2D_def (s θ : ℕ → ℝ) (r₀ : EuclideanSpace ℝ (Fin 2)) (j : ℕ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    selfSimilarStep2D s θ r₀ j r =
      (∑ i ∈ Finset.range j, similarityMap2D (s i) (θ i) r₀) +
        similarityMap2D (s j) (θ j) r := by rfl

/-- At `j = 0`, `selfSimilarStep2D` reduces to the linear map `similarityMap2D (s 0) (θ 0)`. -/
theorem selfSimilarStep2D_zero_left (s θ : ℕ → ℝ) (r₀ r : EuclideanSpace ℝ (Fin 2)) :
    selfSimilarStep2D s θ r₀ 0 r = similarityMap2D (s 0) (θ 0) r := by
  simp [selfSimilarStep2D_def]

/-- Endpoint gluing identity `S_j(r₀) = S_{j+1}(0)` connecting consecutive similarity pieces. -/
theorem selfSimilarStep2D_at_generator (s θ : ℕ → ℝ) (r₀ : EuclideanSpace ℝ (Fin 2)) (j : ℕ) :
    selfSimilarStep2D s θ r₀ j r₀ = selfSimilarStep2D s θ r₀ (j + 1) 0 := by
  simp [selfSimilarStep2D_def, Finset.sum_range_succ]

/-- For a self-similar generator family of length `n > 0`, the final step satisfies
`S_{n - 1}(r₀) = r₀`. -/
theorem selfSimilarStep2D_last_at_generator {n : ℕ} (hn : 0 < n) {s θ : ℕ → ℝ}
    (hgen : IsSelfSimilarGenerator2D n s θ) (r₀ : EuclideanSpace ℝ (Fin 2)) :
    selfSimilarStep2D s θ r₀ (n - 1) r₀ = r₀ := by
  rw [selfSimilarStep2D_def, ← Finset.sum_range_succ, Nat.sub_add_cancel hn]
  exact hgen.2 r₀

/-- Right-hand side of the self-similar parameterization equation at parameter `t`. -/
noncomputable def selfSimilarParamRHS2D (m : ℕ) (s θ : ℕ → ℝ) (r₀ : EuclideanSpace ℝ (Fin 2))
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let k := ⌊(m : ℝ) * t⌋₊
  selfSimilarStep2D s θ r₀ k (u ((m : ℝ) * t - (k : ℝ)))

/-- Explicit unfolding of `selfSimilarParamRHS2D`. -/
theorem selfSimilarParamRHS2D_def (m : ℕ) (s θ : ℕ → ℝ) (r₀ : EuclideanSpace ℝ (Fin 2))
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    selfSimilarParamRHS2D m s θ r₀ u t =
      selfSimilarStep2D s θ r₀ ⌊(m : ℝ) * t⌋₊
        (u ((m : ℝ) * t - (⌊(m : ℝ) * t⌋₊ : ℝ))) := by rfl

/-- Predicate stating that `u : ℝ → EuclideanSpace ℝ (Fin 2)` satisfies the self-similar
parameterization functional equation on `[0, 1]`. -/
def IsSelfSimilarParam2D (m : ℕ) (s θ : ℕ → ℝ) (r₀ : EuclideanSpace ℝ (Fin 2))
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, u t = selfSimilarParamRHS2D m s θ r₀ u t

/-- Explicit unfolding of `IsSelfSimilarParam2D`. -/
theorem isSelfSimilarParam2D_def (m : ℕ) (s θ : ℕ → ℝ) (r₀ : EuclideanSpace ℝ (Fin 2))
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsSelfSimilarParam2D m s θ r₀ u =
      (∀ t ∈ Icc (0 : ℝ) 1, u t = selfSimilarParamRHS2D m s θ r₀ u t) := by rfl

/-- Characterization of `IsSelfSimilarParam2D`. -/
@[grind =]
theorem isSelfSimilarParam2D_iff (m : ℕ) (s θ : ℕ → ℝ) (r₀ : EuclideanSpace ℝ (Fin 2))
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsSelfSimilarParam2D m s θ r₀ u ↔
      ∀ t ∈ Icc (0 : ℝ) 1, u t = selfSimilarParamRHS2D m s θ r₀ u t := by rfl

/-- Any self-similar parameterization with `|s 0| < 1` starts at the origin: `u 0 = 0`. -/
theorem IsSelfSimilarParam2D.apply_zero {m : ℕ} {s θ : ℕ → ℝ} {r₀ : EuclideanSpace ℝ (Fin 2)}
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} (hu : IsSelfSimilarParam2D m s θ r₀ u)
    (hs0 : |s 0| < 1) : u 0 = 0 := by
  have h0 : u 0 = similarityMap2D (s 0) (θ 0) (u 0) := by
    simpa [selfSimilarParamRHS2D_def, selfSimilarStep2D_zero_left] using
      hu 0 ⟨le_rfl, zero_le_one⟩
  have hnorm : ‖u 0‖ = |s 0| * ‖u 0‖ := by
    conv_lhs => rw [h0]
    exact norm_similarityMap2D (s 0) (θ 0) (u 0)
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (u 0)])

/-- Positive witness: the linear segment `t ↦ t • r₀` is a self-similar parameterization for
`m = 2`, constant scaling `1 / 2`, and angle `0`. -/
theorem isSelfSimilarParam2D_linear (r₀ : EuclideanSpace ℝ (Fin 2)) :
    IsSelfSimilarParam2D 2 (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 0) r₀ (fun t ↦ t • r₀) := by
  intro t _
  rw [selfSimilarParamRHS2D_def, selfSimilarStep2D_def]
  simp only [similarityMap2D_zero_angle, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← add_smul]
  congr 1; push_cast; ring

/-- Negative witness: a nonzero constant curve is never a self-similar parameterization when
`|s 0| < 1`. -/
theorem not_isSelfSimilarParam2D_const (m : ℕ) {s θ : ℕ → ℝ} (hs0 : |s 0| < 1)
    (r₀ c : EuclideanSpace ℝ (Fin 2)) (hc : c ≠ 0) :
    ¬ IsSelfSimilarParam2D m s θ r₀ (fun _ ↦ c) := fun h ↦ hc (h.apply_zero hs0)

end SelfSimilar

/-! ### Subdivision mass, coarse-grained mass, rise, and staircase functions -/

section Mass

variable {n : ℕ}

/-- Subdivision `α`-mass `σ^α[u, P] = ∑ i, ‖u(t_{i+1}) - u(t_i)‖^α / Γ(α + 1)` over a finite
subdivision `P : IntervalSubdivision a b`. -/
noncomputable def sigmaAlpha (u : ℝ → EuclideanSpace ℝ (Fin n)) (α : ℝ) {a b : ℝ}
    (P : IntervalSubdivision a b) : ℝ :=
  ∑ i : Fin P.n, ‖u (P.pts i.succ) - u (P.pts i.castSucc)‖ ^ α / Real.Gamma (α + 1)

/-- Explicit unfolding of `sigmaAlpha`. -/
theorem sigmaAlpha_def (u : ℝ → EuclideanSpace ℝ (Fin n)) (α : ℝ) {a b : ℝ}
    (P : IntervalSubdivision a b) :
    sigmaAlpha u α P =
      ∑ i : Fin P.n, ‖u (P.pts i.succ) - u (P.pts i.castSucc)‖ ^ α / Real.Gamma (α + 1) := by rfl

/-- For `0 < α`, the subdivision `α`-mass `sigmaAlpha u α P` is nonnegative. -/
theorem sigmaAlpha_nonneg (u : ℝ → EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α)
    {a b : ℝ} (P : IntervalSubdivision a b) : 0 ≤ sigmaAlpha u α P := by
  rw [sigmaAlpha_def]
  exact Finset.sum_nonneg fun i _ ↦
    div_nonneg (Real.rpow_nonneg (norm_nonneg _) α) (Real.Gamma_pos_of_pos (by linarith)).le

/-- On the single-cell uniform subdivision of `[a, b]`, `sigmaAlpha` equals
`‖u b - u a‖^α / Γ(α + 1)`. -/
theorem sigmaAlpha_uniform_one (u : ℝ → EuclideanSpace ℝ (Fin n)) (α : ℝ) {a b : ℝ}
    (hab : a ≤ b) :
    sigmaAlpha u α (IntervalSubdivision.uniform hab 1 Nat.one_pos) =
      ‖u b - u a‖ ^ α / Real.Gamma (α + 1) := by
  rw [sigmaAlpha_def]
  change ∑ i : Fin 1,
      ‖u ((IntervalSubdivision.uniform hab 1 Nat.one_pos).pts i.succ) -
        u ((IntervalSubdivision.uniform hab 1 Nat.one_pos).pts i.castSucc)‖ ^ α /
        Real.Gamma (α + 1) = _
  simp [IntervalSubdivision.uniform_pts]

/-- Every compact interval `[a, b]` (`a ≤ b`) admits a finite subdivision of mesh at most `δ`
for any `δ > 0`. -/
theorem exists_subdivision_mesh_le {a b : ℝ} (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : IntervalSubdivision a b, P.mesh ≤ δ := by
  let k : ℕ := ⌊(b - a) / δ⌋₊ + 1
  refine ⟨IntervalSubdivision.uniform hab k (Nat.succ_pos _), ?_⟩
  rw [IntervalSubdivision.mesh_uniform]
  have hk : (b - a) / δ < (k : ℝ) := by
    dsimp only [k]; push_cast; exact Nat.lt_floor_add_one ((b - a) / δ)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [div_le_iff₀ hkpos]
  have h1 := (div_lt_iff₀ hδ).mp hk
  linarith

/-- Coarse-grained `α`-mass `γ_δ^α(u, a, b) = inf { σ^α[u, P] | P.mesh ≤ δ }`. -/
noncomputable def gammaDelta (u : ℝ → EuclideanSpace ℝ (Fin n)) (α δ a b : ℝ) : ℝ :=
  sInf (sigmaAlpha u α '' {P : IntervalSubdivision a b | P.mesh ≤ δ})

/-- Explicit unfolding of `gammaDelta`. -/
theorem gammaDelta_def (u : ℝ → EuclideanSpace ℝ (Fin n)) (α δ a b : ℝ) :
    gammaDelta u α δ a b =
      sInf (sigmaAlpha u α '' {P : IntervalSubdivision a b | P.mesh ≤ δ}) := by rfl

/-- The image of `sigmaAlpha u α` over subdivisions of mesh `≤ δ` is nonempty whenever `a ≤ b`
and `0 < δ`. -/
theorem nonempty_image_sigmaAlpha_mesh_le (u : ℝ → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    (sigmaAlpha u α '' {P : IntervalSubdivision a b | P.mesh ≤ δ}).Nonempty := by
  obtain ⟨P, hP⟩ := exists_subdivision_mesh_le hab hδ
  exact ⟨sigmaAlpha u α P, P, hP, rfl⟩

/-- For `0 < α`, the image of `sigmaAlpha u α` over subdivisions of mesh `≤ δ` is bounded below
by `0`. -/
theorem bddBelow_image_sigmaAlpha (u : ℝ → EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : 0 < α) (δ a b : ℝ) :
    BddBelow (sigmaAlpha u α '' {P : IntervalSubdivision a b | P.mesh ≤ δ}) :=
  ⟨0, by rintro _ ⟨P, _, rfl⟩; exact sigmaAlpha_nonneg u hα P⟩

/-- Coarse-grained mass is bounded above by `sigmaAlpha u α P` for every subdivision `P` with
`P.mesh ≤ δ`. -/
theorem gammaDelta_le_sigmaAlpha (u : ℝ → EuclideanSpace ℝ (Fin n)) {α δ a b : ℝ}
    (hα : 0 < α) (P : IntervalSubdivision a b) (hP : P.mesh ≤ δ) :
    gammaDelta u α δ a b ≤ sigmaAlpha u α P :=
  csInf_le (bddBelow_image_sigmaAlpha u hα δ a b) ⟨P, hP, rfl⟩

/-- For `0 < α`, the coarse-grained mass `gammaDelta u α δ a b` is nonnegative. -/
theorem gammaDelta_nonneg (u : ℝ → EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α)
    (δ a b : ℝ) : 0 ≤ gammaDelta u α δ a b :=
  Real.sInf_nonneg <| by rintro _ ⟨P, _, rfl⟩; exact sigmaAlpha_nonneg u hα P

/-- Coarse-grained mass is antitone in the mesh threshold `δ > 0`. -/
theorem gammaDelta_antitone (u : ℝ → EuclideanSpace ℝ (Fin n)) {α a b δ₁ δ₂ : ℝ}
    (hα : 0 < α) (hab : a ≤ b) (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    gammaDelta u α δ₂ a b ≤ gammaDelta u α δ₁ a b :=
  csInf_le_csInf (bddBelow_image_sigmaAlpha u hα δ₂ a b)
    (nonempty_image_sigmaAlpha_mesh_le u α hab hδ₁)
    (Set.image_mono fun _ hP ↦ le_trans hP hδ)

/-- On a degenerate interval `[a, a]`, the coarse-grained mass vanishes for `0 < α` and
`0 < δ`. -/
theorem gammaDelta_self (u : ℝ → EuclideanSpace ℝ (Fin n)) {α δ : ℝ} (hα : 0 < α)
    (hδ : 0 < δ) (a : ℝ) : gammaDelta u α δ a a = 0 := by
  refine le_antisymm ?_ (gammaDelta_nonneg u hα δ a a)
  let P := IntervalSubdivision.uniform (le_refl a) 1 Nat.one_pos
  have hmesh : P.mesh ≤ δ := by
    simp only [P, IntervalSubdivision.mesh_uniform, sub_self, zero_div]; exact hδ.le
  calc
    gammaDelta u α δ a a ≤ sigmaAlpha u α P := gammaDelta_le_sigmaAlpha u hα P hmesh
    _ = ‖u a - u a‖ ^ α / Real.Gamma (α + 1) := sigmaAlpha_uniform_one u α le_rfl
    _ = 0 := by simp [Real.zero_rpow hα.ne']

/-- Predicate asserting that the coarse-grained mass `gammaDelta u α δ a b` converges to `m` as
`δ → 0⁺`. -/
def HasFractalMass (u : ℝ → EuclideanSpace ℝ (Fin n)) (α a b m : ℝ) : Prop :=
  Tendsto (fun δ ↦ gammaDelta u α δ a b) (𝓝[>] 0) (𝓝 m)

/-- Explicit unfolding of `HasFractalMass`. -/
theorem hasFractalMass_def (u : ℝ → EuclideanSpace ℝ (Fin n)) (α a b m : ℝ) :
    HasFractalMass u α a b m =
      Tendsto (fun δ ↦ gammaDelta u α δ a b) (𝓝[>] 0) (𝓝 m) := by rfl

/-- Characterization of `HasFractalMass`. -/
@[simp, grind =]
theorem hasFractalMass_iff (u : ℝ → EuclideanSpace ℝ (Fin n)) (α a b m : ℝ) :
    HasFractalMass u α a b m ↔
      Tendsto (fun δ ↦ gammaDelta u α δ a b) (𝓝[>] 0) (𝓝 m) := by rfl

/-- The fractal `α`-mass `γ^α(u, a, b) = lim_{δ → 0⁺} γ_δ^α(u, a, b)`. -/
noncomputable def fractalMass (u : ℝ → EuclideanSpace ℝ (Fin n)) (α a b : ℝ) : ℝ :=
  limUnder (𝓝[>] 0) (fun δ ↦ gammaDelta u α δ a b)

/-- Explicit unfolding of `fractalMass`. -/
theorem fractalMass_def (u : ℝ → EuclideanSpace ℝ (Fin n)) (α a b : ℝ) :
    fractalMass u α a b = limUnder (𝓝[>] 0) (fun δ ↦ gammaDelta u α δ a b) := by rfl

/-- When `HasFractalMass u α a b m` holds, `fractalMass u α a b` equals `m`. -/
theorem HasFractalMass.fractalMass_eq {u : ℝ → EuclideanSpace ℝ (Fin n)} {α a b m : ℝ}
    (h : HasFractalMass u α a b m) : fractalMass u α a b = m :=
  h.limUnder_eq

/-- Positive witness: on `[a, a]`, every curve has fractal `α`-mass `0` for `0 < α`. -/
theorem hasFractalMass_self (u : ℝ → EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α)
    (a : ℝ) : HasFractalMass u α a a 0 := by
  rw [hasFractalMass_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (gammaDelta_self u hα hδ a).symm

/-- On `[a, a]`, `fractalMass u α a a = 0` for `0 < α`. -/
theorem fractalMass_self (u : ℝ → EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α)
    (a : ℝ) : fractalMass u α a a = 0 :=
  (hasFractalMass_self u hα a).fractalMass_eq

/-- Negative witness: on `[a, a]`, no curve has fractal `α`-mass `1` for `0 < α`. -/
theorem not_hasFractalMass_self_one (u : ℝ → EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : 0 < α) (a : ℝ) : ¬ HasFractalMass u α a a 1 := fun h1 ↦ by
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique h1 (hasFractalMass_self u hα a)
  norm_num at heq

/-- Signed rise function `S_u^α(v)` anchored at `p₀`. -/
noncomputable def riseFunction (u : ℝ → EuclideanSpace ℝ (Fin n)) (α p₀ v : ℝ) : ℝ :=
  if p₀ ≤ v then fractalMass u α p₀ v else -fractalMass u α v p₀

/-- Explicit unfolding of `riseFunction`. -/
theorem riseFunction_def (u : ℝ → EuclideanSpace ℝ (Fin n)) (α p₀ v : ℝ) :
    riseFunction u α p₀ v =
      if p₀ ≤ v then fractalMass u α p₀ v else -fractalMass u α v p₀ := by rfl

/-- Value of `riseFunction` when `p₀ ≤ v`. -/
theorem riseFunction_of_le (u : ℝ → EuclideanSpace ℝ (Fin n)) (α : ℝ) {p₀ v : ℝ}
    (h : p₀ ≤ v) : riseFunction u α p₀ v = fractalMass u α p₀ v := by
  simp [riseFunction_def, h]

/-- Value of `riseFunction` when `v < p₀`. -/
theorem riseFunction_of_lt (u : ℝ → EuclideanSpace ℝ (Fin n)) (α : ℝ) {p₀ v : ℝ}
    (h : v < p₀) : riseFunction u α p₀ v = -fractalMass u α v p₀ := by
  simp [riseFunction_def, not_le.mpr h]

/-- The rise function vanishes at its basepoint `p₀` for `0 < α`. -/
theorem riseFunction_base (u : ℝ → EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α)
    (p₀ : ℝ) : riseFunction u α p₀ p₀ = 0 := by
  rw [riseFunction_of_le u α le_rfl, fractalMass_self u hα p₀]

/-- Staircase function `J(θ) = S_u^α(u⁻¹(θ))` on the ambient space `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def staircaseFunction (u : ℝ → EuclideanSpace ℝ (Fin n)) (α p₀ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  riseFunction u α p₀ (Function.invFun u θ)

/-- Explicit unfolding of `staircaseFunction`. -/
theorem staircaseFunction_def (u : ℝ → EuclideanSpace ℝ (Fin n)) (α p₀ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    staircaseFunction u α p₀ θ = riseFunction u α p₀ (Function.invFun u θ) := by rfl

/-- For an injective parameterization `u`, evaluating `staircaseFunction` at `u t` recovers
`riseFunction u α p₀ t`. -/
@[simp]
theorem staircaseFunction_apply_param {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : Function.Injective u) (α p₀ t : ℝ) :
    staircaseFunction u α p₀ (u t) = riseFunction u α p₀ t := by
  rw [staircaseFunction_def, Function.leftInverse_invFun hu t]

end Mass

/-! ### $\gamma$-dimension, critical threshold, and unit-segment computation -/

section GammaDim

variable {n : ℕ}

/-- Predicate asserting that the coarse-grained mass diverges to `+∞` as `δ → 0⁺`. -/
def HasInfiniteFractalMass (u : ℝ → EuclideanSpace ℝ (Fin n)) (α a b : ℝ) : Prop :=
  Tendsto (fun δ ↦ gammaDelta u α δ a b) (𝓝[>] 0) atTop

/-- Explicit unfolding of `HasInfiniteFractalMass`. -/
theorem hasInfiniteFractalMass_def (u : ℝ → EuclideanSpace ℝ (Fin n)) (α a b : ℝ) :
    HasInfiniteFractalMass u α a b =
      Tendsto (fun δ ↦ gammaDelta u α δ a b) (𝓝[>] 0) atTop := by rfl

/-- Characterization of `HasInfiniteFractalMass`. -/
@[simp, grind =]
theorem hasInfiniteFractalMass_iff (u : ℝ → EuclideanSpace ℝ (Fin n)) (α a b : ℝ) :
    HasInfiniteFractalMass u α a b ↔
      Tendsto (fun δ ↦ gammaDelta u α δ a b) (𝓝[>] 0) atTop := by rfl

/-- Infinite fractal mass is incompatible with any finite fractal mass limit `m`. -/
theorem HasInfiniteFractalMass.not_hasFractalMass {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {α a b : ℝ} (h : HasInfiniteFractalMass u α a b) (m : ℝ) :
    ¬ HasFractalMass u α a b m :=
  not_tendsto_nhds_of_tendsto_atTop h m

/-- Negative witness: on `[a, a]`, no curve has infinite fractal mass for `0 < α`. -/
theorem not_hasInfiniteFractalMass_self (u : ℝ → EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : 0 < α) (a : ℝ) : ¬ HasInfiniteFractalMass u α a a := fun hinf ↦
  hinf.not_hasFractalMass 0 (hasFractalMass_self u hα a)

private lemma sum_sub_pts_eq {a b : ℝ} (P : IntervalSubdivision a b) :
    ∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) = b - a := by
  have htelescope : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ),
      ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
    intro m
    induction m with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      have hih := ih (fun j : Fin (m + 1) ↦ f j.castSucc)
      have hcast : ∀ i : Fin m,
          f i.castSucc.succ - f i.castSucc.castSucc =
            f i.succ.castSucc - f i.castSucc.castSucc := fun _ ↦ rfl
      simp_rw [hcast]
      rw [hih]
      change f (Fin.last m).castSucc - f 0 + (f (Fin.last (m + 1)) - f (Fin.last m).castSucc) =
        f (Fin.last (m + 1)) - f 0
      ring
  rw [htelescope P.n P.pts, P.pts_last, P.pts_zero]

private lemma sigmaAlpha_smul_unit {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (α : ℝ) {a b : ℝ} (P : IntervalSubdivision a b) :
    sigmaAlpha (fun t : ℝ ↦ t • v) α P =
      (∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) ^ α) / Real.Gamma (α + 1) := by
  rw [sigmaAlpha_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnorm : ‖P.pts i.succ • v - P.pts i.castSucc • v‖ = P.pts i.succ - P.pts i.castSucc := by
    rw [← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (P.sub_nonneg_pts i)]
  rw [hnorm]

private lemma tendsto_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun δ : ℝ ↦ δ ^ r) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun δ : ℝ ↦ δ ^ r) := Real.continuous_rpow_const hr.le
  simpa [Real.zero_rpow hr.ne'] using
    (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/-- For a unit-speed line segment `t ↦ t • v` (`‖v‖ = 1`) on `[a, b]` (`a < b`), the fractal
`α`-mass is infinite whenever `0 < α < 1`. -/
theorem hasInfiniteFractalMass_smul_unit {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {a b α : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α < 1) :
    HasInfiniteFractalMass (fun t : ℝ ↦ t • v) α a b := by
  rw [hasInfiniteFractalMass_iff]
  have hΓpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hlower : ∀ δ : ℝ, 0 < δ →
      ((b - a) / Real.Gamma (α + 1)) * (δ ^ (1 - α))⁻¹ ≤
        gammaDelta (fun t : ℝ ↦ t • v) α δ a b := by
    intro δ hδ
    rw [gammaDelta_def]
    refine le_csInf (nonempty_image_sigmaAlpha_mesh_le _ α hab.le hδ) ?_
    rintro _ ⟨P, hP, rfl⟩
    rw [sigmaAlpha_smul_unit hv α P]
    have hsum : b - a ≤ (∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) ^ α) * δ ^ (1 - α) := by
      rw [← sum_sub_pts_eq P, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      set d := P.pts i.succ - P.pts i.castSucc
      have hd0 : 0 ≤ d := P.sub_nonneg_pts i
      have hdδ : d ≤ δ := (P.sub_le_mesh i).trans hP
      rcases eq_or_lt_of_le hd0 with hzero | hpos
      · simp [← hzero, Real.zero_rpow hα0.ne']
      · calc
          d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
          _ = d ^ (α + (1 - α)) := by ring_nf
          _ = d ^ α * d ^ (1 - α) := Real.rpow_add hpos α (1 - α)
          _ ≤ d ^ α * δ ^ (1 - α) := by gcongr
    have hdiv : (b - a) * (δ ^ (1 - α))⁻¹ ≤
        ∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) ^ α := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hδ (1 - α))]
      exact hsum
    simpa [div_mul_eq_mul_div] using div_le_div_of_nonneg_right hdiv hΓpos.le
  have hrpow : Tendsto (fun δ : ℝ ↦ δ ^ (1 - α)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_rpow_nhdsGT_zero h1α)
      (by filter_upwards [self_mem_nhdsWithin] with δ hδ; exact Real.rpow_pos_of_pos hδ (1 - α))
  have hbound : Tendsto (fun δ : ℝ ↦ ((b - a) / Real.Gamma (α + 1)) * (δ ^ (1 - α))⁻¹)
      (𝓝[>] 0) atTop :=
    hrpow.inv_tendsto_nhdsGT_zero.const_mul_atTop (div_pos (sub_pos.mpr hab) hΓpos)
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hbound
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact hlower δ hδ

/-- For a unit-speed line segment `t ↦ t • v` (`‖v‖ = 1`) on `[a, b]` (`a < b`), the fractal
`α`-mass vanishes whenever `1 < α`. -/
theorem hasFractalMass_smul_unit_zero_of_one_lt {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ = 1) {a b α : ℝ} (hab : a < b) (hα1 : 1 < α) :
    HasFractalMass (fun t : ℝ ↦ t • v) α a b 0 := by
  rw [hasFractalMass_iff]
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hαsub : 0 < α - 1 := sub_pos.mpr hα1
  have hΓpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hupper : ∀ δ : ℝ, 0 < δ →
      gammaDelta (fun t : ℝ ↦ t • v) α δ a b ≤
        ((b - a) / Real.Gamma (α + 1)) * δ ^ (α - 1) := by
    intro δ hδ
    obtain ⟨P, hP⟩ := exists_subdivision_mesh_le hab.le hδ
    calc
      gammaDelta (fun t : ℝ ↦ t • v) α δ a b ≤ sigmaAlpha (fun t : ℝ ↦ t • v) α P :=
        gammaDelta_le_sigmaAlpha _ hα0 P hP
      _ = (∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) ^ α) / Real.Gamma (α + 1) :=
        sigmaAlpha_smul_unit hv α P
      _ ≤ ((b - a) * δ ^ (α - 1)) / Real.Gamma (α + 1) := by
        refine div_le_div_of_nonneg_right ?_ hΓpos.le
        rw [← sum_sub_pts_eq P, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        set d := P.pts i.succ - P.pts i.castSucc
        have hd0 : 0 ≤ d := P.sub_nonneg_pts i
        have hdδ : d ≤ δ := (P.sub_le_mesh i).trans hP
        rcases eq_or_lt_of_le hd0 with hzero | hpos
        · simp [← hzero, Real.zero_rpow hα0.ne']
        · calc
            d ^ α = d ^ (1 + (α - 1)) := by ring_nf
            _ = d ^ (1 : ℝ) * d ^ (α - 1) := Real.rpow_add hpos 1 (α - 1)
            _ = d * d ^ (α - 1) := by rw [Real.rpow_one]
            _ ≤ d * δ ^ (α - 1) := by gcongr
      _ = ((b - a) / Real.Gamma (α + 1)) * δ ^ (α - 1) := by ring
  have hlim : Tendsto (fun δ : ℝ ↦ ((b - a) / Real.Gamma (α + 1)) * δ ^ (α - 1))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_nhdsGT_zero hαsub).const_mul ((b - a) / Real.Gamma (α + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun δ ↦ gammaDelta_nonneg _ hα0 δ a b) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact hupper δ hδ

/-- Lower `γ`-dimension `inf { α > 0 | γ^α(u, a, b) = 0 }`. -/
noncomputable def gammaDimInf (u : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) : ℝ :=
  sInf {α : ℝ | 0 < α ∧ HasFractalMass u α a b 0}

/-- Explicit unfolding of `gammaDimInf`. -/
theorem gammaDimInf_def (u : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    gammaDimInf u a b = sInf {α : ℝ | 0 < α ∧ HasFractalMass u α a b 0} := by rfl

/-- Upper `γ`-dimension `sup { α > 0 | γ^α(u, a, b) = ∞ }`. -/
noncomputable def gammaDimSup (u : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) : ℝ :=
  sSup {α : ℝ | 0 < α ∧ HasInfiniteFractalMass u α a b}

/-- Explicit unfolding of `gammaDimSup`. -/
theorem gammaDimSup_def (u : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    gammaDimSup u a b = sSup {α : ℝ | 0 < α ∧ HasInfiniteFractalMass u α a b} := by rfl

/-- Predicate stating that `d > 0` is the sharp critical `γ`-dimension threshold of `u` on
`[a, b]`: the fractal mass is infinite for `0 < α < d` and vanishes for `d < α`. -/
def IsCriticalGammaDim (u : ℝ → EuclideanSpace ℝ (Fin n)) (a b d : ℝ) : Prop :=
  0 < d ∧
    (∀ α : ℝ, 0 < α → α < d → HasInfiniteFractalMass u α a b) ∧
    (∀ α : ℝ, d < α → HasFractalMass u α a b 0)

/-- Explicit unfolding of `IsCriticalGammaDim`. -/
theorem isCriticalGammaDim_def (u : ℝ → EuclideanSpace ℝ (Fin n)) (a b d : ℝ) :
    IsCriticalGammaDim u a b d =
      (0 < d ∧
        (∀ α : ℝ, 0 < α → α < d → HasInfiniteFractalMass u α a b) ∧
        (∀ α : ℝ, d < α → HasFractalMass u α a b 0)) := by rfl

/-- Characterization of `IsCriticalGammaDim`. -/
@[grind =]
theorem isCriticalGammaDim_iff (u : ℝ → EuclideanSpace ℝ (Fin n)) (a b d : ℝ) :
    IsCriticalGammaDim u a b d ↔
      0 < d ∧
        (∀ α : ℝ, 0 < α → α < d → HasInfiniteFractalMass u α a b) ∧
        (∀ α : ℝ, d < α → HasFractalMass u α a b 0) := by rfl

/-- Positive witness: a unit-speed line segment on `[a, b]` (`a < b`) has critical
`γ`-dimension `1`. -/
theorem isCriticalGammaDim_smul_unit {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {a b : ℝ} (hab : a < b) : IsCriticalGammaDim (fun t : ℝ ↦ t • v) a b 1 :=
  ⟨zero_lt_one,
    fun _ hα0 hα1 ↦ hasInfiniteFractalMass_smul_unit hv hab hα0 hα1,
    fun _ hα1 ↦ hasFractalMass_smul_unit_zero_of_one_lt hv hab hα1⟩

/-- Negative witness: no curve on a degenerate interval `[a, a]` has a positive critical
`γ`-dimension. -/
theorem not_isCriticalGammaDim_self (u : ℝ → EuclideanSpace ℝ (Fin n)) (a d : ℝ) :
    ¬ IsCriticalGammaDim u a a d := by
  rintro ⟨hd, hinf, _⟩
  exact not_hasInfiniteFractalMass_self u (half_pos hd) a
    (hinf (d / 2) (half_pos hd) (half_lt_self hd))

private lemma sInf_eq_of_Ioi {S : Set ℝ} {d : ℝ}
    (hgt : ∀ α : ℝ, d < α → α ∈ S) (hlb : ∀ α ∈ S, d ≤ α) : sInf S = d := by
  have hne : S.Nonempty := ⟨d + 1, hgt (d + 1) (by linarith)⟩
  refine le_antisymm ?_ (le_csInf hne hlb)
  exact le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨d, hlb⟩ (hgt (d + ε) (by linarith))

private lemma sSup_eq_of_Ioo {T : Set ℝ} {d : ℝ} (hd : 0 < d)
    (hlt : ∀ α : ℝ, 0 < α → α < d → α ∈ T) (hub : ∀ α ∈ T, α ≤ d) : sSup T = d := by
  have hne : T.Nonempty := ⟨d / 2, hlt (d / 2) (half_pos hd) (half_lt_self hd)⟩
  refine le_antisymm (csSup_le hne hub) ?_
  refine le_of_forall_lt fun x hx ↦ ?_
  let α : ℝ := max (d / 2) ((x + d) / 2)
  have hα0 : 0 < α := lt_of_lt_of_le (half_pos hd) (le_max_left _ _)
  have hαd : α < d := max_lt (half_lt_self hd) (by linarith)
  have hxα : x < α := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  exact lt_of_lt_of_le hxα (le_csSup ⟨d, hub⟩ (hlt α hα0 hαd))

/-- Under a critical threshold `IsCriticalGammaDim u a b d`, the lower `γ`-dimension equals `d`. -/
theorem gammaDimInf_eq_of_isCriticalGammaDim {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {a b d : ℝ} (h : IsCriticalGammaDim u a b d) : gammaDimInf u a b = d := by
  rcases h with ⟨hd, hinf, hzero⟩
  rw [gammaDimInf_def]
  exact sInf_eq_of_Ioi (fun α hα ↦ ⟨by linarith, hzero α hα⟩) fun α hα ↦ by
    by_contra hlt
    exact (hinf α hα.1 (lt_of_not_ge hlt)).not_hasFractalMass 0 hα.2

/-- Under a critical threshold `IsCriticalGammaDim u a b d`, the upper `γ`-dimension equals `d`. -/
theorem gammaDimSup_eq_of_isCriticalGammaDim {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {a b d : ℝ} (h : IsCriticalGammaDim u a b d) : gammaDimSup u a b = d := by
  rcases h with ⟨hd, hinf, hzero⟩
  rw [gammaDimSup_def]
  exact sSup_eq_of_Ioo hd (fun α hα0 hαd ↦ ⟨hα0, hinf α hα0 hαd⟩) fun α hα ↦ by
    by_contra hlt
    exact hα.2.not_hasFractalMass 0 (hzero α (lt_of_not_ge hlt))

/-- Critical threshold theorem: whenever `IsCriticalGammaDim u a b d` holds, the lower and upper
`γ`-dimensions coincide. -/
theorem gammaDimInf_eq_gammaDimSup {u : ℝ → EuclideanSpace ℝ (Fin n)} {a b d : ℝ}
    (h : IsCriticalGammaDim u a b d) : gammaDimInf u a b = gammaDimSup u a b := by
  rw [gammaDimInf_eq_of_isCriticalGammaDim h, gammaDimSup_eq_of_isCriticalGammaDim h]

end GammaDim

/-! ### Abstract mass-profile separation without a critical threshold -/

section MassProfile

/-- Lower `γ`-dimension of an abstract extended-nonnegative mass profile `M : ℝ → ENNReal`. -/
noncomputable def gammaDimInfProfile (M : ℝ → ENNReal) : ℝ :=
  sInf {α : ℝ | 0 < α ∧ M α = 0}

/-- Explicit unfolding of `gammaDimInfProfile`. -/
theorem gammaDimInfProfile_def (M : ℝ → ENNReal) :
    gammaDimInfProfile M = sInf {α : ℝ | 0 < α ∧ M α = 0} := by rfl

/-- Upper `γ`-dimension of an abstract extended-nonnegative mass profile `M : ℝ → ENNReal`. -/
noncomputable def gammaDimSupProfile (M : ℝ → ENNReal) : ℝ :=
  sSup {α : ℝ | 0 < α ∧ M α = ⊤}

/-- Explicit unfolding of `gammaDimSupProfile`. -/
theorem gammaDimSupProfile_def (M : ℝ → ENNReal) :
    gammaDimSupProfile M = sSup {α : ℝ | 0 < α ∧ M α = ⊤} := by rfl

/-- Any abstract mass profile with a sharp threshold `d > 0` (`M α = ⊤` for `0 < α < d` and
`M α = 0` for `d < α`) has equal lower and upper `γ`-dimensions. -/
theorem gammaDimInfProfile_eq_gammaDimSupProfile_of_threshold {M : ℝ → ENNReal} {d : ℝ}
    (hd : 0 < d) (hinf : ∀ α : ℝ, 0 < α → α < d → M α = ⊤)
    (hzero : ∀ α : ℝ, d < α → M α = 0) :
    gammaDimInfProfile M = gammaDimSupProfile M := by
  have hInfEq : gammaDimInfProfile M = d := by
    rw [gammaDimInfProfile_def]
    exact sInf_eq_of_Ioi (fun α hα ↦ ⟨by linarith, hzero α hα⟩) fun α hα ↦ by
      by_contra hlt
      exact ENNReal.zero_ne_top (hα.2.symm.trans (hinf α hα.1 (lt_of_not_ge hlt)))
  have hSupEq : gammaDimSupProfile M = d := by
    rw [gammaDimSupProfile_def]
    exact sSup_eq_of_Ioo hd (fun α hα0 hαd ↦ ⟨hα0, hinf α hα0 hαd⟩) fun α hα ↦ by
      by_contra hlt
      exact ENNReal.top_ne_zero (hα.2.symm.trans (hzero α (lt_of_not_ge hlt)))
  rw [hInfEq, hSupEq]

/-- Antitone mass profile taking value `⊤` on `(-∞, 1)`, `1` on `[1, 2]`, and `0` on `(2, ∞)`,
exhibiting strict separation between lower and upper `γ`-dimensions when no single critical
threshold exists. -/
noncomputable def nonThresholdMassProfile (α : ℝ) : ENNReal :=
  if α < 1 then ⊤ else if α ≤ 2 then 1 else 0

/-- Explicit unfolding of `nonThresholdMassProfile`. -/
theorem nonThresholdMassProfile_def (α : ℝ) :
    nonThresholdMassProfile α = if α < 1 then ⊤ else if α ≤ 2 then 1 else 0 := by rfl

/-- `nonThresholdMassProfile` is antitone on `ℝ`. -/
theorem antitone_nonThresholdMassProfile : Antitone nonThresholdMassProfile := by
  intro α₁ α₂ hle
  rw [nonThresholdMassProfile_def, nonThresholdMassProfile_def]
  split_ifs <;> first | exact le_rfl | exact le_top | exact zero_le_one | linarith

/-- For `nonThresholdMassProfile`, `gammaDimInfProfile` (`2`) differs from `gammaDimSupProfile`
(`1`). -/
theorem gammaDimInfProfile_nonThresholdMassProfile_ne_gammaDimSupProfile :
    gammaDimInfProfile nonThresholdMassProfile ≠
      gammaDimSupProfile nonThresholdMassProfile := by
  have hInf : gammaDimInfProfile nonThresholdMassProfile = 2 := by
    rw [gammaDimInfProfile_def]
    refine sInf_eq_of_Ioi (fun α h2 ↦ ⟨by linarith, ?_⟩) fun α hα ↦ ?_
    · rw [nonThresholdMassProfile_def]
      simp [not_lt.mpr (by linarith : (1 : ℝ) ≤ α), not_le.mpr h2]
    · by_contra hlt
      have hle2 : α ≤ 2 := (lt_of_not_ge hlt).le
      have h0 := hα.2
      rw [nonThresholdMassProfile_def] at h0
      by_cases h1 : α < 1 <;> simp [h1, hle2] at h0
  have hSup : gammaDimSupProfile nonThresholdMassProfile = 1 := by
    rw [gammaDimSupProfile_def]
    refine sSup_eq_of_Ioo zero_lt_one (fun α hα0 hα1 ↦ ⟨hα0, ?_⟩) fun α hα ↦ ?_
    · simp [nonThresholdMassProfile_def, hα1]
    · by_contra hlt
      have hnot1 : ¬ α < 1 := not_lt.mpr (lt_of_not_ge hlt).le
      have htop := hα.2
      rw [nonThresholdMassProfile_def] at htop
      by_cases h2 : α ≤ 2 <;> simp [hnot1, h2] at htop
  rw [hInf, hSup]
  norm_num

/-- Existence of an antitone extended-nonnegative mass profile whose lower and upper
`γ`-dimensions strictly differ. -/
theorem exists_gammaDimInfProfile_ne_gammaDimSupProfile :
    ∃ M : ℝ → ENNReal, Antitone M ∧ gammaDimInfProfile M ≠ gammaDimSupProfile M :=
  ⟨nonThresholdMassProfile, antitone_nonThresholdMassProfile,
    gammaDimInfProfile_nonThresholdMassProfile_ne_gammaDimSupProfile⟩

end MassProfile

end PaperLib.FractalCurveCalculus
