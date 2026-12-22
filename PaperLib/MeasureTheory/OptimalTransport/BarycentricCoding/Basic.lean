module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Barycenter.Uniqueness.Euclidean
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FrechetMean

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Barycenter

/-!
# Barycentric Coding in Wasserstein Space

This module develops foundational objects and variational properties for barycentric coding in
quadratic Euclidean Wasserstein space $W_2(\mathbb{R}^d)$:

1. **Simplex weight vectors** (`MeasureTheory.IsSimplexWeight`): probability vectors
   $w \in \Delta^{m-1}$ with $w_j \ge 0$ and $\sum_j w_j = 1$, together with coordinate bounds,
   positivity extraction, and vertex weights.
2. **Euclidean 2-Wasserstein barycenters** (`MeasureTheory.IsWassersteinBarycenter`,
   `MeasureTheory.wassersteinBarycenter`): characterization as minimizers of the weighted
   $W_2^2$ objective over probability laws (and equivalently over finite-second-moment laws),
   existence via finite-support Fréchet barycenters on $P_2(\mathbb{R}^d)$, Agueh–Carlier
   uniqueness when an active atom is absolutely continuous with respect to Lebesgue measure, and
   recovery of single atoms at simplex vertices.
3. **Barycentric coding regularity assumptions** (`MeasureTheory.IsBarycentricCodingRegular`):
   the regularity conditions A1–A3 on a dictionary of reference laws $D_0, \dots, D_{m-1}$ and
   target law $\mu$ on $\mathbb{R}^d$ (bounded open convex support with uniform upper and lower
   density bounds, or global support $\mathbb{R}^d$ with uniform upper density bound and local
   $\alpha$-Hölder continuity).
4. **Brenier optimal transport maps and the barycentric Gram matrix**
   (`MeasureTheory.brenierMap`, `MeasureTheory.barycentricGramMatrix`): measurable selection of
   the quadratic Brenier optimal transport map $T_{\mu \to \nu}$ from an absolutely continuous
   law $\mu$ of finite second moment to $\nu$, almost-everywhere uniqueness, $L^2(\mu)$
   integrability, the squared-displacement identity
   $\int \|T_{\mu \to \nu}(x) - x\|^2 \, \mathrm{d}\mu(x) = W_2(\mu, \nu)^2$, symmetry and
   positive semidefiniteness of the barycentric Gram matrix
   $G_{jl} = \int \langle T_{\mu \to D_j}(x) - x, T_{\mu \to D_l}(x) - x \rangle \, \mathrm{d}\mu$,
   kernel characterization $G w = 0 \iff w^\top G w = 0$, and the unconditional variational
   first-order necessary condition $G w = 0$ (and $\sum_j w_j T_{\mu \to D_j} = \mathrm{id}$
   $\mu$-a.e.) at any Wasserstein barycenter.
5. **Non-vacuity witnesses** (`MeasureTheory.exists_isBarycentricCodingRegular_ball`,
   `MeasureTheory.exists_isBarycentricCodingRegular_univ_gaussian`): explicit inhabitants of
   `MeasureTheory.IsBarycentricCodingRegular` in both regimes (bounded open convex ball and
   globally supported standard Gaussian).

## Main declarations

- `MeasureTheory.IsSimplexWeight`, `MeasureTheory.isSimplexWeight_def`,
  `MeasureTheory.isSimplexWeight_iff`, `MeasureTheory.IsSimplexWeight.nonneg`,
  `MeasureTheory.IsSimplexWeight.sum_eq_one`, `MeasureTheory.IsSimplexWeight.le_one`,
  `MeasureTheory.IsSimplexWeight.pos_of_ne_zero`,
  `MeasureTheory.IsSimplexWeight.exists_pos`, `MeasureTheory.isSimplexWeight_single`.
- `MeasureTheory.IsWassersteinBarycenter`, `MeasureTheory.isWassersteinBarycenter_def`,
  `MeasureTheory.isWassersteinBarycenter_iff`,
  `MeasureTheory.IsWassersteinBarycenter.isSimplexWeight`,
  `MeasureTheory.IsWassersteinBarycenter.isProbabilityMeasure`,
  `MeasureTheory.IsWassersteinBarycenter.hasFiniteMoment`,
  `MeasureTheory.IsWassersteinBarycenter.isProbabilityMeasure_atom`,
  `MeasureTheory.IsWassersteinBarycenter.hasFiniteMoment_atom`,
  `MeasureTheory.IsWassersteinBarycenter.isMinOn`,
  `MeasureTheory.isWassersteinBarycenter_iff_real`,
  `MeasureTheory.exists_isWassersteinBarycenter`, `MeasureTheory.wassersteinBarycenter`,
  `MeasureTheory.isWassersteinBarycenter_wassersteinBarycenter`,
  `MeasureTheory.unique_isWassersteinBarycenter`,
  `MeasureTheory.isWassersteinBarycenter_single`.
- `MeasureTheory.IsBarycentricCodingRegular`, `MeasureTheory.isBarycentricCodingRegular_def`,
  `MeasureTheory.isBarycentricCodingRegular_iff`,
  `MeasureTheory.IsBarycentricCodingRegular.isProbabilityMeasure_target`,
  `MeasureTheory.IsBarycentricCodingRegular.isProbabilityMeasure_atom`,
  `MeasureTheory.IsBarycentricCodingRegular.hasFiniteMoment_target`,
  `MeasureTheory.IsBarycentricCodingRegular.hasFiniteMoment_atom`,
  `MeasureTheory.IsBarycentricCodingRegular.absolutelyContinuous_target`,
  `MeasureTheory.IsBarycentricCodingRegular.absolutelyContinuous_atom`.
- `MeasureTheory.brenierMap`,
  `MeasureTheory.exists_measurable_isKantorovichOptimalTransportMap_of_ac`,
  `MeasureTheory.measurable_brenierMap`,
  `MeasureTheory.isKantorovichOptimalTransportMap_brenierMap_of_exists`,
  `MeasureTheory.isKantorovichOptimalTransportMap_brenierMap`,
  `MeasureTheory.hasLaw_brenierMap`, `MeasureTheory.brenierMap_ae_eq`,
  `MeasureTheory.memLp_brenierMap`, `MeasureTheory.integrable_brenierMap_sub_id_sq`,
  `MeasureTheory.integral_norm_brenierMap_sub_sq`.
- `MeasureTheory.barycentricGramMatrix`, `MeasureTheory.barycentricGramMatrix_apply`,
  `MeasureTheory.barycentricGramMatrix_isSymm`,
  `MeasureTheory.dotProduct_mulVec_barycentricGramMatrix_eq`,
  `MeasureTheory.barycentricGramMatrix_posSemidef`,
  `MeasureTheory.mulVec_barycentricGramMatrix_eq_zero_iff`,
  `MeasureTheory.dotProduct_mulVec_barycentricGramMatrix_eq_zero_of_isWassersteinBarycenter`,
  `MeasureTheory.mulVec_barycentricGramMatrix_eq_zero_of_isWassersteinBarycenter`,
  `MeasureTheory.ae_sum_smul_brenierMap_eq_id_of_isWassersteinBarycenter`.
- `MeasureTheory.exists_isBarycentricCodingRegular_ball`,
  `MeasureTheory.exists_isBarycentricCodingRegular_univ_gaussian`.

## References

* Marshall Mueller, Shuchin Aeron, James M. Murphy, Abiy Tasissa, *Geometric Sparse Coding in
  Wasserstein Space*, arXiv:2210.12135 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Simplex Weight Vectors -/

section SimplexWeight

/-- A vector `w : Fin m → ℝ` is a *simplex weight vector* if all coordinates are nonnegative and
sum to `1`. -/
def IsSimplexWeight {m : ℕ} (w : Fin m → ℝ) : Prop :=
  (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1

/-- Definitional unfolding of `MeasureTheory.IsSimplexWeight`. -/
theorem isSimplexWeight_def {m : ℕ} (w : Fin m → ℝ) :
    IsSimplexWeight w = ((∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1) := rfl

/-- Characterization of `MeasureTheory.IsSimplexWeight`. -/
@[simp, grind =]
theorem isSimplexWeight_iff {m : ℕ} {w : Fin m → ℝ} :
    IsSimplexWeight w ↔ (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 := Iff.rfl

/-- Every coordinate of a simplex weight vector is nonnegative. -/
theorem IsSimplexWeight.nonneg {m : ℕ} {w : Fin m → ℝ} (hw : IsSimplexWeight w) (j : Fin m) :
    0 ≤ w j := hw.1 j

/-- The coordinates of a simplex weight vector sum to `1`. -/
theorem IsSimplexWeight.sum_eq_one {m : ℕ} {w : Fin m → ℝ} (hw : IsSimplexWeight w) :
    ∑ j, w j = 1 := hw.2

/-- Every coordinate of a simplex weight vector is at most `1`. -/
theorem IsSimplexWeight.le_one {m : ℕ} {w : Fin m → ℝ} (hw : IsSimplexWeight w) (j : Fin m) :
    w j ≤ 1 :=
  (Finset.single_le_sum (fun i _ ↦ hw.nonneg i) (Finset.mem_univ j)).trans_eq hw.sum_eq_one

/-- Any nonzero coordinate of a simplex weight vector is strictly positive. -/
theorem IsSimplexWeight.pos_of_ne_zero {m : ℕ} {w : Fin m → ℝ} (hw : IsSimplexWeight w)
    {j : Fin m} (hj : w j ≠ 0) : 0 < w j :=
  lt_of_le_of_ne (hw.nonneg j) hj.symm

/-- Every simplex weight vector has at least one strictly positive coordinate. -/
theorem IsSimplexWeight.exists_pos {m : ℕ} {w : Fin m → ℝ} (hw : IsSimplexWeight w) :
    ∃ j, 0 < w j := by
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.sum_eq_one.trans_ne one_ne_zero)
  exact ⟨j, hw.pos_of_ne_zero hj⟩

/-- The standard vertex indicator `fun j ↦ if j = j₀ then 1 else 0` is a simplex weight
vector. -/
theorem isSimplexWeight_single {m : ℕ} (j₀ : Fin m) :
    IsSimplexWeight (fun j : Fin m ↦ if j = j₀ then (1 : ℝ) else 0) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp

end SimplexWeight

/-! ### 2. Euclidean 2-Wasserstein Barycenters -/

section WassersteinBarycenter

/-- A measure `μ` on `EuclideanSpace ℝ (Fin d)` is a *quadratic Wasserstein barycenter* of the
dictionary `D : Fin m → Measure (EuclideanSpace ℝ (Fin d))` with weights `w : Fin m → ℝ` if `w` is a
simplex weight vector, `μ` and every `D j` are probability measures with finite second moments, and
`μ` minimizes `ν ↦ ∑ j, ENNReal.ofReal (w j) * W₂(ν, D j) ^ 2` over all probability measures
`ν`. -/
def IsWassersteinBarycenter {d m : ℕ}
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsSimplexWeight w ∧ IsProbabilityMeasure μ ∧ HasFiniteMoment 2 μ ∧
    (∀ j, IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j)) ∧
    IsMinOn
      (fun ν ↦ ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 ν (D j) ^ (2 : ℝ))
      {ν | IsProbabilityMeasure ν} μ

/-- Definitional unfolding of `MeasureTheory.IsWassersteinBarycenter`. -/
theorem isWassersteinBarycenter_def {d m : ℕ}
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsWassersteinBarycenter D w μ =
      (IsSimplexWeight w ∧ IsProbabilityMeasure μ ∧ HasFiniteMoment 2 μ ∧
        (∀ j, IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j)) ∧
        IsMinOn
          (fun ν ↦ ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 ν (D j) ^ (2 : ℝ))
          {ν | IsProbabilityMeasure ν} μ) := rfl

/-- Characterization of `MeasureTheory.IsWassersteinBarycenter`. -/
@[simp, grind =]
theorem isWassersteinBarycenter_iff {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {w : Fin m → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsWassersteinBarycenter D w μ ↔
      IsSimplexWeight w ∧ IsProbabilityMeasure μ ∧ HasFiniteMoment 2 μ ∧
        (∀ j, IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j)) ∧
        IsMinOn
          (fun ν ↦ ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 ν (D j) ^ (2 : ℝ))
          {ν | IsProbabilityMeasure ν} μ := Iff.rfl

/-- The weight vector of a Wasserstein barycenter is a simplex weight vector. -/
theorem IsWassersteinBarycenter.isSimplexWeight {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {w : Fin m → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsWassersteinBarycenter D w μ) : IsSimplexWeight w := h.1

/-- A Wasserstein barycenter is a probability measure. -/
theorem IsWassersteinBarycenter.isProbabilityMeasure {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {w : Fin m → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsWassersteinBarycenter D w μ) : IsProbabilityMeasure μ := h.2.1

/-- A Wasserstein barycenter has finite second moment. -/
theorem IsWassersteinBarycenter.hasFiniteMoment {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {w : Fin m → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsWassersteinBarycenter D w μ) : HasFiniteMoment 2 μ := h.2.2.1

/-- Every dictionary atom of a Wasserstein barycenter is a probability measure. -/
theorem IsWassersteinBarycenter.isProbabilityMeasure_atom {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {w : Fin m → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsWassersteinBarycenter D w μ) (j : Fin m) : IsProbabilityMeasure (D j) :=
  (h.2.2.2.1 j).1

/-- Every dictionary atom of a Wasserstein barycenter has finite second moment. -/
theorem IsWassersteinBarycenter.hasFiniteMoment_atom {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {w : Fin m → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsWassersteinBarycenter D w μ) (j : Fin m) : HasFiniteMoment 2 (D j) :=
  (h.2.2.2.1 j).2

/-- A Wasserstein barycenter minimizes the extended-valued weighted quadratic Wasserstein cost over
all probability measures. -/
theorem IsWassersteinBarycenter.isMinOn {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {w : Fin m → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsWassersteinBarycenter D w μ) :
    IsMinOn
      (fun ν ↦ ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 ν (D j) ^ (2 : ℝ))
      {ν | IsProbabilityMeasure ν} μ := h.2.2.2.2

private theorem sum_ofReal_mul_wassersteinEDist_sq_eq {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))} {w : Fin m → ℝ}
    (hw : IsSimplexWeight w)
    (hD : ∀ j, IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsProbabilityMeasure ν)
    (hν2 : HasFiniteMoment 2 ν) :
    ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 ν (D j) ^ (2 : ℝ) =
      ENNReal.ofReal (∑ j, w j * (wassersteinEDist 2 ν (D j)).toReal ^ 2) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hw.nonneg j) (sq_nonneg _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hDj := (hD j).1
  have hfin : wassersteinEDist 2 ν (D j) ≠ ∞ :=
    (hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist hν2).1
      (hD j).2
  rw [ENNReal.rpow_two, ENNReal.ofReal_mul (hw.nonneg j),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]

/-- Real-valued variational characterization of `MeasureTheory.IsWassersteinBarycenter`: minimizing
the extended-valued weighted $W_2^2$ cost over all probability measures is equivalent to minimizing
the real-valued weighted $W_2^2$ cost over all probability measures with finite second moment. -/
theorem isWassersteinBarycenter_iff_real {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {w : Fin m → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsWassersteinBarycenter D w μ ↔
      IsSimplexWeight w ∧ IsProbabilityMeasure μ ∧ HasFiniteMoment 2 μ ∧
        (∀ j, IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j)) ∧
        IsMinOn
          (fun ν ↦ ∑ j, w j * (wassersteinEDist 2 ν (D j)).toReal ^ 2)
          {ν | IsProbabilityMeasure ν ∧ HasFiniteMoment 2 ν} μ := by
  rw [isWassersteinBarycenter_iff]
  refine and_congr_right fun hw ↦ and_congr_right fun hμ ↦
    and_congr_right fun hμ2 ↦ and_congr_right fun hD ↦ ?_
  have hμ_eq := sum_ofReal_mul_wassersteinEDist_sq_eq hw hD hμ hμ2
  constructor
  · intro hmin ν ⟨hν, hν2⟩
    have hle : ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 μ (D j) ^ (2 : ℝ) ≤
        ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 ν (D j) ^ (2 : ℝ) := hmin hν
    change ∑ j, w j * (wassersteinEDist 2 μ (D j)).toReal ^ 2 ≤
      ∑ j, w j * (wassersteinEDist 2 ν (D j)).toReal ^ 2
    rw [hμ_eq, sum_ofReal_mul_wassersteinEDist_sq_eq hw hD hν hν2] at hle
    exact (ENNReal.ofReal_le_ofReal_iff
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw.nonneg j) (sq_nonneg _))).1 hle
  · intro hmin ν (hν : IsProbabilityMeasure ν)
    change ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 μ (D j) ^ (2 : ℝ) ≤
      ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 ν (D j) ^ (2 : ℝ)
    by_cases hν2 : HasFiniteMoment 2 ν
    · rw [hμ_eq, sum_ofReal_mul_wassersteinEDist_sq_eq hw hD hν hν2]
      exact ENNReal.ofReal_le_ofReal (hmin ⟨hν, hν2⟩)
    · obtain ⟨j₀, hj₀⟩ := hw.exists_pos
      have := (hD j₀).1
      have htop :
          ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 ν (D j) ^ (2 : ℝ) = ∞ := by
        by_contra hne
        exact hν2 (hasFiniteMoment_of_sum_mul_wassersteinEDist_rpow_ne_top measurable_edist
          (Finset.mem_univ j₀) (ENNReal.ofReal_pos.2 hj₀).ne' (hD j₀).2 two_pos hne)
      rw [htop]
      exact le_top

private theorem wassersteinSpace_mk_toMeasure {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (h1 : IsProbabilityMeasure μ)
    (h2 : HasFiniteMoment 2 μ) :
    ((WassersteinSpace.mk ⟨μ, h1⟩ h2 : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) = μ :=
  (congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk ⟨μ, h1⟩ h2)).trans
    (ProbabilityMeasure.coe_mk μ h1)

/-- **Existence of Euclidean quadratic Wasserstein barycenters.** Every finite family of
probability measures with finite second moments on `EuclideanSpace ℝ (Fin d)` and simplex weight
vector `w` admits at least one quadratic Wasserstein barycenter. -/
theorem exists_isWassersteinBarycenter {d m : ℕ}
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) (w : Fin m → ℝ)
    (hD : ∀ j, IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j))
    (hw : IsSimplexWeight w) :
    ∃ μ, IsWassersteinBarycenter D w μ := by
  let w' : Fin m → ℝ≥0 := fun j ↦ ⟨w j, hw.nonneg j⟩
  have hw' : ∑ j, w' j = 1 := by
    apply NNReal.coe_injective
    have hsum : ∀ s : Finset (Fin m), ((∑ j ∈ s, w' j : ℝ≥0) : ℝ) = ∑ j ∈ s, w j := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, NNReal.coe_add, ih, Finset.sum_insert ha]
        rfl
    simpa [hsum Finset.univ] using hw.sum_eq_one
  let D' : Fin m → WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ WassersteinSpace.mk ⟨D j, (hD j).1⟩ (hD j).2
  have hD' (j : Fin m) :
      ((D' j : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) = D j :=
    wassersteinSpace_mk_toMeasure (D j) (hD j).1 (hD j).2
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  obtain ⟨ν, hν⟩ :=
    WassersteinSpace.exists_isFrechetBarycenter_sum_smul_dirac ENNReal.ofNat_ne_top hw' D'
  have hmin :=
    WassersteinSpace.isMinOn_sum_mul_wassersteinEDist_rpow_of_isFrechetBarycenter
      ENNReal.ofNat_ne_top hν
  simp only [ENNReal.toReal_ofNat, hD'] at hmin
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)))
  refine ⟨μ, hw, inferInstance, ν.hasFiniteMoment, hD, fun ν' hν' ↦ ?_⟩
  have hle : ∑ j, (w' j : ℝ≥0∞) * wassersteinEDist 2 μ (D j) ^ (2 : ℝ) ≤
      ∑ j, (w' j : ℝ≥0∞) * wassersteinEDist 2 ν' (D j) ^ (2 : ℝ) := hmin hν'
  change ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 μ (D j) ^ (2 : ℝ) ≤
    ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 ν' (D j) ^ (2 : ℝ)
  simp_rw [ENNReal.ofReal_eq_coe_nnreal (hw.nonneg _)]
  exact hle

/-- Noncomputable choice of a quadratic Wasserstein barycenter for a finite family `D` of
finite-second-moment probability measures on `EuclideanSpace ℝ (Fin d)` and simplex weights `w`. -/
def wassersteinBarycenter {d m : ℕ}
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) (w : Fin m → ℝ)
    (hD : ∀ j, IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j))
    (hw : IsSimplexWeight w) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Classical.choose (exists_isWassersteinBarycenter D w hD hw)

/-- The chosen measure `MeasureTheory.wassersteinBarycenter` is a quadratic Wasserstein
barycenter. -/
theorem isWassersteinBarycenter_wassersteinBarycenter {d m : ℕ}
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) (w : Fin m → ℝ)
    (hD : ∀ j, IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j))
    (hw : IsSimplexWeight w) :
    IsWassersteinBarycenter D w (wassersteinBarycenter D w hD hw) :=
  Classical.choose_spec (exists_isWassersteinBarycenter D w hD hw)

/-- **Agueh–Carlier uniqueness of Euclidean quadratic Wasserstein barycenters.** If at least one
dictionary atom `D j₀` with positive weight `w j₀ > 0` is absolutely continuous with respect to
Lebesgue measure, then any two quadratic Wasserstein barycenters of `(D, w)` coincide. -/
theorem unique_isWassersteinBarycenter {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))} {w : Fin m → ℝ}
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsWassersteinBarycenter D w μ₁) (h₂ : IsWassersteinBarycenter D w μ₂)
    (hac : ∃ j₀, 0 < w j₀ ∧ D j₀ ≪ volume) :
    μ₁ = μ₂ := by
  have hw := h₁.isSimplexWeight
  have hμ₁prob := h₁.isProbabilityMeasure
  have hμ₂prob := h₂.isProbabilityMeasure
  let w' : Fin m → ℝ≥0 := fun j ↦ ⟨w j, hw.nonneg j⟩
  let D' : Fin m → WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ WassersteinSpace.mk ⟨D j, h₁.isProbabilityMeasure_atom j⟩ (h₁.hasFiniteMoment_atom j)
  have hD' (j : Fin m) :
      ((D' j : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) = D j :=
    wassersteinSpace_mk_toMeasure (D j) (h₁.isProbabilityMeasure_atom j)
      (h₁.hasFiniteMoment_atom j)
  let ν₁ : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) :=
    WassersteinSpace.mk ⟨μ₁, hμ₁prob⟩ h₁.hasFiniteMoment
  let ν₂ : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) :=
    WassersteinSpace.mk ⟨μ₂, hμ₂prob⟩ h₂.hasFiniteMoment
  have hν₁_eq :
      ((ν₁ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) = μ₁ :=
    wassersteinSpace_mk_toMeasure μ₁ hμ₁prob h₁.hasFiniteMoment
  have hν₂_eq :
      ((ν₂ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) = μ₂ :=
    wassersteinSpace_mk_toMeasure μ₂ hμ₂prob h₂.hasFiniteMoment
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have hbary (ν : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
      (hmin : IsMinOn
        (fun σ ↦ ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 σ (D j) ^ (2 : ℝ))
        {σ | IsProbabilityMeasure σ}
        ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))) :
      IsFrechetBarycenter 2 (∑ j, w' j • Measure.dirac (D' j)) ν := by
    rw [WassersteinSpace.isFrechetBarycenter_sum_smul_dirac_iff_isMinOn ENNReal.ofNat_ne_top D' ν,
      isMinOn_univ_iff]
    intro z
    simp only [ENNReal.toReal_ofNat, hD']
    let z' : Measure (EuclideanSpace ℝ (Fin d)) :=
      ((z : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)))
    have hz : ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2
        ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)))
        (D j) ^ (2 : ℝ) ≤
        ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 z' (D j) ^ (2 : ℝ) :=
      hmin (inferInstance : IsProbabilityMeasure z')
    simp_rw [ENNReal.ofReal_eq_coe_nnreal (hw.nonneg _)] at hz
    exact hz
  have hν₁ := hbary ν₁ (hν₁_eq.symm ▸ h₁.isMinOn)
  have hν₂ := hbary ν₂ (hν₂_eq.symm ▸ h₂.isMinOn)
  obtain ⟨j₀, hj₀pos, hj₀ac⟩ := hac
  have hw'j₀ : w' j₀ ≠ 0 := by
    intro hzero
    have : w j₀ = 0 := congrArg NNReal.toReal hzero
    linarith
  have hsub := WassersteinSpace.subsingleton_frechetBarycenters_two_sum_smul_dirac
    (ρ := volume) (w := w') (μ := D') hw'j₀ (by simpa [hD'] using hj₀ac)
  have heq : ν₁ = ν₂ := hsub (mem_frechetBarycenters.2 hν₁) (mem_frechetBarycenters.2 hν₂)
  exact hν₁_eq.symm.trans ((congrArg
    (fun ν : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) ↦
      ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d))))
    heq).trans hν₂_eq)

/-- At a vertex of the probability simplex (`w j₀ = 1`), the unique quadratic Wasserstein
barycenter is the corresponding atom `D j₀`. -/
theorem isWassersteinBarycenter_single {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))} {w : Fin m → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hD : ∀ j, IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j))
    (hw : IsSimplexWeight w) {j₀ : Fin m} (hj₀ : w j₀ = 1) :
    IsWassersteinBarycenter D w μ ↔ μ = D j₀ := by
  have hw_zero : ∀ j, j ≠ j₀ → w j = 0 := by
    have hsum : ∑ j ∈ Finset.univ.erase j₀, w j = 0 := by
      have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ j₀)
      rw [hw.sum_eq_one, hj₀] at hadd
      linarith
    exact fun j hj ↦ (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hw.nonneg i).1
      hsum j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  have hobj (ν : Measure (EuclideanSpace ℝ (Fin d))) :
      ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 ν (D j) ^ (2 : ℝ) =
        wassersteinEDist 2 ν (D j₀) ^ (2 : ℝ) := by
    rw [Finset.sum_eq_single j₀
      (fun j _ hj ↦ by simp [hw_zero j hj])
      (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem),
      hj₀, ENNReal.ofReal_one, one_mul]
  constructor
  · intro h
    have hμ := h.isProbabilityMeasure
    have hDj₀ := (hD j₀).1
    have hle : ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 μ (D j) ^ (2 : ℝ) ≤
        ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 (D j₀) (D j) ^ (2 : ℝ) :=
      h.isMinOn hDj₀
    rw [hobj μ, hobj (D j₀), wassersteinEDist_self, ENNReal.zero_rpow_of_pos two_pos,
      nonpos_iff_eq_zero, ENNReal.rpow_eq_zero_iff] at hle
    rcases hle with ⟨hle0, _⟩ | ⟨_, hneg⟩
    · exact eq_of_wassersteinEDist_eq_zero two_ne_zero μ (D j₀) hle0
    · norm_num at hneg
  · rintro rfl
    refine ⟨hw, (hD j₀).1, (hD j₀).2, hD, fun ν _ ↦ ?_⟩
    change ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 (D j₀) (D j) ^ (2 : ℝ) ≤
      ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 ν (D j) ^ (2 : ℝ)
    rw [hobj (D j₀), hobj ν, wassersteinEDist_self, ENNReal.zero_rpow_of_pos two_pos]
    exact zero_le

end WassersteinBarycenter

/-! ### 3. Barycentric Coding Regularity Assumptions A1–A3 -/

section Regularity

/-- Regularity predicate `MeasureTheory.IsBarycentricCodingRegular D μ` (assumptions A1–A3) for a
dictionary `D : Fin m → Measure (EuclideanSpace ℝ (Fin d))` and target measure `μ`:
- `μ` and every `D j` are probability measures with finite second moments;
- there is a common support set `Ω` which is either `Set.univ` or bounded, open, and convex,
  carrying full mass (`μ Ωᶜ = 0`, `∀ j, D j Ωᶜ = 0`) with `μ` having full support on `Ω`
  (`∀ U, IsOpen U → (U ∩ Ω).Nonempty → 0 < μ U`);
- `μ` and every `D j` have nonnegative Lebesgue densities `g` and `G j` uniformly bounded above by
  a constant `M` on `Ω`, with every dictionary density `G j` strictly positive on `Ω`;
- either `Ω = Set.univ` and `g, G j` are locally Hölder continuous on `ℝ^d`, or `Ω ≠ Set.univ` and
  `g, G j` are uniformly bounded below on `Ω` by a constant `c > 0`. -/
def IsBarycentricCodingRegular {d m : ℕ}
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ j, IsProbabilityMeasure (D j)) ∧
    HasFiniteMoment 2 μ ∧ (∀ j, HasFiniteMoment 2 (D j)) ∧
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (g : EuclideanSpace ℝ (Fin d) → ℝ)
      (G : Fin m → EuclideanSpace ℝ (Fin d) → ℝ),
      (Ω = Set.univ ∨ (IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω)) ∧
      μ Ωᶜ = 0 ∧ (∀ j, D j Ωᶜ = 0) ∧
      (∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → (U ∩ Ω).Nonempty → 0 < μ U) ∧
      (∀ x, 0 ≤ g x) ∧ (∀ j x, 0 ≤ G j x) ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) ∧
      (∀ j, D j = volume.withDensity (fun x ↦ ENNReal.ofReal (G j x))) ∧
      (∃ M : ℝ, (∀ x ∈ Ω, g x ≤ M) ∧ (∀ j, ∀ x ∈ Ω, G j x ≤ M)) ∧
      (∀ j, ∀ x ∈ Ω, 0 < G j x) ∧
      ((Ω = Set.univ ∧
        (∀ x, ∃ U ∈ 𝓝 x, ∃ C α : ℝ≥0, 0 < α ∧ HolderOnWith C α g U) ∧
        (∀ j, ∀ x, ∃ U ∈ 𝓝 x, ∃ C α : ℝ≥0, 0 < α ∧ HolderOnWith C α (G j) U)) ∨
       (Ω ≠ Set.univ ∧ ∃ c : ℝ, 0 < c ∧
        (∀ x ∈ Ω, c ≤ g x) ∧ (∀ j, ∀ x ∈ Ω, c ≤ G j x)))

/-- Definitional unfolding of `MeasureTheory.IsBarycentricCodingRegular`. -/
theorem isBarycentricCodingRegular_def {d m : ℕ}
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsBarycentricCodingRegular D μ =
      (IsProbabilityMeasure μ ∧ (∀ j, IsProbabilityMeasure (D j)) ∧
        HasFiniteMoment 2 μ ∧ (∀ j, HasFiniteMoment 2 (D j)) ∧
        ∃ (Ω : Set (EuclideanSpace ℝ (Fin d)))
          (g : EuclideanSpace ℝ (Fin d) → ℝ)
          (G : Fin m → EuclideanSpace ℝ (Fin d) → ℝ),
          (Ω = Set.univ ∨ (IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω)) ∧
          μ Ωᶜ = 0 ∧ (∀ j, D j Ωᶜ = 0) ∧
          (∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → (U ∩ Ω).Nonempty → 0 < μ U) ∧
          (∀ x, 0 ≤ g x) ∧ (∀ j x, 0 ≤ G j x) ∧
          μ = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) ∧
          (∀ j, D j = volume.withDensity (fun x ↦ ENNReal.ofReal (G j x))) ∧
          (∃ M : ℝ, (∀ x ∈ Ω, g x ≤ M) ∧ (∀ j, ∀ x ∈ Ω, G j x ≤ M)) ∧
          (∀ j, ∀ x ∈ Ω, 0 < G j x) ∧
          ((Ω = Set.univ ∧
            (∀ x, ∃ U ∈ 𝓝 x, ∃ C α : ℝ≥0, 0 < α ∧ HolderOnWith C α g U) ∧
            (∀ j, ∀ x, ∃ U ∈ 𝓝 x, ∃ C α : ℝ≥0, 0 < α ∧ HolderOnWith C α (G j) U)) ∨
           (Ω ≠ Set.univ ∧ ∃ c : ℝ, 0 < c ∧
            (∀ x ∈ Ω, c ≤ g x) ∧ (∀ j, ∀ x ∈ Ω, c ≤ G j x)))) := rfl

/-- Characterization of `MeasureTheory.IsBarycentricCodingRegular`. -/
@[simp, grind =]
theorem isBarycentricCodingRegular_iff {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsBarycentricCodingRegular D μ ↔
      IsProbabilityMeasure μ ∧ (∀ j, IsProbabilityMeasure (D j)) ∧
        HasFiniteMoment 2 μ ∧ (∀ j, HasFiniteMoment 2 (D j)) ∧
        ∃ (Ω : Set (EuclideanSpace ℝ (Fin d)))
          (g : EuclideanSpace ℝ (Fin d) → ℝ)
          (G : Fin m → EuclideanSpace ℝ (Fin d) → ℝ),
          (Ω = Set.univ ∨ (IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω)) ∧
          μ Ωᶜ = 0 ∧ (∀ j, D j Ωᶜ = 0) ∧
          (∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → (U ∩ Ω).Nonempty → 0 < μ U) ∧
          (∀ x, 0 ≤ g x) ∧ (∀ j x, 0 ≤ G j x) ∧
          μ = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) ∧
          (∀ j, D j = volume.withDensity (fun x ↦ ENNReal.ofReal (G j x))) ∧
          (∃ M : ℝ, (∀ x ∈ Ω, g x ≤ M) ∧ (∀ j, ∀ x ∈ Ω, G j x ≤ M)) ∧
          (∀ j, ∀ x ∈ Ω, 0 < G j x) ∧
          ((Ω = Set.univ ∧
            (∀ x, ∃ U ∈ 𝓝 x, ∃ C α : ℝ≥0, 0 < α ∧ HolderOnWith C α g U) ∧
            (∀ j, ∀ x, ∃ U ∈ 𝓝 x, ∃ C α : ℝ≥0, 0 < α ∧ HolderOnWith C α (G j) U)) ∨
           (Ω ≠ Set.univ ∧ ∃ c : ℝ, 0 < c ∧
            (∀ x ∈ Ω, c ≤ g x) ∧ (∀ j, ∀ x ∈ Ω, c ≤ G j x))) := Iff.rfl

/-- Under `MeasureTheory.IsBarycentricCodingRegular`, the target measure `μ` is a probability
measure. -/
theorem IsBarycentricCodingRegular.isProbabilityMeasure_target {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsBarycentricCodingRegular D μ) : IsProbabilityMeasure μ := h.1

/-- Under `MeasureTheory.IsBarycentricCodingRegular`, every dictionary measure `D j` is a
probability measure. -/
theorem IsBarycentricCodingRegular.isProbabilityMeasure_atom {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsBarycentricCodingRegular D μ) (j : Fin m) : IsProbabilityMeasure (D j) := h.2.1 j

/-- Under `MeasureTheory.IsBarycentricCodingRegular`, the target measure `μ` has finite second
moment. -/
theorem IsBarycentricCodingRegular.hasFiniteMoment_target {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsBarycentricCodingRegular D μ) : HasFiniteMoment 2 μ := h.2.2.1

/-- Under `MeasureTheory.IsBarycentricCodingRegular`, every dictionary measure `D j` has finite
second moment. -/
theorem IsBarycentricCodingRegular.hasFiniteMoment_atom {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsBarycentricCodingRegular D μ) (j : Fin m) : HasFiniteMoment 2 (D j) := h.2.2.2.1 j

/-- Under `MeasureTheory.IsBarycentricCodingRegular`, the target measure `μ` is absolutely
continuous with respect to Lebesgue measure. -/
theorem IsBarycentricCodingRegular.absolutelyContinuous_target {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsBarycentricCodingRegular D μ) : μ ≪ volume := by
  obtain ⟨_, g, _, _, _, _, _, _, _, hμg, _⟩ := h.2.2.2.2
  rw [hμg]
  exact withDensity_absolutelyContinuous volume _

/-- Under `MeasureTheory.IsBarycentricCodingRegular`, every dictionary measure `D j` is
absolutely continuous with respect to Lebesgue measure. -/
theorem IsBarycentricCodingRegular.absolutelyContinuous_atom {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsBarycentricCodingRegular D μ) (j : Fin m) : D j ≪ volume := by
  obtain ⟨_, _, G, _, _, _, _, _, _, _, hDG, _⟩ := h.2.2.2.2
  rw [hDG j]
  exact withDensity_absolutelyContinuous volume _

end Regularity

/-! ### 4. Brenier Optimal Transport Map and Barycentric Gram Matrix -/

section BrenierAndGram

/-- Measurable selection of the quadratic Kantorovich optimal transport map from `μ` to `ν` on
`EuclideanSpace ℝ (Fin d)` (defaulting to `id` when no measurable optimal map exists). -/
def brenierMap {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Measurable T ∧
        IsKantorovichOptimalTransportMap
          (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν T
  then Classical.choose h
  else id

private theorem transportCost_norm_sub_sq_div_two_ne_top_of_moments {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ2 : HasFiniteMoment 2 μ) (hν : IsProbabilityMeasure ν) (hν2 : HasFiniteMoment 2 ν) :
    transportCost (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞ := by
  have h := transportCost_norm_sub_sq_div_two_ne_top
    (WassersteinSpace.mk ⟨μ, ‹_›⟩ hμ2) (WassersteinSpace.mk ⟨ν, hν⟩ hν2)
  rwa [WassersteinSpace.coe_mk ⟨μ, ‹_›⟩ hμ2, WassersteinSpace.coe_mk ⟨ν, hν⟩ hν2] at h

/-- **Existence of measurable Brenier optimal transport maps.** If `μ` is an absolutely
continuous probability measure with finite second moment and `ν` is a probability measure with
finite second moment on `EuclideanSpace ℝ (Fin d)`, there exists a measurable Kantorovich optimal
transport map from `μ` to `ν` for the quadratic cost `‖x - y‖ ^ 2 / 2`. -/
theorem exists_measurable_isKantorovichOptimalTransportMap_of_ac {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) (hμ2 : HasFiniteMoment 2 μ)
    (hν : IsProbabilityMeasure ν) (hν2 : HasFiniteMoment 2 ν) :
    ∃ T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Measurable T ∧
        IsKantorovichOptimalTransportMap
          (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν T := by
  have hfin := transportCost_norm_sub_sq_div_two_ne_top_of_moments hμ2 hν hν2
  obtain ⟨u, -, -, -, -, hT, -⟩ :=
    exists_isKantorovichOptimalTransportMap_gradient (ρ := volume) hμ hfin
  exact ⟨_, measurable_gradient _, hT⟩

/-- The chosen map `MeasureTheory.brenierMap μ ν` is always Borel measurable. -/
@[fun_prop]
theorem measurable_brenierMap {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    Measurable (brenierMap μ ν) := by
  classical
  rw [brenierMap]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact measurable_id

/-- Whenever a measurable quadratic Kantorovich optimal transport map from `μ` to `ν` exists,
`MeasureTheory.brenierMap μ ν` is a quadratic Kantorovich optimal transport map from `μ` to `ν`. -/
theorem isKantorovichOptimalTransportMap_brenierMap_of_exists {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (h : ∃ T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Measurable T ∧
        IsKantorovichOptimalTransportMap
          (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν T) :
    IsKantorovichOptimalTransportMap
      (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν (brenierMap μ ν) := by
  classical
  rw [brenierMap]
  split_ifs with h'
  · exact (Classical.choose_spec h').2
  · exact absurd h h'

/-- When `μ` is absolutely continuous with respect to Lebesgue measure and `μ, ν` have finite
second moments, `MeasureTheory.brenierMap μ ν` is a Kantorovich optimal transport map for
`‖x - y‖ ^ 2 / 2`. -/
theorem isKantorovichOptimalTransportMap_brenierMap {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) (hμ2 : HasFiniteMoment 2 μ)
    (hν : IsProbabilityMeasure ν) (hν2 : HasFiniteMoment 2 ν) :
    IsKantorovichOptimalTransportMap
      (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν (brenierMap μ ν) :=
  isKantorovichOptimalTransportMap_brenierMap_of_exists
    (exists_measurable_isKantorovichOptimalTransportMap_of_ac hμ hμ2 hν hν2)

/-- When `μ` is absolutely continuous with respect to Lebesgue measure and `μ, ν` have finite
second moments, `MeasureTheory.brenierMap μ ν` pushes `μ` forward to `ν`. -/
theorem hasLaw_brenierMap {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) (hμ2 : HasFiniteMoment 2 μ)
    (hν : IsProbabilityMeasure ν) (hν2 : HasFiniteMoment 2 ν) :
    HasLaw (brenierMap μ ν) ν μ :=
  (isKantorovichOptimalTransportMap_brenierMap hμ hμ2 hν hν2).toHasLaw

/-- **Almost-everywhere uniqueness of the Brenier map.** Any Kantorovich optimal transport map `S`
from `μ` to `ν` for `‖x - y‖ ^ 2 / 2` agrees `μ`-almost everywhere with
`MeasureTheory.brenierMap μ ν`. -/
theorem brenierMap_ae_eq {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) (hμ2 : HasFiniteMoment 2 μ)
    (hν : IsProbabilityMeasure ν) (hν2 : HasFiniteMoment 2 ν)
    {S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hS : IsKantorovichOptimalTransportMap
      (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν S) :
    brenierMap μ ν =ᵐ[μ] S := by
  have hfin := transportCost_norm_sub_sq_div_two_ne_top_of_moments hμ2 hν hν2
  obtain ⟨u, -, -, -, -, -, -, huniq⟩ :=
    exists_isKantorovichOptimalTransportMap_gradient (ρ := volume) hμ hfin
  exact (huniq _ (isKantorovichOptimalTransportMap_brenierMap hμ hμ2 hν hν2)).trans
    (huniq S hS).symm

/-- When `μ` is absolutely continuous with respect to Lebesgue measure and `μ, ν` have finite
second moments, `MeasureTheory.brenierMap μ ν` lies in `L^2(μ)`. -/
theorem memLp_brenierMap {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) (hμ2 : HasFiniteMoment 2 μ)
    (hν : IsProbabilityMeasure ν) (hν2 : HasFiniteMoment 2 ν) :
    MemLp (brenierMap μ ν) 2 μ := by
  have hmom : HasFiniteMoment 2 (μ.map (brenierMap μ ν)) := by
    rw [(hasLaw_brenierMap hμ hμ2 hν hν2).map_eq]
    exact hν2
  exact memLp_of_hasFiniteMoment_map (measurable_brenierMap μ ν).aemeasurable hmom

/-- When `μ` is absolutely continuous with respect to Lebesgue measure and `μ, ν` have finite
second moments, the squared displacement `x ↦ ‖brenierMap μ ν x - x‖ ^ 2` is `μ`-integrable. -/
theorem integrable_brenierMap_sub_id_sq {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) (hμ2 : HasFiniteMoment 2 μ)
    (hν : IsProbabilityMeasure ν) (hν2 : HasFiniteMoment 2 ν) :
    Integrable (fun x ↦ ‖brenierMap μ ν x - x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm
    ((measurable_brenierMap μ ν).sub measurable_id).aestronglyMeasurable).1
    ((memLp_brenierMap hμ hμ2 hν hν2).sub hμ2.memLp_id)

/-- **Squared-displacement identity for the Brenier map.** When `μ` is absolutely continuous with
respect to Lebesgue measure and `μ, ν` have finite second moments, the `μ`-integral of
`‖brenierMap μ ν x - x‖ ^ 2` equals `W₂(μ, ν) ^ 2`. -/
theorem integral_norm_brenierMap_sub_sq {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) (hμ2 : HasFiniteMoment 2 μ)
    (hν : IsProbabilityMeasure ν) (hν2 : HasFiniteMoment 2 ν) :
    ∫ x, ‖brenierMap μ ν x - x‖ ^ 2 ∂μ = (wassersteinEDist 2 μ ν).toReal ^ 2 := by
  have hT := isKantorovichOptimalTransportMap_brenierMap hμ hμ2 hν hν2
  have hopt_half :
      IsOptimalCoupling (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (graphPlan (brenierMap μ ν) μ) μ ν :=
    (isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hT.toHasLaw
      continuous_ofReal_norm_sub_sq_div_two.measurable.aemeasurable).1 hT
  have hopt_sq :
      IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ))
        (graphPlan (brenierMap μ ν) μ) μ ν :=
    isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two hopt_half
  let μ' : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) := WassersteinSpace.mk ⟨μ, ‹_›⟩ hμ2
  let ν' : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) := WassersteinSpace.mk ⟨ν, hν⟩ hν2
  have hμ' :
      ((μ' : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) = μ :=
    wassersteinSpace_mk_toMeasure μ ‹_› hμ2
  have hν' :
      ((ν' : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) = ν :=
    wassersteinSpace_mk_toMeasure ν hν hν2
  have hdist := WassersteinSpace.dist_sq_eq_integral (ν₀ := μ') (ν₁ := ν')
    (by simpa only [hμ', hν'] using hopt_sq)
  have hgraph :
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(graphPlan (brenierMap μ ν) μ) =
        ∫ x, ‖brenierMap μ ν x - x‖ ^ 2 ∂μ := by
    rw [integral_graphPlan (measurable_brenierMap μ ν).aemeasurable (by fun_prop)]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [norm_sub_rev])
  simpa only [WassersteinSpace.dist_def, hμ', hν'] using hgraph.symm.trans hdist.symm

/-- The *barycentric Gram matrix* `G(μ, D)` of a measure `μ` with respect to a dictionary
`D : Fin m → Measure (EuclideanSpace ℝ (Fin d))`, with `(j, l)`-entry
`∫ x, ⟪brenierMap μ (D j) x - x, brenierMap μ (D l) x - x⟫ ∂μ`. -/
def barycentricGramMatrix {d m : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j l ↦
    ∫ x, inner ℝ (brenierMap μ (D j) x - x) (brenierMap μ (D l) x - x) ∂μ

/-- Entrywise formula for `MeasureTheory.barycentricGramMatrix`. -/
theorem barycentricGramMatrix_apply {d m : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) (j l : Fin m) :
    barycentricGramMatrix μ D j l =
      ∫ x, inner ℝ (brenierMap μ (D j) x - x) (brenierMap μ (D l) x - x) ∂μ := rfl

/-- The barycentric Gram matrix is symmetric. -/
theorem barycentricGramMatrix_isSymm {d m : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) :
    (barycentricGramMatrix μ D).IsSymm := by
  ext j l
  simp only [Matrix.transpose_apply, barycentricGramMatrix_apply, real_inner_comm]

private theorem memLp_brenierMap_sub_id {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) (hμ2 : HasFiniteMoment 2 μ)
    (hν : IsProbabilityMeasure ν) (hν2 : HasFiniteMoment 2 ν) :
    MemLp (fun x ↦ brenierMap μ ν x - x) 2 μ :=
  (memLp_brenierMap hμ hμ2 hν hν2).sub hμ2.memLp_id

/-- **Quadratic form identity for the barycentric Gram matrix.** For any vector `w : Fin m → ℝ`,
`dotProduct w ((barycentricGramMatrix μ D).mulVec w)` equals
`∫ x, ‖∑ j, w j • (brenierMap μ (D j) x - x)‖ ^ 2 ∂μ`. -/
theorem dotProduct_mulVec_barycentricGramMatrix_eq {d m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ : μ ≪ volume) (hμ2 : HasFiniteMoment 2 μ)
    (hD : ∀ j, IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j))
    (w : Fin m → ℝ) :
    dotProduct w ((barycentricGramMatrix μ D).mulVec w) =
      ∫ x, ‖∑ j, w j • (brenierMap μ (D j) x - x)‖ ^ 2 ∂μ := by
  let v : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun j x ↦ brenierMap μ (D j) x - x
  have hv (j : Fin m) : MemLp (v j) 2 μ :=
    memLp_brenierMap_sub_id hμ hμ2 (hD j).1 (hD j).2
  have hint (j l : Fin m) :
      Integrable (fun x ↦ w j * (w l * inner ℝ (v j x) (v l x))) μ :=
    (((hv j).integrable_inner (hv l)).const_mul (w l)).const_mul (w j)
  have hsum_int (j : Fin m) :
      Integrable (fun x ↦ ∑ l, w j * (w l * inner ℝ (v j x) (v l x))) μ :=
    integrable_finsetSum Finset.univ fun l _ ↦ hint j l
  calc dotProduct w ((barycentricGramMatrix μ D).mulVec w)
      = ∑ j, w j * ∑ l, (∫ x, inner ℝ (v j x) (v l x) ∂μ) * w l := by
        simp [dotProduct, Matrix.mulVec, barycentricGramMatrix_apply, v]
    _ = ∑ j, ∑ l, ∫ x, w j * (w l * inner ℝ (v j x) (v l x)) ∂μ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [mul_comm _ (w l), ← integral_const_mul, ← integral_const_mul]
    _ = ∑ j, ∫ x, (∑ l, w j * (w l * inner ℝ (v j x) (v l x))) ∂μ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← integral_finsetSum Finset.univ fun l _ ↦ hint j l]
    _ = ∫ x, (∑ j, ∑ l, w j * (w l * inner ℝ (v j x) (v l x))) ∂μ := by
        rw [← integral_finsetSum Finset.univ fun j _ ↦ hsum_int j]
    _ = ∫ x, ‖∑ j, w j • v j x‖ ^ 2 ∂μ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right]

/-- The barycentric Gram matrix `MeasureTheory.barycentricGramMatrix μ D` is positive
semidefinite. -/
theorem barycentricGramMatrix_posSemidef {d m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ : μ ≪ volume) (hμ2 : HasFiniteMoment 2 μ)
    (hD : ∀ j, IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j)) :
    (barycentricGramMatrix μ D).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (barycentricGramMatrix_isSymm μ D) fun w ↦ ?_
  rw [star_trivial, dotProduct_mulVec_barycentricGramMatrix_eq hμ hμ2 hD w]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Kernel characterization of the barycentric Gram matrix: `G w = 0` if and only if
`w ⬝ᵥ (G *ᵥ w) = 0`. -/
theorem mulVec_barycentricGramMatrix_eq_zero_iff {d m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ : μ ≪ volume) (hμ2 : HasFiniteMoment 2 μ)
    (hD : ∀ j, IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j))
    (w : Fin m → ℝ) :
    (barycentricGramMatrix μ D).mulVec w = 0 ↔
      dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0 := by
  simpa using (barycentricGramMatrix_posSemidef hμ hμ2 hD).dotProduct_mulVec_zero_iff (x := w).symm

/-- **Unconditional variational necessary condition (quadratic form).** If `μ` is a quadratic
Wasserstein barycenter of `(D, w)` and `μ` is absolutely continuous with respect to Lebesgue
measure, then `dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0`. -/
theorem dotProduct_mulVec_barycentricGramMatrix_eq_zero_of_isWassersteinBarycenter {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))} {w : Fin m → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsWassersteinBarycenter D w μ) (hμac : μ ≪ volume) :
    dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0 := by
  have hw := hμ.isSimplexWeight
  have hμprob := hμ.isProbabilityMeasure
  have hμ2 := hμ.hasFiniteMoment
  have hD (j : Fin m) : IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j) :=
    ⟨hμ.isProbabilityMeasure_atom j, hμ.hasFiniteMoment_atom j⟩
  let T : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ brenierMap μ (D j)
  let S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ ∑ j, w j • T j x
  have hS : Measurable S :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_brenierMap μ (D j)).const_smul (w j)
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := μ.map S
  have hνprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 hμprob
  have hcoup (j : Fin m) : IsCoupling (μ.map fun x ↦ (S x, T j x)) ν (D j) := by
    refine ⟨Measure.fst_map_prodMk hS (measurable_brenierMap μ (D j)), ?_⟩
    rw [Measure.snd_map_prodMk hS (measurable_brenierMap μ (D j)),
      (hasLaw_brenierMap hμac hμ2 (hD j).1 (hD j).2).map_eq]
  have hW_le (j : Fin m) :
      ENNReal.ofReal (w j) * wassersteinEDist 2 ν (D j) ^ (2 : ℝ) ≤
        ∫⁻ x, ENNReal.ofReal (w j * ‖S x - T j x‖ ^ 2) ∂μ := by
    have hle := wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top (hcoup j)
    simp only [ENNReal.toReal_ofNat] at hle
    rw [lintegral_map (measurable_edist.pow_const _)
      (hS.prodMk (measurable_brenierMap μ (D j)))] at hle
    have hle' := mul_le_mul_right hle (ENNReal.ofReal (w j))
    rw [← lintegral_const_mul _ (by fun_prop)] at hle'
    refine hle'.trans_eq (lintegral_congr fun x ↦ ?_)
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two, ← ENNReal.ofReal_mul (hw.nonneg j)]
  let A : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ j, w j * ‖T j x - x‖ ^ 2
  let B : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖∑ j, w j • (T j x - x)‖ ^ 2
  let C : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ j, w j * ‖S x - T j x‖ ^ 2
  have hC_nonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ C x :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw.nonneg j) (sq_nonneg _)
  have hABC (x : EuclideanSpace ℝ (Fin d)) : C x = A x - B x := by
    have hvar := Finset.sum_mul_norm_sub_sq_eq Finset.univ hw.sum_eq_one x (fun j ↦ T j x)
    have hTrev : (∑ j, w j * ‖x - T j x‖ ^ 2) = A x :=
      Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev]
    have hSx : ‖x - S x‖ ^ 2 = B x := by
      have hsub : x - S x = - ∑ j, w j • (T j x - x) := by
        simp only [S, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw.sum_eq_one,
          one_smul, neg_sub]
      rw [hsub, norm_neg]
    dsimp only [C]
    linarith
  have hA_int : Integrable A μ :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_brenierMap_sub_id_sq hμac hμ2 (hD j).1 (hD j).2).const_mul (w j)
  have hB_mem : MemLp (fun x ↦ ∑ j, w j • (T j x - x)) 2 μ :=
    memLp_finsetSum Finset.univ fun j _ ↦
      (memLp_brenierMap_sub_id hμac hμ2 (hD j).1 (hD j).2).const_smul (w j)
  have hB_int : Integrable B μ :=
    (memLp_two_iff_integrable_sq_norm hB_mem.aestronglyMeasurable).1 hB_mem
  have hC_int : Integrable C μ := (hA_int.sub hB_int).congr (.of_forall fun x ↦ (hABC x).symm)
  have hμ_cost :
      ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 μ (D j) ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x, A x ∂μ) := by
    rw [sum_ofReal_mul_wassersteinEDist_sq_eq hw hD hμprob hμ2]
    congr 1
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (integrable_brenierMap_sub_id_sq hμac hμ2 (hD j).1 (hD j).2).const_mul (w j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, ← integral_norm_brenierMap_sub_sq hμac hμ2 (hD j).1 (hD j).2]
  have hν_cost :
      ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 ν (D j) ^ (2 : ℝ) ≤
        ENNReal.ofReal (∫ x, C x ∂μ) := by
    calc ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 ν (D j) ^ (2 : ℝ)
        ≤ ∑ j, ∫⁻ x, ENNReal.ofReal (w j * ‖S x - T j x‖ ^ 2) ∂μ :=
          Finset.sum_le_sum fun j _ ↦ hW_le j
      _ = ∫⁻ x, ∑ j, ENNReal.ofReal (w j * ‖S x - T j x‖ ^ 2) ∂μ :=
          (lintegral_finsetSum Finset.univ fun j _ ↦ by fun_prop).symm
      _ = ∫⁻ x, ENNReal.ofReal (C x) ∂μ :=
          lintegral_congr fun x ↦
            (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hw.nonneg j) (sq_nonneg _)).symm
      _ = ENNReal.ofReal (∫ x, C x ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hC_int (.of_forall hC_nonneg)).symm
  have hmin_ineq := (hμ.isMinOn hνprob).trans hν_cost
  dsimp only at hmin_ineq
  rw [hμ_cost, ENNReal.ofReal_le_ofReal_iff (integral_nonneg hC_nonneg)] at hmin_ineq
  have hC_sub : ∫ x, C x ∂μ = ∫ x, A x ∂μ - ∫ x, B x ∂μ := by
    rw [← integral_sub hA_int hB_int]
    exact integral_congr_ae (.of_forall hABC)
  have hB_le : ∫ x, B x ∂μ ≤ 0 := by linarith
  have hB_eq : ∫ x, B x ∂μ = 0 := le_antisymm hB_le (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [dotProduct_mulVec_barycentricGramMatrix_eq hμac hμ2 hD w]
  exact hB_eq

/-- **Unconditional variational necessary condition (matrix-vector product).** If `μ` is a
quadratic Wasserstein barycenter of `(D, w)` and `μ` is absolutely continuous with respect to
Lebesgue measure, then `(barycentricGramMatrix μ D).mulVec w = 0`. -/
theorem mulVec_barycentricGramMatrix_eq_zero_of_isWassersteinBarycenter {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))} {w : Fin m → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsWassersteinBarycenter D w μ) (hμac : μ ≪ volume) :
    (barycentricGramMatrix μ D).mulVec w = 0 := by
  have := hμ.isProbabilityMeasure
  have hD (j : Fin m) : IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j) :=
    ⟨hμ.isProbabilityMeasure_atom j, hμ.hasFiniteMoment_atom j⟩
  exact (mulVec_barycentricGramMatrix_eq_zero_iff hμac hμ.hasFiniteMoment hD w).2
    (dotProduct_mulVec_barycentricGramMatrix_eq_zero_of_isWassersteinBarycenter hμ hμac)

/-- **Agueh–Carlier first-order optimality condition.** If `μ` is a quadratic Wasserstein
barycenter of `(D, w)` and `μ` is absolutely continuous with respect to Lebesgue measure, then
`∑ j, w j • brenierMap μ (D j) x = x` for `μ`-almost every `x`. -/
theorem ae_sum_smul_brenierMap_eq_id_of_isWassersteinBarycenter {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))} {w : Fin m → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsWassersteinBarycenter D w μ) (hμac : μ ≪ volume) :
    ∀ᵐ x ∂μ, ∑ j, w j • brenierMap μ (D j) x = x := by
  have := hμ.isProbabilityMeasure
  have hw := hμ.isSimplexWeight
  have hμ2 := hμ.hasFiniteMoment
  have hD (j : Fin m) : IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j) :=
    ⟨hμ.isProbabilityMeasure_atom j, hμ.hasFiniteMoment_atom j⟩
  have hmem : MemLp (fun x ↦ ∑ j, w j • (brenierMap μ (D j) x - x)) 2 μ :=
    memLp_finsetSum Finset.univ fun j _ ↦
      (memLp_brenierMap_sub_id hμac hμ2 (hD j).1 (hD j).2).const_smul (w j)
  have hint : Integrable (fun x ↦ ‖∑ j, w j • (brenierMap μ (D j) x - x)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  have hzero : ∫ x, ‖∑ j, w j • (brenierMap μ (D j) x - x)‖ ^ 2 ∂μ = 0 := by
    rw [← dotProduct_mulVec_barycentricGramMatrix_eq hμac hμ2 hD w]
    exact dotProduct_mulVec_barycentricGramMatrix_eq_zero_of_isWassersteinBarycenter hμ hμac
  have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hint).1 hzero
  filter_upwards [hae] with x hx
  have hnorm : ∑ j, w j • (brenierMap μ (D j) x - x) = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hx)
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw.sum_eq_one, one_smul,
    sub_eq_zero] at hnorm
  exact hnorm

end BrenierAndGram

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuity

/-- **Non-vacuity witness (bounded open convex ball).** The regularity predicate
`MeasureTheory.IsBarycentricCodingRegular` is inhabited on the bounded open convex ball
`Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)` with uniform unit density. -/
theorem exists_isBarycentricCodingRegular_ball :
    ∃ (D : Fin 1 → Measure (EuclideanSpace ℝ (Fin 1)))
      (μ : Measure (EuclideanSpace ℝ (Fin 1))),
      IsBarycentricCodingRegular D μ := by
  classical
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x ∈ Ω then 1 else 0
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.withDensity (fun x ↦ ENNReal.ofReal (g x))
  let D : Fin 1 → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ μ
  have hvol : volume Ω = 1 := by
    rw [EuclideanSpace.volume_ball (Fin 1) (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)]
    simp only [Fintype.card_unique, Nat.cast_one, pow_one]
    have hgamma : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2) * √Real.pi := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    rw [hgamma]
    have hpi : (0 : ℝ) < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
    have hdiv : √Real.pi / ((1 / 2 : ℝ) * √Real.pi) = 2 := by field_simp
    rw [hdiv, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hind : (fun x ↦ ENNReal.ofReal (g x)) = Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x
    by_cases hx : x ∈ Ω <;> simp [g, hx]
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply' _ Set.univ, Measure.restrict_univ, hind,
      lintegral_indicator measurableSet_ball, setLIntegral_const, one_mul, hvol]
  have hμ_compl : μ Ωᶜ = 0 := by
    rw [withDensity_apply' _ Ωᶜ, hind]
    refine setLIntegral_eq_zero measurableSet_ball.compl fun x hx ↦ ?_
    exact Set.indicator_of_notMem hx _
  have hμ2 : HasFiniteMoment 2 μ :=
    hasFiniteMoment_of_ae_mem_of_isBounded (0 : EuclideanSpace ℝ (Fin 1))
      Metric.isBounded_ball (ae_iff.2 hμ_compl)
  have hΩ_ne_univ : Ω ≠ Set.univ := by
    intro huniv
    have hmem : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ Ω := huniv ▸ Set.mem_univ _
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, norm_one] at hmem
    norm_num at hmem
  have hμ_supp : ∀ U : Set (EuclideanSpace ℝ (Fin 1)),
      IsOpen U → (U ∩ Ω).Nonempty → 0 < μ U := by
    intro U hU hne
    rw [withDensity_apply' _ U, hind, lintegral_indicator measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball, setLIntegral_const, one_mul, Set.inter_comm]
    exact (hU.inter Metric.isOpen_ball).measure_pos volume hne
  refine ⟨D, μ, hμ_prob, fun _ ↦ hμ_prob, hμ2, fun _ ↦ hμ2, Ω, g, fun _ ↦ g,
    Or.inr ⟨Metric.isOpen_ball, convex_ball 0 (1 / 2), Metric.isBounded_ball⟩,
    hμ_compl, fun _ ↦ hμ_compl, hμ_supp, fun x ↦ by dsimp [g]; split_ifs <;> norm_num,
    fun _ x ↦ by dsimp [g]; split_ifs <;> norm_num, rfl, fun _ ↦ rfl,
    ⟨1, fun x hx ↦ by simp [g, hx], fun _ x hx ↦ by simp [g, hx]⟩,
    fun _ x hx ↦ by simp [g, hx],
    Or.inr ⟨hΩ_ne_univ, 1, one_pos, fun x hx ↦ by simp [g, hx], fun _ x hx ↦ by simp [g, hx]⟩⟩

/-- **Non-vacuity witness (globally supported standard Gaussian).** The regularity predicate
`MeasureTheory.IsBarycentricCodingRegular` is inhabited on `Set.univ` in
`EuclideanSpace ℝ (Fin 1)` by the standard normal law `ProbabilityTheory.gaussianReal 0 1`
transported along the canonical coordinate equivalence `ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_isBarycentricCodingRegular_univ_gaussian :
    ∃ (D : Fin 1 → Measure (EuclideanSpace ℝ (Fin 1)))
      (μ : Measure (EuclideanSpace ℝ (Fin 1))),
      IsBarycentricCodingRegular D μ := by
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have he_symm (x : EuclideanSpace ℝ (Fin 1)) : e.symm x = x 0 := rfl
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp ((volume_preserving_funUnique (Fin 1) ℝ).symm _)
  let g : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(x 0) ^ 2 / 2)
  have hg_pdf (x : EuclideanSpace ℝ (Fin 1)) :
      ENNReal.ofReal (g x) = gaussianPDF 0 1 (e.symm x) := by
    simp [g, gaussianPDF, gaussianPDFReal, he_symm]
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hμ_map : (gaussianReal 0 1).map e = μ := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, MeasurableEquiv.map_withDensity, he_mp.map_eq]
    simp only [μ, hg_pdf]
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [← hμ_map]
    exact (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance
  have hμ_mem : MemLp id 2 μ := by
    rw [← hμ_map, memLp_map_measure_iff aestronglyMeasurable_id e.measurable.aemeasurable]
    refine (memLp_id_gaussianReal 2).congr_eNorm e.measurable.aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    have hnorm : ‖e t‖ = |t| := by
      rw [EuclideanSpace.norm_eq]
      simp [e, Real.sqrt_sq_eq_abs]
    simp only [Function.comp_apply, id_eq, eNorm, nnNorm, hnorm, Real.norm_eq_abs]
  have hμ2 : HasFiniteMoment 2 μ := by
    refine hasFiniteMoment_def.2 ⟨0, hμ_mem.congr_eNorm measurable_edist_right.aestronglyMeasurable
      (.of_forall fun y ↦ ?_)⟩
    simp [eDist_eq_eNorm_sub]
  have hexp_lip : LipschitzWith 1 (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) := by
    have hexp_diff : Differentiable ℝ (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) := by fun_prop
    refine lipschitzWith_of_nnNorm_deriv_le hexp_diff fun t ↦ ?_
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-t) t :=
        (((hasDerivAt_id t).pow 2).neg.div_const 2).congr_deriv (by simp; ring)
      simpa [mul_comm] using hd1.exp
    rw [← NNReal.coe_le_coe, coe_nnNorm, hd.deriv, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (Real.exp_pos _), show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring, Real.exp_neg,
      NNReal.coe_one]
    have h1 : |t| ≤ 1 + t ^ 2 / 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    have h2 : 1 + t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (t ^ 2 / 2)]
    exact mul_inv_le_one_of_le₀ (h1.trans h2) (Real.exp_pos _).le
  have hcoord_lip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact PiLp.norm_apply_le (x - y) 0
  let C : ℝ≥0 := ⟨(√(2 * Real.pi))⁻¹, by positivity⟩
  have hmul_lip : LipschitzWith C (fun u : ℝ ↦ (√(2 * Real.pi))⁻¹ * u) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), Real.dist_eq]
    rfl
  have hg_lip : LipschitzWith C g := by
    have hcomp := (hmul_lip.comp hexp_lip).comp hcoord_lip
    rw [mul_one, mul_one] at hcomp
    exact hcomp
  have hg_hold : HolderOnWith C 1 g Set.univ := hg_lip.holderWith.holderOnWith Set.univ
  have hbound (x : EuclideanSpace ℝ (Fin 1)) : g x ≤ (√(2 * Real.pi))⁻¹ :=
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _))
        (by norm_num)))
  have hμ_supp : ∀ U : Set (EuclideanSpace ℝ (Fin 1)),
      IsOpen U → (U ∩ Set.univ).Nonempty → 0 < μ U := by
    intro U hU hne
    have hm : Measurable (fun x ↦ ENNReal.ofReal (g x)) :=
      ENNReal.measurable_ofReal.comp hg_lip.continuous.measurable
    rw [withDensity_apply' _ U, lintegral_pos_iff_support hm]
    have hsup : Function.support (fun x ↦ ENNReal.ofReal (g x)) = Set.univ := by
      ext x
      simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
      exact (ENNReal.ofReal_pos.2 (by dsimp [g]; positivity)).ne'
    rw [hsup, Measure.restrict_apply_univ]
    exact hU.measure_pos volume (by simpa using hne)
  refine ⟨fun _ ↦ μ, μ, hμ_prob, fun _ ↦ hμ_prob, hμ2, fun _ ↦ hμ2, Set.univ, g, fun _ ↦ g,
    Or.inl rfl, by simp, fun _ ↦ by simp, hμ_supp, fun x ↦ by dsimp [g]; positivity,
    fun _ x ↦ by dsimp [g]; positivity, rfl, fun _ ↦ rfl,
    ⟨(√(2 * Real.pi))⁻¹, fun x _ ↦ hbound x, fun _ x _ ↦ hbound x⟩,
    fun _ x _ ↦ by dsimp [g]; positivity,
    Or.inl ⟨rfl, fun x ↦ ⟨Set.univ, Filter.univ_mem, C, 1, zero_lt_one, hg_hold⟩,
      fun _ x ↦ ⟨Set.univ, Filter.univ_mem, C, 1, zero_lt_one, hg_hold⟩⟩⟩

end NonVacuity

end MeasureTheory
