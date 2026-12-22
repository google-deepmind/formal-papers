module

public import PaperLib.Analysis.Approximation.SimplexBernstein.PolyApprox
public import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace

import PaperLib.Analysis.Approximation.Jackson.Bernstein
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.TietzeExtension

/-!
# Admissible Polynomial Meshes and Lebesgue Constants on Compact Euclidean Subsets

Foundational theory of polynomial norming sets, admissible polynomial meshes, and discrete Lebesgue
constant estimation on compact subsets $K \subseteq \mathbb{R}^d$, proved under standard Lean
axioms:

1. **Reference domains & determining sets**: `NumericalAnalysis.unitCube`,
   `NumericalAnalysis.unitSimplex`, `NumericalAnalysis.unitBall`,
   `NumericalAnalysis.IsPolyDetermining`, and the dimension formula $\binom{n+d}{n}$
   (`NumericalAnalysis.finrank_polyRestrictionSubmodule_eq_choose`).
2. **Norming sets & admissible/optimal meshes**: `NumericalAnalysis.IsPolyNormingSet`,
   `NumericalAnalysis.IsAdmissiblePolyMesh`, `NumericalAnalysis.IsOptimalPolyMesh`, cardinality
   lower bound $\binom{n+d}{n} \le \# X$, affine invariance, finite unions, and power sharpening
   (`NumericalAnalysis.supNormOn_pow`, `NumericalAnalysis.IsPolyNormingSet.pow_root`).
3. **Sampling operators, Lebesgue constants & 2D witnesses**: `NumericalAnalysis.extendByZero`,
   `NumericalAnalysis.samplingOperator`, `NumericalAnalysis.lebesgueFunction`,
   `NumericalAnalysis.lebesgueConstant`, Tietze operator-norm identity, discrete mesh bounds
   `NumericalAnalysis.lebesgueConstant_bounds_of_isPolyNormingSet`, error bounds, and explicit 2D
   corner/Chebyshev–Lobatto witnesses.

## Main declarations

* `NumericalAnalysis.unitCube`, `NumericalAnalysis.unitSimplex`, `NumericalAnalysis.unitBall`,
  `NumericalAnalysis.IsPolyDetermining`, `NumericalAnalysis.isPolyDetermining_of_interior_nonempty`,
  `NumericalAnalysis.isPolyDetermining_unitCube`, `NumericalAnalysis.isPolyDetermining_unitSimplex`,
  `NumericalAnalysis.isPolyDetermining_unitBall`,
  `NumericalAnalysis.finrank_polyRestrictionSubmodule_eq_choose`.
* `NumericalAnalysis.IsPolyNormingSet`, `NumericalAnalysis.one_le_of_isPolyNormingSet`,
  `NumericalAnalysis.finrank_polyRestrictionSubmodule_le_card_of_isPolyNormingSet`,
  `NumericalAnalysis.choose_le_card_of_isPolyNormingSet`, `NumericalAnalysis.IsAdmissiblePolyMesh`,
  `NumericalAnalysis.IsOptimalPolyMesh`.
* `NumericalAnalysis.exists_mvPolynomial_comp_affineEquiv`,
  `NumericalAnalysis.IsPolyNormingSet.image_affineEquiv`,
  `NumericalAnalysis.IsAdmissiblePolyMesh.image_affineEquiv`,
  `NumericalAnalysis.IsPolyNormingSet.biUnion`, `NumericalAnalysis.IsAdmissiblePolyMesh.biUnion`,
  `NumericalAnalysis.supNormOn_pow`, `NumericalAnalysis.IsPolyNormingSet.pow_root`.
* `NumericalAnalysis.extendByZero`, `NumericalAnalysis.samplingOperator`,
  `NumericalAnalysis.lebesgueFunction`, `NumericalAnalysis.lebesgueConstant`,
  `NumericalAnalysis.norm_samplingOperator_eq_lebesgueConstant`,
  `NumericalAnalysis.lebesgueMeshNorm`,
  `NumericalAnalysis.lebesgueConstant_bounds_of_isPolyNormingSet`,
  `NumericalAnalysis.lebesgue_absError_le`, `NumericalAnalysis.lebesgue_relError_le`,
  `NumericalAnalysis.lebesgue_midpoint_relError_le`,
  `NumericalAnalysis.isPolyNormingSet_unitCube_corners2D`,
  `NumericalAnalysis.isAdmissiblePolyMesh_unitCube2`,
  `NumericalAnalysis.exists_polyMesh_lebesgue_witness_2D`.

## References

* L. Bialas-Ciez, D. J. Kenne, A. Sommariva, M. Vianello, *Evaluating Lebesgue constants by
  Chebyshev polynomial meshes on cube, simplex and ball*, arXiv:2311.18656 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric MvPolynomial Set Topology
open scoped BigOperators Finset Polynomial Real

namespace NumericalAnalysis

/-! ### 1. Reference Compact Euclidean Domains -/

section ReferenceDomains

/-- The $d$-dimensional unit hypercube $[-1, 1]^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional equation for `NumericalAnalysis.unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = {x | ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1} := rfl

/-- Membership characterization for `NumericalAnalysis.unitCube`. -/
@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

private lemma isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) := by
  have heq : unitCube d =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    ext x; simp
  rw [heq]; exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- The unit hypercube `unitCube d` is compact for every dimension `d`. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d)).of_isClosed_subset
    (isClosed_unitCube d) fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin d, (x i) ^ 2
      ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by nlinarith [(hx i).1, (hx i).2]
    _ = (d : ℝ) := by simp

/-- The unit hypercube `unitCube d` is nonempty for every dimension `d`. -/
theorem nonempty_unitCube (d : ℕ) : (unitCube d).Nonempty :=
  ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- Compactness typeclass instance for `unitCube d`. -/
instance compactSpace_unitCube (d : ℕ) : CompactSpace (unitCube d) :=
  isCompact_iff_compactSpace.mp (isCompact_unitCube d)

/-- The ordered $d$-dimensional unit simplex
$\{x \in [0, 1]^d : x_0 \ge x_1 \ge \dots \ge x_{d-1}\}$ in `EuclideanSpace ℝ (Fin d)`. -/
def unitSimplex (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1) ∧ Antitone x}

/-- Definitional equation for `NumericalAnalysis.unitSimplex`. -/
theorem unitSimplex_def (d : ℕ) :
    unitSimplex d =
      {x : EuclideanSpace ℝ (Fin d) | (∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1) ∧ Antitone x} := rfl

/-- Membership characterization for `NumericalAnalysis.unitSimplex`. -/
@[simp, grind =]
theorem mem_unitSimplex_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitSimplex d ↔ (∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1) ∧ Antitone x := Iff.rfl

private lemma isClosed_unitSimplex (d : ℕ) : IsClosed (unitSimplex d) := by
  have heq : unitSimplex d =
      (⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc (0 : ℝ) 1) ∩
      (⋂ i : Fin d, ⋂ j : Fin d, ⋂ (_ : i ≤ j),
        {x : EuclideanSpace ℝ (Fin d) | x j ≤ x i}) := by
    ext x
    simp only [mem_unitSimplex_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_ofPred_eq]
    rfl
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)).inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (PiLp.continuous_apply 2 _ j) (PiLp.continuous_apply 2 _ i))

/-- The ordered unit simplex `unitSimplex d` is compact for every dimension `d`. -/
theorem isCompact_unitSimplex (d : ℕ) : IsCompact (unitSimplex d) :=
  (isCompact_unitCube d).of_isClosed_subset (isClosed_unitSimplex d)
    fun _ hx i ↦ ⟨by linarith [(hx.1 i).1], (hx.1 i).2⟩

/-- The ordered unit simplex `unitSimplex d` is nonempty for every dimension `d`. -/
theorem nonempty_unitSimplex (d : ℕ) : (unitSimplex d).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ _ ↦ le_rfl⟩

/-- Compactness typeclass instance for `unitSimplex d`. -/
instance compactSpace_unitSimplex (d : ℕ) : CompactSpace (unitSimplex d) :=
  isCompact_iff_compactSpace.mp (isCompact_unitSimplex d)

/-- The closed Euclidean unit ball $\{x \in \mathbb{R}^d : \sum_{i=0}^{d-1} x_i^2 \le 1\}$. -/
def unitBall (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∑ i : Fin d, (x i) ^ 2 ≤ 1}

/-- Definitional equation for `NumericalAnalysis.unitBall`. -/
theorem unitBall_def (d : ℕ) : unitBall d = {x | ∑ i : Fin d, (x i) ^ 2 ≤ 1} := rfl

/-- Membership characterization for `NumericalAnalysis.unitBall`. -/
@[simp, grind =]
theorem mem_unitBall_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitBall d ↔ ∑ i : Fin d, (x i) ^ 2 ≤ 1 := Iff.rfl

/-- `unitBall d` coincides with the metric closed unit ball `Metric.closedBall 0 1`. -/
theorem unitBall_eq_closedBall (d : ℕ) :
    unitBall d = Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  ext x; rw [mem_unitBall_iff, mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := EuclideanSpace.real_norm_sq_eq x
  exact ⟨fun hx ↦ le_of_sq_le_sq (by rw [hsq, one_pow]; exact hx) zero_le_one,
    fun hx ↦ by rw [← hsq]; nlinarith [norm_nonneg x]⟩

/-- The closed Euclidean unit ball `unitBall d` is compact for every dimension `d`. -/
theorem isCompact_unitBall (d : ℕ) : IsCompact (unitBall d) := by
  rw [unitBall_eq_closedBall]; exact isCompact_closedBall 0 1

/-- The closed Euclidean unit ball `unitBall d` is nonempty for every dimension `d`. -/
theorem nonempty_unitBall (d : ℕ) : (unitBall d).Nonempty := by
  rw [unitBall_eq_closedBall]; exact Metric.nonempty_closedBall.mpr zero_le_one

/-- Compactness typeclass instance for `unitBall d`. -/
instance compactSpace_unitBall (d : ℕ) : CompactSpace (unitBall d) :=
  isCompact_iff_compactSpace.mp (isCompact_unitBall d)

/-- A subset `K ⊆ EuclideanSpace ℝ (Fin d)` is **polynomially determining** if every `d`-variate
polynomial vanishing on `K` is identically zero. -/
def IsPolyDetermining (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ p : MvPolynomial (Fin d) ℝ, (∀ x ∈ K, TauCeti.polynomialEvalₗ (Fin d) p x = 0) → p = 0

/-- Definitional equation for `NumericalAnalysis.IsPolyDetermining`. -/
theorem isPolyDetermining_def (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) :
    IsPolyDetermining d K =
      (∀ p : MvPolynomial (Fin d) ℝ,
        (∀ x ∈ K, TauCeti.polynomialEvalₗ (Fin d) p x = 0) → p = 0) := rfl

/-- Equational characterization of `NumericalAnalysis.IsPolyDetermining`. -/
@[simp, grind =]
theorem isPolyDetermining_iff {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} :
    IsPolyDetermining d K ↔
      ∀ p : MvPolynomial (Fin d) ℝ,
        (∀ x ∈ K, TauCeti.polynomialEvalₗ (Fin d) p x = 0) → p = 0 := Iff.rfl

/-- Any subset `K ⊆ EuclideanSpace ℝ (Fin d)` with nonempty interior is polynomially
determining. -/
theorem isPolyDetermining_of_interior_nonempty {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : (interior K).Nonempty) : IsPolyDetermining d K := fun p hp ↦ by
  have hmem : (TauCeti.polynomialEvalₗ (Fin d) p : EuclideanSpace ℝ (Fin d) → ℝ) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p.totalDegree :=
    Module.mem_polyFunSubmodule_euclidean_iff.mpr
      ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl,
        fun x ↦ TauCeti.polynomialEvalₗ_apply (Fin d) p x⟩
  exact TauCeti.polynomialEvalₗ_injective (Fin d) <|
    (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hK hmem hp).trans
      (map_zero (TauCeti.polynomialEvalₗ (Fin d))).symm

/-- The unit hypercube `unitCube d` is polynomially determining for every dimension `d`. -/
theorem isPolyDetermining_unitCube (d : ℕ) : IsPolyDetermining d (unitCube d) := by
  refine isPolyDetermining_of_interior_nonempty ⟨0, mem_interior.mpr
    ⟨Metric.ball 0 (1 / 2), fun x hx i ↦ ?_, Metric.isOpen_ball, mem_ball_self (by norm_num)⟩⟩
  have hxi : |x i| < 1 / 2 :=
    (Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans_lt (mem_ball_zero_iff.mp hx)
  exact ⟨by linarith [(abs_lt.mp hxi).1], by linarith [(abs_lt.mp hxi).2]⟩

/-- The ordered unit simplex `unitSimplex d` is polynomially determining for every `d`. -/
theorem isPolyDetermining_unitSimplex (d : ℕ) : IsPolyDetermining d (unitSimplex d) := by
  let D : ℝ := (d : ℝ) + 1; have hD : 0 < D := by positivity
  let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦ ((d : ℝ) - (i : ℝ)) / D
  refine isPolyDetermining_of_interior_nonempty ⟨c, mem_interior.mpr
    ⟨Metric.ball c (1 / (2 * D)), fun x hx ↦ ?_, Metric.isOpen_ball,
      mem_ball_self (by positivity)⟩⟩
  have hb : ∀ i : Fin d, -1 < 2 * D * x i - 2 * ((d : ℝ) - (i : ℝ)) ∧
      2 * D * x i - 2 * ((d : ℝ) - (i : ℝ)) < 1 := fun i ↦ by
    have hi : |x i - c i| < 1 / (2 * D) :=
      (Real.norm_eq_abs ((x - c) i) ▸ PiLp.norm_apply_le (x - c) i).trans_lt
        (mem_ball_iff_norm.mp hx)
    have h1 := mul_lt_mul_of_pos_left (abs_lt.mp hi).1 (by positivity : 0 < 2 * D)
    have h2 := mul_lt_mul_of_pos_left (abs_lt.mp hi).2 (by positivity : 0 < 2 * D)
    dsimp [c] at h1 h2; field_simp [hD.ne'] at h1 h2; exact ⟨by linarith, by linarith⟩
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hi_lt : (i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast i.isLt
    have hi_nn : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    exact ⟨by nlinarith [(hb i).1], by dsimp [D] at *; nlinarith [(hb i).2]⟩
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      nlinarith [(hb i).1, (hb j).2]

/-- The closed Euclidean unit ball `unitBall d` is polynomially determining for every `d`. -/
theorem isPolyDetermining_unitBall (d : ℕ) : IsPolyDetermining d (unitBall d) := by
  rw [unitBall_eq_closedBall]
  exact isPolyDetermining_of_interior_nonempty ⟨0, mem_interior.mpr
    ⟨Metric.ball 0 1, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩⟩

/-- On any polynomially determining set `K ⊆ ℝ^d`, the space of degree-`≤ n` polynomial
restrictions has dimension `Nat.choose (n + d) n`. -/
theorem finrank_polyRestrictionSubmodule_eq_choose {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsPolyDetermining d K) (n : ℕ) :
    Module.finrank ℝ (MvPolynomial.polyRestrictionSubmodule K n) = (n + d).choose n := by
  have hinj : Function.Injective (MvPolynomial.evalOnSet K).toLinearMap :=
    (injective_iff_map_eq_zero _).mpr fun p hp ↦ hK p fun x hx ↦ by
      simpa [MvPolynomial.evalOnSet_apply, TauCeti.polynomialEvalₗ_apply] using
        DFunLike.congr_fun hp ⟨x, hx⟩
  let e := (TauCeti.restrictTotalDegreeEquivPolynomialsDegLE (Fin d) n).symm.trans
    (Submodule.equivMapOfInjective (MvPolynomial.evalOnSet K).toLinearMap hinj
      (MvPolynomial.restrictTotalDegree (Fin d) ℝ n))
  rw [MvPolynomial.polyRestrictionSubmodule_def, ← e.finrank_eq,
    TauCeti.finrank_polynomialsDegLE, Fintype.card_fin, Nat.choose_symm_add]

end ReferenceDomains

/-! ### 2. Polynomial Norming Sets and Admissible Polynomial Meshes -/

section NormingAndMesh

private lemma supNormOn_const {E : Type*} {S : Set E} (hS : S.Nonempty) (a : ℝ) :
    FiniteElement.supNormOn S (fun _ ↦ a) = |a| := by
  rw [FiniteElement.supNormOn_def]
  have himg : (fun _ : E ↦ |a|) '' S = {|a|} := by
    ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
    obtain ⟨x₀, hx₀⟩ := hS
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hy ↦ ⟨x₀, hx₀, hy.symm⟩⟩
  rw [himg, csSup_singleton]

private lemma bddAbove_abs_eval_of_isCompact {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (p : MvPolynomial (Fin d) ℝ) :
    BddAbove ((fun x ↦ |TauCeti.polynomialEvalₗ (Fin d) p x|) '' K) := by
  classical
  have heval : ∀ x : EuclideanSpace ℝ (Fin d), TauCeti.polynomialEvalₗ (Fin d) p x =
      ∑ s ∈ p.support, p.coeff s * ∏ i : Fin d, (x i) ^ (s i) := fun x ↦ by
    rw [TauCeti.polynomialEvalₗ_apply, p.as_sum, map_sum]
    simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
  have hcoord : ∀ i : Fin d, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
    fun i ↦ PiLp.continuous_apply 2 _ i
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      |TauCeti.polynomialEvalₗ (Fin d) p x|) := by simp_rw [heval]; fun_prop
  exact (hK.image hcont).bddAbove

/-- A subset `X` of `K ⊆ EuclideanSpace ℝ (Fin d)` is a **polynomial norming set** of degree `n`
with constant `c` if `X ⊆ K` and every `p` of total degree `≤ n` satisfies
`supNormOn K (polynomialEvalₗ (Fin d) p) ≤ c * supNormOn X (polynomialEvalₗ (Fin d) p)`. -/
def IsPolyNormingSet (d n : ℕ) (K X : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) : Prop :=
  X ⊆ K ∧ ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ n →
    FiniteElement.supNormOn K (TauCeti.polynomialEvalₗ (Fin d) p) ≤
      c * FiniteElement.supNormOn X (TauCeti.polynomialEvalₗ (Fin d) p)

/-- Definitional equation for `NumericalAnalysis.IsPolyNormingSet`. -/
theorem isPolyNormingSet_def (d n : ℕ) (K X : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) :
    IsPolyNormingSet d n K X c =
      (X ⊆ K ∧ ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ n →
        FiniteElement.supNormOn K (TauCeti.polynomialEvalₗ (Fin d) p) ≤
          c * FiniteElement.supNormOn X (TauCeti.polynomialEvalₗ (Fin d) p)) := rfl

/-- Equational characterization of `NumericalAnalysis.IsPolyNormingSet`. -/
@[simp, grind =]
theorem isPolyNormingSet_iff {d n : ℕ} {K X : Set (EuclideanSpace ℝ (Fin d))} {c : ℝ} :
    IsPolyNormingSet d n K X c ↔
      X ⊆ K ∧ ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ n →
        FiniteElement.supNormOn K (TauCeti.polynomialEvalₗ (Fin d) p) ≤
          c * FiniteElement.supNormOn X (TauCeti.polynomialEvalₗ (Fin d) p) := Iff.rfl

/-- Every norming constant `c` on a nonempty domain `K` satisfies `1 ≤ c`. -/
theorem one_le_of_isPolyNormingSet {d n : ℕ} {K X : Set (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    (hK : K.Nonempty) (h : IsPolyNormingSet d n K X c) : 1 ≤ c := by
  have h1 := h.2 (MvPolynomial.C 1) (by simp)
  rw [TauCeti.polynomialEvalₗ_C (Fin d) 1, supNormOn_const hK 1, abs_one] at h1
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [FiniteElement.supNormOn_def] at h1; linarith
  · rw [supNormOn_const hX 1, abs_one, mul_one] at h1; exact h1

/-- Monotonicity of `IsPolyNormingSet` in the norming constant `c`. -/
theorem IsPolyNormingSet.mono_const {d n : ℕ} {K X : Set (EuclideanSpace ℝ (Fin d))}
    {c₁ c₂ : ℝ} (h : IsPolyNormingSet d n K X c₁) (hc : c₁ ≤ c₂) :
    IsPolyNormingSet d n K X c₂ :=
  ⟨h.1, fun p hp ↦
    (h.2 p hp).trans (mul_le_mul_of_nonneg_right hc (FiniteElement.supNormOn_nonneg _))⟩

/-- Antitonicity of `IsPolyNormingSet` in the polynomial degree bound `n`. -/
theorem IsPolyNormingSet.anti_deg {d m n : ℕ} {K X : Set (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    (h : IsPolyNormingSet d m K X c) (hnm : n ≤ m) :
    IsPolyNormingSet d n K X c :=
  ⟨h.1, fun p hp ↦ h.2 p (hp.trans hnm)⟩

/-- Monotonicity of `IsPolyNormingSet` under enlarging the discrete mesh `X ⊆ Y ⊆ K` on compact
`K`. -/
theorem IsPolyNormingSet.mono_mesh {d n : ℕ} {K X Y : Set (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    (h : IsPolyNormingSet d n K X c) (hK : IsCompact K) (hXY : X ⊆ Y) (hYK : Y ⊆ K) :
    IsPolyNormingSet d n K Y c := by
  refine ⟨hYK, fun p hp ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · have hX0 : X = ∅ := Set.subset_empty_iff.mp (hK_empty ▸ h.1)
    have hY0 : Y = ∅ := Set.subset_empty_iff.mp (hK_empty ▸ hYK)
    rw [hY0, ← hX0]; exact h.2 p hp
  · have hc : 0 ≤ c := by linarith [one_le_of_isPolyNormingSet hK_ne h]
    refine (h.2 p hp).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rcases X.eq_empty_or_nonempty with rfl | hX_ne
    · rw [FiniteElement.supNormOn_def]
      simp only [Set.image_empty, Real.sSup_empty]
      exact FiniteElement.supNormOn_nonneg _
    · exact csSup_le_csSup ((bddAbove_abs_eval_of_isCompact hK p).mono (Set.image_mono hYK))
        (hX_ne.image _) (Set.image_mono hXY)

/-- An **admissible polynomial mesh** on `K` with constant `c` and exponent `α` is a sequence
`X : ℕ → Finset (EuclideanSpace ℝ (Fin d))` such that for `n ≥ 1`, `(X n : Set _) ⊆ K`,
`IsPolyNormingSet d n K (X n) c`, and `(X n).card ≤ C * n ^ α` for some `C > 0`. -/
def IsAdmissiblePolyMesh (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (c α : ℝ) : Prop :=
  (∀ n ≥ 1, (X n : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) ∧
    (∀ n ≥ 1, IsPolyNormingSet d n K (X n) c) ∧
    ∃ C > 0, ∀ n ≥ 1, ((X n).card : ℝ) ≤ C * (n : ℝ) ^ α

/-- Definitional equation for `NumericalAnalysis.IsAdmissiblePolyMesh`. -/
theorem isAdmissiblePolyMesh_def (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (c α : ℝ) :
    IsAdmissiblePolyMesh d K X c α =
      ((∀ n ≥ 1, (X n : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) ∧
        (∀ n ≥ 1, IsPolyNormingSet d n K (X n) c) ∧
        ∃ C > 0, ∀ n ≥ 1, ((X n).card : ℝ) ≤ C * (n : ℝ) ^ α) := rfl

/-- Equational characterization of `NumericalAnalysis.IsAdmissiblePolyMesh`. -/
@[simp, grind =]
theorem isAdmissiblePolyMesh_iff {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {X : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {c α : ℝ} :
    IsAdmissiblePolyMesh d K X c α ↔
      (∀ n ≥ 1, (X n : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) ∧
        (∀ n ≥ 1, IsPolyNormingSet d n K (X n) c) ∧
        ∃ C > 0, ∀ n ≥ 1, ((X n).card : ℝ) ≤ C * (n : ℝ) ^ α := Iff.rfl

/-- Extract the degree-`n` polynomial norming property (`n ≥ 1`) from an admissible polynomial
mesh. -/
theorem IsAdmissiblePolyMesh.isPolyNormingSet {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {X : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {c α : ℝ}
    (h : IsAdmissiblePolyMesh d K X c α) {n : ℕ} (hn : 1 ≤ n) :
    IsPolyNormingSet d n K (X n) c :=
  h.2.1 n hn

/-- Every finite polynomial norming set `X` of degree `n` on a compact set `K ⊆ ℝ^d` has
cardinality at least `finrank ℝ (polyRestrictionSubmodule K n)`. -/
theorem finrank_polyRestrictionSubmodule_le_card_of_isPolyNormingSet {d n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    {X : Finset (EuclideanSpace ℝ (Fin d))} {c : ℝ} (hX : IsPolyNormingSet d n K X c) :
    Module.finrank ℝ (MvPolynomial.polyRestrictionSubmodule K n) ≤ X.card := by
  let T : MvPolynomial.polyRestrictionSubmodule K n →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun f x ↦ f.val ⟨x.val, hX.1 x.property⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun f hf ↦ by
    obtain ⟨p, hp_deg, hp_eval⟩ := MvPolynomial.mem_polyRestrictionSubmodule_iff.mp f.property
    have hpX : FiniteElement.supNormOn (X : Set (EuclideanSpace ℝ (Fin d)))
        (TauCeti.polynomialEvalₗ (Fin d) p) = 0 := by
      rcases (X : Set (EuclideanSpace ℝ (Fin d))).eq_empty_or_nonempty with hXe | hXne
      · simp [hXe, FiniteElement.supNormOn_def]
      · refine le_antisymm (FiniteElement.supNormOn_le_of_forall hXne fun x hx ↦ ?_)
          (FiniteElement.supNormOn_nonneg _)
        have hfx : f.val ⟨x, hX.1 hx⟩ = 0 := congr_fun hf ⟨x, hx⟩
        rw [TauCeti.polynomialEvalₗ_apply, ← MvPolynomial.evalOnSet_apply K p ⟨x, hX.1 hx⟩,
          hp_eval, hfx, abs_zero]
    have hnorm : ‖f.val‖ ≤ 0 := by
      rw [← FiniteElement.supNormOn_eq_norm_continuousMap
        (g := TauCeti.polynomialEvalₗ (Fin d) p) f.val fun x ↦ by
        rw [TauCeti.polynomialEvalₗ_apply, ← MvPolynomial.evalOnSet_apply, hp_eval]]
      exact (hX.2 p hp_deg).trans (by simp [hpX])
    exact Subtype.ext (norm_le_zero_iff.mp hnorm)
  simpa using LinearMap.finrank_le_finrank_of_injective hT

/-- On a polynomially determining compact set `K ⊆ ℝ^d`, every finite polynomial norming set `X`
of degree `n` has cardinality `# X ≥ Nat.choose (n + d) n`. -/
theorem choose_le_card_of_isPolyNormingSet {d n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    {X : Finset (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    (hK : IsPolyDetermining d K) (hX : IsPolyNormingSet d n K X c) :
    (n + d).choose n ≤ X.card :=
  finrank_polyRestrictionSubmodule_eq_choose hK n ▸
    finrank_polyRestrictionSubmodule_le_card_of_isPolyNormingSet hX

/-- An **optimal polynomial mesh** on `K ⊆ EuclideanSpace ℝ (Fin d)` with constant `c` is an
admissible polynomial mesh whose cardinality growth exponent equals the ambient dimension `d`. -/
def IsOptimalPolyMesh (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (c : ℝ) : Prop :=
  IsAdmissiblePolyMesh d K X c (d : ℝ)

/-- Definitional equation for `NumericalAnalysis.IsOptimalPolyMesh`. -/
theorem isOptimalPolyMesh_def (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (c : ℝ) :
    IsOptimalPolyMesh d K X c = IsAdmissiblePolyMesh d K X c (d : ℝ) := rfl

/-- Equational characterization of `NumericalAnalysis.IsOptimalPolyMesh`. -/
@[simp, grind =]
theorem isOptimalPolyMesh_iff {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {X : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {c : ℝ} :
    IsOptimalPolyMesh d K X c ↔ IsAdmissiblePolyMesh d K X c (d : ℝ) := Iff.rfl

end NormingAndMesh

/-! ### 3. Affine Invariance and Finite Union Property -/

section AffineAndUnion

private lemma totalDegree_aeval_le_of_le_one {d n : ℕ}
    {L : Fin d → MvPolynomial (Fin d) ℝ} (hL : ∀ i, (L i).totalDegree ≤ 1)
    {p : MvPolynomial (Fin d) ℝ} (hp : p.totalDegree ≤ n) :
    (MvPolynomial.aeval L p).totalDegree ≤ n := by
  classical
  rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  have hs_deg : s.sum (fun _ e ↦ e) ≤ n := (le_totalDegree hs).trans hp
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (L i ^ s i).totalDegree
      ≤ ∑ i ∈ s.support, s i * (L i).totalDegree :=
          Finset.sum_le_sum fun i _ ↦ totalDegree_pow _ _
    _ ≤ ∑ i ∈ s.support, s i * 1 := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hL i)
    _ = ∑ i ∈ s.support, s i := by simp
    _ ≤ n := hs_deg

private lemma eval_aeval_real {d : ℕ} (y : Fin d → ℝ) (L : Fin d → MvPolynomial (Fin d) ℝ)
    (p : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.eval y (MvPolynomial.aeval L p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval y (L i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, eval_X]; rw [hp]

/-- Composing a degree-`≤ n` polynomial with an affine equivalence `A : E ≃ᵃ[ℝ] E` yields a
polynomial `q` of total degree `≤ n` such that
`polynomialEvalₗ (Fin d) p ∘ A = polynomialEvalₗ (Fin d) q`. -/
theorem exists_mvPolynomial_comp_affineEquiv {d n : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {p : MvPolynomial (Fin d) ℝ} (hp : p.totalDegree ≤ n) :
    ∃ q : MvPolynomial (Fin d) ℝ,
      q.totalDegree ≤ n ∧
      TauCeti.polynomialEvalₗ (Fin d) p ∘ A = TauCeti.polynomialEvalₗ (Fin d) q := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ WithLp.toLp 2 (Pi.single j (1 : ℝ))
  let L : Fin d → MvPolynomial (Fin d) ℝ := fun i ↦
    MvPolynomial.C ((A 0) i) + ∑ j : Fin d, MvPolynomial.C ((A.linear (e j)) i) * MvPolynomial.X j
  have hL_deg : ∀ i : Fin d, (L i).totalDegree ≤ 1 := fun i ↦
    (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun _ _ ↦ (totalDegree_mul _ _).trans (by simp))))
  refine ⟨MvPolynomial.aeval L p, totalDegree_aeval_le_of_le_one hL_deg hp, ?_⟩
  ext x
  rw [Function.comp_apply, TauCeti.polynomialEvalₗ_apply, TauCeti.polynomialEvalₗ_apply,
    eval_aeval_real]
  have hcoord : (fun i : Fin d ↦ (A x) i) =
      fun i : Fin d ↦ MvPolynomial.eval (fun j ↦ x j) (L i) := by
    ext i
    have hx_eq : x = ∑ j : Fin d, x j • e j := by ext k; simp [e, Pi.single_apply]
    have hAx : A x = A 0 + ∑ j : Fin d, x j • A.linear (e j) := by
      calc A x = A (x +ᵥ (0 : EuclideanSpace ℝ (Fin d))) := by simp
        _ = A.linear x +ᵥ A 0 := AffineMap.map_vadd A.toAffineMap 0 x
        _ = A 0 + A.linear (∑ j : Fin d, x j • e j) := by rw [← hx_eq, vadd_eq_add, add_comm]
        _ = A 0 + ∑ j : Fin d, x j • A.linear (e j) := by rw [map_sum]; simp_rw [map_smul]
    simp only [L, map_add, map_sum, map_mul, eval_C, eval_X]
    rw [hAx]; simp [mul_comm]
  rw [hcoord]

/-- Affine invariance of polynomial norming sets: `A '' X` is `c`-norming on `A '' K` for degree
`n`. -/
theorem IsPolyNormingSet.image_affineEquiv {d n : ℕ}
    {K X : Set (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    (h : IsPolyNormingSet d n K X c)
    (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsPolyNormingSet d n (A '' K) (A '' X) c := by
  refine ⟨Set.image_mono h.1, fun p hp ↦ ?_⟩
  obtain ⟨q, hq, hpq⟩ := exists_mvPolynomial_comp_affineEquiv A hp
  calc FiniteElement.supNormOn (A '' K) (TauCeti.polynomialEvalₗ (Fin d) p)
      = FiniteElement.supNormOn K (TauCeti.polynomialEvalₗ (Fin d) p ∘ A) :=
          FiniteElement.supNormOn_image_comp A K _
    _ = FiniteElement.supNormOn K (TauCeti.polynomialEvalₗ (Fin d) q) := by rw [hpq]
    _ ≤ c * FiniteElement.supNormOn X (TauCeti.polynomialEvalₗ (Fin d) q) := h.2 q hq
    _ = c * FiniteElement.supNormOn X (TauCeti.polynomialEvalₗ (Fin d) p ∘ A) := by rw [hpq]
    _ = c * FiniteElement.supNormOn (A '' X) (TauCeti.polynomialEvalₗ (Fin d) p) := by
          rw [FiniteElement.supNormOn_image_comp]

/-- Affine invariance of admissible polynomial meshes, preserving constant `c` and exponent `α`.
-/
theorem IsAdmissiblePolyMesh.image_affineEquiv {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {X : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {c α : ℝ}
    (h : IsAdmissiblePolyMesh d K X c α)
    (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsAdmissiblePolyMesh d (A '' K) (fun n ↦ (X n).map A.toEquiv.toEmbedding) c α := by
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, ?_⟩
  · simp only [Finset.coe_map, Equiv.coe_toEmbedding, AffineEquiv.coe_toEquiv]
    exact Set.image_mono (h.1 n hn)
  · simp only [Finset.coe_map, Equiv.coe_toEmbedding, AffineEquiv.coe_toEquiv]
    exact (h.isPolyNormingSet hn).image_affineEquiv A
  · simpa only [Finset.card_map] using h.2.2

/-- Finite union property for polynomial norming sets: `⋃ i ∈ R, X i` is `R.sup' hR c`-norming
on `⋃ i ∈ R, K i`. -/
theorem IsPolyNormingSet.biUnion {d n : ℕ} {ι : Type*}
    (R : Finset ι) (hR : R.Nonempty)
    (K : ι → Set (EuclideanSpace ℝ (Fin d))) (hK : ∀ i ∈ R, IsCompact (K i))
    (X : ι → Set (EuclideanSpace ℝ (Fin d))) (c : ι → ℝ)
    (h : ∀ i ∈ R, IsPolyNormingSet d n (K i) (X i) (c i)) :
    IsPolyNormingSet d n (⋃ i ∈ R, K i) (⋃ i ∈ R, X i) (R.sup' hR c) := by
  refine ⟨Set.iUnion₂_mono fun i hi ↦ (h i hi).1, fun p hp ↦ ?_⟩
  set f := TauCeti.polynomialEvalₗ (Fin d) p
  by_cases hne : (⋃ i ∈ R, K i).Nonempty
  · refine FiniteElement.supNormOn_le_of_forall hne fun x hx ↦ ?_
    obtain ⟨x₀, hx₀⟩ := hne
    simp only [Set.mem_iUnion, exists_prop] at hx₀ hx
    obtain ⟨i₀, hi₀, hxi₀⟩ := hx₀; obtain ⟨i, hi, hxi⟩ := hx
    have hc_sup_nonneg : 0 ≤ R.sup' hR c := by
      linarith [(one_le_of_isPolyNormingSet ⟨x₀, hxi₀⟩ (h i₀ hi₀)).trans (Finset.le_sup' c hi₀)]
    have h1 := FiniteElement.abs_apply_le_supNormOn
      (bddAbove_abs_eval_of_isCompact (hK i hi) p) hxi
    have h2 : FiniteElement.supNormOn (K i) f ≤ c i * FiniteElement.supNormOn (X i) f :=
      (h i hi).2 p hp
    have h3 : c i * FiniteElement.supNormOn (X i) f ≤
        R.sup' hR c * FiniteElement.supNormOn (X i) f :=
      mul_le_mul_of_nonneg_right (Finset.le_sup' c hi) (FiniteElement.supNormOn_nonneg f)
    have h4 : FiniteElement.supNormOn (X i) f ≤ FiniteElement.supNormOn (⋃ j ∈ R, X j) f := by
      rcases (X i).eq_empty_or_nonempty with hXi | hXi
      · rw [hXi, FiniteElement.supNormOn_def]
        simp only [Set.image_empty, Real.sSup_empty]
        exact FiniteElement.supNormOn_nonneg f
      · have hbdd_X : BddAbove ((fun y ↦ |f y|) '' ⋃ j ∈ R, X j) :=
          (bddAbove_abs_eval_of_isCompact (R.isCompact_biUnion fun j hj ↦ hK j hj) p).mono
            (Set.image_mono (Set.iUnion₂_mono fun j hj ↦ (h j hj).1))
        exact csSup_le_csSup hbdd_X (hXi.image _) (Set.image_mono (Set.subset_biUnion_of_mem hi))
    exact h1.trans (h2.trans (h3.trans (mul_le_mul_of_nonneg_left h4 hc_sup_nonneg)))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hX_empty : (⋃ i ∈ R, X i) = ∅ :=
      Set.subset_empty_iff.mp (hne ▸ Set.iUnion₂_mono fun i hi ↦ (h i hi).1)
    rw [hne, hX_empty]; simp [FiniteElement.supNormOn_def]

/-- Finite union property for admissible polynomial meshes: `fun n ↦ R.biUnion fun i ↦ X i n` is
admissible on `⋃ i ∈ R, K i` with constant `R.sup' hR c` and exponent `R.sup' hR α`. -/
theorem IsAdmissiblePolyMesh.biUnion {d : ℕ} {ι : Type*}
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (R : Finset ι) (hR : R.Nonempty)
    (K : ι → Set (EuclideanSpace ℝ (Fin d))) (hK : ∀ i ∈ R, IsCompact (K i))
    (X : ι → ℕ → Finset (EuclideanSpace ℝ (Fin d))) (c α : ι → ℝ)
    (h : ∀ i ∈ R, IsAdmissiblePolyMesh d (K i) (X i) (c i) (α i)) :
    IsAdmissiblePolyMesh d (⋃ i ∈ R, K i) (fun n ↦ R.biUnion fun i ↦ X i n)
      (R.sup' hR c) (R.sup' hR α) := by
  classical
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, ?_⟩
  · rw [Finset.coe_biUnion]; exact Set.iUnion₂_mono fun i hi ↦ (h i hi).1 n hn
  · rw [Finset.coe_biUnion]
    exact IsPolyNormingSet.biUnion R hR K hK (fun i ↦ (X i n : Set _)) c
      fun i hi ↦ (h i hi).isPolyNormingSet hn
  · choose C hC_pos hC_bound using fun i : R ↦ (h i.val i.property).2.2
    let Cext : ι → ℝ := fun i ↦ if hi : i ∈ R then C ⟨i, hi⟩ else 0
    have hCext_pos : ∀ i ∈ R, 0 < Cext i := fun i hi ↦ by simpa [Cext, hi] using hC_pos ⟨i, hi⟩
    refine ⟨∑ i ∈ R, Cext i, Finset.sum_pos hCext_pos hR, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc (((R.biUnion fun i ↦ X i n).card : ℕ) : ℝ)
        ≤ ∑ i ∈ R, ((X i n).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ i ∈ R, Cext i * (n : ℝ) ^ (α i) :=
          Finset.sum_le_sum fun i hi ↦ by simpa [Cext, hi] using hC_bound ⟨i, hi⟩ n hn
      _ ≤ ∑ i ∈ R, Cext i * (n : ℝ) ^ (R.sup' hR α) :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn1 (Finset.le_sup' α hi)) (hCext_pos i hi).le
      _ = (∑ i ∈ R, Cext i) * (n : ℝ) ^ (R.sup' hR α) := (Finset.sum_mul _ _ _).symm

/-- Finite union property for admissible polynomial meshes sharing a uniform exponent `α`. -/
theorem IsAdmissiblePolyMesh.biUnion_const_exp {d : ℕ} {ι : Type*}
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (R : Finset ι) (hR : R.Nonempty)
    (K : ι → Set (EuclideanSpace ℝ (Fin d))) (hK : ∀ i ∈ R, IsCompact (K i))
    (X : ι → ℕ → Finset (EuclideanSpace ℝ (Fin d))) (c : ι → ℝ) (α : ℝ)
    (h : ∀ i ∈ R, IsAdmissiblePolyMesh d (K i) (X i) (c i) α) :
    IsAdmissiblePolyMesh d (⋃ i ∈ R, K i) (fun n ↦ R.biUnion fun i ↦ X i n)
      (R.sup' hR c) α := by
  simpa [Finset.sup'_const hR α] using
    IsAdmissiblePolyMesh.biUnion R hR K hK X c (fun _ ↦ α) h

end AffineAndUnion

/-! ### 4. Power-Degree Sharpening -/

section PowerSharpening

/-- Supremum seminorm of a positive integer power: `supNormOn S (f ^ m) = (supNormOn S f) ^ m`
for every `m ≥ 1`. -/
theorem supNormOn_pow {E : Type*} (S : Set E) (f : E → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    FiniteElement.supNormOn S (fun x ↦ (f x) ^ m) = (FiniteElement.supNormOn S f) ^ m := by
  have hm0 : m ≠ 0 := by omega
  rw [FiniteElement.supNormOn_def, FiniteElement.supNormOn_def]
  set A : Set ℝ := (fun x ↦ |f x|) '' S
  set B : Set ℝ := (fun x ↦ |(f x) ^ m|) '' S
  by_cases hA_bdd : BddAbove A
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [A, B, zero_pow hm0]
    · have hA_ne : A.Nonempty := hS.image _
      have hB_ne : B.Nonempty := hS.image _
      have hA_nonneg : 0 ≤ sSup A :=
        Real.sSup_nonneg (Set.forall_mem_image.mpr fun _ _ ↦ abs_nonneg _)
      have hB_nonneg : 0 ≤ sSup B :=
        Real.sSup_nonneg (Set.forall_mem_image.mpr fun _ _ ↦ abs_nonneg _)
      have hB_bdd : BddAbove B := ⟨(sSup A) ^ m, Set.forall_mem_image.mpr fun x hx ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (le_csSup hA_bdd ⟨x, hx, rfl⟩) m⟩
      refine le_antisymm (csSup_le hB_ne (Set.forall_mem_image.mpr fun x hx ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (le_csSup hA_bdd ⟨x, hx, rfl⟩) m)) ?_
      rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
      · rw [← hA0, zero_pow hm0]; exact hB_nonneg
      · by_contra! hlt
        set r : ℝ := (sSup B) ^ (1 / (m : ℝ))
        have hr_pow : r ^ m = sSup B := by
          simpa [r, ← Real.rpow_natCast] using Real.rpow_inv_natCast_pow hB_nonneg hm0
        have hr_lt : r < sSup A := by
          by_contra! hle; linarith [pow_le_pow_left₀ hA_nonneg hle m]
        obtain ⟨y, ⟨x, hx, hy⟩, hx_gt⟩ := exists_lt_of_lt_csSup hA_ne hr_lt
        rw [← hy] at hx_gt
        have hpow_lt := pow_lt_pow_left₀ hx_gt (Real.rpow_nonneg hB_nonneg _) hm0
        have hx_le : |f x| ^ m ≤ sSup B := by rw [← abs_pow]; exact le_csSup hB_bdd ⟨x, hx, rfl⟩
        linarith
  · have hB_not_bdd : ¬ BddAbove B := by
      rintro ⟨M, hM⟩; apply hA_bdd
      refine ⟨max 1 M, Set.forall_mem_image.mpr fun x hx ↦ ?_⟩
      rcases le_total |f x| 1 with hle1 | hge1
      · exact hle1.trans (le_max_left 1 M)
      · have hpow_ge : |f x| ≤ |f x| ^ m := by
          calc |f x| = |f x| ^ 1 := (pow_one _).symm
            _ ≤ |f x| ^ m := pow_le_pow_right₀ hge1 hm
        exact (hpow_ge.trans (by rw [← abs_pow]; exact hM ⟨x, hx, rfl⟩)).trans (le_max_right 1 M)
    rw [Real.sSup_of_not_bddAbove hA_bdd, Real.sSup_of_not_bddAbove hB_not_bdd, zero_pow hm0]

/-- Power-degree sharpening: if `m ≥ 1`, `0 ≤ c`, and `X` is `c`-norming on `K` for degree `m * n`,
then `X` is `c ^ (1 / m)`-norming on `K` for degree `n`. -/
theorem IsPolyNormingSet.pow_root {d m n : ℕ} {K X : Set (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    (hm : 1 ≤ m) (hc : 0 ≤ c) (h : IsPolyNormingSet d (m * n) K X c) :
    IsPolyNormingSet d n K X (c ^ (1 / (m : ℝ))) := by
  refine ⟨h.1, fun p hp ↦ ?_⟩
  have hm0 : m ≠ 0 := by omega
  have hdeg : (p ^ m).totalDegree ≤ m * n :=
    (MvPolynomial.totalDegree_pow p m).trans (Nat.mul_le_mul_left m hp)
  have heval : TauCeti.polynomialEvalₗ (Fin d) (p ^ m) =
      fun x ↦ (TauCeti.polynomialEvalₗ (Fin d) p x) ^ m := by
    ext x; simp [TauCeti.polynomialEvalₗ_apply]
  have hpm := h.2 (p ^ m) hdeg
  rw [heval, supNormOn_pow K _ hm, supNormOn_pow X _ hm] at hpm
  set A := FiniteElement.supNormOn K (TauCeti.polynomialEvalₗ (Fin d) p)
  set B := FiniteElement.supNormOn X (TauCeti.polynomialEvalₗ (Fin d) p)
  have hA : 0 ≤ A := FiniteElement.supNormOn_nonneg _
  have hB : 0 ≤ B := FiniteElement.supNormOn_nonneg _
  have hrpow := Real.rpow_le_rpow (pow_nonneg hA m) hpm (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  have hA_eq : (A ^ m : ℝ) ^ (1 / (m : ℝ)) = A := by
    rw [← Real.rpow_natCast A m, ← Real.rpow_mul hA,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hm0), Real.rpow_one]
  have hB_eq : (B ^ m : ℝ) ^ (1 / (m : ℝ)) = B := by
    rw [← Real.rpow_natCast B m, ← Real.rpow_mul hB,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hm0), Real.rpow_one]
  rw [hA_eq, Real.mul_rpow hc (pow_nonneg hB m), hB_eq] at hrpow
  exact hrpow

end PowerSharpening

/-! ### 5. Sampling Projection Operators and Lebesgue Constants -/

section LebesgueConstants

/-- Extend a function `f : K → ℝ` on a subset `K : Set E` to `E → ℝ` by `0` outside `K`. -/
noncomputable def extendByZero {E : Type*} (K : Set E) (f : K → ℝ) (x : E) : ℝ :=
  @dite ℝ (x ∈ K) (Classical.propDecidable _) (fun hx ↦ f ⟨x, hx⟩) (fun _ ↦ 0)

/-- Definitional equation for `NumericalAnalysis.extendByZero`. -/
theorem extendByZero_def {E : Type*} (K : Set E) (f : K → ℝ) :
    extendByZero K f =
      fun x ↦ @dite ℝ (x ∈ K) (Classical.propDecidable _) (fun hx ↦ f ⟨x, hx⟩) (fun _ ↦ 0) :=
  rfl

/-- On points of `K`, `extendByZero K f` agrees with `f`. -/
@[simp, grind =]
theorem extendByZero_coe {E : Type*} (K : Set E) (f : K → ℝ) (x : K) :
    extendByZero K f x.val = f x := by dsimp only [extendByZero]; exact dite_eq_left x.property

/-- Outside `K`, `extendByZero K f` vanishes. -/
@[simp]
theorem extendByZero_of_not_mem {E : Type*} (K : Set E) (f : K → ℝ) {x : E} (hx : x ∉ K) :
    extendByZero K f x = 0 := by dsimp only [extendByZero]; exact dite_eq_right hx

/-- Continuous linear sampling operator `C(K, ℝ) →L[ℝ] C(K, ℝ)` sending `f ↦ ∑ i, f (ξ i) • φ i`.
-/
noncomputable def samplingOperator {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace K] (ξ : Fin M → K) (φ : Fin M → C(K, ℝ)) : C(K, ℝ) →L[ℝ] C(K, ℝ) :=
  ∑ i : Fin M, (ContinuousMap.evalCLM ℝ (ξ i)).smulRight (φ i)

/-- Definitional action of `NumericalAnalysis.samplingOperator`. -/
theorem samplingOperator_def {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace K] (ξ : Fin M → K) (φ : Fin M → C(K, ℝ)) (f : C(K, ℝ)) :
    samplingOperator K ξ φ f = ∑ i : Fin M, f (ξ i) • φ i := by ext x; simp [samplingOperator]

/-- Pointwise evaluation of `NumericalAnalysis.samplingOperator`. -/
@[simp, grind =]
theorem samplingOperator_apply {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace K] (ξ : Fin M → K) (φ : Fin M → C(K, ℝ)) (f : C(K, ℝ)) (x : K) :
    samplingOperator K ξ φ f x = ∑ i : Fin M, f (ξ i) * φ i x := by simp [samplingOperator]

/-- The Lebesgue function `x ↦ ∑ i, |φ i x|` in `C(K, ℝ)`. -/
noncomputable def lebesgueFunction {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin M → C(K, ℝ)) : C(K, ℝ) :=
  ⟨fun x ↦ ∑ i : Fin M, |φ i x|, by fun_prop⟩

/-- Definitional equation for `NumericalAnalysis.lebesgueFunction`. -/
theorem lebesgueFunction_def {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin M → C(K, ℝ)) :
    lebesgueFunction K φ = ⟨fun x ↦ ∑ i : Fin M, |φ i x|, by fun_prop⟩ := rfl

/-- Pointwise evaluation of `NumericalAnalysis.lebesgueFunction`. -/
@[simp, grind =]
theorem lebesgueFunction_apply {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin M → C(K, ℝ)) (x : K) : lebesgueFunction K φ x = ∑ i : Fin M, |φ i x| := rfl

/-- Pointwise nonnegativity of `NumericalAnalysis.lebesgueFunction`. -/
theorem lebesgueFunction_nonneg {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin M → C(K, ℝ)) (x : K) : 0 ≤ lebesgueFunction K φ x := by
  rw [lebesgueFunction_apply]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The Lebesgue constant `‖lebesgueFunction K φ‖` on a compact set `K`. -/
noncomputable def lebesgueConstant {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace K] (φ : Fin M → C(K, ℝ)) : ℝ := ‖lebesgueFunction K φ‖

/-- Definitional equation for `NumericalAnalysis.lebesgueConstant`. -/
theorem lebesgueConstant_def {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace K] (φ : Fin M → C(K, ℝ)) :
    lebesgueConstant K φ = ‖lebesgueFunction K φ‖ := rfl

/-- Nonnegativity of `NumericalAnalysis.lebesgueConstant`. -/
theorem lebesgueConstant_nonneg {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace K] (φ : Fin M → C(K, ℝ)) : 0 ≤ lebesgueConstant K φ := norm_nonneg _

/-- If `K` is nonempty and `samplingOperator K ξ φ` reproduces `1`, then
`1 ≤ lebesgueConstant K φ`. -/
theorem one_le_lebesgueConstant_of_proj {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace K] (hK : K.Nonempty) (ξ : Fin M → K) (φ : Fin M → C(K, ℝ))
    (hproj : samplingOperator K ξ φ (ContinuousMap.const K 1) = ContinuousMap.const K 1) :
    1 ≤ lebesgueConstant K φ := by
  obtain ⟨x₀, hx₀⟩ := hK
  have hsum : ∑ i : Fin M, φ i ⟨x₀, hx₀⟩ = 1 := by
    simpa [samplingOperator_apply] using DFunLike.congr_fun hproj ⟨x₀, hx₀⟩
  calc (1 : ℝ) = |∑ i : Fin M, φ i ⟨x₀, hx₀⟩| := by simp [hsum]
    _ ≤ ∑ i : Fin M, |φ i ⟨x₀, hx₀⟩| := Finset.abs_sum_le_sum_abs _ _
    _ = lebesgueFunction K φ ⟨x₀, hx₀⟩ := (lebesgueFunction_apply K φ ⟨x₀, hx₀⟩).symm
    _ ≤ |lebesgueFunction K φ ⟨x₀, hx₀⟩| := le_abs_self _
    _ ≤ lebesgueConstant K φ := by
        simpa [Real.norm_eq_abs, lebesgueConstant_def] using
          ContinuousMap.norm_coe_le_norm (lebesgueFunction K φ) ⟨x₀, hx₀⟩

private lemma exists_max_lebesgueFunction {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace K] [Nonempty K] (φ : Fin M → C(K, ℝ)) :
    ∃ xStar : K, lebesgueConstant K φ = lebesgueFunction K φ xStar := by
  obtain ⟨xStar, -, hxStar_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (lebesgueFunction K φ).continuous.continuousOn
  refine ⟨xStar, le_antisymm ?_ ((le_abs_self _).trans ?_)⟩
  · rw [lebesgueConstant_def]
    refine (ContinuousMap.norm_le _ (lebesgueFunction_nonneg K φ xStar)).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (lebesgueFunction_nonneg K φ x)]; exact hxStar_max trivial
  · simpa [Real.norm_eq_abs, lebesgueConstant_def] using
      ContinuousMap.norm_coe_le_norm (lebesgueFunction K φ) xStar

/-- **Operator norm identity for sampling projections**: if `ξ : Fin M → K` is injective on compact
`K`, then `‖samplingOperator K ξ φ‖ = lebesgueConstant K φ`. -/
theorem norm_samplingOperator_eq_lebesgueConstant {d M : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (ξ : Fin M → K) (φ : Fin M → C(K, ℝ)) (hξ : Function.Injective ξ) :
    ‖samplingOperator K ξ φ‖ = lebesgueConstant K φ := by
  rcases isEmpty_or_nonempty K with hK_empty | hK_ne
  · have hop0 : samplingOperator K ξ φ = 0 := by ext f x; exact IsEmpty.elim hK_empty x
    have hleb0 : lebesgueFunction K φ = 0 := by ext x; exact IsEmpty.elim hK_empty x
    rw [hop0, lebesgueConstant_def, hleb0, ContinuousLinearMap.opNorm_zero, norm_zero]
  · refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (lebesgueConstant_nonneg K φ) fun f ↦ ?_
      refine (ContinuousMap.norm_le _
        (mul_nonneg (lebesgueConstant_nonneg K φ) (norm_nonneg f))).mpr fun x ↦ ?_
      calc ‖samplingOperator K ξ φ f x‖
          = |∑ i : Fin M, f (ξ i) * φ i x| := by rw [samplingOperator_apply, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin M, |f (ξ i) * φ i x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin M, |f (ξ i)| * |φ i x| := by simp_rw [abs_mul]
        _ ≤ ∑ i : Fin M, ‖f‖ * |φ i x| := by
            gcongr with i
            simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (ξ i)
        _ = ‖f‖ * lebesgueFunction K φ x := by rw [← Finset.mul_sum, lebesgueFunction_apply]
        _ ≤ ‖f‖ * lebesgueConstant K φ := by
            gcongr; exact (le_abs_self _).trans (by
              simpa [Real.norm_eq_abs, lebesgueConstant_def] using
                ContinuousMap.norm_coe_le_norm (lebesgueFunction K φ) x)
        _ = lebesgueConstant K φ * ‖f‖ := mul_comm _ _
    · obtain ⟨xStar, hxStar⟩ := exists_max_lebesgueFunction K φ
      have he : Topology.IsClosedEmbedding ξ := continuous_of_discreteTopology.isClosedEmbedding hξ
      let f₀ : C(Fin M, ℝ) :=
        ⟨fun i ↦ if 0 ≤ φ i xStar then 1 else -1, continuous_of_discreteTopology⟩
      have hf₀ : ∀ i, f₀ i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
        change (if 0 ≤ φ i xStar then (1 : ℝ) else -1) ∈ Set.Icc (-1 : ℝ) 1
        split_ifs <;> constructor <;> norm_num
      obtain ⟨g, hg_mem, hg_ext⟩ :=
        f₀.exists_extension_forall_mem_of_isClosedEmbedding hf₀ ⟨0, by norm_num⟩ he
      have hg_norm : ‖g‖ ≤ 1 := (ContinuousMap.norm_le g zero_le_one).mpr fun y ↦ by
        rw [Real.norm_eq_abs, abs_le]; exact hg_mem y
      calc lebesgueConstant K φ = lebesgueFunction K φ xStar := hxStar
        _ = ∑ i : Fin M, |φ i xStar| := lebesgueFunction_apply K φ xStar
        _ = ∑ i : Fin M, g (ξ i) * φ i xStar := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hgi : g (ξ i) = f₀ i := congr_fun hg_ext i
            rw [hgi]
            change |φ i xStar| = (if 0 ≤ φ i xStar then (1 : ℝ) else -1) * φ i xStar
            split_ifs with h
            · rw [one_mul, abs_of_nonneg h]
            · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
        _ = samplingOperator K ξ φ g xStar := (samplingOperator_apply K ξ φ g xStar).symm
        _ ≤ |samplingOperator K ξ φ g xStar| := le_abs_self _
        _ ≤ ‖samplingOperator K ξ φ g‖ := by
            simpa [Real.norm_eq_abs] using
              ContinuousMap.norm_coe_le_norm (samplingOperator K ξ φ g) xStar
        _ ≤ ‖samplingOperator K ξ φ‖ * ‖g‖ := (samplingOperator K ξ φ).le_opNorm g
        _ ≤ ‖samplingOperator K ξ φ‖ * 1 := by gcongr
        _ = ‖samplingOperator K ξ φ‖ := mul_one _

/-- Discrete mesh Lebesgue norm `supNormOn X (extendByZero K (lebesgueFunction K φ))`. -/
noncomputable def lebesgueMeshNorm {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin M → C(K, ℝ)) (X : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  FiniteElement.supNormOn X (extendByZero K (lebesgueFunction K φ))

/-- Definitional equation for `NumericalAnalysis.lebesgueMeshNorm`. -/
theorem lebesgueMeshNorm_def {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin M → C(K, ℝ)) (X : Set (EuclideanSpace ℝ (Fin d))) :
    lebesgueMeshNorm K φ X =
      FiniteElement.supNormOn X (extendByZero K (lebesgueFunction K φ)) := rfl

/-- Nonnegativity of `NumericalAnalysis.lebesgueMeshNorm`. -/
theorem lebesgueMeshNorm_nonneg {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin M → C(K, ℝ)) (X : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ lebesgueMeshNorm K φ X := FiniteElement.supNormOn_nonneg _

private lemma extendByZero_lebesgueFunction_nonneg {d M : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (φ : Fin M → C(K, ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ extendByZero K (lebesgueFunction K φ) x := by
  by_cases hx : x ∈ K
  · rw [extendByZero_coe K _ ⟨x, hx⟩]; exact lebesgueFunction_nonneg K φ _
  · rw [extendByZero_of_not_mem K _ hx]

/-- On a nonempty finite mesh `X`, `lebesgueMeshNorm K φ X` equals `Finset.sup'` of
`extendByZero K (lebesgueFunction K φ)`. -/
theorem lebesgueMeshNorm_eq_sup' {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin M → C(K, ℝ)) (X : Finset (EuclideanSpace ℝ (Fin d))) (hX : X.Nonempty) :
    lebesgueMeshNorm K φ X = X.sup' hX (fun x ↦ extendByZero K (lebesgueFunction K φ) x) := by
  rw [lebesgueMeshNorm_def, FiniteElement.supNormOn_def]
  set g := extendByZero K (lebesgueFunction K φ)
  have hbdd : BddAbove ((fun x ↦ |g x|) '' (X : Set (EuclideanSpace ℝ (Fin d)))) :=
    (X.finite_toSet.image _).bddAbove
  refine le_antisymm ?_ ?_
  · refine csSup_le ((Finset.coe_nonempty.mpr hX).image _)
      (Set.forall_mem_image.mpr fun x hx ↦ ?_)
    rw [abs_of_nonneg (extendByZero_lebesgueFunction_nonneg K φ x)]; exact Finset.le_sup' g hx
  · refine Finset.sup'_le hX _ fun x hx ↦ ?_
    calc g x = |g x| := (abs_of_nonneg (extendByZero_lebesgueFunction_nonneg K φ x)).symm
      _ ≤ sSup ((fun y ↦ |g y|) '' (X : Set (EuclideanSpace ℝ (Fin d)))) :=
          le_csSup hbdd ⟨x, hx, rfl⟩

/-- On a nonempty finite mesh `X ⊆ K`, `lebesgueMeshNorm K φ X` equals `Finset.sup'` of
`lebesgueFunction K φ` over `X.attach`. -/
theorem lebesgueMeshNorm_eq_sup'_of_subset {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin M → C(K, ℝ)) (X : Finset (EuclideanSpace ℝ (Fin d))) (hX : X.Nonempty)
    (hXK : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) :
    lebesgueMeshNorm K φ X =
      X.attach.sup' hX.attach (fun x ↦ lebesgueFunction K φ ⟨x.val, hXK x.property⟩) := by
  rw [lebesgueMeshNorm_eq_sup' K φ X hX]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hX _ fun x hx ↦ ?_
    rw [extendByZero_coe K _ ⟨x, hXK hx⟩]
    exact Finset.le_sup' (fun y : X ↦ lebesgueFunction K φ ⟨y.val, hXK y.property⟩)
      (Finset.mem_attach X ⟨x, hx⟩)
  · refine Finset.sup'_le hX.attach _ fun x _ ↦ ?_
    have hcoe : lebesgueFunction K φ ⟨x.val, hXK x.property⟩ =
        extendByZero K (lebesgueFunction K φ) x.val :=
      (extendByZero_coe K (lebesgueFunction K φ) ⟨x.val, hXK x.property⟩).symm
    rw [hcoe]; exact Finset.le_sup' (fun y ↦ extendByZero K (lebesgueFunction K φ) y) x.property

/-- On a compact set `K`, `lebesgueMeshNorm K φ X ≤ lebesgueConstant K φ`. -/
theorem lebesgueMeshNorm_le_lebesgueConstant {d M : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (φ : Fin M → C(K, ℝ)) (X : Set (EuclideanSpace ℝ (Fin d))) :
    lebesgueMeshNorm K φ X ≤ lebesgueConstant K φ := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [lebesgueMeshNorm_def, FiniteElement.supNormOn_def, lebesgueConstant_nonneg]
  · rw [lebesgueMeshNorm_def]
    refine FiniteElement.supNormOn_le_of_forall hX fun x _ ↦ ?_
    by_cases hx : x ∈ K
    · rw [extendByZero_coe K _ ⟨x, hx⟩]
      simpa [Real.norm_eq_abs, lebesgueConstant_def] using
        ContinuousMap.norm_coe_le_norm (lebesgueFunction K φ) ⟨x, hx⟩
    · rw [extendByZero_of_not_mem K _ hx, abs_zero]; exact lebesgueConstant_nonneg K φ

/-- **Two-sided Lebesgue constant bounds via polynomial norming sets**: if `K` is compact,
`ξ : Fin M → K` is injective, each `φ i` restricts a degree-`≤ n` polynomial on `K`, and `X` is
`c`-norming on `K` for degree `n` (`0 ≤ c`), then
`lebesgueMeshNorm K φ X ≤ ‖samplingOperator K ξ φ‖` and
`‖samplingOperator K ξ φ‖ ≤ c * lebesgueMeshNorm K φ X`. -/
theorem lebesgueConstant_bounds_of_isPolyNormingSet {d M n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (ξ : Fin M → K) (φ : Fin M → C(K, ℝ)) (X : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (hξ : Function.Injective ξ)
    (hφ : ∀ i, φ i ∈ MvPolynomial.polyRestrictionSubmodule K n)
    (hX : IsPolyNormingSet d n K X c) (hc : 0 ≤ c) :
    lebesgueMeshNorm K φ X ≤ ‖samplingOperator K ξ φ‖ ∧
      ‖samplingOperator K ξ φ‖ ≤ c * lebesgueMeshNorm K φ X := by
  rw [norm_samplingOperator_eq_lebesgueConstant K ξ φ hξ]
  refine ⟨lebesgueMeshNorm_le_lebesgueConstant K φ X, ?_⟩
  rcases isEmpty_or_nonempty K with hK_empty | hK_ne
  · have hleb0 : lebesgueFunction K φ = 0 := by ext x; exact IsEmpty.elim hK_empty x
    rw [lebesgueConstant_def, hleb0, norm_zero]; exact mul_nonneg hc (lebesgueMeshNorm_nonneg K φ X)
  · obtain ⟨xStar, hxStar⟩ := exists_max_lebesgueFunction K φ
    let σ : Fin M → ℝ := fun i ↦ if 0 ≤ φ i xStar then 1 else -1
    let ψ : C(K, ℝ) := ∑ i : Fin M, σ i • φ i
    obtain ⟨p, hp_deg, hp_eval⟩ := MvPolynomial.mem_polyRestrictionSubmodule_iff.mp
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (σ i) (hφ i) :
        ψ ∈ MvPolynomial.polyRestrictionSubmodule K n)
    have hp_coe : ∀ x : K, TauCeti.polynomialEvalₗ (Fin d) p x.val = ψ x := fun x ↦ by
      simpa [ψ, MvPolynomial.evalOnSet_apply, TauCeti.polynomialEvalₗ_apply] using
        DFunLike.congr_fun hp_eval x
    have hK_comp : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
    have hleb_le_K : lebesgueConstant K φ ≤
        FiniteElement.supNormOn K (TauCeti.polynomialEvalₗ (Fin d) p) := by
      calc lebesgueConstant K φ = lebesgueFunction K φ xStar := hxStar
        _ = ∑ i : Fin M, |φ i xStar| := lebesgueFunction_apply K φ xStar
        _ = ∑ i : Fin M, σ i * φ i xStar := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [σ]
            split_ifs with h
            · rw [one_mul, abs_of_nonneg h]
            · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
        _ = ψ xStar := by simp [ψ]
        _ = TauCeti.polynomialEvalₗ (Fin d) p xStar.val := (hp_coe xStar).symm
        _ ≤ |TauCeti.polynomialEvalₗ (Fin d) p xStar.val| := le_abs_self _
        _ ≤ FiniteElement.supNormOn K (TauCeti.polynomialEvalₗ (Fin d) p) :=
            FiniteElement.abs_apply_le_supNormOn
                (bddAbove_abs_eval_of_isCompact hK_comp p) xStar.property
    have hX_le_mesh : FiniteElement.supNormOn X (TauCeti.polynomialEvalₗ (Fin d) p) ≤
        lebesgueMeshNorm K φ X := by
      rcases X.eq_empty_or_nonempty with rfl | hX_ne
      · simp [FiniteElement.supNormOn_def, lebesgueMeshNorm_nonneg]
      · refine FiniteElement.supNormOn_le_of_forall hX_ne fun x hx ↦ ?_
        have hxK : x ∈ K := hX.1 hx
        have hbdd_mesh : BddAbove
            ((fun y ↦ |extendByZero K (lebesgueFunction K φ) y|) '' X) := by
          refine ⟨lebesgueConstant K φ, Set.forall_mem_image.mpr fun y hy ↦ ?_⟩
          rw [extendByZero_coe K _ ⟨y, hX.1 hy⟩]
          simpa [Real.norm_eq_abs, lebesgueConstant_def] using
            ContinuousMap.norm_coe_le_norm (lebesgueFunction K φ) ⟨y, hX.1 hy⟩
        calc |TauCeti.polynomialEvalₗ (Fin d) p x|
            = |ψ ⟨x, hxK⟩| := by rw [hp_coe ⟨x, hxK⟩]
          _ = |∑ i : Fin M, σ i * φ i ⟨x, hxK⟩| := by simp [ψ]
          _ ≤ ∑ i : Fin M, |σ i * φ i ⟨x, hxK⟩| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin M, |φ i ⟨x, hxK⟩| := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [abs_mul, show |σ i| = 1 by dsimp only [σ]; split_ifs <;> norm_num, one_mul]
          _ = lebesgueFunction K φ ⟨x, hxK⟩ := (lebesgueFunction_apply K φ ⟨x, hxK⟩).symm
          _ = |extendByZero K (lebesgueFunction K φ) x| := by
              rw [extendByZero_coe K _ ⟨x, hxK⟩, abs_of_nonneg (lebesgueFunction_nonneg K φ _)]
          _ ≤ lebesgueMeshNorm K φ X := FiniteElement.abs_apply_le_supNormOn hbdd_mesh hx
    exact hleb_le_K.trans ((hX.2 p hp_deg).trans (mul_le_mul_of_nonneg_left hX_le_mesh hc))

end LebesgueConstants

/-! ### 6. Error Bounds and Concrete 2D Non-Vacuity Witnesses -/

section ErrorBoundsAndWitnesses

/-- Absolute error bound: if `A ≤ L ≤ c * A`, then `|L - A| ≤ (c - 1) * A`. -/
theorem lebesgue_absError_le {c A L : ℝ} (hAL : A ≤ L) (hLA : L ≤ c * A) :
    |L - A| ≤ (c - 1) * A := by rw [abs_of_nonneg (sub_nonneg.mpr hAL)]; linarith

/-- Relative error bound (normalized by `L`): if `1 ≤ c` and `A ≤ L ≤ c * A`, then
`|L - A| / L ≤ (c - 1) / c`. -/
theorem lebesgue_relError_le {c A L : ℝ} (hc : 1 ≤ c) (hAL : A ≤ L) (hLA : L ≤ c * A) :
    |L - A| / L ≤ (c - 1) / c := by
  have hc_pos : 0 < c := by linarith
  rcases eq_or_lt_of_le hc with rfl | hc_gt
  · simp [le_antisymm (by simpa using hLA) hAL]
  · have hA_nonneg : 0 ≤ A := by nlinarith
    rcases eq_or_lt_of_le (hA_nonneg.trans hAL) with rfl | hL_pos
    · simp only [zero_sub, abs_neg, div_zero]; exact div_nonneg (by linarith) hc_pos.le
    · rw [div_le_div_iff₀ hL_pos hc_pos, abs_of_nonneg (sub_nonneg.mpr hAL)]; nlinarith

/-- Relative error bound (normalized by `A`): if `1 ≤ c` and `A ≤ L ≤ c * A`, then
`|L - A| / A ≤ c - 1`. -/
theorem lebesgue_relError_mesh_le {c A L : ℝ} (hc : 1 ≤ c) (hAL : A ≤ L) (hLA : L ≤ c * A) :
    |L - A| / A ≤ c - 1 := by
  rcases eq_or_lt_of_le hc with rfl | hc_gt
  · simp [le_antisymm (by simpa using hLA) hAL]
  · have hA_nonneg : 0 ≤ A := by nlinarith
    rcases eq_or_lt_of_le hA_nonneg with rfl | hA_pos
    · simp; linarith
    · rw [div_le_iff₀ hA_pos]; exact lebesgue_absError_le hAL hLA

/-- Absolute error bound for the midpoint estimator `(1 + c) / 2 * A`: if `A ≤ L ≤ c * A`, then
`|L - (1 + c) / 2 * A| ≤ (c - 1) / 2 * A`. -/
theorem lebesgue_midpoint_absError_le {c A L : ℝ} (hAL : A ≤ L) (hLA : L ≤ c * A) :
    |L - (1 + c) / 2 * A| ≤ (c - 1) / 2 * A := abs_le.mpr ⟨by linarith, by linarith⟩

/-- Relative error bound for the midpoint estimator `(1 + c) / 2 * A`: if `1 ≤ c` and
`A ≤ L ≤ c * A`, then `|L - (1 + c) / 2 * A| / ((1 + c) / 2 * A) ≤ (c - 1) / (c + 1)`. -/
theorem lebesgue_midpoint_relError_le {c A L : ℝ} (hc : 1 ≤ c) (hAL : A ≤ L) (hLA : L ≤ c * A) :
    |L - (1 + c) / 2 * A| / ((1 + c) / 2 * A) ≤ (c - 1) / (c + 1) := by
  have hc1_pos : 0 < c + 1 := by linarith
  rcases eq_or_lt_of_le hc with rfl | hc_gt
  · simp [le_antisymm (by simpa using hLA) hAL]
  · have hA_nonneg : 0 ≤ A := by nlinarith
    rcases eq_or_lt_of_le hA_nonneg with rfl | hA_pos
    · simp only [mul_zero, sub_zero, div_zero]; exact div_nonneg (by linarith) hc1_pos.le
    · have hM_pos : 0 < (1 + c) / 2 * A := by positivity
      rw [div_le_div_iff₀ hM_pos hc1_pos]
      calc |L - (1 + c) / 2 * A| * (c + 1)
          ≤ ((c - 1) / 2 * A) * (c + 1) :=
              mul_le_mul_of_nonneg_right (lebesgue_midpoint_absError_le hAL hLA) hc1_pos.le
        _ = (c - 1) * ((1 + c) / 2 * A) := by ring

/-- Relative error bound (normalized by `L`) for the midpoint estimator `(1 + c) / 2 * A`: if
`1 ≤ c` and `A ≤ L ≤ c * A`, then `|L - (1 + c) / 2 * A| / L ≤ (c - 1) / 2`. -/
theorem lebesgue_midpoint_relError_true_le {c A L : ℝ}
    (hc : 1 ≤ c) (hAL : A ≤ L) (hLA : L ≤ c * A) :
    |L - (1 + c) / 2 * A| / L ≤ (c - 1) / 2 := by
  rcases eq_or_lt_of_le hc with rfl | hc_gt
  · simp [le_antisymm (by simpa using hLA) hAL]
  · have hA_nonneg : 0 ≤ A := by nlinarith
    rcases eq_or_lt_of_le (hA_nonneg.trans hAL) with rfl | hL_pos
    · simp; linarith
    · rw [div_le_iff₀ hL_pos]
      exact (lebesgue_midpoint_absError_le hAL hLA).trans
        (mul_le_mul_of_nonneg_left hAL (by linarith))

/-- Construct a 2D Euclidean point `WithLp.toLp 2 ![a, b]`. -/
def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

/-- Definitional equation for `NumericalAnalysis.vec2`. -/
theorem vec2_def (a b : ℝ) : vec2 a b = WithLp.toLp 2 ![a, b] := rfl

/-- Coordinate evaluation of `NumericalAnalysis.vec2`. -/
@[simp, grind =]
theorem vec2_apply (a b : ℝ) (i : Fin 2) : vec2 a b i = ![a, b] i := rfl

/-- The four corners `{(-1, -1), (-1, 1), (1, -1), (1, 1)}` of `unitCube 2`. -/
noncomputable def corners2D : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact {vec2 (-1) (-1), vec2 (-1) 1, vec2 1 (-1), vec2 1 1}

/-- Definitional equation for `NumericalAnalysis.corners2D`. -/
theorem corners2D_def [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    corners2D = {vec2 (-1) (-1), vec2 (-1) 1, vec2 1 (-1), vec2 1 1} := by ext x; simp [corners2D]

private lemma mvPoly_deg_le_one_eval_eq {p : MvPolynomial (Fin 2) ℝ} (hp : p.totalDegree ≤ 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.polynomialEvalₗ (Fin 2) p x =
      p.coeff 0 + p.coeff (Finsupp.single 0 1) * x 0 + p.coeff (Finsupp.single 1 1) * x 1 := by
  classical
  rw [TauCeti.polynomialEvalₗ_apply, p.as_sum, map_sum]
  have hsub : p.support ⊆ {0, Finsupp.single 0 1, Finsupp.single 1 1} := fun s hs ↦ by
    have hdeg : s 0 + s 1 ≤ 1 := by
      have hle := MvPolynomial.le_totalDegree hs
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle; omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases (by omega : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1)) with
      ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> [left; (right; left); (right; right)] <;>
      ext i <;> fin_cases i <;> simp [h0, h1]
  rw [Finset.sum_subset hsub (fun s _ hns ↦ by simp [MvPolynomial.notMem_support_iff.mp hns])]
  have hne01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  have hne02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    simpa using DFunLike.congr_fun h 1
  have hne12 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
    Finset.sum_singleton]
  simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]; ring

/-- The 4 corners of `unitCube 2` form a sharp `c = 1` polynomial norming set for degree `n = 1`
on `unitCube 2`. -/
theorem isPolyNormingSet_unitCube_corners2D : IsPolyNormingSet 2 1 (unitCube 2) corners2D 1 := by
  classical
  refine ⟨fun x hx ↦ ?_, fun p hp ↦ ?_⟩
  · simp only [Finset.mem_coe, corners2D_def, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> intro i <;> fin_cases i <;> norm_num
  · rw [one_mul]
    let sgn : ℝ → ℝ := fun t ↦ if 0 ≤ t then 1 else -1
    have hsgn_mul : ∀ t : ℝ, sgn t * t = |t| := fun t ↦ by
      by_cases h : 0 ≤ t
      · simp [sgn, h, abs_of_nonneg h]
      · simp [sgn, h, abs_of_neg (not_le.mp h)]
    have hsgn_sq : ∀ t : ℝ, sgn t * sgn t = 1 := fun t ↦ by by_cases h : 0 ≤ t <;> simp [sgn, h]
    set a₀ := p.coeff 0; set a₁ := p.coeff (Finsupp.single 0 1)
    set a₂ := p.coeff (Finsupp.single 1 1)
    let v := vec2 (sgn a₀ * sgn a₁) (sgn a₀ * sgn a₂)
    have hv_mem : v ∈ corners2D := by rw [corners2D_def]; dsimp only [v, sgn]; split_ifs <;> simp
    have hv_val : |TauCeti.polynomialEvalₗ (Fin 2) p v| = |a₀| + |a₁| + |a₂| := by
      rw [mvPoly_deg_le_one_eval_eq hp v]
      simp only [v, vec2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hfactor : a₀ + a₁ * (sgn a₀ * sgn a₁) + a₂ * (sgn a₀ * sgn a₂) =
          sgn a₀ * (|a₀| + |a₁| + |a₂|) := by
        rw [← hsgn_mul a₀, ← hsgn_mul a₁, ← hsgn_mul a₂]
        linear_combination -a₀ * hsgn_sq a₀
      have hsgn_abs : |sgn a₀| = 1 := by by_cases h : 0 ≤ a₀ <;> simp [sgn, h]
      rw [hfactor, abs_mul, hsgn_abs, one_mul, abs_of_nonneg (by positivity)]
    have hbdd : BddAbove ((fun y ↦ |TauCeti.polynomialEvalₗ (Fin 2) p y|) ''
        (corners2D : Set (EuclideanSpace ℝ (Fin 2)))) := (corners2D.finite_toSet.image _).bddAbove
    refine FiniteElement.supNormOn_le_of_forall (nonempty_unitCube 2) fun x hx ↦ ?_
    have hx0 : |x 0| ≤ 1 := abs_le.mpr (hx 0); have hx1 : |x 1| ≤ 1 := abs_le.mpr (hx 1)
    refine (?_ : |TauCeti.polynomialEvalₗ (Fin 2) p x| ≤ _).trans
      (FiniteElement.abs_apply_le_supNormOn hbdd hv_mem)
    rw [mvPoly_deg_le_one_eval_eq hp x, hv_val]
    calc |a₀ + a₁ * x 0 + a₂ * x 1| ≤ (|a₀| + |a₁ * x 0|) + |a₂ * x 1| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |a₀| + |a₁| * |x 0| + |a₂| * |x 1| := by simp_rw [abs_mul]
      _ ≤ |a₀| + |a₁| * 1 + |a₂| * 1 := by gcongr
      _ = |a₀| + |a₁| + |a₂| := by ring

private lemma trig_poly_deriv_bound {n : ℕ} (q : ℝ[X]) (hq : q.natDegree ≤ n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ q.eval (Real.cos s))
      (deriv (fun s : ℝ ↦ q.eval (Real.cos s)) t) t ∧
      |deriv (fun s : ℝ ↦ q.eval (Real.cos s)) t| ≤
        (n : ℝ) * sSup ((fun x ↦ |q.eval x|) '' Set.Icc (-1 : ℝ) 1) := by
  have h2pi_pos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let cosMap : C(AddCircle (2 * Real.pi), ℂ) :=
    (1 / 2 : ℂ) • (AddCircle.fourier (T := 2 * Real.pi) 1 + AddCircle.fourier (T :=
        2 * Real.pi) (-1))
  have hcosMap_coe : ∀ s : ℝ, cosMap (s : AddCircle (2 * Real.pi)) = (Real.cos s : ℂ) := fun s ↦ by
    simp only [cosMap, smul_apply, add_apply, smul_eq_mul,
      AddCircle.fourier_coe_apply]
    have h1 : 2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑s / ↑(2 * Real.pi) =
        (s : ℂ) * Complex.I := by push_cast; field_simp [h2pi]
    have h2 : 2 * ↑Real.pi * Complex.I * ↑(-1 : ℤ) * ↑s / ↑(2 * Real.pi) =
        -(s : ℂ) * Complex.I := by push_cast; field_simp [h2pi]
    rw [h1, h2, Complex.ofReal_cos s, Complex.cos]; ring
  have hcosMap_mem : cosMap ∈ AddCircle.trigPolySubspace (2 * Real.pi) 1 :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ (AddCircle.fourier_mem_trigPolySubspace (by simp))
      (AddCircle.fourier_mem_trigPolySubspace (by simp)))
  have hpow_mem : ∀ k : ℕ, cosMap ^ k ∈ AddCircle.trigPolySubspace (2 * Real.pi) k := fun k ↦ by
    induction k with
    | zero => simpa using AddCircle.one_mem_trigPolySubspace (2 * Real.pi) 0
    | succ k ih => rw [pow_succ]; exact AddCircle.mul_mem_trigPolySubspace ih hcosMap_mem
  let Q : C(AddCircle (2 * Real.pi), ℂ) := ∑ k ∈ q.support, (q.coeff k : ℂ) • cosMap ^ k
  have hQ_mem : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) n :=
    Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
      (AddCircle.trigPolySubspace_mono (Polynomial.le_natDegree_of_mem_supp k hk |>.trans hq)
        (hpow_mem k))
  have hQ_coe : ∀ s : ℝ, Q (s : AddCircle (2 * Real.pi)) =
      Complex.ofReal (q.eval (Real.cos s)) := fun s ↦ by
    simp only [Q, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, FunLike.coe_pow, Pi.pow_apply, hcosMap_coe, Polynomial.eval_eq_sum,
      Polynomial.sum_def, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ q.eval (Real.cos s)) := by fun_prop
  have hderiv_coe : Complex.ofReal (deriv (fun u : ℝ ↦ q.eval (Real.cos u)) t) =
      deriv (fun u : ℝ ↦ Q (u : AddCircle (2 * Real.pi))) t :=
    (((hdiff t).hasDerivAt.ofReal_comp).congr_of_eventuallyEq
      (Eventually.of_forall hQ_coe)).deriv.symm
  refine ⟨(hdiff t).hasDerivAt, ?_⟩
  set M := sSup ((fun x ↦ |q.eval x|) '' Set.Icc (-1 : ℝ) 1)
  have hbdd : BddAbove ((fun x ↦ |q.eval x|) '' Set.Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.image (q.continuous.abs)).bddAbove
  have hQ_norm : ‖Q‖ ≤ M := (ContinuousMap.norm_le Q
    (Real.sSup_nonneg (Set.forall_mem_image.mpr fun _ _ ↦ abs_nonneg _))).mpr fun u ↦ by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    change ‖Q (s : AddCircle (2 * Real.pi))‖ ≤ M
    rw [hQ_coe s, Complex.norm_real, Real.norm_eq_abs]
    exact le_csSup hbdd ⟨Real.cos s, Real.cos_mem_Icc s, rfl⟩
  have hbern := AddCircle.norm_trigPolyDeriv_le (T := 2 * Real.pi) n ⟨Q, hQ_mem⟩
  rw [show 2 * Real.pi * (n : ℝ) / (2 * Real.pi) = (n : ℝ) by field_simp [h2pi]] at hbern
  have hpt_bern := (ContinuousMap.norm_coe_le_norm
    ((AddCircle.trigPolyDeriv (T := 2 * Real.pi) n ⟨Q, hQ_mem⟩ : C(AddCircle (2 * Real.pi), ℂ)))
    (t : AddCircle (2 * Real.pi))).trans hbern
  rw [← (AddCircle.hasDerivAt_coe_trigPoly ⟨Q, hQ_mem⟩ t).deriv, ← hderiv_coe,
    Complex.norm_real, Real.norm_eq_abs] at hpt_bern
  exact hpt_bern.trans (mul_le_mul_of_nonneg_left hQ_norm (Nat.cast_nonneg n))

private lemma poly_Icc_le_chebyshevLobatto {n : ℕ} (hn : 1 ≤ n) (q : ℝ[X])
    (hq : q.natDegree ≤ n) :
    sSup ((fun x ↦ |q.eval x|) '' Set.Icc (-1 : ℝ) 1) ≤
      (4 / (4 - Real.pi)) *
        (Finset.range (2 * n + 1)).sup' ⟨0, Finset.mem_range.mpr (by positivity)⟩
          (fun k ↦ |q.eval (Real.cos (k * Real.pi / (2 * n)))|) := by
  have hne : ((fun x ↦ |q.eval x|) '' Set.Icc (-1 : ℝ) 1).Nonempty :=
    ⟨|q.eval 0|, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  set M := sSup ((fun x ↦ |q.eval x|) '' Set.Icc (-1 : ℝ) 1)
  have hrange_ne : (Finset.range (2 * n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by positivity)⟩
  set G := (Finset.range (2 * n + 1)).sup' hrange_ne
    (fun k ↦ |q.eval (Real.cos (k * Real.pi / (2 * n)))|)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi4 : 0 < 4 - Real.pi := by linarith [Real.pi_lt_four]
  have hM_le : M ≤ G + (Real.pi / 4) * M := by
    refine csSup_le hne (Set.forall_mem_image.mpr fun x hx ↦ ?_)
    set θ := Real.arccos x
    have hθ_mem : θ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩
    let u : ℝ := θ * (2 * n) / Real.pi
    have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg hθ_mem.1 (by positivity)) Real.pi_pos.le
    let k : ℕ := Nat.floor (u + 1 / 2)
    have hk_mem : k ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr <|
      (Nat.floor_lt (by positivity)).mpr <| by
        have h1 : u ≤ 2 * n := (div_le_iff₀ Real.pi_pos).mpr
          ((mul_le_mul_of_nonneg_right hθ_mem.2 (by positivity)).trans_eq (mul_comm _ _))
        push_cast; linarith
    set θk : ℝ := k * Real.pi / (2 * n)
    have hθ_dist : |θ - θk| ≤ Real.pi / (4 * n) := by
      have hk_floor : (k : ℝ) ≤ u + 1 / 2 := Nat.floor_le (by positivity)
      have hk_succ : u + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiff_le : |(k : ℝ) - u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have heq : θ - θk = -(Real.pi / (2 * n)) * ((k : ℝ) - u) := by
        dsimp only [θk, u]; field_simp [hn_pos.ne', Real.pi_ne_zero]; ring
      have hpi2n : 0 < Real.pi / (2 * n) := div_pos Real.pi_pos (by positivity)
      rw [heq, abs_mul, abs_neg, abs_of_pos hpi2n]
      exact (mul_le_mul_of_nonneg_left hdiff_le hpi2n.le).trans_eq (by ring)
    have hmvt : |q.eval (Real.cos θ) - q.eval (Real.cos θk)| ≤ (n : ℝ) * M * |θ - θk| := by
      have hbound := (convex_convexHull ℝ ({θ, θk} : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun s _ ↦ (trig_poly_deriv_bound q hq s).1.differentiableAt)
        (fun s _ ↦ by rw [Real.norm_eq_abs]; exact (trig_poly_deriv_bound q hq s).2)
        (subset_convexHull ℝ ({θ, θk} : Set ℝ) (Set.mem_insert_of_mem θ (Set.mem_singleton θk)))
        (subset_convexHull ℝ ({θ, θk} : Set ℝ) (Set.mem_insert θ _))
      simpa [Real.norm_eq_abs, dist_eq_norm, mul_comm, mul_assoc, mul_left_comm] using hbound
    have hstep : (n : ℝ) * M * |θ - θk| ≤ (Real.pi / 4) * M := by
      have hM_nn : 0 ≤ M := Real.sSup_nonneg (Set.forall_mem_image.mpr fun _ _ ↦ abs_nonneg _)
      exact (mul_le_mul_of_nonneg_left hθ_dist (by positivity)).trans_eq
        (by field_simp [hn_pos.ne'])
    have hGk : |q.eval (Real.cos θk)| ≤ G :=
      Finset.le_sup' (fun j : ℕ ↦ |q.eval (Real.cos (j * Real.pi / (2 * n)))|) hk_mem
    have htri : |q.eval x| ≤
        |q.eval (Real.cos θk)| + |q.eval (Real.cos θ) - q.eval (Real.cos θk)| :=
      (congrArg abs (by rw [← Real.cos_arccos hx.1 hx.2]; ring :
        q.eval x = q.eval (Real.cos θk) +
          (q.eval (Real.cos θ) - q.eval (Real.cos θk)))).trans_le (abs_add_le _ _)
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hpi4]; linarith

/-- Explicit 2D Chebyshev–Lobatto product mesh on `unitCube 2` of cardinality at most `(2n + 1)^2`.
-/
noncomputable def chebyshevLobattoMesh2D (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact ((Finset.range (2 * n + 1)).product (Finset.range (2 * n + 1))).image
    fun jk ↦ vec2 (Real.cos (jk.1 * Real.pi / (2 * n))) (Real.cos (jk.2 * Real.pi / (2 * n)))

/-- Definitional equation for `NumericalAnalysis.chebyshevLobattoMesh2D`. -/
theorem chebyshevLobattoMesh2D_def [DecidableEq (EuclideanSpace ℝ (Fin 2))] (n : ℕ) :
    chebyshevLobattoMesh2D n =
      ((Finset.range (2 * n + 1)).product (Finset.range (2 * n + 1))).image
        fun jk ↦ vec2 (Real.cos (jk.1 * Real.pi / (2 * n)))
          (Real.cos (jk.2 * Real.pi / (2 * n))) := by
  ext x; simp [chebyshevLobattoMesh2D]

private lemma mvPoly_slice_x_bound {n : ℕ} (hn : 1 ≤ n) (p : MvPolynomial (Fin 2) ℝ)
    (hp : p.totalDegree ≤ n) {u v : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |TauCeti.polynomialEvalₗ (Fin 2) p (vec2 u v)| ≤
      (4 / (4 - Real.pi)) *
        (Finset.range (2 * n + 1)).sup' ⟨0, Finset.mem_range.mpr (by positivity)⟩
          (fun j ↦ |TauCeti.polynomialEvalₗ (Fin 2) p
            (vec2 (Real.cos (j * Real.pi / (2 * n))) v)|) := by
  classical
  let q : ℝ[X] := ∑ s ∈ p.support, Polynomial.C (p.coeff s * v ^ (s 1)) * Polynomial.X ^ (s 0)
  have hq_eval : ∀ t : ℝ, q.eval t = TauCeti.polynomialEvalₗ (Fin 2) p (vec2 t v) := fun t ↦ by
    rw [TauCeti.polynomialEvalₗ_apply, p.as_sum, map_sum]
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ rfl), Fin.prod_univ_two]; simp; ring
  have hq_deg : q.natDegree ≤ n := (Polynomial.natDegree_sum_le _ _).trans <|
    Finset.sup_le fun s hs ↦ (Polynomial.natDegree_C_mul_X_pow_le _ _).trans <| by
      have hle := MvPolynomial.le_totalDegree hs
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle; omega
  have hbdd : BddAbove ((fun t ↦ |q.eval t|) '' Set.Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.image q.continuous.abs).bddAbove
  rw [← hq_eval u]; have h2 := poly_Icc_le_chebyshevLobatto hn q hq_deg
  simp_rw [← hq_eval]; exact (le_csSup hbdd ⟨u, hu, rfl⟩).trans h2

/-- Explicit admissible polynomial mesh witness on `unitCube 2` with constant `(4 / (4 - π)) ^ 2`
and optimal dimension exponent `α = 2`. -/
theorem isAdmissiblePolyMesh_unitCube2 :
    IsAdmissiblePolyMesh 2 (unitCube 2) chebyshevLobattoMesh2D ((4 / (4 - Real.pi)) ^ 2) 2 := by
  classical
  have hsub : ∀ n, (chebyshevLobattoMesh2D n : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitCube 2 := by
    intro n x hx; rw [Finset.mem_coe, chebyshevLobattoMesh2D_def, Finset.mem_image] at hx
    rcases hx with ⟨⟨j, k⟩, _, rfl⟩; intro i; fin_cases i <;> exact Real.cos_mem_Icc _
  refine ⟨fun n _ ↦ hsub n, fun n hn ↦ ⟨hsub n, fun p hp ↦ ?_⟩, 9, by norm_num, fun n hn ↦ ?_⟩
  · set C1 : ℝ := 4 / (4 - Real.pi)
    have hC1_nn : 0 ≤ C1 := div_nonneg (by norm_num) (by linarith [Real.pi_lt_four])
    have hrange_ne : (Finset.range (2 * n + 1)).Nonempty :=
      ⟨0, Finset.mem_range.mpr (by positivity)⟩
    set M_X := FiniteElement.supNormOn (chebyshevLobattoMesh2D n :
      Set (EuclideanSpace ℝ (Fin 2))) (TauCeti.polynomialEvalₗ (Fin 2) p)
    have hbdd_X : BddAbove ((fun y ↦ |TauCeti.polynomialEvalₗ (Fin 2) p y|) ''
        (chebyshevLobattoMesh2D n : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (bddAbove_abs_eval_of_isCompact (isCompact_unitCube 2) p).mono (Set.image_mono (hsub n))
    refine FiniteElement.supNormOn_le_of_forall (nonempty_unitCube 2) fun x hx ↦ ?_
    have hx_eq : x = vec2 (x 0) (x 1) := by ext i; fin_cases i <;> rfl
    have hstep1 : |TauCeti.polynomialEvalₗ (Fin 2) p x| ≤ C1 * (Finset.range (2 * n + 1)).sup'
        hrange_ne (fun j ↦ |TauCeti.polynomialEvalₗ (Fin 2) p
          (vec2 (Real.cos (j * Real.pi / (2 * n))) (x 1))|) := by
      conv_lhs => rw [hx_eq]
      exact mvPoly_slice_x_bound hn p hp (hx 0)
    let pSwap := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p
    have hpSwap_deg : pSwap.totalDegree ≤ n := (MvPolynomial.totalDegree_rename_le _ p).trans hp
    have hpSwap_eval : ∀ a b : ℝ, TauCeti.polynomialEvalₗ (Fin 2) pSwap (vec2 a b) =
        TauCeti.polynomialEvalₗ (Fin 2) p (vec2 b a) := fun a b ↦ by
      have hc : (fun i : Fin 2 ↦ vec2 a b i) ∘ Equiv.swap (0 : Fin 2) 1 = fun i ↦ vec2 b a i := by
        ext i; fin_cases i <;> rfl
      simp only [pSwap, TauCeti.polynomialEvalₗ_apply, MvPolynomial.eval_rename]; rw [hc]
    have hstep2 : (Finset.range (2 * n + 1)).sup' hrange_ne
        (fun j ↦ |TauCeti.polynomialEvalₗ (Fin 2) p
          (vec2 (Real.cos (j * Real.pi / (2 * n))) (x 1))|) ≤ C1 * M_X := by
      refine Finset.sup'_le hrange_ne _ fun j hj ↦ ?_
      set uj := Real.cos (j * Real.pi / (2 * n))
      rw [← hpSwap_eval (x 1) uj]
      refine (mvPoly_slice_x_bound hn pSwap hpSwap_deg (v := uj) (hx 1)).trans
        (mul_le_mul_of_nonneg_left (Finset.sup'_le hrange_ne _ fun k hk ↦ ?_) hC1_nn)
      rw [hpSwap_eval]; refine FiniteElement.abs_apply_le_supNormOn hbdd_X ?_
      rw [Finset.mem_coe, chebyshevLobattoMesh2D_def, Finset.mem_image]
      exact ⟨⟨j, k⟩, Finset.mem_product.mpr ⟨hj, hk⟩, rfl⟩
    exact (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hC1_nn)).trans_eq (by ring)
  · have hcard : (chebyshevLobattoMesh2D n).card ≤ (2 * n + 1) * (2 * n + 1) := by
      rw [chebyshevLobattoMesh2D_def]; exact Finset.card_image_le.trans (by simp)
    have hle_real : ((chebyshevLobattoMesh2D n).card : ℝ) ≤ 9 * (n : ℝ) ^ 2 := by
      exact_mod_cast (by nlinarith : (chebyshevLobattoMesh2D n).card ≤ 9 * n ^ 2)
    simpa [Real.rpow_natCast] using hle_real

/-- Non-degenerate 2D witness jointly inhabiting `IsPolyNormingSet`, `IsAdmissiblePolyMesh`,
`samplingOperator` constant reproduction, exact Lebesgue constant `3`, and
`lebesgueConstant_bounds_of_isPolyNormingSet` on `unitCube 2` with 3 non-collinear nodes. -/
theorem exists_polyMesh_lebesgue_witness_2D :
    ∃ (ξ : Fin 3 → unitCube 2) (φ : Fin 3 → C(unitCube 2, ℝ)),
      Function.Injective ξ ∧
      (∀ i, φ i ∈ MvPolynomial.polyRestrictionSubmodule (unitCube 2) 1) ∧
      IsPolyNormingSet 2 1 (unitCube 2) corners2D 1 ∧
      IsAdmissiblePolyMesh 2 (unitCube 2) chebyshevLobattoMesh2D ((4 / (4 - Real.pi)) ^ 2) 2 ∧
      samplingOperator (unitCube 2) ξ φ (ContinuousMap.const (unitCube 2) 1) =
        ContinuousMap.const (unitCube 2) 1 ∧
      lebesgueMeshNorm (unitCube 2) φ corners2D = 3 ∧
      ‖samplingOperator (unitCube 2) ξ φ‖ = 3 ∧
      lebesgueMeshNorm (unitCube 2) φ corners2D ≤ ‖samplingOperator (unitCube 2) ξ φ‖ ∧
      ‖samplingOperator (unitCube 2) ξ φ‖ ≤ 1 * lebesgueMeshNorm (unitCube 2) φ corners2D := by
  classical
  let K := unitCube 2
  let ξ : Fin 3 → K := ![⟨vec2 (-1) (-1), fun i ↦ by fin_cases i <;> simp⟩,
    ⟨vec2 1 (-1), fun i ↦ by fin_cases i <;> simp⟩, ⟨vec2 (-1) 1, fun i ↦ by fin_cases i <;> simp⟩]
  have hξ_inj : Function.Injective ξ := fun i j hij ↦ by
    have h0 := congrArg (fun x : K ↦ x.val 0) hij; have h1 := congrArg (fun x : K ↦ x.val 1) hij
    fin_cases i <;> fin_cases j <;> simp [ξ] at h0 h1 ⊢ <;> linarith
  let p0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (-1 / 2) * (MvPolynomial.X 0 + MvPolynomial.X 1)
  let p1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (1 / 2) * (1 + MvPolynomial.X 0)
  let p2 : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (1 / 2) * (1 + MvPolynomial.X 1)
  let φ : Fin 3 → C(K, ℝ) :=
    ![MvPolynomial.evalOnSet K p0, MvPolynomial.evalOnSet K p1, MvPolynomial.evalOnSet K p2]
  have hφ_mem : ∀ i : Fin 3, φ i ∈ MvPolynomial.polyRestrictionSubmodule K 1 := fun i ↦ by
    fin_cases i
    · exact MvPolynomial.mem_polyRestrictionSubmodule_iff.mpr ⟨p0,
        (MvPolynomial.totalDegree_mul _ _).trans (by
          simpa using (MvPolynomial.totalDegree_add (MvPolynomial.X 0) (MvPolynomial.X 1)).trans
            (by simp)), rfl⟩
    · exact MvPolynomial.mem_polyRestrictionSubmodule_iff.mpr ⟨p1,
        (MvPolynomial.totalDegree_mul _ _).trans (by
          simpa using (MvPolynomial.totalDegree_add 1 (MvPolynomial.X 0)).trans (by simp)), rfl⟩
    · exact MvPolynomial.mem_polyRestrictionSubmodule_iff.mpr ⟨p2,
        (MvPolynomial.totalDegree_mul _ _).trans (by
          simpa using (MvPolynomial.totalDegree_add 1 (MvPolynomial.X 1)).trans (by simp)), rfl⟩
  have hproj : samplingOperator K ξ φ (ContinuousMap.const K 1) = ContinuousMap.const K 1 := by
    ext x; simp [samplingOperator_apply, Fin.sum_univ_three, φ, p0, p1, p2]; ring
  have hleb_le : ∀ x : K, lebesgueFunction K φ x ≤ 3 := fun x ↦ by
    rw [lebesgueFunction_apply, Fin.sum_univ_three]
    simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      MvPolynomial.evalOnSet_apply]
    simp only [p0, p1, p2, map_mul, map_add, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hx0 := x.property 0; have hx1 := x.property 1
    have h0_le : |(-1 / 2 : ℝ) * (x.val 0 + x.val 1)| ≤ 1 := by
      rw [abs_mul, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
      have habs : |x.val 0 + x.val 1| ≤ 2 :=
        (abs_add_le (x.val 0) (x.val 1)).trans (by linarith [abs_le.mpr hx0, abs_le.mpr hx1])
      linarith
    rw [abs_of_nonneg (by linarith [hx0.1] : 0 ≤ (1 / 2 : ℝ) * (1 + x.val 0)),
      abs_of_nonneg (by linarith [hx1.1] : 0 ≤ (1 / 2 : ℝ) * (1 + x.val 1))]
    linarith [hx0.2, hx1.2]
  have hv11_mem : vec2 1 1 ∈ K := fun i ↦ by fin_cases i <;> simp
  have hleb_at_11 : lebesgueFunction K φ ⟨vec2 1 1, hv11_mem⟩ = 3 := by
    rw [lebesgueFunction_apply, Fin.sum_univ_three]
    simp [φ, MvPolynomial.evalOnSet_apply, p0, p1, p2]; norm_num
  have hleb_eq : lebesgueConstant K φ = 3 := le_antisymm
    ((ContinuousMap.norm_le _ (by norm_num)).mpr fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (lebesgueFunction_nonneg K φ x)]; exact hleb_le x)
    (hleb_at_11 ▸ (le_abs_self _).trans (by
      simpa [Real.norm_eq_abs, lebesgueConstant_def] using
        ContinuousMap.norm_coe_le_norm (lebesgueFunction K φ) ⟨vec2 1 1, hv11_mem⟩))
  have hnorm_eq : ‖samplingOperator K ξ φ‖ = 3 :=
    (norm_samplingOperator_eq_lebesgueConstant K ξ φ hξ_inj).trans hleb_eq
  have hmesh_eq : lebesgueMeshNorm K φ corners2D = 3 := by
    refine le_antisymm ((lebesgueMeshNorm_le_lebesgueConstant K φ corners2D).trans_eq hleb_eq) ?_
    have hv11_c : vec2 1 1 ∈ (corners2D : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [Finset.mem_coe, corners2D_def]; simp
    have hbdd : BddAbove ((fun y ↦ |extendByZero K (lebesgueFunction K φ) y|) ''
        (corners2D : Set (EuclideanSpace ℝ (Fin 2)))) := (corners2D.finite_toSet.image _).bddAbove
    calc (3 : ℝ) = |extendByZero K (lebesgueFunction K φ) (vec2 1 1)| := by
          rw [extendByZero_coe K _ ⟨vec2 1 1, hv11_mem⟩, hleb_at_11]; norm_num
      _ ≤ lebesgueMeshNorm K φ corners2D := FiniteElement.abs_apply_le_supNormOn hbdd hv11_c
  have hbounds := lebesgueConstant_bounds_of_isPolyNormingSet K ξ φ corners2D 1
    hξ_inj hφ_mem isPolyNormingSet_unitCube_corners2D zero_le_one
  exact ⟨ξ, φ, hξ_inj, hφ_mem, isPolyNormingSet_unitCube_corners2D,
    isAdmissiblePolyMesh_unitCube2, hproj, hmesh_eq, hnorm_eq, hbounds.1, hbounds.2⟩

end ErrorBoundsAndWitnesses

end NumericalAnalysis
