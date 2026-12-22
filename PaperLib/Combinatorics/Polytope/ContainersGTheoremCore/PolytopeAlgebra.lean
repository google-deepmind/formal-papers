module

public import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayBound.Basic
public import PaperLib.Geometry.Convex.MixedVolume.SimplePolytope
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# McMullen's Volume Polynomial and Polytope Algebra

This module constructs McMullen's multivariate volume polynomial and Macaulay inverse-system
polytope algebra on `Convex.SimplePolytopeType n N`, proving exact facet differentiation,
translation invariance, Stanley--Reisner non-face relations, Poincaré duality (Gorenstein
symmetry of the Hilbert function), and Macaulay's upper bound on the reduced polytope algebra.

## Main declarations

- `Convex.linearFormOfLM`, `Convex.polyDiffOp`: linear forms of linear maps and constant-coefficient
  differential operators (`X i ↦ pderiv i`).
- `Convex.mvPolynomial_eq_zero_of_eval_eq_zero_on_open`: open-set uniqueness for real
  multivariate polynomials.
- `Convex.SimplePolytopeType.volumePoly`, `eval_volumePoly_eq_volume_real`, `pderiv_volumePoly`,
  `sum_inner_smul_pderiv_volumePoly`: homogeneous degree-`n` volume polynomial, exact facet
  differentiation, and translation invariance.
- `Convex.SimplePolytopeType.polytopeAnnIdeal`, `isHomogeneous_polytopeAnnIdeal`,
  `translationForm_mem_polytopeAnnIdeal`, `prod_X_mem_polytopeAnnIdeal_of_not_face`: Macaulay
  inverse-system annihilator ideal with linear and Stanley--Reisner relations.
- `Convex.SimplePolytopeType.polytopePairing`, `hilbertFun_polytopeAnnIdeal_symm`: nondegenerate
  degree-`n` pairing and Poincaré duality / Dehn--Sommerville symmetry `H(k) = H(n - k)`.
- `Convex.SimplePolytopeType.reducedPolytopeIdeal`, `lefschetzMulMap`,
  `hilbertFun_reducedPolytopeIdeal_add_one_le_macaulayUpper`,
  `hilbertFun_reducedPolytopeIdeal_eq_sub_of_injective`: reduced polytope algebra, Macaulay's
  upper bound, and exact difference formula under Lefschetz injectivity.
- Explicit non-degenerate verification on `Convex.squareSimplePolytopeType`.

All proofs use standard Lean axioms only.
-/

public section

namespace PaperLib.Convex
open PaperLib _root_.Convex

open MeasureTheory
open scoped RealInnerProductSpace

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Linear forms, open-set uniqueness, and polynomial chain rules -/

section PolyPrelims

/-- The homogeneous degree-`1` polynomial representing coordinate `k` of a linear map
`L : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)`. -/
@[expose] noncomputable def linearFormOfLM {N M : ℕ} (L : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (k : Fin M) : MvPolynomial (Fin N) ℝ :=
  ∑ j : Fin N, MvPolynomial.C (L (Pi.single j 1) k) * MvPolynomial.X j

theorem linearFormOfLM_def {N M : ℕ} (L : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (k : Fin M) :
    linearFormOfLM L k = ∑ j : Fin N, MvPolynomial.C (L (Pi.single j 1) k) * MvPolynomial.X j :=
  rfl

/-- Evaluating `linearFormOfLM L k` at `h : Fin N → ℝ` equals `L h k`. -/
@[simp, grind =]
theorem eval_linearFormOfLM {N M : ℕ} (L : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (k : Fin M)
    (h : Fin N → ℝ) : MvPolynomial.eval h (linearFormOfLM L k) = L h k := by
  have hh : h = ∑ j : Fin N, h j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hh, map_sum]
  simp only [linearFormOfLM_def, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- `linearFormOfLM L k` is homogeneous of degree `1`. -/
theorem isHomogeneous_linearFormOfLM {N M : ℕ} (L : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (k : Fin M) :
    (linearFormOfLM L k).IsHomogeneous 1 := by
  rw [linearFormOfLM_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
  simpa only [zero_add] using
    (MvPolynomial.isHomogeneous_C (Fin N) (L (Pi.single j 1) k)).mul
      (MvPolynomial.isHomogeneous_X ℝ j)

/-- Partial derivative of `linearFormOfLM L k` with respect to variable `j`. -/
@[simp, grind =]
theorem pderiv_linearFormOfLM {N M : ℕ} (L : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (k : Fin M)
    (j : Fin N) :
    MvPolynomial.pderiv j (linearFormOfLM L k) = MvPolynomial.C (L (Pi.single j 1) k) := by
  rw [linearFormOfLM_def, map_sum, Finset.sum_eq_single j]
  · simp [MvPolynomial.pderiv_X]
  · intro i _ hij; simp [MvPolynomial.pderiv_X, hij.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma isHomogeneous_smul {N d : ℕ} (c : ℝ) {P : MvPolynomial (Fin N) ℝ}
    (hP : P.IsHomogeneous d) : (c • P).IsHomogeneous d := by
  rw [MvPolynomial.smul_eq_C_mul]; exact hP.C_mul c

private lemma degree_eq_of_isHomogeneous {N d : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hP : P.IsHomogeneous d) {α : Fin N →₀ ℕ} (hα : P.coeff α ≠ 0) : α.degree = d := by
  rw [Finsupp.degree_eq_weight_one]; exact hP hα

private lemma eval_aeval_eq {M N : ℕ} (h : Fin N → ℝ) (f : Fin M → MvPolynomial (Fin N) ℝ)
    (Q : MvPolynomial (Fin M) ℝ) :
    MvPolynomial.eval h (MvPolynomial.aeval f Q) =
      MvPolynomial.eval (fun k ↦ MvPolynomial.eval h (f k)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P k hP => simp [hP]

/-- A real multivariate polynomial vanishing on a nonempty open subset of `Fin N → ℝ` is zero. -/
theorem mvPolynomial_eq_zero_of_eval_eq_zero_on_open :
    ∀ {N : ℕ} {U : Set (Fin N → ℝ)}, IsOpen U → U.Nonempty →
      ∀ {P : MvPolynomial (Fin N) ℝ}, (∀ h ∈ U, MvPolynomial.eval h P = 0) → P = 0
  | 0, U, _, ⟨h₀, hh₀⟩, P, hP => by
    have hconst : P = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
      ext e; have he : e = 0 := by ext i; exact Fin.elim0 i
      subst he; simp [MvPolynomial.constantCoeff_eq]
    have h0 : MvPolynomial.constantCoeff P = 0 := by
      have := hP h₀ hh₀; rwa [hconst, MvPolynomial.eval_C] at this
    rw [hconst, h0, map_zero]
  | N + 1, U, hU, ⟨h₀, hh₀⟩, P, hP => by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU h₀ hh₀
    have hcons_mem : ∀ y ∈ Metric.ball (Fin.tail h₀) ε, ∀ t ∈ Metric.ball (h₀ 0) ε,
        Fin.cons t y ∈ U := fun y hy t ht ↦ hball <| (Metric.mem_ball.mpr <|
      (dist_pi_lt_iff hε).mpr fun i ↦ Fin.cases
        (by simpa [Fin.cons_zero] using Metric.mem_ball.mp ht)
        (fun j ↦ by simpa [Fin.cons_succ, Fin.tail] using
          (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hy) j) i)
    have hcoeff_zero : ∀ k : ℕ, (MvPolynomial.finSuccEquiv ℝ N P).coeff k = 0 := fun k ↦ by
      refine mvPolynomial_eq_zero_of_eval_eq_zero_on_open Metric.isOpen_ball
        ⟨Fin.tail h₀, Metric.mem_ball_self hε⟩ fun y hy ↦ ?_
      let q : Polynomial ℝ := (MvPolynomial.finSuccEquiv ℝ N P).map (MvPolynomial.eval y)
      have hq_zero : q = 0 := by
        by_contra hq
        have hsub : Set.Ioo (h₀ 0 - ε) (h₀ 0 + ε) ⊆ (q.roots.toFinset : Set ℝ) := fun t ht ↦ by
          have ht_ball : t ∈ Metric.ball (h₀ 0) ε := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hev : q.eval t = 0 := by
            rw [← MvPolynomial.eval_eq_eval_mv_eval']
            exact hP _ (hcons_mem y hy t ht_ball)
          simp [Polynomial.mem_roots hq, hev]
        exact (Set.Ioo_infinite (by linarith)) ((q.roots.toFinset.finite_toSet).subset hsub)
      simpa [q, Polynomial.coeff_map] using congrArg (fun f : Polynomial ℝ ↦ f.coeff k) hq_zero
    exact (MvPolynomial.finSuccEquiv ℝ N).injective <| by
      rw [map_zero]
      exact AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ by simpa using hcoeff_zero k)

/-- Two real multivariate polynomials agreeing on a nonempty open subset of `Fin N → ℝ` are
equal. -/
theorem mvPolynomial_eq_of_eval_eq_on_open {N : ℕ} {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) {P Q : MvPolynomial (Fin N) ℝ}
    (hPQ : ∀ h ∈ U, MvPolynomial.eval h P = MvPolynomial.eval h Q) : P = Q :=
  sub_eq_zero.mp <| mvPolynomial_eq_zero_of_eval_eq_zero_on_open hU hne fun h hh ↦ by
    rw [map_sub, hPQ h hh, sub_self]

private lemma hasDerivAt_eval_add_smul {N : ℕ} (P : MvPolynomial (Fin N) ℝ) (h v : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval (h + t • v) P)
      (∑ i : Fin N, v i * MvPolynomial.eval h (MvPolynomial.pderiv i P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [hasDerivAt_const]
  | add P Q hP hQ =>
    convert hP.add hQ using 1
    · ext t; simp
    · simp only [map_add, mul_add, Finset.sum_add_distrib]
  | mul_X P j hP =>
    have hcoord : HasDerivAt (fun t : ℝ ↦ h j + t * v j) (v j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (h j)
    convert hP.mul hcoord using 1
    · ext t; simp
    · simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
        MvPolynomial.eval_X, zero_smul, add_zero, zero_mul]
      have hterm : ∑ i : Fin N, v i * (MvPolynomial.eval h (MvPolynomial.pderiv i P) * h j +
          MvPolynomial.eval h P * MvPolynomial.eval h (if j = i then 1 else 0)) =
          (∑ i : Fin N, v i * MvPolynomial.eval h (MvPolynomial.pderiv i P)) * h j +
          MvPolynomial.eval h P * v j := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
        congr 1; rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro i _ hij; simp [hij.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      exact hterm

private lemma pderiv_aeval {M N : ℕ} (f : Fin M → MvPolynomial (Fin N) ℝ)
    (Q : MvPolynomial (Fin M) ℝ) (j : Fin N) :
    MvPolynomial.pderiv j (MvPolynomial.aeval f Q) =
      ∑ k : Fin M, MvPolynomial.pderiv j (f k) * MvPolynomial.aeval f (MvPolynomial.pderiv k Q)
        := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [map_add, mul_add, Finset.sum_add_distrib, hP, hQ]
  | mul_X P m hP =>
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, hP]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
      MvPolynomial.aeval_X, Finset.sum_mul]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hdelta : ∑ k : Fin M, MvPolynomial.pderiv j (f k) *
        (MvPolynomial.aeval f P * MvPolynomial.aeval f
          (if m = k then (1 : MvPolynomial (Fin M) ℝ) else 0)) =
        MvPolynomial.aeval f P * MvPolynomial.pderiv j (f m) := by
      rw [Finset.sum_eq_single m]
      · simp [mul_comm]
      · intro k _ hkm; simp [hkm.symm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    rw [hdelta]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring

end PolyPrelims

/-! ### Multivariate volume polynomial `SimplePolytopeType.volumePoly` -/

namespace SimplePolytopeType
open _root_.Convex.SimplePolytopeType
/-- McMullen's multivariate volume polynomial of `T : SimplePolytopeType n N`, defined
recursively via facet height reduction so that for `2 ≤ n` and `h ∈ T.cone`,
`MvPolynomial.eval h T.volumePoly = volume.real (halfspacePolytope T.normals h)`. -/
@[expose] noncomputable def volumePoly :
    ∀ {n N : ℕ}, SimplePolytopeType n N → MvPolynomial (Fin N) ℝ
  | 0, _, _ => 1
  | 1, _, _ => ∑ i, MvPolynomial.X i
  | m + 2, _, T =>
    (1 / ((m + 2 : ℕ) : ℝ)) •
      ∑ i, MvPolynomial.X i *
        MvPolynomial.aeval
          (fun k ↦ linearFormOfLM (T.facetHeightMap (Nat.le_add_left 2 m) i) k)
          (volumePoly (T.facetType (Nat.le_add_left 2 m) i))

@[simp]
theorem volumePoly_zero {N : ℕ} (T : SimplePolytopeType 0 N) : (volumePoly T) = 1 := rfl

@[simp]
theorem volumePoly_one {N : ℕ} (T : SimplePolytopeType 1 N) :
    (volumePoly T) = ∑ i : Fin N, MvPolynomial.X i := rfl

theorem volumePoly_add_two {m N : ℕ} (T : SimplePolytopeType (m + 2) N) :
    (volumePoly T) =
      (1 / ((m + 2 : ℕ) : ℝ)) •
        ∑ i : Fin N, MvPolynomial.X i *
          MvPolynomial.aeval
            (fun k ↦ linearFormOfLM (T.facetHeightMap (Nat.le_add_left 2 m) i) k)
            (volumePoly (T.facetType (Nat.le_add_left 2 m) i)) := rfl

/-- `T.volumePoly` is homogeneous of degree `n`. -/
theorem isHomogeneous_volumePoly :
    ∀ {n N : ℕ} (T : SimplePolytopeType n N), (volumePoly T).IsHomogeneous n
  | 0, _, _ => MvPolynomial.isHomogeneous_one _ _
  | 1, _, _ => MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ MvPolynomial.isHomogeneous_X ℝ i
  | m + 2, _, T => by
    rw [volumePoly_add_two]
    refine isHomogeneous_smul _ (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_)
    have haev := (isHomogeneous_volumePoly (T.facetType (Nat.le_add_left 2 m) i)).aeval
      (fun k ↦ linearFormOfLM (T.facetHeightMap (Nat.le_add_left 2 m) i) k)
      (fun k ↦ isHomogeneous_linearFormOfLM _ k)
    convert (MvPolynomial.isHomogeneous_X ℝ i).mul haev using 1
    omega

private lemma eval_volumePoly_add_two {m N : ℕ} (T : SimplePolytopeType (m + 2) N)
    {h : Fin N → ℝ} (hh : h ∈ T.cone) :
    MvPolynomial.eval h (volumePoly T) = volume.real (halfspacePolytope T.normals h) := by
  induction m generalizing N with
  | zero =>
    rw [volumePoly_add_two, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sum,
      T.volume_real_halfspacePolytope_eq_sum_facet (le_refl 2) hh]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, MvPolynomial.eval_X, eval_aeval_eq]
    congr 1
    simp_rw [eval_linearFormOfLM]
    rw [← T.edgeLengthLM_eq_volume_real i hh, T.edgeLengthLM_apply i h]
    have h1 : (volumePoly (T.facetType (Nat.le_add_left 2 0) i)) = ∑ k, MvPolynomial.X k := rfl
    rw [h1, map_sum]; simp
  | succ m ih =>
    have hn : 2 ≤ m + 3 := Nat.le_add_left 2 (m + 1)
    rw [volumePoly_add_two, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sum,
      T.volume_real_halfspacePolytope_eq_sum_facet hn hh]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, MvPolynomial.eval_X, eval_aeval_eq]
    congr 1
    simp_rw [eval_linearFormOfLM]
    exact ih (T.facetType hn i) (T.facetHeightMap_mem_cone hn i hh)

/-- For `2 ≤ n` and any `h ∈ T.cone`, evaluating `T.volumePoly` at `h` equals the Euclidean
volume `volume.real (halfspacePolytope T.normals h)`. -/
theorem eval_volumePoly_eq_volume_real {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    {h : Fin N → ℝ} (hh : h ∈ T.cone) :
    MvPolynomial.eval h (volumePoly T) = volume.real (halfspacePolytope T.normals h) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact eval_volumePoly_add_two T hh

/-- For `2 ≤ n` and `T.cone.Nonempty`, `T.volumePoly` is nonzero. -/
theorem volumePoly_ne_zero {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (hne : T.cone.Nonempty) : (volumePoly T) ≠ 0 := by
  obtain ⟨h, hh⟩ := hne
  intro hzero
  have hev := (eval_volumePoly_eq_volume_real T) hn hh
  rw [hzero, map_zero] at hev
  obtain ⟨x, hx⟩ := T.nonempty_interior_convexBodyOfCone hh
  rw [T.coe_convexBodyOfCone hh] at hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hvol_pos : 0 < volume (halfspacePolytope T.normals h) :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume x hr)
      (measure_mono (hball.trans interior_subset))
  have hpos : 0 < volume.real (halfspacePolytope T.normals h) :=
    ENNReal.toReal_pos hvol_pos.ne' (T.isCompact_halfspacePolytope hh).measure_lt_top.ne
  linarith

/-- Exact facet differentiation of `T.volumePoly`: for `2 ≤ n` and `T.cone.Nonempty`,
`∂_i V_T` equals the pullback of the `(n - 1)`-dimensional facet volume polynomial along
`T.facetHeightMap hn i`. -/
theorem pderiv_volumePoly {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (hne : T.cone.Nonempty) (i : Fin N) :
    MvPolynomial.pderiv i (volumePoly T) =
      MvPolynomial.aeval
        (fun k ↦ linearFormOfLM (T.facetHeightMap hn i) k)
        (volumePoly (T.facetType hn i)) := by
  refine mvPolynomial_eq_of_eval_eq_on_open T.isOpen_cone hne fun h hh ↦ ?_
  have hcont : Continuous (fun t : ℝ ↦ h + t • Pi.single i (1 : ℝ)) := by fun_prop
  have hev_nhds : (fun t : ℝ ↦ MvPolynomial.eval (h + t • Pi.single i (1 : ℝ)) (volumePoly T)) =ᶠ[
      nhds (0 : ℝ)]
      (fun t : ℝ ↦ volume.real (halfspacePolytope T.normals (h + t • Pi.single i (1 : ℝ)))) := by
    filter_upwards [(T.isOpen_cone.preimage hcont).mem_nhds (by simpa using hh)] with t ht
    exact (eval_volumePoly_eq_volume_real T) hn ht
  have hd_poly : HasDerivAt
      (fun t : ℝ ↦ MvPolynomial.eval (h + t • Pi.single i (1 : ℝ)) (volumePoly T))
      (MvPolynomial.eval h (MvPolynomial.pderiv i (volumePoly T))) 0 := by
    simpa [Finset.sum_eq_single i, Pi.single_apply] using
      hasDerivAt_eval_add_smul (volumePoly T) h (Pi.single i 1)
  have heq_vol : MvPolynomial.eval h (MvPolynomial.pderiv i (volumePoly T)) =
      volume.real (halfspacePolytope (T.facetType hn i).normals (T.facetHeightMap hn i h)) :=
    (hd_poly.congr_of_eventuallyEq hev_nhds.symm).unique
      (T.hasDerivAt_volume_real_halfspacePolytope_update hn hh i)
  rw [heq_vol, eval_aeval_eq]
  simp_rw [eval_linearFormOfLM]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases m with
  | zero =>
    rw [← T.edgeLengthLM_eq_volume_real i hh, T.edgeLengthLM_apply i h]
    have h1 : (volumePoly (T.facetType (Nat.le_add_left 2 0) i)) = ∑ k, MvPolynomial.X k := rfl
    rw [h1, map_sum]; simp
  | succ m =>
    exact ((eval_volumePoly_eq_volume_real (T.facetType hn i)) (by omega)
      (T.facetHeightMap_mem_cone hn i hh)).symm

/-- Translation invariance of `T.volumePoly`: for every vector `v ∈ ℝ^n`,
`∑ i, ⟪v, T.normals i⟫ • ∂_i V_T = 0`. -/
theorem sum_inner_smul_pderiv_volumePoly {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (hne : T.cone.Nonempty) (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin N, ⟪v, T.normals i⟫ • MvPolynomial.pderiv i (volumePoly T) = 0 := by
  refine mvPolynomial_eq_zero_of_eval_eq_zero_on_open T.isOpen_cone hne fun h hh ↦ ?_
  have hconst : (fun t : ℝ ↦
      MvPolynomial.eval (h + t • translationVecLM T.normals v) (volumePoly T)) =
      fun _ : ℝ ↦ volume.real (halfspacePolytope T.normals h) := by
    ext t
    have hmem : h + t • translationVecLM T.normals v ∈ T.cone := by
      rw [← map_smul]; exact T.add_translationVecLM_mem_cone hh (t • v)
    rw [(eval_volumePoly_eq_volume_real T) hn hmem, ← map_smul,
      halfspacePolytope_add_translationVecLM, Measure.real_def, measure_vadd, ← Measure.real_def]
  have hd0 : HasDerivAt
      (fun t : ℝ ↦ MvPolynomial.eval (h +
        t • translationVecLM T.normals v) (volumePoly T)) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 _
  simpa [map_sum, map_smul, translationVecLM_apply] using
    (hasDerivAt_eval_add_smul (volumePoly T) h (translationVecLM T.normals v)).unique hd0

end SimplePolytopeType

/-! ### Constant-coefficient differential operators and Macaulay apolarity pairing -/

section DiffOp

private def multiFact {N : ℕ} (e : Fin N →₀ ℕ) : ℕ :=
  e.prod fun _ k ↦ k.factorial

private lemma multiFact_eq_univ_prod {N : ℕ} (e : Fin N →₀ ℕ) :
    multiFact e = ∏ i : Fin N, (e i).factorial := by
  rw [multiFact, Finsupp.prod]
  exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
    simp [Finsupp.notMem_support_iff.mp hi]

private noncomputable def pderivPow {N : ℕ} (e : Fin N →₀ ℕ) :
    Module.End ℝ (MvPolynomial (Fin N) ℝ) :=
  (multiFact e : ℝ) • MvPolynomial.hasseDeriv e

private lemma pderivPow_zero {N : ℕ} : pderivPow (0 : Fin N →₀ ℕ) = 1 := by
  simp [pderivPow, multiFact, MvPolynomial.hasseDeriv_zero]; rfl

private lemma pderivPow_single {N : ℕ} (i : Fin N) :
    pderivPow (Finsupp.single i 1) = (MvPolynomial.pderiv i).toLinearMap :=
  LinearMap.ext fun P ↦ by
    have h := MvPolynomial.factorial_smul_hasseDeriv_single (R := ℝ) i 1 P
    simpa [pderivPow, multiFact, Finsupp.prod_single_index] using h

private lemma pderivPow_add {N : ℕ} (e₁ e₂ : Fin N →₀ ℕ) :
    pderivPow (e₁ + e₂) = pderivPow e₁ * pderivPow e₂ := by
  change (multiFact (e₁ + e₂) : ℝ) • MvPolynomial.hasseDeriv (e₁ + e₂) =
    ((multiFact e₁ : ℝ) • MvPolynomial.hasseDeriv e₁).comp
      ((multiFact e₂ : ℝ) • MvPolynomial.hasseDeriv e₂)
  rw [LinearMap.smul_comp, LinearMap.comp_smul, MvPolynomial.hasseDeriv_comp,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
  congr 1
  have hnat : multiFact (e₁ + e₂) =
      multiFact e₁ * multiFact e₂ * (e₁.prod fun j k ↦ (k + e₂ j).choose k) := by
    rw [multiFact_eq_univ_prod, multiFact_eq_univ_prod, multiFact_eq_univ_prod]
    have hch : (e₁.prod fun j k ↦ (k + e₂ j).choose k) =
        ∏ i : Fin N, (e₁ i + e₂ i).choose (e₁ i) :=
      Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi]
    rw [hch, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (e₁ i) (e₂ i))
    rw [Nat.add_sub_cancel_left] at hc
    simp only [add_apply]; linarith
  rw [hnat]; push_cast; ring

private lemma pderivPow_coeff {N : ℕ} (e m : Fin N →₀ ℕ) (Q : MvPolynomial (Fin N) ℝ) :
    (pderivPow e Q).coeff m =
      (multiFact e : ℝ) * ((e.prod fun j k ↦ (m j + k).choose k : ℕ) : ℝ) * Q.coeff (m + e) := by
  simp only [pderivPow, LinearMap.smul_apply, AddMonoidAlgebra.coeff_smul, smul_apply,
    smul_eq_mul, MvPolynomial.hasseDeriv_coeff, mul_assoc]

private lemma sum_support_pderivPow_add {N : ℕ} (R S : MvPolynomial (Fin N) ℝ) :
    (∑ e ∈ (R + S).support, (R + S).coeff e • pderivPow e) =
      (∑ e ∈ R.support, R.coeff e • pderivPow e) + (∑ e ∈ S.support, S.coeff e • pderivPow e) := by
  have hext : ∀ {T : MvPolynomial (Fin N) ℝ} {U : Finset (Fin N →₀ ℕ)}, T.support ⊆ U →
      (∑ e ∈ T.support, T.coeff e • pderivPow e) = ∑ e ∈ U, T.coeff e • pderivPow e :=
    fun hsub ↦ Finset.sum_subset hsub fun e _ he ↦ by
      rw [MvPolynomial.notMem_support_iff.mp he, zero_smul]
  rw [hext MvPolynomial.support_add, hext Finset.subset_union_left, hext Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ by
    simp only [AddMonoidAlgebra.coeff_add, add_apply, add_smul]

/-- The constant-coefficient differential operator action
`MvPolynomial (Fin N) ℝ →ₐ[ℝ] Module.End ℝ (MvPolynomial (Fin N) ℝ)` sending `X i` to
`MvPolynomial.pderiv i`. -/
noncomputable def polyDiffOp {N : ℕ} :
    MvPolynomial (Fin N) ℝ →ₐ[ℝ] Module.End ℝ (MvPolynomial (Fin N) ℝ) where
  toFun P := ∑ e ∈ P.support, P.coeff e • pderivPow e
  map_one' := by
    have h1 : (1 : MvPolynomial (Fin N) ℝ) = MvPolynomial.monomial 0 1 := rfl
    rw [h1, MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
      Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      one_smul, pderivPow_zero]
  map_mul' P Q := by
    induction P using MvPolynomial.induction_on' with
    | monomial e₁ a =>
      induction Q using MvPolynomial.induction_on' with
      | monomial e₂ b =>
        rw [MvPolynomial.monomial_mul_monomial]
        by_cases ha : a = 0
        · subst ha; simp
        · by_cases hb : b = 0
          · subst hb; simp
          · have hab : a * b ≠ 0 := mul_ne_zero ha hb
            simp [MvPolynomial.support_monomial, ha, hb, hab, pderivPow_add, mul_smul,
              smul_comm a b]
      | add Q₁ Q₂ hQ₁ hQ₂ =>
        rw [mul_add, sum_support_pderivPow_add, sum_support_pderivPow_add, hQ₁, hQ₂, mul_add]
    | add P₁ P₂ hP₁ hP₂ =>
      rw [add_mul, sum_support_pderivPow_add, sum_support_pderivPow_add, hP₁, hP₂, add_mul]
  map_zero' := by simp
  map_add' P Q := sum_support_pderivPow_add P Q
  commutes' r := by
    change (∑ e ∈ (MvPolynomial.C r : MvPolynomial (Fin N) ℝ).support,
      (MvPolynomial.C r).coeff e • pderivPow e) =
      algebraMap ℝ (Module.End ℝ (MvPolynomial (Fin N) ℝ)) r
    by_cases hr : r = 0
    · subst hr; simp
    · have hC : (MvPolynomial.C r : MvPolynomial (Fin N) ℝ) = MvPolynomial.monomial 0 r :=
        (congrFun MvPolynomial.monomial_zero' r).symm
      rw [hC, MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hr),
        Finset.sum_singleton, MvPolynomial.coeff_monomial,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), pderivPow_zero, Algebra.algebraMap_eq_smul_one]

private lemma polyDiffOp_apply_eq {N : ℕ} (P : MvPolynomial (Fin N) ℝ) :
    polyDiffOp P = ∑ e ∈ P.support, P.coeff e • pderivPow e := rfl

@[grind =]
theorem polyDiffOp_C {N : ℕ} (a : ℝ) : polyDiffOp (MvPolynomial.C a : MvPolynomial (Fin N) ℝ) =
    a • (1 : Module.End ℝ (MvPolynomial (Fin N) ℝ)) := by
  have h : polyDiffOp (MvPolynomial.C a : MvPolynomial (Fin N) ℝ) =
      algebraMap ℝ (Module.End ℝ (MvPolynomial (Fin N) ℝ)) a := (polyDiffOp (N := N)).commutes a
  rwa [Algebra.algebraMap_eq_smul_one] at h

@[simp, grind =]
theorem polyDiffOp_X {N : ℕ} (i : Fin N) :
    polyDiffOp (MvPolynomial.X i : MvPolynomial (Fin N) ℝ) =
      (MvPolynomial.pderiv i).toLinearMap := by
  rw [polyDiffOp_apply_eq, MvPolynomial.X, MvPolynomial.support_monomial,
    ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), Finset.sum_singleton,
    MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_smul,
    pderivPow_single]

theorem polyDiffOp_mul {N : ℕ} (P Q : MvPolynomial (Fin N) ℝ) :
    polyDiffOp (P * Q) = polyDiffOp P * polyDiffOp Q := map_mul polyDiffOp P Q

/-- Applying a homogeneous degree-`k` differential operator to a homogeneous degree-`d` polynomial
yields a homogeneous polynomial of degree `d - k` when `k ≤ d`. -/
theorem isHomogeneous_polyDiffOp {N k d : ℕ} {P Q : MvPolynomial (Fin N) ℝ}
    (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous d) (hkd : k ≤ d) :
    (polyDiffOp P Q).IsHomogeneous (d - k) := by
  intro m hm
  rw [polyDiffOp_apply_eq, LinearMap.sum_apply, MvPolynomial.coeff_sum] at hm
  obtain ⟨e, he, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [LinearMap.smul_apply, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul,
    pderivPow_coeff] at hterm
  have hQne : Q.coeff (m + e) ≠ 0 := fun h0 ↦ hterm (by simp [h0])
  have he_deg := degree_eq_of_isHomogeneous hP (MvPolynomial.mem_support_iff.mp he)
  have hme_deg := degree_eq_of_isHomogeneous hQ hQne
  rw [map_add] at hme_deg
  have hwt : (Finsupp.weight 1) m = m.degree :=
    (DFunLike.congr_fun Finsupp.degree_eq_weight_one m).symm
  omega

/-- A homogeneous differential operator of degree strictly exceeding `d` annihilates every
homogeneous polynomial of degree `d`. -/
theorem polyDiffOp_eq_zero_of_lt {N k d : ℕ} {P Q : MvPolynomial (Fin N) ℝ}
    (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous d) (hdk : d < k) :
    polyDiffOp P Q = 0 := by
  ext m
  rw [polyDiffOp_apply_eq, LinearMap.sum_apply, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero,
    zero_apply]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [LinearMap.smul_apply, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul,
    pderivPow_coeff]
  have hQ0 : Q.coeff (m + e) = 0 := by
    by_contra hne
    have he_deg := degree_eq_of_isHomogeneous hP (MvPolynomial.mem_support_iff.mp he)
    have hme_deg := degree_eq_of_isHomogeneous hQ hne
    rw [map_add] at hme_deg; omega
  simp [hQ0]

/-- Explicit positive-definite formula for the Macaulay apolarity pairing
`constantCoeff (polyDiffOp P Q)`. -/
theorem constantCoeff_polyDiffOp {N : ℕ} (P Q : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.constantCoeff (polyDiffOp P Q) =
      ∑ e ∈ P.support, P.coeff e * Q.coeff e * (∏ i : Fin N, ((e i).factorial : ℝ)) := by
  rw [MvPolynomial.constantCoeff_eq, polyDiffOp_apply_eq, LinearMap.sum_apply,
    MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [LinearMap.smul_apply, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul,
    pderivPow_coeff, zero_add]
  have hch1 : (e.prod fun j k ↦ ((0 : Fin N →₀ ℕ) j + k).choose k) = 1 := by
    rw [Finsupp.prod]; exact Finset.prod_eq_one fun i _ ↦ by simp
  rw [hch1, Nat.cast_one, mul_one, multiFact_eq_univ_prod, Nat.cast_prod]; ring

/-- Nondegeneracy of the real apolarity pairing: `constantCoeff (polyDiffOp P P) = 0 ↔ P = 0`. -/
@[simp]
theorem constantCoeff_polyDiffOp_self_eq_zero_iff {N : ℕ} {P : MvPolynomial (Fin N) ℝ} :
    MvPolynomial.constantCoeff (polyDiffOp P P) = 0 ↔ P = 0 := by
  constructor
  · intro h0
    rw [constantCoeff_polyDiffOp] at h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg (mul_self_nonneg _)
        (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _)).mp h0
    ext e
    by_cases he : e ∈ P.support
    · have hfac_pos : (0 : ℝ) < ∏ i : Fin N, ((e i).factorial : ℝ) :=
        Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
      simpa using mul_self_eq_zero.mp ((mul_eq_zero.mp (hall e he)).resolve_right hfac_pos.ne')
    · simpa using MvPolynomial.notMem_support_iff.mp he
  · rintro rfl; simp

end DiffOp

/-! ### McMullen's polytope algebra, relations, and Poincaré duality -/

namespace SimplePolytopeType
open _root_.Convex.SimplePolytopeType
/-- McMullen's polytope annihilator ideal `Ann(V_T) = {P | polyDiffOp P T.volumePoly = 0}` in
`MvPolynomial (Fin N) ℝ`. -/
noncomputable def polytopeAnnIdeal {n N : ℕ} (T : SimplePolytopeType n N) :
    Ideal (MvPolynomial (Fin N) ℝ) where
  carrier := {P | polyDiffOp P (volumePoly T) = 0}
  add_mem' {P Q} hP hQ := by
    change polyDiffOp (P + Q) (volumePoly T) = 0
    have hP' : polyDiffOp P (volumePoly T) = 0 := hP
    have hQ' : polyDiffOp Q (volumePoly T) = 0 := hQ
    rw [map_add, LinearMap.add_apply, hP', hQ', add_zero]
  zero_mem' := by simp
  smul_mem' c {P} hP := by
    change polyDiffOp (c * P) (volumePoly T) = 0
    have hP' : polyDiffOp P (volumePoly T) = 0 := hP
    rw [map_mul, mul_apply_eq_comp, hP', map_zero]

@[simp, grind =]
theorem mem_polytopeAnnIdeal_iff {n N : ℕ} (T : SimplePolytopeType n N)
    {P : MvPolynomial (Fin N) ℝ} :
    P ∈ (polytopeAnnIdeal T) ↔ polyDiffOp P (volumePoly T) = 0 := by rfl

/-- `T.polytopeAnnIdeal` is a homogeneous ideal with respect to the total-degree grading. -/
theorem isHomogeneous_polytopeAnnIdeal {n N : ℕ} (T : SimplePolytopeType n N) :
    (polytopeAnnIdeal T).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin N) ℝ) := by
  intro k P hP
  have hdec : ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin N) ℝ) P k :
      MvPolynomial (Fin N) ℝ)) = MvPolynomial.homogeneousComponent k P :=
    MvPolynomial.decomposition.decompose'_apply P k
  rw [hdec, mem_polytopeAnnIdeal_iff]
  by_cases hkn : k ≤ n
  · ext α
    rw [AddMonoidAlgebra.coeff_zero, zero_apply]
    by_cases hdeg : α.degree = n - k
    · by_cases hk_range : k ∈ Finset.range (P.totalDegree + 1)
      · have h0 : (polyDiffOp P (volumePoly T)).coeff α = 0 := by
          rw [(mem_polytopeAnnIdeal_iff T).mp hP, AddMonoidAlgebra.coeff_zero, zero_apply]
        rw [← MvPolynomial.sum_homogeneousComponent P, map_sum, LinearMap.sum_apply,
          MvPolynomial.coeff_sum, Finset.sum_eq_single k] at h0
        · exact h0
        · intro j _ hjk
          by_cases hjn : j ≤ n
          · by_contra hne
            have hαj := degree_eq_of_isHomogeneous
              (isHomogeneous_polyDiffOp (MvPolynomial.homogeneousComponent_isHomogeneous j P)
                (isHomogeneous_volumePoly T) hjn) hne
            omega
          · rw [polyDiffOp_eq_zero_of_lt (MvPolynomial.homogeneousComponent_isHomogeneous j P)
              (isHomogeneous_volumePoly T) (by omega), AddMonoidAlgebra.coeff_zero,
              zero_apply]
        · intro hk; exact absurd hk_range hk
      · have hcomp0 : MvPolynomial.homogeneousComponent k P = 0 :=
          MvPolynomial.homogeneousComponent_eq_zero' k P fun d hd hdk ↦ by
            have hle : d.degree ≤ P.totalDegree := by
              rw [MvPolynomial.totalDegree, Finsupp.degree_apply]
              exact Finset.le_sup (f := fun s : Fin N →₀ ℕ ↦ s.sum fun _ e ↦ e) hd
            simp only [Finset.mem_range, not_lt] at hk_range; omega
        rw [hcomp0, map_zero, LinearMap.zero_apply, AddMonoidAlgebra.coeff_zero, zero_apply]
    · by_contra hne
      exact hdeg (degree_eq_of_isHomogeneous (isHomogeneous_polyDiffOp
        (MvPolynomial.homogeneousComponent_isHomogeneous k P) (isHomogeneous_volumePoly T) hkn) hne)
  · exact polyDiffOp_eq_zero_of_lt (MvPolynomial.homogeneousComponent_isHomogeneous k P)
      (isHomogeneous_volumePoly T) (by omega)

/-- Every linear translation form `∑ i, ⟪v, T.normals i⟫ • X i` lies in `T.polytopeAnnIdeal`. -/
theorem translationForm_mem_polytopeAnnIdeal {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (hne : T.cone.Nonempty) (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin N, ⟪v, T.normals i⟫ • MvPolynomial.X i ∈ (polytopeAnnIdeal T) := by
  rw [mem_polytopeAnnIdeal_iff, map_sum, LinearMap.sum_apply]
  have heq : ∑ i : Fin N, (polyDiffOp (⟪v, T.normals i⟫ • MvPolynomial.X i)) (volumePoly T) =
      ∑ i : Fin N, ⟪v, T.normals i⟫ • MvPolynomial.pderiv i (volumePoly T) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, LinearMap.smul_apply, polyDiffOp_X]; rfl
  rw [heq]
  exact (sum_inner_smul_pderiv_volumePoly T) hn hne v

private lemma exists_vertex_of_facetType_vertex {n N : ℕ} (T : SimplePolytopeType n N)
    (hn : 2 ≤ n) (hne : T.cone.Nonempty) (i : Fin N)
    {J : Finset (Fin (T.neighborCount i))} (hJ : J ∈ (T.facetType hn i).vertices) :
    ∃ I ∈ T.vertices, i ∈ I ∧ ∀ k ∈ J, T.neighborIdx i k ∈ I := by
  obtain ⟨h, hh⟩ := hne
  let y := (T.facetType hn i).vertexPoint J (T.facetHeightMap hn i h)
  have hy_mem := (T.facetType hn i).vertexPoint_mem_halfspacePolytope
    (T.facetHeightMap_mem_cone hn i hh) hJ
  let x := T.facetEmbed hn i h y
  have hx_facet : x ∈ facetSet T.normals h i := by
    rw [← T.facetEmbed_image_halfspacePolytope hn i hh]; exact ⟨y, hy_mem, rfl⟩
  have hx_hull : x ∈ convexHull ℝ ((fun I ↦ T.vertexPoint I h) ''
      (T.vertices : Set (Finset (Fin N)))) := by rw [← hh.2.1]; exact hx_facet.1
  rw [← Finset.coe_image, Finset.convexHull_eq] at hx_hull
  obtain ⟨w, hw0, hw1, hcm⟩ := hx_hull
  have hex : ∃ z ∈ T.vertices.image (fun I ↦ T.vertexPoint I h), w z ≠ 0 := by
    by_contra hall; push Not at hall; have h0 := Finset.sum_eq_zero hall; linarith
  obtain ⟨z, hz_mem, hwz⟩ := hex
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hz_mem
  refine ⟨I, hI,
    T.mem_vertex_of_centerMass_tight hh hw0 hw1 hI hwz (by rw [hcm]; exact hx_facet.2),
    fun k hk ↦ ?_⟩
  have hinner_k : ⟪x, T.normals (T.neighborIdx i k)⟫ = h (T.neighborIdx i k) := by
    have hdiff := T.inner_facetEmbed_neighborIdx hn i h y k
    rw [(T.facetType hn i).inner_vertexPoint_eq hJ (T.facetHeightMap hn i h) hk,
      sub_self, mul_zero] at hdiff
    linarith
  exact T.mem_vertex_of_centerMass_tight hh hw0 hw1 hI hwz (by rw [hcm]; exact hinner_k)

private lemma pderiv_aeval_facetHeightMap {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (i j : Fin N) (hji : j ≠ i) (Q : MvPolynomial (Fin (T.neighborCount i)) ℝ) :
    MvPolynomial.pderiv j
        (MvPolynomial.aeval (fun k ↦ linearFormOfLM (T.facetHeightMap hn i) k) Q) =
      if hj : j ∈ T.neighborFinset i then
        let k := (T.neighborEquiv i).symm ⟨j, hj⟩
        (T.facetNormalScale i k)⁻¹ •
          MvPolynomial.aeval (fun m ↦ linearFormOfLM (T.facetHeightMap hn i) m)
            (MvPolynomial.pderiv k Q)
      else 0 := by
  rw [pderiv_aeval]
  have hp : ∀ k : Fin (T.neighborCount i),
      MvPolynomial.pderiv j (linearFormOfLM (T.facetHeightMap hn i) k) =
        if T.neighborIdx i k = j then MvPolynomial.C (T.facetNormalScale i k)⁻¹ else 0 :=
    fun k ↦ by
      rw [pderiv_linearFormOfLM, facetHeightMap_apply, Pi.single_eq_of_ne hji.symm, zero_mul,
        sub_zero]
      by_cases hkj : T.neighborIdx i k = j <;> simp [hkj]
  simp_rw [hp]
  split_ifs with hj
  · let k₀ := (T.neighborEquiv i).symm ⟨j, hj⟩
    rw [Finset.sum_eq_single k₀]
    · have hk₀ : T.neighborIdx i k₀ = j := T.neighborIdx_symm_apply i ⟨j, hj⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk₀ h), ← MvPolynomial.smul_eq_C_mul]
    · intro k _ hkk₀
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (T.neighborIdx_injective i
        (h.trans (T.neighborIdx_symm_apply i ⟨j, hj⟩).symm)) hkk₀), zero_mul]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : T.neighborIdx i k ≠ j := fun h ↦ hj (h ▸ T.neighborIdx_mem i k)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]

/-- Stanley--Reisner non-face relations in `T.polytopeAnnIdeal`: if a facet index subset `S` is
not contained in any vertex of `T`, then `∏ i ∈ S, X i ∈ T.polytopeAnnIdeal`. -/
theorem prod_X_mem_polytopeAnnIdeal_of_not_face :
    ∀ {n N : ℕ} (T : SimplePolytopeType n N), 1 ≤ n → T.cone.Nonempty →
      ∀ {S : Finset (Fin N)}, (¬ ∃ I ∈ T.vertices, S ⊆ I) →
        ∏ i ∈ S, MvPolynomial.X i ∈ (polytopeAnnIdeal T)
  | 0, _, _, hn, _, _, _ => by omega
  | 1, _, T, _, _, S, hS => by
    rw [mem_polytopeAnnIdeal_iff]
    have hcard : 2 ≤ S.card := by
      by_contra hlt; push Not at hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
      · obtain ⟨I, hI⟩ := T.vertices_nonempty
        exact hS ⟨I, hI, by simp [Finset.card_eq_zero.mp h0]⟩
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        obtain ⟨I, hI, hiI⟩ := T.incident_facet i
        exact hS ⟨I, hI, Finset.singleton_subset_iff.mpr hiI⟩
    have hhom_prod : (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial _ ℝ)).IsHomogeneous S.card := by
      simpa using MvPolynomial.IsHomogeneous.prod S (fun i ↦ MvPolynomial.X i) (fun _ ↦ 1)
        (fun i _ ↦ MvPolynomial.isHomogeneous_X ℝ i)
    exact polyDiffOp_eq_zero_of_lt hhom_prod (isHomogeneous_volumePoly T) (by omega)
  | m + 2, N, T, _, hne, S, hS => by
    classical
    have hn : 2 ≤ m + 2 := Nat.le_add_left 2 m
    rw [mem_polytopeAnnIdeal_iff]
    have hSne : S.Nonempty := by
      by_contra hempty
      obtain ⟨I, hI⟩ := T.vertices_nonempty
      exact hS ⟨I, hI, by simp [Finset.not_nonempty_iff_eq_empty.mp hempty]⟩
    obtain ⟨i, hiS⟩ := hSne
    let S' := S.erase i
    have hprod_split : ∏ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin N) ℝ) =
        (∏ j ∈ S', MvPolynomial.X j) * MvPolynomial.X i := by
      rw [mul_comm, ← Finset.mul_prod_erase S _ hiS]
    rw [hprod_split, map_mul, mul_apply_eq_comp, polyDiffOp_X]
    change polyDiffOp (∏ j ∈ S', MvPolynomial.X j) (MvPolynomial.pderiv i (volumePoly T)) = 0
    rw [(pderiv_volumePoly T) hn hne i]
    by_cases hnb : ∀ j ∈ S', j ∈ T.neighborFinset i
    · have hpull : ∀ (A : Finset (Fin N)) (hA_ne : ∀ j ∈ A, j ≠ i)
          (hA_nb : ∀ j ∈ A, j ∈ T.neighborFinset i)
          (Q : MvPolynomial (Fin (T.neighborCount i)) ℝ),
          ∃ c : ℝ,
            polyDiffOp (∏ j ∈ A, MvPolynomial.X j)
              (MvPolynomial.aeval (fun k ↦ linearFormOfLM (T.facetHeightMap hn i) k) Q) =
              c • MvPolynomial.aeval (fun k ↦ linearFormOfLM (T.facetHeightMap hn i) k)
                (polyDiffOp (∏ j ∈ A.attach,
                  MvPolynomial.X ((T.neighborEquiv i).symm ⟨j.val, hA_nb j.val j.property⟩)) Q) :=
                      by
        intro A; induction A using Finset.induction with
        | empty => intro _ _ Q; exact ⟨1, by simp⟩
        | @insert j A hjA ih =>
          intro hA_ne hA_nb Q
          have hji : j ≠ i := hA_ne j (Finset.mem_insert_self j A)
          have hj_nb : j ∈ T.neighborFinset i := hA_nb j (Finset.mem_insert_self j A)
          let k₀ := (T.neighborEquiv i).symm ⟨j, hj_nb⟩
          have hA_nb' : ∀ a ∈ A, a ∈ T.neighborFinset i := fun a ha ↦
            hA_nb a (Finset.mem_insert_of_mem ha)
          obtain ⟨c, hc⟩ := ih (fun a ha ↦ hA_ne a (Finset.mem_insert_of_mem ha)) hA_nb'
            (MvPolynomial.pderiv k₀ Q)
          refine ⟨(T.facetNormalScale i k₀)⁻¹ * c, ?_⟩
          rw [Finset.prod_insert hjA, mul_comm, map_mul, mul_apply_eq_comp, polyDiffOp_X]
          change polyDiffOp (∏ a ∈ A, MvPolynomial.X a)
            (MvPolynomial.pderiv j
              (MvPolynomial.aeval (fun k ↦ linearFormOfLM (T.facetHeightMap hn i) k) Q)) = _
          rw [pderiv_aeval_facetHeightMap T hn i j hji Q]
          simp only [hj_nb, ↓reduceDIte]
          rw [map_smul, hc, smul_smul]
          congr 2
          let g : Fin N → MvPolynomial (Fin (T.neighborCount i)) ℝ := fun a ↦
            if ha : a ∈ T.neighborFinset i then MvPolynomial.X ((T.neighborEquiv i).symm ⟨a, ha⟩)
            else 1
          have hattach : ∀ (B : Finset (Fin N)) (hB : ∀ a ∈ B, a ∈ T.neighborFinset i),
              (∏ x ∈ B.attach, (MvPolynomial.X
                  ((T.neighborEquiv i).symm ⟨x.val, hB x.val x.property⟩) :
                MvPolynomial (Fin (T.neighborCount i)) ℝ)) = ∏ a ∈ B, g a := fun B hB ↦ by
            rw [← Finset.prod_attach B g]
            exact Finset.prod_congr rfl fun x _ ↦ by simp [g, hB x.val x.property]
          have hprod_eq :
              (∏ x ∈ (insert j A).attach,
                (MvPolynomial.X ((T.neighborEquiv i).symm ⟨x.val, hA_nb x.val x.property⟩) :
                  MvPolynomial (Fin (T.neighborCount i)) ℝ)) =
              (∏ x ∈ A.attach, MvPolynomial.X
                  ((T.neighborEquiv i).symm ⟨x.val, hA_nb' x.val x.property⟩)) *
                MvPolynomial.X k₀ := by
            rw [hattach _ hA_nb, hattach _ hA_nb', Finset.prod_insert hjA, mul_comm]
            simp [g, hj_nb, k₀]
          rw [hprod_eq, map_mul, mul_apply_eq_comp, polyDiffOp_X]; rfl
      obtain ⟨c, hc⟩ := hpull S' (fun j hj ↦ (Finset.mem_erase.mp hj).1) hnb
        (volumePoly (T.facetType hn i))
      rw [hc]
      let K : Finset (Fin (T.neighborCount i)) :=
        S'.attach.image (fun j ↦ (T.neighborEquiv i).symm ⟨j.val, hnb j.val j.property⟩)
      have hK_prod :
          (∏ j ∈ S'.attach,
            (MvPolynomial.X ((T.neighborEquiv i).symm ⟨j.val, hnb j.val j.property⟩) :
              MvPolynomial (Fin (T.neighborCount i)) ℝ)) = ∏ k ∈ K, MvPolynomial.X k := by
        symm
        refine Finset.prod_image fun a _ b _ hab ↦ Subtype.ext ?_
        simpa only [neighborIdx_symm_apply] using congrArg (fun k ↦ T.neighborIdx i k) hab
      rw [hK_prod]
      have hfac_hne : (T.facetType hn i).cone.Nonempty := by
        obtain ⟨h, hh⟩ := hne; exact ⟨T.facetHeightMap hn i h, T.facetHeightMap_mem_cone hn i hh⟩
      have hK_not_face : ¬ ∃ J ∈ (T.facetType hn i).vertices, K ⊆ J := by
        rintro ⟨J, hJ, hKJ⟩
        obtain ⟨I, hI, hiI, hJI⟩ := exists_vertex_of_facetType_vertex T hn hne i hJ
        refine hS ⟨I, hI, fun j hjS ↦ ?_⟩
        by_cases hji : j = i
        · exact hji ▸ hiI
        · have hjS' : j ∈ S' := Finset.mem_erase.mpr ⟨hji, hjS⟩
          have hkK : (T.neighborEquiv i).symm ⟨j, hnb j hjS'⟩ ∈ K :=
            Finset.mem_image_of_mem _ (Finset.mem_attach S' ⟨j, hjS'⟩)
          simpa [neighborIdx_symm_apply] using hJI _ (hKJ hkK)
      have hrec := prod_X_mem_polytopeAnnIdeal_of_not_face (T.facetType hn i) (by omega)
        hfac_hne hK_not_face
      rw [mem_polytopeAnnIdeal_iff] at hrec
      rw [hrec, map_zero, smul_zero]
    · push Not at hnb
      obtain ⟨j, hjS', hj_not_nb⟩ := hnb
      have hsplit : ∏ a ∈ S', (MvPolynomial.X a : MvPolynomial (Fin N) ℝ) =
          (∏ a ∈ S'.erase j, MvPolynomial.X a) * MvPolynomial.X j := by
        rw [mul_comm, ← Finset.mul_prod_erase S' _ hjS']
      rw [hsplit, map_mul, mul_apply_eq_comp, polyDiffOp_X]
      change polyDiffOp (∏ a ∈ S'.erase j, MvPolynomial.X a)
        (MvPolynomial.pderiv j
          (MvPolynomial.aeval (fun k ↦ linearFormOfLM (T.facetHeightMap hn i) k)
            (volumePoly (T.facetType hn i)))) = 0
      rw [pderiv_aeval_facetHeightMap T hn i j (Finset.mem_erase.mp hjS').1]
      simp only [hj_not_nb, ↓reduceDIte, map_zero]

/-! ### Poincaré duality and Dehn--Sommerville symmetry -/

section PoincareDuality

/-- The degree-`k` homogeneous piece of `ℝ[X_0, ..., X_m] / I` as an `ℝ`-vector space. -/
abbrev homogeneousQuotient (m : ℕ) (I : Ideal (MvPolynomial (Fin (m + 1)) ℝ)) (k : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ k ⧸
    (I.restrictScalars ℝ).comap (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ k).subtype

private lemma finiteDimensional_homogeneousSubmodule (m k : ℕ) :
    Module.Finite ℝ (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ k) := by
  let S : Finset (Fin (m + 1) →₀ ℕ) :=
    (Finset.univ : Finset (Fin (m + 1) → Fin (k + 1))).image
      (fun f ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (f i).val))
  let F : Finset (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ k) :=
    (S.filter (fun e ↦ e.degree = k)).attach.image fun ⟨e, he⟩ ↦
      ⟨MvPolynomial.monomial e 1, MvPolynomial.isHomogeneous_monomial 1 (Finset.mem_filter.mp he).2⟩
  refine Module.Finite.of_fg ((Submodule.fg_top _).mp ⟨F, eq_top_iff.mpr fun ⟨P, hP⟩ _ ↦ ?_⟩)
  have hP_sum : (⟨P, hP⟩ : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ k) =
      ∑ e ∈ P.support.attach,
        P.coeff e.val • (⟨MvPolynomial.monomial e.val 1,
          MvPolynomial.isHomogeneous_monomial 1
            (degree_eq_of_isHomogeneous hP (MvPolynomial.mem_support_iff.mp e.property))⟩ :
            MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ k) := by
    apply Subtype.ext; rw [Submodule.coe_sum]
    simp only [SetLike.val_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    conv_lhs => rw [P.as_sum]
    exact (Finset.sum_attach P.support (fun e ↦ MvPolynomial.monomial e (P.coeff e))).symm
  rw [hP_sum]
  refine Submodule.sum_mem _ fun ⟨e, he⟩ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have he_deg := degree_eq_of_isHomogeneous hP (MvPolynomial.mem_support_iff.mp he)
  have he_le : ∀ i : Fin (m + 1), e i < k + 1 := fun i ↦ by
    have hle : e i ≤ e.degree := by
      rw [Finsupp.degree_apply]
      by_cases hi : i ∈ e.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      · simp [Finsupp.notMem_support_iff.mp hi]
    omega
  have heS : e ∈ S.filter (fun d ↦ d.degree = k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨fun i ↦ ⟨e i, he_le i⟩, Finset.mem_univ _, by ext i; simp⟩, he_deg⟩
  exact Finset.mem_image.mpr ⟨⟨e, heS⟩, Finset.mem_attach _ _, rfl⟩

private lemma finiteDimensional_homogeneousQuotient (m : ℕ)
    (I : Ideal (MvPolynomial (Fin (m + 1)) ℝ)) (k : ℕ) :
    Module.Finite ℝ (homogeneousQuotient m I k) := by
  have := finiteDimensional_homogeneousSubmodule m k
  exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)

private noncomputable def quotLinearEquivOfKer {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {N : Submodule ℝ V} (φ : V →ₗ[ℝ] W) (hker : LinearMap.ker φ = N)
    (hsurj : Function.Surjective φ) : (V ⧸ N) ≃ₗ[ℝ] W :=
  (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearEquiv.ofBijective (Submodule.liftQ _ φ le_rfl)
      ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
        fun w ↦ let ⟨v, hv⟩ := hsurj w; ⟨Submodule.Quotient.mk v, hv⟩⟩)

/-- The degree-`n` Poincaré duality bilinear pairing
`A^k(T) →ₗ[ℝ] A^{n - k}(T) →ₗ[ℝ] ℝ` given by
`([P], [Q]) ↦ constantCoeff (polyDiffOp (P * Q) T.volumePoly)`. -/
noncomputable def polytopePairing {n m : ℕ} (T : SimplePolytopeType n (m + 1)) (k : ℕ) :
    homogeneousQuotient m (polytopeAnnIdeal T) k →ₗ[ℝ]
      homogeneousQuotient m (polytopeAnnIdeal T) (n - k) →ₗ[ℝ] ℝ := by
  let raw : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ k →ₗ[ℝ]
      MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ (n - k) →ₗ[ℝ] ℝ :=
    { toFun := fun P ↦
        { toFun := fun Q ↦ MvPolynomial.constantCoeff (polyDiffOp (P.val * Q.val) (volumePoly T))
          map_add' := fun Q₁ Q₂ ↦ by simp [mul_add]
          map_smul' := fun c Q ↦ by simp }
      map_add' := fun P₁ P₂ ↦ by ext Q; simp [add_mul]
      map_smul' := fun c P ↦ by ext Q; simp }
  let liftR : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ k →ₗ[ℝ]
      homogeneousQuotient m (polytopeAnnIdeal T) (n - k) →ₗ[ℝ] ℝ :=
    { toFun := fun P ↦
        Submodule.liftQ _ (raw P) fun Q hQ ↦ by
          change MvPolynomial.constantCoeff (polyDiffOp (P.val * Q.val) (volumePoly T)) = 0
          have hQ0 : polyDiffOp Q.val (volumePoly T) = 0 := hQ
          rw [map_mul, mul_apply_eq_comp, hQ0, map_zero, map_zero]
      map_add' := fun P₁ P₂ ↦ LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun Q ↦ by
        change raw (P₁ + P₂) Q = raw P₁ Q + raw P₂ Q
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun c P ↦ LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun Q ↦ by
        change raw (c • P) Q = c * raw P Q
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul] }
  exact Submodule.liftQ _ liftR fun P hP ↦ LinearMap.ext fun y ↦
    Submodule.Quotient.induction_on _ y fun Q ↦ by
      change MvPolynomial.constantCoeff (polyDiffOp (P.val * Q.val) (volumePoly T)) = 0
      have hP0 : polyDiffOp P.val (volumePoly T) = 0 := hP
      rw [mul_comm, map_mul, mul_apply_eq_comp, hP0, map_zero, map_zero]

@[simp, grind =]
theorem polytopePairing_apply {n m : ℕ} (T : SimplePolytopeType n (m + 1)) (k : ℕ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ k)
    (Q : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ (n - k)) :
    (polytopePairing T) k (Submodule.Quotient.mk P) (Submodule.Quotient.mk Q) =
      MvPolynomial.constantCoeff (polyDiffOp (P.val * Q.val) (volumePoly T)) := by rfl

/-- Left nondegeneracy of `T.polytopePairing k` for `k ≤ n`. -/
theorem polytopePairing_injective_left {n m k : ℕ} (T : SimplePolytopeType n (m + 1))
    (hk : k ≤ n) : Function.Injective ((polytopePairing T) k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Submodule.Quotient.mk_eq_zero]
  change polyDiffOp P.val (volumePoly T) = 0
  let R : MvPolynomial (Fin (m + 1)) ℝ := polyDiffOp P.val (volumePoly T)
  have hR_hom : R.IsHomogeneous (n - k) :=
    isHomogeneous_polyDiffOp P.property (isHomogeneous_volumePoly T) hk
  have h0 : (polytopePairing T) k (Submodule.Quotient.mk P) (Submodule.Quotient.mk ⟨R, hR_hom⟩) =
    0 :=
    by rw [hx]; rfl
  rw [polytopePairing_apply, mul_comm, map_mul, mul_apply_eq_comp] at h0
  exact constantCoeff_polyDiffOp_self_eq_zero_iff.mp h0

/-- Right nondegeneracy of `T.polytopePairing k` for `k ≤ n`. -/
theorem polytopePairing_injective_right {n m k : ℕ} (T : SimplePolytopeType n (m + 1))
    (hk : k ≤ n) (y : homogeneousQuotient m (polytopeAnnIdeal T) (n - k))
    (hy : ∀ x, (polytopePairing T) k x y = 0) : y = 0 := by
  obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Submodule.Quotient.mk_eq_zero]
  change polyDiffOp Q.val (volumePoly T) = 0
  let R : MvPolynomial (Fin (m + 1)) ℝ := polyDiffOp Q.val (volumePoly T)
  have hR_hom : R.IsHomogeneous k := by
    have h := isHomogeneous_polyDiffOp Q.property (isHomogeneous_volumePoly T) (Nat.sub_le n k)
    rwa [Nat.sub_sub_self hk] at h
  have h0 := hy (Submodule.Quotient.mk ⟨R, hR_hom⟩)
  rw [polytopePairing_apply, map_mul, mul_apply_eq_comp] at h0
  exact constantCoeff_polyDiffOp_self_eq_zero_iff.mp h0

/-- **Poincaré Duality / Dehn--Sommerville Symmetry** for McMullen's polytope algebra:
for all `k ≤ n`, `H(A^*(T), k) = H(A^*(T), n - k)`. -/
theorem hilbertFun_polytopeAnnIdeal_symm {n m k : ℕ} (T : SimplePolytopeType n (m + 1))
    (hk : k ≤ n) :
    MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) k =
      MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) (n - k) := by
  have hle : ∀ j ≤ n,
      MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) j ≤
        MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) (n - j) := fun j hj ↦ by
    have := finiteDimensional_homogeneousQuotient m (polytopeAnnIdeal T) j
    have := finiteDimensional_homogeneousQuotient m (polytopeAnnIdeal T) (n - j)
    have h1 : Module.finrank ℝ (homogeneousQuotient m (polytopeAnnIdeal T) j) ≤
        Module.finrank ℝ (Module.Dual ℝ (homogeneousQuotient m (polytopeAnnIdeal T) (n - j))) :=
      LinearMap.finrank_le_finrank_of_injective ((polytopePairing_injective_left T) hj)
    rwa [Subspace.dual_finrank_eq] at h1
  exact le_antisymm (hle k hk) (by simpa [Nat.sub_sub_self hk] using hle (n - k) (Nat.sub_le n k))

/-- Above dimension `n`, the Hilbert function of McMullen's polytope algebra vanishes. -/
theorem hilbertFun_polytopeAnnIdeal_eq_zero_of_gt {n m k : ℕ} (T : SimplePolytopeType n (m + 1))
    (hkn : n < k) : MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) k = 0 := by
  have htop : ((polytopeAnnIdeal T).restrictScalars ℝ).comap
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ k).subtype = ⊤ :=
    eq_top_iff.mpr fun ⟨_, hP⟩ _ ↦ polyDiffOp_eq_zero_of_lt hP (isHomogeneous_volumePoly T) hkn
  have : Subsingleton (homogeneousQuotient m (polytopeAnnIdeal T) k) := ⟨fun x y ↦ by
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Submodule.Quotient.eq, htop]; trivial⟩
  exact Module.finrank_zero_of_subsingleton

private noncomputable def constantCoeffDegZeroLM (m : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ 0 →ₗ[ℝ] ℝ where
  toFun P := MvPolynomial.constantCoeff P.val
  map_add' P Q := map_add MvPolynomial.constantCoeff P.val Q.val
  map_smul' c P := by simp [MvPolynomial.smul_eq_C_mul]

/-- Whenever `T.volumePoly ≠ 0`, the degree-`0` piece of McMullen's polytope algebra is
`1`-dimensional. -/
theorem hilbertFun_polytopeAnnIdeal_zero_eq_one {n m : ℕ} (T : SimplePolytopeType n (m + 1))
    (hne : (volumePoly T) ≠ 0) : MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) 0 = 1 := by
  have hker : LinearMap.ker (constantCoeffDegZeroLM m) =
      ((polytopeAnnIdeal T).restrictScalars ℝ).comap
        (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ 0).subtype := by
    ext ⟨P, hP⟩
    have hPC := hP.eq_C_constantCoeff
    simp only [constantCoeffDegZeroLM, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.coe_subtype,
      mem_polytopeAnnIdeal_iff]
    conv_rhs => rw [hPC, polyDiffOp_C, LinearMap.smul_apply]
    change MvPolynomial.constantCoeff P = 0 ↔ MvPolynomial.constantCoeff P • (volumePoly T) = 0
    exact (smul_eq_zero_iff_left hne).symm
  have hsurj : Function.Surjective (constantCoeffDegZeroLM m) := fun r ↦
    ⟨⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩, by simp [constantCoeffDegZeroLM]⟩
  let e := quotLinearEquivOfKer (constantCoeffDegZeroLM m) hker hsurj
  change Module.finrank ℝ (homogeneousQuotient m (polytopeAnnIdeal T) 0) = 1
  rw [e.finrank_eq, Module.finrank_self]

/-- Whenever `T.volumePoly ≠ 0`, the top degree-`n` piece of McMullen's polytope algebra is
`1`-dimensional by Poincaré duality. -/
theorem hilbertFun_polytopeAnnIdeal_top_eq_one {n m : ℕ} (T : SimplePolytopeType n (m + 1))
    (hne : (volumePoly T) ≠ 0) : MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) n = 1 := by
  rw [(hilbertFun_polytopeAnnIdeal_symm T) le_rfl, Nat.sub_self]
  exact (hilbertFun_polytopeAnnIdeal_zero_eq_one T) hne

end PoincareDuality

/-! ### Reduced polytope algebra and Macaulay upper bound -/

section ReducedPolytopeAlgebra

/-- The linear form `∑ i, h i • X i` associated with a support vector `h : Fin (m + 1) → ℝ`. -/
@[expose] noncomputable def supportLinearForm {m : ℕ} (h : Fin (m + 1) → ℝ) :
    MvPolynomial (Fin (m + 1)) ℝ :=
  ∑ i : Fin (m + 1), h i • MvPolynomial.X i

theorem supportLinearForm_def {m : ℕ} (h : Fin (m + 1) → ℝ) :
    supportLinearForm h = ∑ i : Fin (m + 1), h i • MvPolynomial.X i := rfl

theorem isHomogeneous_supportLinearForm {m : ℕ} (h : Fin (m + 1) → ℝ) :
    (supportLinearForm h).IsHomogeneous 1 := by
  rw [supportLinearForm_def]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦
    isHomogeneous_smul (h i) (MvPolynomial.isHomogeneous_X ℝ i)

/-- The ideal `T.polytopeAnnIdeal ⊔ Ideal.span {∑ i, h i • X i}` defining the reduced polytope
algebra `A^*(T) / (L_h)`. -/
@[expose] noncomputable def reducedPolytopeIdeal {n m : ℕ} (T : SimplePolytopeType n (m + 1))
    (h : Fin (m + 1) → ℝ) : Ideal (MvPolynomial (Fin (m + 1)) ℝ) :=
  (polytopeAnnIdeal T) ⊔ Ideal.span {supportLinearForm h}

theorem reducedPolytopeIdeal_def {n m : ℕ} (T : SimplePolytopeType n (m + 1))
    (h : Fin (m + 1) → ℝ) :
    (reducedPolytopeIdeal T) h = (polytopeAnnIdeal T) ⊔ Ideal.span {supportLinearForm h} := rfl

/-- `T.reducedPolytopeIdeal h` is a homogeneous ideal. -/
theorem isHomogeneous_reducedPolytopeIdeal {n m : ℕ} (T : SimplePolytopeType n (m + 1))
    (h : Fin (m + 1) → ℝ) :
    ((reducedPolytopeIdeal T) h).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (m +
      1)) ℝ) :=
  (isHomogeneous_polytopeAnnIdeal T).sup <|
    Ideal.homogeneous_span _ _ fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]; exact ⟨1, isHomogeneous_supportLinearForm h⟩

/-- **Macaulay Upper Bound** on the Hilbert function of the reduced polytope algebra
`A^*(T) / (L_h)`: for all `1 ≤ k`, `H(I_L, k + 1) ≤ H(I_L, k)^{⟨k⟩}`. -/
theorem hilbertFun_reducedPolytopeIdeal_add_one_le_macaulayUpper {n m k : ℕ}
    (T : SimplePolytopeType n (m + 1)) (h : Fin (m + 1) → ℝ) (hk : 1 ≤ k) :
    MvPolynomial.hilbertFun ℝ m ((reducedPolytopeIdeal T) h) (k + 1) ≤
      Nat.macaulayUpper k (MvPolynomial.hilbertFun ℝ m ((reducedPolytopeIdeal T) h) k) :=
  MvPolynomial.hilbertFun_add_one_le_macaulayUpper ℝ m ((reducedPolytopeIdeal T) h)
    ((isHomogeneous_reducedPolytopeIdeal T) h) hk

/-- Multiplication by the linear form `supportLinearForm h` from degree `k` to degree `k + 1` on
the polytope algebra `A^*(T)`. -/
noncomputable def lefschetzMulMap {n m : ℕ} (T : SimplePolytopeType n (m + 1))
    (h : Fin (m + 1) → ℝ) (k : ℕ) :
    homogeneousQuotient m (polytopeAnnIdeal T) k →ₗ[ℝ]
      homogeneousQuotient m (polytopeAnnIdeal T) (k + 1) := by
  let L := supportLinearForm h
  have hL : L.IsHomogeneous 1 := isHomogeneous_supportLinearForm h
  let raw : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ k →ₗ[ℝ]
      homogeneousQuotient m (polytopeAnnIdeal T) (k + 1) :=
    { toFun := fun P ↦
        Submodule.Quotient.mk ⟨L * P.val, by simpa [Nat.add_comm] using hL.mul P.property⟩
      map_add' := fun P₁ P₂ ↦ by
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; simp [mul_add]
      map_smul' := fun c P ↦ by
        rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext; simp }
  refine Submodule.liftQ _ raw fun P hP ↦ ?_
  change Submodule.Quotient.mk
    (⟨L * P.val, by simpa [Nat.add_comm] using hL.mul P.property⟩ :
      MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ (k + 1)) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact Ideal.mul_mem_left (polytopeAnnIdeal T) L hP

@[simp, grind =]
theorem lefschetzMulMap_apply {n m : ℕ} (T : SimplePolytopeType n (m + 1))
    (h : Fin (m + 1) → ℝ) (k : ℕ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ k) :
    (lefschetzMulMap T) h k (Submodule.Quotient.mk P) =
      Submodule.Quotient.mk ⟨supportLinearForm h * P.val,
        by simpa [Nat.add_comm] using (isHomogeneous_supportLinearForm h).mul P.property⟩ := by rfl

/-- Under Lefschetz injectivity of `T.lefschetzMulMap h k`, the degree-`(k + 1)` Hilbert function
of the reduced polytope algebra equals the first difference `H(k + 1) - H(k)`. -/
theorem hilbertFun_reducedPolytopeIdeal_eq_sub_of_injective {n m k : ℕ}
    (T : SimplePolytopeType n (m + 1)) (h : Fin (m + 1) → ℝ)
    (hinj : Function.Injective ((lefschetzMulMap T) h k)) :
    MvPolynomial.hilbertFun ℝ m ((reducedPolytopeIdeal T) h) (k + 1) =
      MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) (k + 1) -
        MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) k := by
  let L := supportLinearForm h
  have hL : L.IsHomogeneous 1 := isHomogeneous_supportLinearForm h
  let H1 := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ (k + 1)
  let I1 := ((polytopeAnnIdeal T).restrictScalars ℝ).comap H1.subtype
  let J1 := (((reducedPolytopeIdeal T) h).restrictScalars ℝ).comap H1.subtype
  let qmap : homogeneousQuotient m (polytopeAnnIdeal T) (k + 1) →ₗ[ℝ]
      homogeneousQuotient m ((reducedPolytopeIdeal T) h) (k + 1) :=
    Submodule.mapQ I1 J1 LinearMap.id fun _ hP ↦ Ideal.mem_sup_left hP
  have hqmap_surj : Function.Surjective qmap := fun y ↦ by
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ y; exact ⟨Submodule.Quotient.mk P, rfl⟩
  have hker_eq : LinearMap.ker qmap = LinearMap.range ((lefschetzMulMap T) h k) := by
    ext x
    obtain ⟨F, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    change Submodule.Quotient.mk F =
      (0 : homogeneousQuotient m ((reducedPolytopeIdeal T) h) (k + 1))
      ↔ ∃ y, (lefschetzMulMap T) h k y = Submodule.Quotient.mk F
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hF
      obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.mp hF
      obtain ⟨C, rfl⟩ := Ideal.mem_span_singleton.mp hB
      change A + L * C = F.val at hAB
      have hcomp_A := MvPolynomial.homogeneousComponent_mem_of_mem
        (isHomogeneous_polytopeAnnIdeal T) hA (k + 1)
      have hcomp_LC : MvPolynomial.homogeneousComponent (k + 1) (L * C) =
          L * MvPolynomial.homogeneousComponent k C := by
        rw [mul_comm, hL.homogeneousComponent_mul_right C (k + 1),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_left 1 k) h), Nat.add_sub_cancel,
          mul_comm]
      have hF_eq : F.val = MvPolynomial.homogeneousComponent (k + 1) A +
          L * MvPolynomial.homogeneousComponent k C := by
        rw [← MvPolynomial.homogeneousComponent_eq_self F.property, ← hAB, map_add, hcomp_LC]
      refine ⟨Submodule.Quotient.mk ⟨MvPolynomial.homogeneousComponent k C,
        MvPolynomial.homogeneousComponent_isHomogeneous k C⟩, ?_⟩
      rw [lefschetzMulMap_apply, Submodule.Quotient.eq]
      change L * MvPolynomial.homogeneousComponent k C - F.val ∈ (polytopeAnnIdeal T)
      rw [show L * MvPolynomial.homogeneousComponent k C - F.val =
        -MvPolynomial.homogeneousComponent (k + 1) A by rw [hF_eq]; ring]
      exact Submodule.neg_mem _ hcomp_A
    · rintro ⟨y, hy⟩
      obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [lefschetzMulMap_apply, Submodule.Quotient.eq] at hy
      have hsub : L * P.val - F.val ∈ (polytopeAnnIdeal T) := hy
      change F.val ∈ (polytopeAnnIdeal T) ⊔ Ideal.span {L}
      rw [show F.val = L * P.val - (L * P.val - F.val) by ring]
      exact Submodule.sub_mem _
        (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨P.val, rfl⟩)) (Ideal.mem_sup_left hsub)
  have := finiteDimensional_homogeneousQuotient m (polytopeAnnIdeal T) k
  have := finiteDimensional_homogeneousQuotient m (polytopeAnnIdeal T) (k + 1)
  have := finiteDimensional_homogeneousQuotient m ((reducedPolytopeIdeal T) h) (k + 1)
  have hrn := LinearMap.finrank_range_add_finrank_ker qmap
  rw [LinearMap.range_eq_top.mpr hqmap_surj, finrank_top, hker_eq,
    LinearMap.finrank_range_of_inj hinj] at hrn
  change Module.finrank ℝ (homogeneousQuotient m ((reducedPolytopeIdeal T) h) (k + 1)) =
    Module.finrank ℝ (homogeneousQuotient m (polytopeAnnIdeal T) (k + 1)) -
      Module.finrank ℝ (homogeneousQuotient m (polytopeAnnIdeal T) k)
  omega

end ReducedPolytopeAlgebra

end SimplePolytopeType

/-! ### Explicit non-degenerate witnesses on `squareSimplePolytopeType` -/

section SquareWitness
open SimplePolytopeType

private lemma inner_squareNormals (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    ⟪x, squareSimplePolytopeType.normals i⟫ =
      match i with | 0 => x.ofLp 0 | 1 => -x.ofLp 0 | 2 => x.ofLp 1 | 3 => -x.ofLp 1 := by
  fin_cases i
  · exact (by simp [EuclideanSpace.inner_single_right] : ⟪x, EuclideanSpace.single 0 1⟫ = x.ofLp 0)
  · exact (by simp [inner_neg_right, EuclideanSpace.inner_single_right] :
      ⟪x, -EuclideanSpace.single 0 1⟫ = -x.ofLp 0)
  · exact (by simp [EuclideanSpace.inner_single_right] : ⟪x, EuclideanSpace.single 1 1⟫ = x.ofLp 1)
  · exact (by simp [inner_neg_right, EuclideanSpace.inner_single_right] :
      ⟪x, -EuclideanSpace.single 1 1⟫ = -x.ofLp 1)

/-- Explicit formula for the volume polynomial of `squareSimplePolytopeType`:
`V = (X 0 + X 1) * (X 2 + X 3)`. -/
theorem squareSimplePolytopeType_volumePoly :
    (volumePoly squareSimplePolytopeType) =
      (MvPolynomial.X 0 + MvPolynomial.X 1) * (MvPolynomial.X 2 + MvPolynomial.X 3) := by
  refine mvPolynomial_eq_of_eval_eq_on_open squareSimplePolytopeType.isOpen_cone
    ⟨fun _ ↦ 1, ones_mem_squareSimplePolytopeType_cone⟩ fun h hh ↦ ?_
  rw [(eval_volumePoly_eq_volume_real squareSimplePolytopeType) (le_refl 2) hh]
  simp only [map_mul, map_add, MvPolynomial.eval_X]
  obtain ⟨x₀, hx₀⟩ := squareSimplePolytopeType.nonempty_halfspacePolytope hh
  have h01 : -h 1 ≤ h 0 := by
    have h0 := hx₀ 0; have h1 := hx₀ 1; rw [inner_squareNormals] at h0 h1; linarith
  have h23 : -h 3 ≤ h 2 := by
    have h2 := hx₀ 2; have h3 := hx₀ 3; rw [inner_squareNormals] at h2 h3; linarith
  let box : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Icc (-h 1) (h 0), Set.Icc (-h 3) (h 2)]
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' box =
      halfspacePolytope squareSimplePolytopeType.normals h := by
    ext x
    simp only [Set.mem_preimage, box, Set.mem_univ_pi, mem_halfspacePolytope_iff,
      MeasurableEquiv.toLp_symm_apply]
    refine ⟨fun hx i ↦ ?_, fun hx i ↦ ?_⟩
    · rw [inner_squareNormals]; fin_cases i
      · exact (hx 0).2
      · exact neg_le.mp (hx 0).1
      · exact (hx 1).2
      · exact neg_le.mp (hx 1).1
    · fin_cases i
      · have h0 := hx 0; have h1 := hx 1; rw [inner_squareNormals] at h0 h1
        exact ⟨neg_le.mp h1, h0⟩
      · have h2 := hx 2; have h3 := hx 3; rw [inner_squareNormals] at h2 h3
        exact ⟨neg_le.mp h3, h2⟩
  have hvol_eq : volume (halfspacePolytope squareSimplePolytopeType.normals h) = volume box := by
    rw [← hpre]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc).nullMeasurableSet
  rw [Measure.real_def, hvol_eq]
  change (Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ)) box).toReal = _
  rw [Measure.pi_pi]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr h01),
    ENNReal.toReal_ofReal (sub_nonneg.mpr h23)]
  ring

private lemma pderiv_square_vol (i : Fin 4) :
    MvPolynomial.pderiv i
      ((MvPolynomial.X 0 + MvPolynomial.X 1) * (MvPolynomial.X 2 + MvPolynomial.X 3) :
        MvPolynomial (Fin 4) ℝ) = if i = 0 ∨ i = 1 then MvPolynomial.X 2 + MvPolynomial.X 3
      else MvPolynomial.X 0 + MvPolynomial.X 1 := by
  fin_cases i <;> simp [MvPolynomial.pderiv_X]

/-- Non-face `{0, 1}` vanishes in the polytope algebra of `squareSimplePolytopeType`. -/
theorem squareSimplePolytopeType_nonface_mem_left :
    MvPolynomial.X 0 * MvPolynomial.X 1 ∈ (polytopeAnnIdeal squareSimplePolytopeType) := by
  rw [show (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 4) ℝ) =
    ∏ i ∈ ({0, 1} : Finset (Fin 4)), MvPolynomial.X i by rw [Finset.prod_pair (by decide)]]
  refine (prod_X_mem_polytopeAnnIdeal_of_not_face squareSimplePolytopeType)
    (by omega)
    ⟨fun _ ↦ 1, ones_mem_squareSimplePolytopeType_cone⟩ ?_
  rintro ⟨I, hI, hsub⟩
  change I ∈ ({{0, 2}, {0, 3}, {1, 2}, {1, 3}} : Finset (Finset (Fin 4))) at hI
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl | rfl | rfl <;> exact absurd hsub (by decide)

/-- Non-face `{2, 3}` vanishes in the polytope algebra of `squareSimplePolytopeType`. -/
theorem squareSimplePolytopeType_nonface_mem_right :
    MvPolynomial.X 2 * MvPolynomial.X 3 ∈ (polytopeAnnIdeal squareSimplePolytopeType) := by
  rw [show (MvPolynomial.X 2 * MvPolynomial.X 3 : MvPolynomial (Fin 4) ℝ) =
    ∏ i ∈ ({2, 3} : Finset (Fin 4)), MvPolynomial.X i by rw [Finset.prod_pair (by decide)]]
  refine (prod_X_mem_polytopeAnnIdeal_of_not_face squareSimplePolytopeType)
    (by omega)
    ⟨fun _ ↦ 1, ones_mem_squareSimplePolytopeType_cone⟩ ?_
  rintro ⟨I, hI, hsub⟩
  change I ∈ ({{0, 2}, {0, 3}, {1, 2}, {1, 3}} : Finset (Finset (Fin 4))) at hI
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl | rfl | rfl <;> exact absurd hsub (by decide)

/-- Translation relation `X 0 - X 1 ∈ squareSimplePolytopeType.polytopeAnnIdeal`. -/
theorem squareSimplePolytopeType_translation_mem_zero :
    MvPolynomial.X 0 - MvPolynomial.X 1 ∈ (polytopeAnnIdeal squareSimplePolytopeType) := by
  have h := (translationForm_mem_polytopeAnnIdeal squareSimplePolytopeType)
    (le_refl 2)
    ⟨fun _ ↦ 1, ones_mem_squareSimplePolytopeType_cone⟩ (EuclideanSpace.single 0 1)
  rwa [show ∑ i : Fin 4, ⟪EuclideanSpace.single (0 : Fin 2) 1,
      squareSimplePolytopeType.normals i⟫ • (MvPolynomial.X i : MvPolynomial (Fin 4) ℝ) =
      MvPolynomial.X 0 - MvPolynomial.X 1 by
    rw [Fin.sum_univ_four]
    simp [inner_squareNormals, sub_eq_add_neg]] at h

/-- Translation relation `X 2 - X 3 ∈ squareSimplePolytopeType.polytopeAnnIdeal`. -/
theorem squareSimplePolytopeType_translation_mem_one :
    MvPolynomial.X 2 - MvPolynomial.X 3 ∈ (polytopeAnnIdeal squareSimplePolytopeType) := by
  have h := (translationForm_mem_polytopeAnnIdeal squareSimplePolytopeType)
    (le_refl 2)
    ⟨fun _ ↦ 1, ones_mem_squareSimplePolytopeType_cone⟩ (EuclideanSpace.single 1 1)
  rwa [show ∑ i : Fin 4, ⟪EuclideanSpace.single (1 : Fin 2) 1,
      squareSimplePolytopeType.normals i⟫ • (MvPolynomial.X i : MvPolynomial (Fin 4) ℝ) =
      MvPolynomial.X 2 - MvPolynomial.X 3 by
    rw [Fin.sum_univ_four]
    simp [inner_squareNormals, sub_eq_add_neg]] at h

/-- Vertex face `{0, 2}` is nonzero in the polytope algebra of `squareSimplePolytopeType`. -/
theorem squareSimplePolytopeType_face_notMem :
    MvPolynomial.X 0 * MvPolynomial.X 2 ∉ (polytopeAnnIdeal squareSimplePolytopeType) := by
  rw [mem_polytopeAnnIdeal_iff, squareSimplePolytopeType_volumePoly,
    polyDiffOp_mul, mul_apply_eq_comp, polyDiffOp_X, polyDiffOp_X]
  change MvPolynomial.pderiv (0 : Fin 4) (MvPolynomial.pderiv (2 : Fin 4)
    ((MvPolynomial.X 0 + MvPolynomial.X 1) * (MvPolynomial.X 2 + MvPolynomial.X 3) :
      MvPolynomial (Fin 4) ℝ)) ≠ 0
  rw [pderiv_square_vol 2]; simp [MvPolynomial.pderiv_X]

/-- Degree-`0` Hilbert function of `squareSimplePolytopeType`: `H(0) = 1`. -/
theorem hilbertFun_squareSimplePolytopeType_zero :
    MvPolynomial.hilbertFun ℝ 3 (polytopeAnnIdeal squareSimplePolytopeType) 0 = 1 :=
  (hilbertFun_polytopeAnnIdeal_zero_eq_one squareSimplePolytopeType)
    ((volumePoly_ne_zero squareSimplePolytopeType) (le_refl 2)
      ⟨fun _ ↦ 1, ones_mem_squareSimplePolytopeType_cone⟩)

/-- Degree-`2` Hilbert function of `squareSimplePolytopeType`: `H(2) = 1`. -/
theorem hilbertFun_squareSimplePolytopeType_two :
    MvPolynomial.hilbertFun ℝ 3 (polytopeAnnIdeal squareSimplePolytopeType) 2 = 1 :=
  (hilbertFun_polytopeAnnIdeal_top_eq_one squareSimplePolytopeType)
    ((volumePoly_ne_zero squareSimplePolytopeType) (le_refl 2)
      ⟨fun _ ↦ 1, ones_mem_squareSimplePolytopeType_cone⟩)

private lemma polyDiffOp_linear_squareVol {P : MvPolynomial (Fin 4) ℝ} (hP : P.IsHomogeneous 1) :
    polyDiffOp P (volumePoly squareSimplePolytopeType) =
      (P.coeff (Finsupp.single 0 1) + P.coeff (Finsupp.single 1 1)) •
        (MvPolynomial.X 2 + MvPolynomial.X 3) +
      (P.coeff (Finsupp.single 2 1) + P.coeff (Finsupp.single 3 1)) •
        (MvPolynomial.X 0 + MvPolynomial.X 1) := by
  rw [squareSimplePolytopeType_volumePoly]
  conv_lhs =>
    rw [← MvPolynomial.homogeneousComponent_eq_self hP,
      MvPolynomial.homogeneousComponent_one_eq_sum]
  rw [Fin.sum_univ_four]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, polyDiffOp_X]
  change P.coeff (Finsupp.single 0 1) • MvPolynomial.pderiv 0 _ +
      P.coeff (Finsupp.single 1 1) • MvPolynomial.pderiv 1 _ +
      P.coeff (Finsupp.single 2 1) • MvPolynomial.pderiv 2 _ +
      P.coeff (Finsupp.single 3 1) • MvPolynomial.pderiv 3 _ = _
  rw [pderiv_square_vol 0, pderiv_square_vol 1, pderiv_square_vol 2, pderiv_square_vol 3]
  simp only [Fin.isValue, true_or, or_true, ↓reduceIte, Fin.reduceEq, or_self]
  module

/-- Degree-`1` Hilbert function of `squareSimplePolytopeType`: `H(1) = 2`. -/
theorem hilbertFun_squareSimplePolytopeType_one :
    MvPolynomial.hilbertFun ℝ 3 (polytopeAnnIdeal squareSimplePolytopeType) 1 = 2 := by
  let H1 := MvPolynomial.homogeneousSubmodule (Fin 4) ℝ 1
  let φ : H1 →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun P ↦ (P.val.coeff (Finsupp.single 0 1) + P.val.coeff (Finsupp.single 1 1),
         P.val.coeff (Finsupp.single 2 1) + P.val.coeff (Finsupp.single 3 1))
      map_add' := fun P Q ↦ by ext <;> simp <;> ring
      map_smul' := fun c P ↦ by ext <;> simp <;> ring }
  have hker : LinearMap.ker φ =
      ((polytopeAnnIdeal squareSimplePolytopeType).restrictScalars ℝ).comap H1.subtype := by
    ext ⟨P, hP⟩
    simp only [φ, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero,
      Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.coe_subtype,
      mem_polytopeAnnIdeal_iff, polyDiffOp_linear_squareVol hP]
    refine ⟨fun ⟨h01, h23⟩ ↦ by rw [h01, h23]; simp, fun h0 ↦ ?_⟩
    have hc0 := congrArg (MvPolynomial.eval (Pi.single 0 1)) h0
    have hc2 := congrArg (MvPolynomial.eval (Pi.single 2 1)) h0
    simp only [map_add, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, map_zero, Pi.single_apply, Fin.reduceEq, ↓reduceIte, add_zero,
      zero_add, mul_zero, mul_one] at hc0 hc2
    exact ⟨hc2, hc0⟩
  have hsurj : Function.Surjective φ := fun ⟨a, b⟩ ↦
    ⟨⟨a • MvPolynomial.X 0 + b • MvPolynomial.X 2,
      (isHomogeneous_smul a (MvPolynomial.isHomogeneous_X ℝ 0)).add
        (isHomogeneous_smul b (MvPolynomial.isHomogeneous_X ℝ 2))⟩,
      by ext <;> simp [φ, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]⟩
  let e := quotLinearEquivOfKer φ hker hsurj
  change Module.finrank ℝ
    (homogeneousQuotient 3 (polytopeAnnIdeal squareSimplePolytopeType) 1) = 2
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Reduced `g`-vector degree `0` on `squareSimplePolytopeType` with `h = (1, 1, 1, 1)`:
`g_0 = 1`. -/
theorem hilbertFun_squareSimplePolytopeType_reduced_zero :
    MvPolynomial.hilbertFun ℝ 3
      ((reducedPolytopeIdeal squareSimplePolytopeType) (fun _ ↦ 1)) 0 = 1 := by
  have hker : LinearMap.ker (constantCoeffDegZeroLM 3) =
      (((reducedPolytopeIdeal squareSimplePolytopeType) (fun _ ↦ 1)).restrictScalars ℝ).comap
        (MvPolynomial.homogeneousSubmodule (Fin 4) ℝ 0).subtype := by
    ext ⟨P, hP⟩
    have hPC := hP.eq_C_constantCoeff
    simp only [constantCoeffDegZeroLM, LinearMap.mem_ker, LinearMap.coe_mk,
      AddHom.coe_mk, Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.coe_subtype]
    refine ⟨fun h0 ↦ by rw [hPC, h0, map_zero]; exact Ideal.zero_mem _, fun hmem ↦ ?_⟩
    obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨C, rfl⟩ := Ideal.mem_span_singleton.mp hB
    have h0L : MvPolynomial.homogeneousComponent 0 (supportLinearForm (fun _ ↦ 1) * C) = 0 := by
      rw [mul_comm, (isHomogeneous_supportLinearForm _
        ).homogeneousComponent_mul_right C 0, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    have hP_mem : P ∈ (polytopeAnnIdeal squareSimplePolytopeType) := by
      rw [← MvPolynomial.homogeneousComponent_eq_self hP, ← hAB, map_add, h0L, add_zero]
      exact MvPolynomial.homogeneousComponent_mem_of_mem
        (isHomogeneous_polytopeAnnIdeal squareSimplePolytopeType) hA 0
    rw [mem_polytopeAnnIdeal_iff, hPC, polyDiffOp_C, LinearMap.smul_apply] at hP_mem
    exact (smul_eq_zero_iff_left ((volumePoly_ne_zero squareSimplePolytopeType) (le_refl 2)
      ⟨fun _ ↦ 1, ones_mem_squareSimplePolytopeType_cone⟩)).mp hP_mem
  let e := quotLinearEquivOfKer
    (constantCoeffDegZeroLM 3) hker
    fun r ↦ ⟨⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩, by simp [constantCoeffDegZeroLM]⟩
  change Module.finrank ℝ (homogeneousQuotient 3
    ((reducedPolytopeIdeal squareSimplePolytopeType) (fun _ ↦ 1)) 0) = 1
  rw [e.finrank_eq, Module.finrank_self]

/-- Reduced `g`-vector degree `1` on `squareSimplePolytopeType` with `h = (1, 1, 1, 1)`:
`g_1 = H(1) - H(0) = 2 - 1 = 1` via Lefschetz injectivity. -/
theorem hilbertFun_squareSimplePolytopeType_reduced_one :
    MvPolynomial.hilbertFun ℝ 3
      ((reducedPolytopeIdeal squareSimplePolytopeType) (fun _ ↦ 1)) 1 = 1 := by
  have hL_ne : polyDiffOp (supportLinearForm (fun _ ↦ 1))
      (volumePoly squareSimplePolytopeType) ≠ 0 := by
    rw [polyDiffOp_linear_squareVol (isHomogeneous_supportLinearForm _)]
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 4 ↦ (1 : ℝ))) h0
    have hcoeff : ∀ i : Fin 4, (supportLinearForm (fun _ : Fin 4 ↦ (1 : ℝ))).coeff
          (Finsupp.single i 1) = 1 := fun i ↦ by
      rw [supportLinearForm_def, MvPolynomial.coeff_sum, Finset.sum_eq_single i]
      · simp [MvPolynomial.coeff_X]
      · intro j _ hji; simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [hcoeff, map_add, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, map_zero] at hev
    norm_num at hev
  have hinj : Function.Injective ((lefschetzMulMap squareSimplePolytopeType) (fun _ ↦ 1) 0) := by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [lefschetzMulMap_apply, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    have hPC := MvPolynomial.IsHomogeneous.eq_C_constantCoeff P.property
    change polyDiffOp (supportLinearForm (fun _ ↦ 1) * P.val)
      (volumePoly squareSimplePolytopeType) = 0 at hx
    rw [hPC, mul_comm, map_mul, mul_apply_eq_comp, polyDiffOp_C, LinearMap.smul_apply] at hx
    have hc0 : MvPolynomial.constantCoeff P.val = 0 := (smul_eq_zero_iff_left hL_ne).mp hx
    change polyDiffOp P.val (volumePoly squareSimplePolytopeType) = 0
    rw [hPC, hc0, map_zero, map_zero, LinearMap.zero_apply]
  rw [(hilbertFun_reducedPolytopeIdeal_eq_sub_of_injective squareSimplePolytopeType) _ hinj,
    hilbertFun_squareSimplePolytopeType_one, hilbertFun_squareSimplePolytopeType_zero]

end SquareWitness

end PaperLib.Convex
