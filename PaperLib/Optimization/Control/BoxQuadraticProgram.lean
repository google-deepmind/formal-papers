module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.Control.ProjectedWellPosedness
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Order.Interval.Set.ProjIcc

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Box-Constrained Positive-Definite Quadratic Programming

Variational, spectral, parametric Lipschitz, closed-form, and Chebyshev margin theory of
box-constrained convex and strictly convex quadratic programs on `EuclideanSpace ℝ ι` under
standard Lean axioms:

1. **Objective, Taylor expansion, and tracking**: `Optimization.quadProgObjective`, continuity,
   exact second-order Taylor identity `quadProgObjective_sub_eq`, weighted tracking equivalence
   `quadTracking_eq_two_mul_quadProgObjective_add` and `isMinOn_quadTracking_iff`, and minimizer
   predicate `Optimization.IsBoxQPMinimizer` on `PaperLib.Optimization.boxSet l b`.
2. **Variational inequality, KKT, spectral growth, and selector**: Stampacchia variational
   equivalences (`isBoxQPMinimizer_iff_variational`, `isBoxQPMinimizer_iff_inner_nonneg`),
   coordinatewise KKT conditions (`isBoxQPMinimizer_iff_coord_mul_nonneg`,
   `isBoxQPMinimizer_iff_coord`), quadratic growth via `Matrix.IsHermitian.minEigenvalue`
   (`quadProgObjective_add_norm_sq_le`), unique existence `existsUnique_isBoxQPMinimizer`, and
   canonical selector `Optimization.boxQPMinimizer`.
3. **Lipschitz stability**: global $(\lambda_{\min}(Q))^{-1}$-Lipschitz continuity in `g`
   (`norm_boxQPMinimizer_sub_le`, `lipschitzWith_boxQPMinimizer`) and parametric feedback bounds
   (`norm_boxQPMinimizer_comp_sub_le`, `norm_boxQPMinimizer_comp_sub_le_on`,
   `eventually_norm_boxQPMinimizer_comp_sub_le`, `lipschitzOnWith_boxQPMinimizer_comp`).
4. **Special regimes and Slater margin**: unconstrained interior recovery and large-box limit
   (`boxQPMinimizer_eq_of_mem_of_eq_zero`, `boxQPMinimizer_eq_neg_inv_of_mem`,
   `boxQPMinimizer_symm_eq_of_abs_le`, `tendsto_boxQPMinimizer_symm_atTop`), diagonal and scalar
   identity closed forms (`boxQPMinimizer_diagonal_apply`,
   `boxQPMinimizer_of_toEuclideanLin_eq_smul_apply`, `boxQPMinimizer_smul_one_apply`), and
   `Optimization.symmetricBoxSlaterMargin` (`unique_maximizer_symmetricBoxSlaterMargin_iff`).
5. **Witnesses**: coupled $2 \times 2$ active-set witness `boxQPMinimizer_coupled_fin2_witness`
   and positive-semidefinite non-uniqueness `exists_ne_isBoxQPMinimizer_posSemidef_witness`.

## Source correspondence

- **Literature**: O. L. Mangasarian and S. Fromovitz (1967), *J. Math. Anal. Appl.* 17(1), 37–47;
  D. Kinderlehrer and G. Stampacchia (1980), *An Introduction to Variational Inequalities and
  Their Applications*, Academic Press; S. Boyd and L. Vandenberghe (2004), *Convex Optimization*,
  Cambridge University Press.

## References

* Alireza Mohammadi, Mark W. Spong, *Quadratic Optimization-Based Nonlinear Control for Protein
  Conformation Prediction*, arXiv:2104.13147 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix NNReal

namespace Optimization
open PaperLib.Optimization

/-! ### 1. Quadratic Objective, Taylor Expansion, and Box Minimizer Predicate -/

section Objective
variable {ι : Type*} [Fintype ι]

/-- Quadratic program objective $\frac{1}{2}\langle u, Q u \rangle + \langle g, u \rangle$ over
`EuclideanSpace ℝ ι`. -/
noncomputable def quadProgObjective (Q : Matrix ι ι ℝ) (g u : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ u (WithLp.toLp 2 (Q *ᵥ u.ofLp)) + inner ℝ g u

/-- Unapplied definitional equality for `Optimization.quadProgObjective`. -/
theorem quadProgObjective_def [DecidableEq ι] (Q : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    quadProgObjective Q g =
      fun u ↦ (1 / 2 : ℝ) * inner ℝ u (Q.toEuclideanLin u) + inner ℝ g u := by rfl

/-- Pointwise evaluation of `Optimization.quadProgObjective`. -/
@[simp, grind =] theorem quadProgObjective_apply [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (g u : EuclideanSpace ℝ ι) :
    quadProgObjective Q g u =
      (1 / 2 : ℝ) * inner ℝ u (Q.toEuclideanLin u) + inner ℝ g u := by rfl

/-- `Optimization.quadProgObjective` vanishes at the origin. -/
@[simp] theorem quadProgObjective_zero (Q : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    quadProgObjective Q g 0 = 0 := by classical simp [quadProgObjective_apply]

/-- `Optimization.quadProgObjective Q g` is continuous on `EuclideanSpace ℝ ι`. -/
theorem continuous_quadProgObjective (Q : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    Continuous (quadProgObjective Q g) := by
  classical
  rw [quadProgObjective_def]
  have hlin : (fun u : EuclideanSpace ℝ ι ↦ Q.toEuclideanLin u) =
      ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) Q) :=
    funext fun u ↦ (Matrix.toEuclideanCLM_apply Q u).symm
  have hcont : Continuous (fun u : EuclideanSpace ℝ ι ↦ Q.toEuclideanLin u) :=
    hlin ▸ (Matrix.toEuclideanCLM (𝕜 := ℝ) Q).continuous
  exact (continuous_const.mul (continuous_id.inner hcont)).add
    (continuous_const.inner continuous_id)

private lemma inner_toEuclideanLin_eq_dotProduct [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    inner ℝ x (Q.toEuclideanLin y) = x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, Matrix.ofLp_toLpLin, RCLike.inner_apply, conj_trivial, dotProduct,
    mul_comm]

private lemma inner_toEuclideanLin_symm [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (x y : EuclideanSpace ℝ ι) :
    inner ℝ x (Q.toEuclideanLin y) = inner ℝ (Q.toEuclideanLin x) y := by
  rw [real_inner_comm y (Q.toEuclideanLin x), inner_toEuclideanLin_eq_dotProduct,
    inner_toEuclideanLin_eq_dotProduct, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hQ.eq, dotProduct_comm]

/-- Exact second-order Taylor identity for `Optimization.quadProgObjective` when `Q.IsSymm`. -/
theorem quadProgObjective_sub_eq [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (g u v : EuclideanSpace ℝ ι) :
    quadProgObjective Q g v - quadProgObjective Q g u =
      inner ℝ (Q.toEuclideanLin u + g) (v - u) +
        (1 / 2 : ℝ) * inner ℝ (v - u) (Q.toEuclideanLin (v - u)) := by
  set d : EuclideanSpace ℝ ι := v - u
  have hv : v = u + d := (add_sub_cancel u v).symm
  have huQd := inner_toEuclideanLin_symm hQ u d
  have hdQu := real_inner_comm (Q.toEuclideanLin u) d
  rw [hv, quadProgObjective_apply, quadProgObjective_apply, map_add, inner_add_left,
    inner_add_right, inner_add_right, inner_add_right g u d, inner_add_left]
  linarith

/-- Equivalence between weighted quadratic tracking `⟪u + d, Q (u + d)⟫` and
`2 * quadProgObjective Q (Q.toEuclideanLin d) u + ⟪d, Q d⟫` for symmetric `Q`. -/
theorem quadTracking_eq_two_mul_quadProgObjective_add [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) (d u : EuclideanSpace ℝ ι) :
    inner ℝ (u + d) (Q.toEuclideanLin (u + d)) =
      2 * quadProgObjective Q (Q.toEuclideanLin d) u + inner ℝ d (Q.toEuclideanLin d) := by
  have h1 := real_inner_comm (Q.toEuclideanLin d) u
  have h2 := inner_toEuclideanLin_symm hQ d u
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, quadProgObjective_apply]
  linarith

/-- Minimizing `u ↦ ⟪u + d, Q (u + d)⟫` on `s` is equivalent to minimizing
`Optimization.quadProgObjective Q (Q.toEuclideanLin d)` on `s` when `Q` is symmetric. -/
theorem isMinOn_quadTracking_iff [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (d : EuclideanSpace ℝ ι) (s : Set (EuclideanSpace ℝ ι)) (uStar : EuclideanSpace ℝ ι) :
    IsMinOn (fun u ↦ inner ℝ (u + d) (Q.toEuclideanLin (u + d))) s uStar ↔
      IsMinOn (quadProgObjective Q (Q.toEuclideanLin d)) s uStar := by
  simp only [IsMinOn, IsMinFilter, eventually_principal,
    quadTracking_eq_two_mul_quadProgObjective_add hQ d]
  exact ⟨fun h u hu ↦ by linarith [h u hu], fun h u hu ↦ by linarith [h u hu]⟩

/-- Predicate stating that `uStar` minimizes `Optimization.quadProgObjective Q g` over
`PaperLib.Optimization.boxSet l b`. -/
def IsBoxQPMinimizer (l b : ι → ℝ) (Q : Matrix ι ι ℝ) (g uStar : EuclideanSpace ℝ ι) : Prop :=
  uStar ∈ boxSet l b ∧ IsMinOn (quadProgObjective Q g) (boxSet l b) uStar

/-- Definitional equality for `Optimization.IsBoxQPMinimizer`. -/
theorem isBoxQPMinimizer_def (l b : ι → ℝ) (Q : Matrix ι ι ℝ) (g uStar : EuclideanSpace ℝ ι) :
    IsBoxQPMinimizer l b Q g uStar =
      (uStar ∈ boxSet l b ∧ IsMinOn (quadProgObjective Q g) (boxSet l b) uStar) := by rfl

/-- Logical equivalence unfolding `Optimization.IsBoxQPMinimizer`. -/
@[simp, grind =] theorem isBoxQPMinimizer_iff {l b : ι → ℝ} {Q : Matrix ι ι ℝ}
    {g uStar : EuclideanSpace ℝ ι} :
    IsBoxQPMinimizer l b Q g uStar ↔
      uStar ∈ boxSet l b ∧ IsMinOn (quadProgObjective Q g) (boxSet l b) uStar := by rfl

end Objective

/-! ### 2. Variational Inequality, Coordinatewise KKT, Strong Convexity, and Selector -/

section VariationalAndExistence
variable {ι : Type*} [Fintype ι]

private lemma posSemidef_inner_nonneg [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (x : EuclideanSpace ℝ ι) : 0 ≤ inner ℝ x (Q.toEuclideanLin x) := by
  rw [inner_toEuclideanLin_eq_dotProduct]; simpa using hQ.dotProduct_mulVec_nonneg x.ofLp

omit [Fintype ι] in
private lemma posSemidef_isSymm {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) : Q.IsSymm := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using hQ.isHermitian

/-- First-order Stampacchia variational characterization of `Optimization.IsBoxQPMinimizer` for
positive-semidefinite `Q` in expanded inner-product form. -/
theorem isBoxQPMinimizer_iff_inner_nonneg [DecidableEq ι] {l b : ι → ℝ} {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) {g uStar : EuclideanSpace ℝ ι} :
    IsBoxQPMinimizer l b Q g uStar ↔
      uStar ∈ boxSet l b ∧
        ∀ v ∈ boxSet l b, 0 ≤ inner ℝ (Q.toEuclideanLin uStar + g) (v - uStar) := by
  have hsym : Q.IsSymm := posSemidef_isSymm hQ
  refine ⟨fun ⟨hu, hmin⟩ ↦ ⟨hu, fun v hv ↦ ?_⟩, fun ⟨hu, hvi⟩ ↦ ⟨hu, fun v hv ↦ ?_⟩⟩
  · set a : ℝ := inner ℝ (Q.toEuclideanLin uStar + g) (v - uStar)
    set c : ℝ := inner ℝ (v - uStar) (Q.toEuclideanLin (v - uStar))
    have hc : 0 ≤ c := posSemidef_inner_nonneg hQ (v - uStar)
    have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ a + (t / 2) * c := fun t ht0 ht1 ↦ by
      let ut : EuclideanSpace ℝ ι := (1 - t) • uStar + t • v
      have hut : ut ∈ boxSet l b :=
        convex_boxSet l b hu hv (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
      have hdiff : ut - uStar = t • (v - uStar) := by
        ext i; simp only [ut, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hsub : 0 ≤ quadProgObjective Q g ut - quadProgObjective Q g uStar :=
        sub_nonneg.mpr (hmin hut)
      rw [quadProgObjective_sub_eq hsym g uStar ut, hdiff, map_smul, inner_smul_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsub
      exact nonneg_of_mul_nonneg_right (by linarith) ht0
    by_contra! ha
    rcases eq_or_lt_of_le hc with h0 | hc_pos
    · have h1 := hstep 1 zero_lt_one le_rfl; rw [← h0, mul_zero, add_zero] at h1; linarith
    · set t0 : ℝ := min 1 (-a / c)
      have ht0_pos : 0 < t0 := lt_min zero_lt_one (div_pos (neg_pos.mpr ha) hc_pos)
      have ht0_c : t0 * c ≤ -a :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hc_pos.le).trans_eq
          (div_mul_cancel₀ (-a) hc_pos.ne')
      linarith [hstep t0 ht0_pos (min_le_left _ _)]
  · have hsub := quadProgObjective_sub_eq hsym g uStar v
    change quadProgObjective Q g uStar ≤ quadProgObjective Q g v
    linarith [hvi v hv, posSemidef_inner_nonneg hQ (v - uStar)]

/-- Equivalence between `Optimization.IsBoxQPMinimizer` and
`GameTheory.IsVariationalInequalitySol` for positive-semidefinite `Q`. -/
theorem isBoxQPMinimizer_iff_variational [DecidableEq ι] {l b : ι → ℝ} {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) {g uStar : EuclideanSpace ℝ ι} :
    IsBoxQPMinimizer l b Q g uStar ↔
      GameTheory.IsVariationalInequalitySol (boxSet l b)
        (fun u ↦ Q.toEuclideanLin u + g) uStar := by
  rw [isBoxQPMinimizer_iff_inner_nonneg hQ, GameTheory.isVariationalInequalitySol_iff]

/-- Coordinatewise interval variational characterization of `Optimization.IsBoxQPMinimizer`. -/
theorem isBoxQPMinimizer_iff_coord_mul_nonneg [DecidableEq ι] {l b : ι → ℝ} {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) {g uStar : EuclideanSpace ℝ ι} :
    IsBoxQPMinimizer l b Q g uStar ↔
      uStar ∈ boxSet l b ∧
        ∀ i, ∀ t ∈ Set.Icc (l i) (b i),
          0 ≤ (Q.toEuclideanLin uStar + g) i * (t - uStar i) := by
  rw [isBoxQPMinimizer_iff_inner_nonneg hQ]
  refine and_congr_right fun hu ↦ ⟨fun h i t ht ↦ ?_, fun h v hv ↦ ?_⟩
  · let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (Function.update uStar.ofLp i t)
    have hv : v ∈ boxSet l b := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [v] using ht
      · simpa [v, Function.update_of_ne hji] using hu j
    have hvi := h v hv
    have hinner : inner ℝ (Q.toEuclideanLin uStar + g) (v - uStar) =
        (Q.toEuclideanLin uStar + g) i * (t - uStar i) := by
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp [v, mul_comm]
      · intro j _ hji; simp [v, Function.update_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rwa [hinner] at hvi
  · rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦ by
      simpa [RCLike.inner_apply, mul_comm] using h i (v i) (hv i)

/-- Coordinatewise KKT / normal-cone sign-saturation characterization of
`Optimization.IsBoxQPMinimizer` for positive-semidefinite `Q`. -/
theorem isBoxQPMinimizer_iff_coord [DecidableEq ι] {l b : ι → ℝ} {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) {g uStar : EuclideanSpace ℝ ι} :
    IsBoxQPMinimizer l b Q g uStar ↔
      uStar ∈ boxSet l b ∧
        ∀ i, (0 < (Q.toEuclideanLin uStar + g) i → uStar i = l i) ∧
          ((Q.toEuclideanLin uStar + g) i < 0 → uStar i = b i) := by
  rw [isBoxQPMinimizer_iff_coord_mul_nonneg hQ]
  refine and_congr_right fun hu ↦ forall_congr' fun i ↦ ⟨fun hi ↦ ⟨?_, ?_⟩, fun hi t ht ↦ ?_⟩
  · intro hpos
    linarith [(hu i).1,
      nonneg_of_mul_nonneg_right (hi (l i) ⟨le_rfl, (hu i).1.trans (hu i).2⟩) hpos]
  · intro hneg
    linarith [(hu i).2,
      nonpos_of_mul_nonneg_right (hi (b i) ⟨(hu i).1.trans (hu i).2, le_rfl⟩) hneg]
  · rcases lt_trichotomy 0 ((Q.toEuclideanLin uStar + g) i) with hpos | heq | hneg
    · rw [hi.1 hpos]; exact mul_nonneg hpos.le (sub_nonneg.mpr ht.1)
    · rw [← heq, zero_mul]
    · rw [hi.2 hneg]; exact mul_nonneg_of_nonpos_of_nonpos hneg.le (sub_nonpos.mpr ht.2)

/-- Quadratic growth bound for `Optimization.quadProgObjective` around a box QP minimizer. -/
theorem quadProgObjective_add_norm_sq_le [DecidableEq ι] [Nonempty ι] {l b : ι → ℝ}
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) {g uStar v : EuclideanSpace ℝ ι}
    (hmin : IsBoxQPMinimizer l b Q g uStar) (hv : v ∈ boxSet l b) :
    quadProgObjective Q g uStar + (1 / 2 : ℝ) * hQ.isHermitian.minEigenvalue * ‖v - uStar‖ ^ 2 ≤
      quadProgObjective Q g v := by
  have hray : hQ.isHermitian.minEigenvalue * ‖v - uStar‖ ^ 2 ≤
      inner ℝ (v - uStar) (Q.toEuclideanLin (v - uStar)) := by
    simpa only [RCLike.re_to_real] using
      hQ.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (v - uStar)
  linarith [((isBoxQPMinimizer_iff_inner_nonneg hQ).mp hmin).2 v hv,
    quadProgObjective_sub_eq (posSemidef_isSymm hQ) g uStar v, hray]

/-- Unique existence of the box QP minimizer for positive-definite `Q` and `∀ i, l i ≤ b i`
(covering both empty and nonempty finite index types `ι`). -/
theorem existsUnique_isBoxQPMinimizer {l b : ι → ℝ} (hlu : ∀ i, l i ≤ b i)
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (g : EuclideanSpace ℝ ι) :
    ∃! uStar, IsBoxQPMinimizer l b Q g uStar := by
  classical
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    (isCompact_boxSet l b).exists_isMinOn (nonempty_boxSet_iff.mpr hlu)
      (continuous_quadProgObjective Q g).continuousOn
  refine ⟨uStar, ⟨huStar_mem, huStar_min⟩, fun v hv ↦ ?_⟩
  by_contra hne
  have hdiff_ne : (v - uStar).ofLp ≠ 0 := fun h0 ↦
    hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
  have hpos : 0 < inner ℝ (v - uStar) (Q.toEuclideanLin (v - uStar)) := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 hdiff_ne
  have hvi1 := ((isBoxQPMinimizer_iff_inner_nonneg hQ.posSemidef).mp ⟨huStar_mem, huStar_min⟩).2
    v hv.1
  have hvi2 := ((isBoxQPMinimizer_iff_inner_nonneg hQ.posSemidef).mp hv).2 uStar huStar_mem
  have hneg : uStar - v = -(v - uStar) := by abel
  rw [hneg, inner_neg_right] at hvi2
  have hsum : inner ℝ (Q.toEuclideanLin v - Q.toEuclideanLin uStar) (v - uStar) ≤ 0 := by
    rw [inner_sub_left]; rw [inner_add_left] at hvi1 hvi2; linarith
  rw [← map_sub, real_inner_comm] at hsum; linarith

/-- Canonical global minimizer of `Optimization.quadProgObjective Q g` over
`PaperLib.Optimization.boxSet l b` when `∀ i, l i ≤ b i` and `Q.PosDef`,
totalized to `0` otherwise. -/
noncomputable def boxQPMinimizer (l b : ι → ℝ) (Q : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  @dite _ ((∀ i, l i ≤ b i) ∧ Q.PosDef) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_isBoxQPMinimizer h.1 h.2 g).choose)
    (fun _ ↦ 0)

/-- Definitional unfolding of `Optimization.boxQPMinimizer`. -/
theorem boxQPMinimizer_def (l b : ι → ℝ) (Q : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    boxQPMinimizer l b Q g =
      @dite _ ((∀ i, l i ≤ b i) ∧ Q.PosDef) (Classical.propDecidable _)
        (fun h ↦ (existsUnique_isBoxQPMinimizer h.1 h.2 g).choose)
        (fun _ ↦ 0) := by rfl

/-- `Optimization.boxQPMinimizer l b Q g` satisfies `Optimization.IsBoxQPMinimizer`. -/
theorem isBoxQPMinimizer_boxQPMinimizer {l b : ι → ℝ} (hlu : ∀ i, l i ≤ b i)
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (g : EuclideanSpace ℝ ι) :
    IsBoxQPMinimizer l b Q g (boxQPMinimizer l b Q g) := by
  rw [boxQPMinimizer_def]; have _ : (∀ i, l i ≤ b i) ∧ Q.PosDef := ⟨hlu, hQ⟩
  split_ifs; exact (existsUnique_isBoxQPMinimizer hlu hQ g).choose_spec.1

/-- `Optimization.boxQPMinimizer l b Q g` belongs to `PaperLib.Optimization.boxSet l b`. -/
theorem boxQPMinimizer_mem_boxSet {l b : ι → ℝ} (hlu : ∀ i, l i ≤ b i) {Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) (g : EuclideanSpace ℝ ι) : boxQPMinimizer l b Q g ∈ boxSet l b :=
  (isBoxQPMinimizer_boxQPMinimizer hlu hQ g).1

/-- `Optimization.boxQPMinimizer l b Q g` minimizes `Optimization.quadProgObjective Q g` on
`PaperLib.Optimization.boxSet l b`. -/
theorem isMinOn_boxQPMinimizer {l b : ι → ℝ} (hlu : ∀ i, l i ≤ b i) {Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) (g : EuclideanSpace ℝ ι) :
    IsMinOn (quadProgObjective Q g) (boxSet l b) (boxQPMinimizer l b Q g) :=
  (isBoxQPMinimizer_boxQPMinimizer hlu hQ g).2

/-- Characterization `uStar = boxQPMinimizer l b Q g ↔ IsBoxQPMinimizer l b Q g uStar`. -/
theorem eq_boxQPMinimizer_iff {l b : ι → ℝ} (hlu : ∀ i, l i ≤ b i) {Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) {g uStar : EuclideanSpace ℝ ι} :
    uStar = boxQPMinimizer l b Q g ↔ IsBoxQPMinimizer l b Q g uStar :=
  ⟨fun h ↦ h ▸ isBoxQPMinimizer_boxQPMinimizer hlu hQ g, fun hu ↦
    (existsUnique_isBoxQPMinimizer hlu hQ g).unique hu (isBoxQPMinimizer_boxQPMinimizer hlu hQ g)⟩

end VariationalAndExistence

/-! ### 3. Global and Parametric Lipschitz Continuity in the Linear Cost -/

section LipschitzStability
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Global `(hQ.isHermitian.minEigenvalue)⁻¹`-Lipschitz norm bound for
`Optimization.boxQPMinimizer` in `g`. -/
theorem norm_boxQPMinimizer_sub_le {l b : ι → ℝ} (hlu : ∀ i, l i ≤ b i) {Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) (g₁ g₂ : EuclideanSpace ℝ ι) :
    ‖boxQPMinimizer l b Q g₁ - boxQPMinimizer l b Q g₂‖ ≤
      hQ.isHermitian.minEigenvalue⁻¹ * ‖g₁ - g₂‖ := by
  set u₁ := boxQPMinimizer l b Q g₁; set u₂ := boxQPMinimizer l b Q g₂
  have hlam : 0 < hQ.isHermitian.minEigenvalue := hQ.minEigenvalue_pos
  rcases eq_or_lt_of_le (norm_nonneg (u₁ - u₂)) with h0 | hpos
  · rw [← h0]; exact mul_nonneg (inv_nonneg.mpr hlam.le) (norm_nonneg _)
  · have h1 := ((isBoxQPMinimizer_iff_inner_nonneg hQ.posSemidef).mp
      (isBoxQPMinimizer_boxQPMinimizer hlu hQ g₁)).2 u₂ (boxQPMinimizer_mem_boxSet hlu hQ g₂)
    have h2 := ((isBoxQPMinimizer_iff_inner_nonneg hQ.posSemidef).mp
      (isBoxQPMinimizer_boxQPMinimizer hlu hQ g₂)).2 u₁ (boxQPMinimizer_mem_boxSet hlu hQ g₁)
    have hneg : u₂ - u₁ = -(u₁ - u₂) := by abel
    rw [hneg, inner_neg_right] at h1
    have hcomb : inner ℝ (Q.toEuclideanLin (u₁ - u₂)) (u₁ - u₂) ≤
        inner ℝ (g₂ - g₁) (u₁ - u₂) := by
      rw [map_sub, inner_sub_left, inner_sub_left]; rw [inner_add_left] at h1 h2; linarith
    have hray : hQ.isHermitian.minEigenvalue * ‖u₁ - u₂‖ ^ 2 ≤
        inner ℝ (Q.toEuclideanLin (u₁ - u₂)) (u₁ - u₂) := by
      rw [real_inner_comm]
      simpa only [RCLike.re_to_real] using
        hQ.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (u₁ - u₂)
    have hcs : inner ℝ (g₂ - g₁) (u₁ - u₂) ≤ ‖g₁ - g₂‖ * ‖u₁ - u₂‖ :=
      (real_inner_le_norm _ _).trans_eq (by rw [norm_sub_rev])
    have hmul : (hQ.isHermitian.minEigenvalue * ‖u₁ - u₂‖) * ‖u₁ - u₂‖ ≤
        ‖g₁ - g₂‖ * ‖u₁ - u₂‖ := by
      calc (hQ.isHermitian.minEigenvalue * ‖u₁ - u₂‖) * ‖u₁ - u₂‖ =
            hQ.isHermitian.minEigenvalue * ‖u₁ - u₂‖ ^ 2 := by ring
        _ ≤ ‖g₁ - g₂‖ * ‖u₁ - u₂‖ := hray.trans (hcomb.trans hcs)
    have hle : hQ.isHermitian.minEigenvalue * ‖u₁ - u₂‖ ≤ ‖g₁ - g₂‖ :=
      le_of_mul_le_mul_right hmul hpos
    calc ‖u₁ - u₂‖ = hQ.isHermitian.minEigenvalue⁻¹ *
          (hQ.isHermitian.minEigenvalue * ‖u₁ - u₂‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
      _ ≤ hQ.isHermitian.minEigenvalue⁻¹ * ‖g₁ - g₂‖ :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hlam.le)

/-- Global `LipschitzWith` continuity of `Optimization.boxQPMinimizer l b Q`. -/
theorem lipschitzWith_boxQPMinimizer {l b : ι → ℝ} (hlu : ∀ i, l i ≤ b i) {Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) :
    LipschitzWith (Real.toNNReal hQ.isHermitian.minEigenvalue⁻¹) (boxQPMinimizer l b Q) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro g₁ g₂
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hQ.minEigenvalue_pos.le), dist_eq_norm, dist_eq_norm]
  exact norm_boxQPMinimizer_sub_le hlu hQ g₁ g₂

/-- Pointwise Lipschitz bound for `x ↦ boxQPMinimizer l b Q (G x)` at `(x, x₀)`. -/
theorem norm_boxQPMinimizer_comp_sub_le {E : Type*} [SeminormedAddCommGroup E] {l b : ι → ℝ}
    (hlu : ∀ i, l i ≤ b i) {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {G : E → EuclideanSpace ℝ ι}
    {x x₀ : E} {L : ℝ} (hG : ‖G x - G x₀‖ ≤ L * ‖x - x₀‖) :
    ‖boxQPMinimizer l b Q (G x) - boxQPMinimizer l b Q (G x₀)‖ ≤
      hQ.isHermitian.minEigenvalue⁻¹ * L * ‖x - x₀‖ := by
  calc ‖boxQPMinimizer l b Q (G x) - boxQPMinimizer l b Q (G x₀)‖
      ≤ hQ.isHermitian.minEigenvalue⁻¹ * ‖G x - G x₀‖ :=
          norm_boxQPMinimizer_sub_le hlu hQ (G x) (G x₀)
    _ ≤ hQ.isHermitian.minEigenvalue⁻¹ * (L * ‖x - x₀‖) :=
        mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr hQ.minEigenvalue_pos.le)
    _ = hQ.isHermitian.minEigenvalue⁻¹ * L * ‖x - x₀‖ := (mul_assoc _ _ _).symm

/-- Set-wise pointwise Lipschitz bound at `x₀` for `x ↦ boxQPMinimizer l b Q (G x)` on `s`. -/
theorem norm_boxQPMinimizer_comp_sub_le_on {E : Type*} [SeminormedAddCommGroup E] {l b : ι → ℝ}
    (hlu : ∀ i, l i ≤ b i) {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {G : E → EuclideanSpace ℝ ι}
    {s : Set E} {x₀ : E} {L : ℝ} (hG : ∀ x ∈ s, ‖G x - G x₀‖ ≤ L * ‖x - x₀‖) :
    ∀ x ∈ s, ‖boxQPMinimizer l b Q (G x) - boxQPMinimizer l b Q (G x₀)‖ ≤
      hQ.isHermitian.minEigenvalue⁻¹ * L * ‖x - x₀‖ :=
  fun x hx ↦ norm_boxQPMinimizer_comp_sub_le hlu hQ (hG x hx)

/-- Neighborhood pointwise Lipschitz bound near `x₀` for `x ↦ boxQPMinimizer l b Q (G x)`. -/
theorem eventually_norm_boxQPMinimizer_comp_sub_le {E : Type*} [SeminormedAddCommGroup E]
    {l b : ι → ℝ} (hlu : ∀ i, l i ≤ b i) {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    {G : E → EuclideanSpace ℝ ι} {x₀ : E} {L : ℝ}
    (hG : ∀ᶠ x in 𝓝 x₀, ‖G x - G x₀‖ ≤ L * ‖x - x₀‖) :
    ∀ᶠ x in 𝓝 x₀, ‖boxQPMinimizer l b Q (G x) - boxQPMinimizer l b Q (G x₀)‖ ≤
      hQ.isHermitian.minEigenvalue⁻¹ * L * ‖x - x₀‖ :=
  hG.mono fun _ hx ↦ norm_boxQPMinimizer_comp_sub_le hlu hQ hx

/-- Local `LipschitzOnWith` composition bound for `x ↦ boxQPMinimizer l b Q (G x)` on `s`. -/
theorem lipschitzOnWith_boxQPMinimizer_comp {X : Type*} [PseudoEMetricSpace X] {l b : ι → ℝ}
    (hlu : ∀ i, l i ≤ b i) {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {G : X → EuclideanSpace ℝ ι}
    {L : ℝ≥0} {s : Set X} (hG : LipschitzOnWith L G s) :
    LipschitzOnWith (Real.toNNReal hQ.isHermitian.minEigenvalue⁻¹ * L)
      (fun x ↦ boxQPMinimizer l b Q (G x)) s :=
  (lipschitzWith_boxQPMinimizer hlu hQ).comp_lipschitzOnWith hG

end LipschitzStability

/-! ### 4. Unconstrained Recovery, Large-Box Limit, Diagonal Form, and Slater Margin -/

section SpecialRegimesAndSlater
variable {ι : Type*} [Fintype ι]

/-- Unconstrained interior recovery (equation form): if `uUnc ∈ boxSet l b` satisfies
`Q.toEuclideanLin uUnc + g = 0` for `Q.PosDef`, then `boxQPMinimizer l b Q g = uUnc`. -/
theorem boxQPMinimizer_eq_of_mem_of_eq_zero [DecidableEq ι] {l b : ι → ℝ} {Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) {g uUnc : EuclideanSpace ℝ ι} (hmem : uUnc ∈ boxSet l b)
    (heq : Q.toEuclideanLin uUnc + g = 0) : boxQPMinimizer l b Q g = uUnc := by
  have hlu : ∀ i, l i ≤ b i := fun i ↦ (hmem i).1.trans (hmem i).2
  symm; rw [eq_boxQPMinimizer_iff hlu hQ, isBoxQPMinimizer_iff_inner_nonneg hQ.posSemidef]
  exact ⟨hmem, fun v _ ↦ by rw [heq, inner_zero_left]⟩

/-- Unconstrained interior recovery (`Q⁻¹` form): if `-(Q⁻¹).toEuclideanLin g ∈ boxSet l b` for
positive-definite `Q`, then `boxQPMinimizer l b Q g = -(Q⁻¹).toEuclideanLin g`. -/
theorem boxQPMinimizer_eq_neg_inv_of_mem [DecidableEq ι] {l b : ι → ℝ} {Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) {g : EuclideanSpace ℝ ι} (hmem : -(Q⁻¹).toEuclideanLin g ∈ boxSet l b) :
    boxQPMinimizer l b Q g = -(Q⁻¹).toEuclideanLin g := by
  refine boxQPMinimizer_eq_of_mem_of_eq_zero hQ hmem ?_
  have hinv : Q.toEuclideanLin ((Q⁻¹).toEuclideanLin g) = g := by
    simpa only [Matrix.toEuclideanCLM_apply] using
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply (𝕜 := ℝ) hQ.det_pos.ne' g
  rw [map_neg, hinv, neg_add_cancel]

/-- Stabilization on symmetric boxes `[-c, c]` whenever `Q.toEuclideanLin uUnc + g = 0` and
`∀ i, |uUnc i| ≤ c i`. -/
theorem boxQPMinimizer_symm_eq_of_abs_le [DecidableEq ι] {c : ι → ℝ} {Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) {g uUnc : EuclideanSpace ℝ ι} (heq : Q.toEuclideanLin uUnc + g = 0)
    (hc : ∀ i, |uUnc i| ≤ c i) : boxQPMinimizer (-c) c Q g = uUnc :=
  boxQPMinimizer_eq_of_mem_of_eq_zero hQ (fun i ↦ by simpa [← abs_le] using hc i) heq

/-- Large-box limit: `boxQPMinimizer (fun _ ↦ -B) (fun _ ↦ B) Q g → uUnc` as `B → ∞`. -/
theorem tendsto_boxQPMinimizer_symm_atTop [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    {g uUnc : EuclideanSpace ℝ ι} (heq : Q.toEuclideanLin uUnc + g = 0) :
    Tendsto (fun B : ℝ ↦ boxQPMinimizer (fun _ ↦ -B) (fun _ ↦ B) Q g) atTop (𝓝 uUnc) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (∑ i : ι, |uUnc i|)] with B hB
  exact (boxQPMinimizer_symm_eq_of_abs_le (c := fun _ ↦ B) hQ heq fun i ↦
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (uUnc j)) (Finset.mem_univ i)).trans hB).symm

omit [Fintype ι] in
private lemma scalar_projIcc_kkt {l b d g : ℝ} (hlu : l ≤ b) (hd : 0 < d) :
    let u : ℝ := Set.projIcc l b hlu (-g / d)
    (0 < d * u + g → u = l) ∧ (d * u + g < 0 → u = b) := by
  dsimp only; refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · have hlt : -g / d < (Set.projIcc l b hlu (-g / d) : ℝ) := (div_lt_iff₀ hd).mpr (by linarith)
    by_contra hne
    rcases le_or_gt (-g / d) l with hle | hgt
    · exact hne (congrArg Subtype.val (Set.projIcc_of_le_left hlu hle))
    · rcases le_or_gt (-g / d) b with hleb | hgtb
      · linarith [congrArg Subtype.val (Set.projIcc_of_mem hlu ⟨hgt.le, hleb⟩)]
      · linarith [congrArg Subtype.val (Set.projIcc_of_right_le hlu hgtb.le)]
  · have hlt : (Set.projIcc l b hlu (-g / d) : ℝ) < -g / d := (lt_div_iff₀ hd).mpr (by linarith)
    by_contra hne
    rcases le_or_gt b (-g / d) with hge | hltb
    · exact hne (congrArg Subtype.val (Set.projIcc_of_right_le hlu hge))
    · rcases le_or_gt l (-g / d) with hgel | hltl
      · linarith [congrArg Subtype.val (Set.projIcc_of_mem hlu ⟨hgel, hltb.le⟩)]
      · linarith [congrArg Subtype.val (Set.projIcc_of_le_left hlu hltl.le),
          (Set.projIcc l b hlu (-g / d)).property.1]

private lemma boxQPMinimizer_apply_of_coord_grad [DecidableEq ι] {l b d : ι → ℝ}
    (hlu : ∀ i, l i ≤ b i) (hd : ∀ i, 0 < d i) {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (hgrad : ∀ (u : EuclideanSpace ℝ ι) (j : ι), (Q.toEuclideanLin u) j = d j * u j)
    (g : EuclideanSpace ℝ ι) (i : ι) :
    boxQPMinimizer l b Q g i = Set.projIcc (l i) (b i) (hlu i) (-g i / d i) := by
  let uStar : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 (fun j ↦ (Set.projIcc (l j) (b j) (hlu j) (-g j / d j) : ℝ))
  suffices hEq : uStar = boxQPMinimizer l b Q g by
    simpa [uStar] using congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hEq.symm
  rw [eq_boxQPMinimizer_iff hlu hQ, isBoxQPMinimizer_iff_coord hQ.posSemidef]
  refine ⟨fun j ↦ (Set.projIcc (l j) (b j) (hlu j) (-g j / d j)).property, fun j ↦ ?_⟩
  have hj : (Q.toEuclideanLin uStar + g) j = d j * uStar j + g j := by simp [hgrad uStar j]
  rw [hj]; exact scalar_projIcc_kkt (hlu j) (hd j)

/-- Closed-form coordinatewise solution for positive diagonal `Q = Matrix.diagonal d`. -/
theorem boxQPMinimizer_diagonal_apply [DecidableEq ι] {l b d : ι → ℝ} (hlu : ∀ i, l i ≤ b i)
    (hd : ∀ i, 0 < d i) (g : EuclideanSpace ℝ ι) (i : ι) :
    boxQPMinimizer l b (Matrix.diagonal d) g i =
      Set.projIcc (l i) (b i) (hlu i) (-g i / d i) :=
  boxQPMinimizer_apply_of_coord_grad hlu hd (Matrix.posDef_diagonal_iff.mpr hd)
    (fun u j ↦ by simp [Matrix.mulVec_diagonal]) g i

/-- Closed-form coordinatewise solution for any scalar-multiple operator `∀ x, Q *ᵥ x = α • x`
(`0 < α`), requiring no `[DecidableEq ι]` instance. -/
theorem boxQPMinimizer_of_toEuclideanLin_eq_smul_apply {l b : ι → ℝ} (hlu : ∀ i, l i ≤ b i)
    {Q : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α) (hQ_op : ∀ x : ι → ℝ, Q *ᵥ x = α • x)
    (g : EuclideanSpace ℝ ι) (i : ι) :
    boxQPMinimizer l b Q g i = Set.projIcc (l i) (b i) (hlu i) (-g i / α) := by
  classical
  have hentry : ∀ j k, Q k j = if k = j then α else 0 := fun j k ↦ by
    have h := congrFun (hQ_op (fun l ↦ if l = j then 1 else 0)) k
    simp only [Matrix.mulVec, dotProduct, mul_boole, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.smul_apply, smul_eq_mul] at h; exact h
  have hQ_herm : Q.IsHermitian := by
    ext j k; simp [Matrix.conjTranspose_apply, hentry j k, hentry k j, eq_comm]
  have hQ : Q.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hQ_herm, fun x hx ↦ ?_⟩
    obtain ⟨k, hxk⟩ : ∃ k, x k ≠ 0 := Function.ne_iff.mp hx
    rw [hQ_op x, dotProduct_smul, smul_eq_mul]
    exact mul_pos hα (by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial]
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
        ⟨k, Finset.mem_univ k, mul_self_pos.mpr hxk⟩)
  exact boxQPMinimizer_apply_of_coord_grad (d := fun _ ↦ α) hlu (fun _ ↦ hα) hQ
    (fun u j ↦ by change (Q *ᵥ u.ofLp) j = _; rw [hQ_op]; rfl) g i

/-- Closed-form coordinatewise solution for `Q = α • (1 : Matrix ι ι ℝ)` (`0 < α`). -/
theorem boxQPMinimizer_smul_one_apply [DecidableEq ι] {l b : ι → ℝ} (hlu : ∀ i, l i ≤ b i)
    {α : ℝ} (hα : 0 < α) (g : EuclideanSpace ℝ ι) (i : ι) :
    boxQPMinimizer l b (α • (1 : Matrix ι ι ℝ)) g i =
      Set.projIcc (l i) (b i) (hlu i) (-g i / α) :=
  boxQPMinimizer_of_toEuclideanLin_eq_smul_apply hlu hα
    (fun x ↦ by rw [Matrix.smul_mulVec, Matrix.one_mulVec]) g i

/-- Symmetric box Slater / Chebyshev inscribed-width margin $\min_{i \in \iota} c_i$. -/
def symmetricBoxSlaterMargin [Nonempty ι] (c : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty c

/-- Unapplied definitional equality for `Optimization.symmetricBoxSlaterMargin`. -/
theorem symmetricBoxSlaterMargin_def [Nonempty ι] :
    symmetricBoxSlaterMargin (ι := ι) = fun c ↦ Finset.univ.inf' Finset.univ_nonempty c := by rfl

/-- Evaluation formula for `Optimization.symmetricBoxSlaterMargin`. -/
@[simp, grind =] theorem symmetricBoxSlaterMargin_apply [Nonempty ι] (c : ι → ℝ) :
    symmetricBoxSlaterMargin c = Finset.univ.inf' Finset.univ_nonempty c := by rfl

/-- Upper bound `w ≤ symmetricBoxSlaterMargin c` for any feasible pair `(u, w)` satisfying
`∀ i, u i + w ≤ c i ∧ -u i + w ≤ c i`. -/
theorem le_symmetricBoxSlaterMargin_of_feasible [Nonempty ι] {c : ι → ℝ} {u : EuclideanSpace ℝ ι}
    {w : ℝ} (hfeas : ∀ i, u i + w ≤ c i ∧ -u i + w ≤ c i) : w ≤ symmetricBoxSlaterMargin c := by
  rw [symmetricBoxSlaterMargin_apply]
  exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by linarith [(hfeas i).1, (hfeas i).2]

/-- Feasibility of the centered pair `(0, symmetricBoxSlaterMargin c)`. -/
theorem zero_feasible_symmetricBoxSlaterMargin [Nonempty ι] (c : ι → ℝ) :
    ∀ i, (0 : EuclideanSpace ℝ ι) i + symmetricBoxSlaterMargin c ≤ c i ∧
      -(0 : EuclideanSpace ℝ ι) i + symmetricBoxSlaterMargin c ≤ c i := fun i ↦ by
  have hle : symmetricBoxSlaterMargin c ≤ c i := Finset.inf'_le c (Finset.mem_univ i)
  simp only [PiLp.zero_apply, zero_add, neg_zero]; exact ⟨hle, hle⟩

/-- Strict positivity `0 < symmetricBoxSlaterMargin c ↔ ∀ i, 0 < c i`. -/
theorem symmetricBoxSlaterMargin_pos_iff [Nonempty ι] {c : ι → ℝ} :
    0 < symmetricBoxSlaterMargin c ↔ ∀ i, 0 < c i := by
  rw [symmetricBoxSlaterMargin_apply, Finset.lt_inf'_iff]; simp

/-- `(0, symmetricBoxSlaterMargin c)` is the unique feasible pair `(u, w)` attaining
`w = symmetricBoxSlaterMargin c` if and only if `∀ i j, c i = c j`. -/
theorem unique_maximizer_symmetricBoxSlaterMargin_iff [Nonempty ι] {c : ι → ℝ} :
    (∀ (u : EuclideanSpace ℝ ι) (w : ℝ),
        (∀ i, u i + w ≤ c i ∧ -u i + w ≤ c i) →
          w = symmetricBoxSlaterMargin c → u = 0 ∧ w = symmetricBoxSlaterMargin c) ↔
      ∀ i j, c i = c j := by
  refine ⟨fun huniq i j ↦ ?_, fun hconst u w hfeas hw ↦ ⟨?_, hw⟩⟩
  · classical
    have hall : ∀ k, c k = symmetricBoxSlaterMargin c := fun k ↦ by
      set m : ℝ := symmetricBoxSlaterMargin c
      let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (Function.update 0 k (c k - m))
      have hfeas : ∀ l, u l + m ≤ c l ∧ -u l + m ≤ c l := fun l ↦ by
        have hm : m ≤ c l := Finset.inf'_le c (Finset.mem_univ l)
        by_cases hlk : l = k
        · subst hlk; simp only [u, Function.update_self]; exact ⟨by linarith, by linarith⟩
        · simp only [u, Function.update_of_ne hlk, Pi.zero_apply, zero_add, neg_zero]
          exact ⟨hm, hm⟩
      have huk : u k = 0 := by simp [(huniq u m hfeas rfl).1]
      simp only [u, Function.update_self] at huk; linarith
    rw [hall i, hall j]
  · ext i
    have hi : symmetricBoxSlaterMargin c = c i := by
      rw [symmetricBoxSlaterMargin_apply]
      exact le_antisymm (Finset.inf'_le c (Finset.mem_univ i))
        (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ by rw [hconst i j])
    have h1 := (hfeas i).1; have h2 := (hfeas i).2
    rw [hw, hi] at h1 h2; simp only [PiLp.zero_apply]; linarith

end SpecialRegimesAndSlater

/-! ### 5. Coupling and Sharpness Witnesses -/

section Witnesses

/-- Non-diagonal $2 \times 2$ positive-definite witness `Q = !![2, 1; 1, 2]` on `[-1, 1]^2` with
`g = (-6, 0)` where active constraint saturation on coordinate `0` couples into coordinate `1`:
`boxQPMinimizer` equals `(1, -1/2)`, differing from coordinatewise clipping `(1, -1)` of
`uUnc = (4, -2)`. -/
theorem boxQPMinimizer_coupled_fin2_witness :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let l : Fin 2 → ℝ := fun _ ↦ -1
    let b : Fin 2 → ℝ := fun _ ↦ 1
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-6, 0]
    let uUnc : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, -2]
    let uStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1 / 2]
    Q.PosDef ∧ Q.toEuclideanLin uUnc + g = 0 ∧ boxQPMinimizer l b Q g = uStar ∧
      boxQPMinimizer l b Q g 1 ≠ (Set.projIcc (-1 : ℝ) 1 (by norm_num) (uUnc 1) : ℝ) := by
  intro Q l b g uUnc uStar
  have hQ_herm : Q.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q]
  have hQ : Q.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hQ_herm, fun x hx ↦ ?_⟩
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h0; exact hx (by ext i; fin_cases i; exacts [h0.1, h0.2])
    have hdot : star x ⬝ᵥ (Q *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [Q, Fin.sum_univ_two, Matrix.mulVec, dotProduct]; ring
    rw [hdot]; rcases hne with h0 | h1 <;> positivity
  have hunc : Q.toEuclideanLin uUnc + g = 0 := by
    ext i; fin_cases i <;> simp [Q, g, uUnc] <;> norm_num
  have hlu : ∀ i : Fin 2, l i ≤ b i := fun _ ↦ by norm_num [l, b]
  have hmin : boxQPMinimizer l b Q g = uStar := by
    symm; rw [eq_boxQPMinimizer_iff hlu hQ, isBoxQPMinimizer_iff_coord hQ.posSemidef]
    refine ⟨Fin.forall_fin_two.mpr ⟨by simp [uStar, l, b], by simp [uStar, l, b]; norm_num⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · have hr0 : (Q.toEuclideanLin uStar + g) 0 = -9 / 2 := by simp [Q, g, uStar]; norm_num
      rw [hr0]; exact ⟨fun h ↦ by linarith, fun _ ↦ by simp [uStar, b]⟩
    · have hr1 : (Q.toEuclideanLin uStar + g) 1 = 0 := by simp [Q, g, uStar]
      rw [hr1]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hclip : (Set.projIcc (-1 : ℝ) 1 (by norm_num) (uUnc 1) : ℝ) = -1 :=
    congrArg Subtype.val (Set.projIcc_of_le_left (by norm_num) (by simp [uUnc]))
  refine ⟨hQ, hunc, hmin, ?_⟩
  rw [hmin, hclip]; simp only [uStar]; norm_num

/-- Sharpness witness when `Q.PosDef` is relaxed to `Q.PosSemidef`: `Q = 0, g = 0` on `[-1, 1]`
admits distinct minimizers `-1` and `1`. -/
theorem exists_ne_isBoxQPMinimizer_posSemidef_witness :
    let l : Fin 1 → ℝ := fun _ ↦ -1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 0
    let g : EuclideanSpace ℝ (Fin 1) := 0
    let u₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    let u₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    Q.PosSemidef ∧ (∀ i, l i ≤ b i) ∧ u₁ ≠ u₂ ∧
      IsBoxQPMinimizer l b Q g u₁ ∧ IsBoxQPMinimizer l b Q g u₂ ∧
      ¬ ∃! uStar, IsBoxQPMinimizer l b Q g uStar := by
  intro l b Q g u₁ u₂
  have hpsd : Q.PosSemidef := Matrix.PosSemidef.zero
  have hlu : ∀ i : Fin 1, l i ≤ b i := fun _ ↦ by norm_num [l, b]
  have hne : u₁ ≠ u₂ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [u₁, u₂] at h0; norm_num at h0
  have hmin1 : IsBoxQPMinimizer l b Q g u₁ :=
    (isBoxQPMinimizer_iff_inner_nonneg hpsd).mpr
      ⟨fun i ↦ by fin_cases i; simp [u₁, l, b], fun _ _ ↦ by simp [Q, g]⟩
  have hmin2 : IsBoxQPMinimizer l b Q g u₂ :=
    (isBoxQPMinimizer_iff_inner_nonneg hpsd).mpr
      ⟨fun i ↦ by fin_cases i; simp [u₂, l, b], fun _ _ ↦ by simp [Q, g]⟩
  exact ⟨hpsd, hlu, hne, hmin1, hmin2, fun hex ↦ hne (hex.unique hmin1 hmin2)⟩

end Witnesses

end Optimization
