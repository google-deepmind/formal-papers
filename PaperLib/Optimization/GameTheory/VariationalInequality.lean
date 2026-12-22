module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Hilbert Metric Projections and Hartman–Stampacchia–Lions Variational Inequalities

This module develops metric projections onto complete convex sets in real inner product spaces and
the existence, uniqueness, compactness, and fixed-point theory of Stampacchia variational
inequalities:

1. **Hilbert metric projection onto complete convex sets**: for any nonempty complete convex subset
   `K` of a real inner product space `E`, `GameTheory.hilbertProjection` selects the unique
   distance-minimizing point in `K`, characterized by the obtuse-angle variational inequality
   `inner ℝ (z - p) (y - p) ≤ 0` for all `y ∈ K`, and satisfies idempotence, firm
   non-expansiveness, `1`-Lipschitz continuity, and continuity.
2. **Variational inequalities and operator monotonicity**: Stampacchia variational inequality
   solutions (`GameTheory.IsVariationalInequalitySol`), monotone, strictly monotone, and
   `α`-strongly monotone operators on subsets (`GameTheory.IsMonotoneOperatorOn`,
   `GameTheory.IsStrictlyMonotoneOperatorOn`, `GameTheory.IsStronglyMonotoneOperatorOn`), the
   projected-gradient fixed-point reformulation `hilbertProjection K _ _ _ (x - γ • G x) = x` for
   `0 < γ`, and Minty's dual variational inequality characterization for continuous monotone
   operators on convex sets.
3. **Hartman–Stampacchia and Lions–Stampacchia theorems**: existence of variational inequality
   solutions for continuous operators on nonempty compact convex subsets of finite-dimensional real
   inner product spaces via Brouwer's fixed-point theorem
   (`TauCeti.brouwerFixedPoint_compactConvex`), compactness of the solution set on compact domains,
   uniqueness under strict monotonicity, strict contraction of the forward-backward operator at step
   size `α / L ^ 2`, and unique existence on arbitrary nonempty complete convex sets for strongly
   monotone Lipschitz operators via the Banach contraction mapping theorem.
4. **Nontrivial separation witnesses**: concrete positive and negative witnesses on
   `EuclideanSpace ℝ (Fin 2)` and `ℝ` separating monotone and `1`-Lipschitz operators from strictly
   and strongly monotone operators via the planar rotation `(x₀, x₁) ↦ (-x₁, x₀)`, demonstrating
   failure of existence for monotone `0`-Lipschitz constant drift `-1` on unbounded `ℝ` (and unit
   drift on `EuclideanSpace ℝ (Fin 2)`), and characterizing the exact three-point solution set
   `{-1, 0, 1}` of the continuous non-monotone map `x ↦ -x` on `[-1, 1]`.

## Main declarations

- `GameTheory.hilbertProjection`, `GameTheory.hilbertProjection_def`,
  `GameTheory.hilbertProjection_mem`, `GameTheory.norm_sub_hilbertProjection_eq_iInf`,
  `GameTheory.inner_hilbertProjection_le_zero`, `GameTheory.eq_hilbertProjection_iff`,
  `GameTheory.hilbertProjection_eq_self`, `GameTheory.hilbertProjection_idem`,
  `GameTheory.norm_hilbertProjection_sub_sq_le_inner`,
  `GameTheory.lipschitzWith_one_hilbertProjection`, `GameTheory.continuous_hilbertProjection`:
  metric projection onto nonempty complete convex sets and its analytic properties.
- `GameTheory.IsVariationalInequalitySol`, `GameTheory.isVariationalInequalitySol_def`,
  `GameTheory.isVariationalInequalitySol_iff`, `GameTheory.IsVariationalInequalitySol.mem`,
  `GameTheory.IsVariationalInequalitySol.inner_nonneg`,
  `GameTheory.IsMonotoneOperatorOn`, `GameTheory.isMonotoneOperatorOn_def`,
  `GameTheory.isMonotoneOperatorOn_iff`,
  `GameTheory.IsStrictlyMonotoneOperatorOn`, `GameTheory.isStrictlyMonotoneOperatorOn_def`,
  `GameTheory.isStrictlyMonotoneOperatorOn_iff`,
  `GameTheory.IsStrictlyMonotoneOperatorOn.isMonotoneOperatorOn`,
  `GameTheory.IsStronglyMonotoneOperatorOn`, `GameTheory.isStronglyMonotoneOperatorOn_def`,
  `GameTheory.isStronglyMonotoneOperatorOn_iff`,
  `GameTheory.IsStronglyMonotoneOperatorOn.isStrictlyMonotoneOperatorOn`,
  `GameTheory.IsStronglyMonotoneOperatorOn.isMonotoneOperatorOn`,
  `GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq`,
  `GameTheory.isVariationalInequalitySol_iff_minty`: variational inequality solutions, operator
  monotonicity hierarchy, projected fixed-point equivalence, and Minty's lemma.
- `GameTheory.exists_isVariationalInequalitySol_of_compact_convex`,
  `GameTheory.isCompact_setOf_isVariationalInequalitySol`,
  `GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn`,
  `GameTheory.norm_hilbertProjection_sub_smul_le`,
  `GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone`:
  Hartman–Stampacchia existence, solution-set compactness, strict-monotonicity uniqueness, and
  Lions–Stampacchia contraction unique existence.
- `GameTheory.planarSkew`, `GameTheory.planarSkew_def`, `GameTheory.planarSkew_apply_zero`,
  `GameTheory.planarSkew_apply_one`, `GameTheory.norm_planarSkew`,
  `GameTheory.lipschitzWith_one_planarSkew`, `GameTheory.lipschitzOnWith_one_planarSkew`,
  `GameTheory.isMonotoneOperatorOn_planarSkew`,
  `GameTheory.not_isStrictlyMonotoneOperatorOn_closedBall_planarSkew`,
  `GameTheory.not_isStronglyMonotoneOperatorOn_closedBall_planarSkew`,
  `GameTheory.isVariationalInequalitySol_closedBall_planarSkew_iff`,
  `GameTheory.isStronglyMonotoneOperatorOn_id`, `GameTheory.isStrictlyMonotoneOperatorOn_id`,
  `GameTheory.isMonotoneOperatorOn_univ_const_neg_one`,
  `GameTheory.lipschitzWith_zero_const_neg_one`,
  `GameTheory.not_exists_isVariationalInequalitySol_real_univ_const_neg_one`,
  `GameTheory.not_exists_isVariationalInequalitySol_univ_const`,
  `GameTheory.not_isMonotoneOperatorOn_Icc_neg`,
  `GameTheory.isVariationalInequalitySol_Icc_neg_iff`,
  `GameTheory.exists_ne_isVariationalInequalitySol_closedBall_neg`: nontrivial separation and
  sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` and `ℝ`.

## References

* Ekaterina Kotliarova, Alexander Gasnikov, Evgenia Gasnikova, Demyan Yarmoshik, *Finding
  equilibrium in two-stage traffic assignment model*, arXiv:2012.04516 (2020) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Topology

namespace GameTheory

section HilbertProjectionAndVI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Metric projection of a point `z : E` onto a nonempty complete convex subset `K` of a real inner
product space `E`, selecting the unique point in `K` minimizing `‖z - w‖` over `w ∈ K`. -/
noncomputable def hilbertProjection (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (z : E) : E :=
  (exists_norm_eq_iInf_of_complete_convex hne hcomp hconv z).choose

/-- Definitional unfolding of `GameTheory.hilbertProjection`. -/
theorem hilbertProjection_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (z : E) :
    hilbertProjection K hne hcomp hconv z =
      (exists_norm_eq_iInf_of_complete_convex hne hcomp hconv z).choose :=
  rfl

/-- The Hilbert metric projection of any `z : E` onto `K` belongs to `K`. -/
theorem hilbertProjection_mem (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (z : E) : hilbertProjection K hne hcomp hconv z ∈ K :=
  (exists_norm_eq_iInf_of_complete_convex hne hcomp hconv z).choose_spec.1

/-- The Hilbert metric projection `hilbertProjection K hne hcomp hconv z` attains the infimum
distance from `z` to `K`. -/
theorem norm_sub_hilbertProjection_eq_iInf (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (z : E) :
    ‖z - hilbertProjection K hne hcomp hconv z‖ = ⨅ w : ↥K, ‖z - w.val‖ :=
  (exists_norm_eq_iInf_of_complete_convex hne hcomp hconv z).choose_spec.2

/-- Obtuse-angle variational characterization of `GameTheory.hilbertProjection`: for every `y ∈ K`,
`inner ℝ (z - hilbertProjection K hne hcomp hconv z)
(y - hilbertProjection K hne hcomp hconv z) ≤ 0`. -/
theorem inner_hilbertProjection_le_zero {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (z : E) {y : E} (hy : y ∈ K) :
    inner ℝ (z - hilbertProjection K hne hcomp hconv z)
      (y - hilbertProjection K hne hcomp hconv z) ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hconv (hilbertProjection_mem K hne hcomp hconv z)).mp
    (norm_sub_hilbertProjection_eq_iInf K hne hcomp hconv z) y hy

/-- Unique characterization of the Hilbert metric projection: `p` equals
`hilbertProjection K hne hcomp hconv z` if and only if `p ∈ K` and `inner ℝ (z - p) (y - p) ≤ 0`
for every `y ∈ K`. -/
theorem eq_hilbertProjection_iff {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {z p : E} :
    p = hilbertProjection K hne hcomp hconv z ↔ p ∈ K ∧ ∀ y ∈ K, inner ℝ (z - p) (y - p) ≤ 0 := by
  refine ⟨?_, fun ⟨hp, hle⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨hilbertProjection_mem K hne hcomp hconv z,
      fun y hy ↦ inner_hilbertProjection_le_zero hne hcomp hconv z hy⟩
  · set q := hilbertProjection K hne hcomp hconv z
    have h₁ : inner ℝ (z - p) (q - p) ≤ 0 := hle q (hilbertProjection_mem K hne hcomp hconv z)
    have h₂ : inner ℝ (z - q) (p - q) ≤ 0 := inner_hilbertProjection_le_zero hne hcomp hconv z hp
    have hsub : (z - q) - (z - p) = p - q := by abel
    have hneg : q - p = -(p - q) := by abel
    rw [hneg, inner_neg_right] at h₁
    have hself : inner ℝ (p - q) (p - q) ≤ 0 := by
      calc inner ℝ (p - q) (p - q)
          = inner ℝ ((z - q) - (z - p)) (p - q) := by rw [hsub]
        _ = inner ℝ (z - q) (p - q) - inner ℝ (z - p) (p - q) := inner_sub_left _ _ _
        _ ≤ 0 := by linarith
    exact sub_eq_zero.mp (real_inner_self_nonpos.mp hself)

/-- Points already lying in `K` are fixed by `GameTheory.hilbertProjection`. -/
@[simp]
theorem hilbertProjection_eq_self {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {z : E} (hz : z ∈ K) :
    hilbertProjection K hne hcomp hconv z = z :=
  eq_comm.mp <| (eq_hilbertProjection_iff hne hcomp hconv).mpr ⟨hz, fun _ _ ↦ by simp⟩

/-- Idempotence of `GameTheory.hilbertProjection`. -/
@[simp]
theorem hilbertProjection_idem (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (z : E) :
    hilbertProjection K hne hcomp hconv (hilbertProjection K hne hcomp hconv z) =
      hilbertProjection K hne hcomp hconv z :=
  hilbertProjection_eq_self hne hcomp hconv (hilbertProjection_mem K hne hcomp hconv z)

/-- Firm non-expansiveness of `GameTheory.hilbertProjection`: the squared norm of the difference of
two projections onto `K` is bounded above by the inner product with the difference of inputs. -/
theorem norm_hilbertProjection_sub_sq_le_inner {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (z₁ z₂ : E) :
    ‖hilbertProjection K hne hcomp hconv z₁ - hilbertProjection K hne hcomp hconv z₂‖ ^ 2 ≤
      inner ℝ (z₁ - z₂)
        (hilbertProjection K hne hcomp hconv z₁ - hilbertProjection K hne hcomp hconv z₂) := by
  set p₁ := hilbertProjection K hne hcomp hconv z₁
  set p₂ := hilbertProjection K hne hcomp hconv z₂
  have h₁ : inner ℝ (z₁ - p₁) (p₂ - p₁) ≤ 0 :=
    inner_hilbertProjection_le_zero hne hcomp hconv z₁ (hilbertProjection_mem K hne hcomp hconv z₂)
  have h₂ : inner ℝ (z₂ - p₂) (p₁ - p₂) ≤ 0 :=
    inner_hilbertProjection_le_zero hne hcomp hconv z₂ (hilbertProjection_mem K hne hcomp hconv z₁)
  have hneg : p₂ - p₁ = -(p₁ - p₂) := by abel
  rw [hneg, inner_neg_right] at h₁
  have hsplit : (z₁ - p₁) - (z₂ - p₂) = (z₁ - z₂) - (p₁ - p₂) := by abel
  have hdiff : 0 ≤ inner ℝ ((z₁ - p₁) - (z₂ - p₂)) (p₁ - p₂) := by
    rw [inner_sub_left]
    linarith
  rw [hsplit, inner_sub_left, real_inner_self_eq_norm_sq] at hdiff
  linarith

/-- Non-expansiveness (`1`-Lipschitz continuity) of `GameTheory.hilbertProjection`. -/
theorem lipschitzWith_one_hilbertProjection (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) : LipschitzWith 1 (hilbertProjection K hne hcomp hconv) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z₁ z₂
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  set d := ‖hilbertProjection K hne hcomp hconv z₁ - hilbertProjection K hne hcomp hconv z₂‖
  rcases eq_or_lt_of_le (norm_nonneg (hilbertProjection K hne hcomp hconv z₁ -
      hilbertProjection K hne hcomp hconv z₂)) with h0 | hpos
  · linarith [norm_nonneg (z₁ - z₂)]
  · have hsq : d * d ≤ ‖z₁ - z₂‖ * d := by
      calc d * d = d ^ 2 := (sq d).symm
        _ ≤ inner ℝ (z₁ - z₂)
              (hilbertProjection K hne hcomp hconv z₁ - hilbertProjection K hne hcomp hconv z₂) :=
            norm_hilbertProjection_sub_sq_le_inner hne hcomp hconv z₁ z₂
        _ ≤ ‖z₁ - z₂‖ * d := real_inner_le_norm _ _
    exact le_of_mul_le_mul_right hsq hpos

/-- Continuity of `GameTheory.hilbertProjection` onto a nonempty complete convex set. -/
theorem continuous_hilbertProjection (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) : Continuous (hilbertProjection K hne hcomp hconv) :=
  (lipschitzWith_one_hilbertProjection K hne hcomp hconv).continuous

/-- A point `x : E` solves the Stampacchia variational inequality `VI(K, G)` on `K : Set E` for an
operator `G : E → E` if `x ∈ K` and `0 ≤ inner ℝ (G x) (y - x)` for all `y ∈ K`. -/
def IsVariationalInequalitySol (K : Set E) (G : E → E) (x : E) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, 0 ≤ inner ℝ (G x) (y - x)

/-- Definitional equality for `GameTheory.IsVariationalInequalitySol`. -/
lemma isVariationalInequalitySol_def (K : Set E) (G : E → E) (x : E) :
    IsVariationalInequalitySol K G x = (x ∈ K ∧ ∀ y ∈ K, 0 ≤ inner ℝ (G x) (y - x)) :=
  rfl

/-- Logical equivalence unfolding `GameTheory.IsVariationalInequalitySol`. -/
@[simp, grind =]
lemma isVariationalInequalitySol_iff {K : Set E} {G : E → E} {x : E} :
    IsVariationalInequalitySol K G x ↔ x ∈ K ∧ ∀ y ∈ K, 0 ≤ inner ℝ (G x) (y - x) :=
  Iff.rfl

/-- Any variational inequality solution `x` of `VI(K, G)` belongs to `K`. -/
lemma IsVariationalInequalitySol.mem {K : Set E} {G : E → E} {x : E}
    (h : IsVariationalInequalitySol K G x) : x ∈ K :=
  h.1

/-- Any variational inequality solution `x` of `VI(K, G)` satisfies `0 ≤ inner ℝ (G x) (y - x)` for
every `y ∈ K`. -/
lemma IsVariationalInequalitySol.inner_nonneg {K : Set E} {G : E → E} {x y : E}
    (h : IsVariationalInequalitySol K G x) (hy : y ∈ K) : 0 ≤ inner ℝ (G x) (y - x) :=
  h.2 y hy

/-- An operator `G : E → E` is monotone on `K : Set E` if `0 ≤ inner ℝ (G x - G y) (x - y)` for all
`x, y ∈ K`. -/
def IsMonotoneOperatorOn (K : Set E) (G : E → E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, 0 ≤ inner ℝ (G x - G y) (x - y)

/-- Definitional equality for `GameTheory.IsMonotoneOperatorOn`. -/
lemma isMonotoneOperatorOn_def (K : Set E) (G : E → E) :
    IsMonotoneOperatorOn K G = (∀ x ∈ K, ∀ y ∈ K, 0 ≤ inner ℝ (G x - G y) (x - y)) :=
  rfl

/-- Logical equivalence unfolding `GameTheory.IsMonotoneOperatorOn`. -/
@[simp, grind =]
lemma isMonotoneOperatorOn_iff {K : Set E} {G : E → E} :
    IsMonotoneOperatorOn K G ↔ ∀ x ∈ K, ∀ y ∈ K, 0 ≤ inner ℝ (G x - G y) (x - y) :=
  Iff.rfl

/-- An operator `G : E → E` is strictly monotone on `K : Set E` if
`0 < inner ℝ (G x - G y) (x - y)` for all distinct `x, y ∈ K`. -/
def IsStrictlyMonotoneOperatorOn (K : Set E) (G : E → E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, x ≠ y → 0 < inner ℝ (G x - G y) (x - y)

/-- Definitional equality for `GameTheory.IsStrictlyMonotoneOperatorOn`. -/
lemma isStrictlyMonotoneOperatorOn_def (K : Set E) (G : E → E) :
    IsStrictlyMonotoneOperatorOn K G =
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → 0 < inner ℝ (G x - G y) (x - y)) :=
  rfl

/-- Logical equivalence unfolding `GameTheory.IsStrictlyMonotoneOperatorOn`. -/
@[simp, grind =]
lemma isStrictlyMonotoneOperatorOn_iff {K : Set E} {G : E → E} :
    IsStrictlyMonotoneOperatorOn K G ↔
      ∀ x ∈ K, ∀ y ∈ K, x ≠ y → 0 < inner ℝ (G x - G y) (x - y) :=
  Iff.rfl

/-- Every strictly monotone operator on `K` is monotone on `K`. -/
theorem IsStrictlyMonotoneOperatorOn.isMonotoneOperatorOn {K : Set E} {G : E → E}
    (h : IsStrictlyMonotoneOperatorOn K G) : IsMonotoneOperatorOn K G := by
  intro x hx y hy
  rcases eq_or_ne x y with rfl | hne
  · simp
  · exact (h x hx y hy hne).le

/-- An operator `G : E → E` is `α`-strongly monotone on `K : Set E` if
`α * ‖x - y‖ ^ 2 ≤ inner ℝ (G x - G y) (x - y)` for all `x, y ∈ K`. -/
def IsStronglyMonotoneOperatorOn (K : Set E) (α : ℝ) (G : E → E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, α * ‖x - y‖ ^ 2 ≤ inner ℝ (G x - G y) (x - y)

/-- Definitional equality for `GameTheory.IsStronglyMonotoneOperatorOn`. -/
lemma isStronglyMonotoneOperatorOn_def (K : Set E) (α : ℝ) (G : E → E) :
    IsStronglyMonotoneOperatorOn K α G =
      (∀ x ∈ K, ∀ y ∈ K, α * ‖x - y‖ ^ 2 ≤ inner ℝ (G x - G y) (x - y)) :=
  rfl

/-- Logical equivalence unfolding `GameTheory.IsStronglyMonotoneOperatorOn`. -/
@[simp, grind =]
lemma isStronglyMonotoneOperatorOn_iff {K : Set E} {α : ℝ} {G : E → E} :
    IsStronglyMonotoneOperatorOn K α G ↔
      ∀ x ∈ K, ∀ y ∈ K, α * ‖x - y‖ ^ 2 ≤ inner ℝ (G x - G y) (x - y) :=
  Iff.rfl

/-- Every `α`-strongly monotone operator on `K` with modulus `0 < α` is strictly monotone on `K`. -/
theorem IsStronglyMonotoneOperatorOn.isStrictlyMonotoneOperatorOn {K : Set E} {α : ℝ} {G : E → E}
    (h : IsStronglyMonotoneOperatorOn K α G) (hα : 0 < α) :
    IsStrictlyMonotoneOperatorOn K G := by
  intro x hx y hy hne
  exact lt_of_lt_of_le (mul_pos hα (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))) (h x hx y hy)

/-- Every `α`-strongly monotone operator on `K` with `0 ≤ α` is monotone on `K`. -/
theorem IsStronglyMonotoneOperatorOn.isMonotoneOperatorOn {K : Set E} {α : ℝ} {G : E → E}
    (h : IsStronglyMonotoneOperatorOn K α G) (hα : 0 ≤ α) :
    IsMonotoneOperatorOn K G :=
  fun x hx y hy ↦ le_trans (mul_nonneg hα (sq_nonneg ‖x - y‖)) (h x hx y hy)

/-- Projected fixed-point reformulation of variational inequalities: for any step size `0 < γ`, `x`
solves `VI(K, G)` on a nonempty complete convex set `K` if and only if `x` is a fixed point of
`z ↦ hilbertProjection K hne hcomp hconv (z - γ • G z)`. -/
theorem isVariationalInequalitySol_iff_hilbertProjection_eq {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {G : E → E} {γ : ℝ} (hγ : 0 < γ) {x : E} :
    IsVariationalInequalitySol K G x ↔
      hilbertProjection K hne hcomp hconv (x - γ • G x) = x := by
  rw [isVariationalInequalitySol_iff, eq_comm, eq_hilbertProjection_iff hne hcomp hconv]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos]
  exact (mul_nonneg_iff_of_pos_left hγ).symm

/-- **Minty's variational inequality lemma**: for an operator `G : E → E` that is monotone and
continuous on a convex set `K`, a point `x` solves the Stampacchia variational inequality `VI(K, G)`
if and only if `x ∈ K` and `0 ≤ inner ℝ (G y) (y - x)` for all `y ∈ K`. -/
theorem isVariationalInequalitySol_iff_minty {K : Set E} (hconv : Convex ℝ K) {G : E → E}
    (hmono : IsMonotoneOperatorOn K G) (hcont : ContinuousOn G K) {x : E} :
    IsVariationalInequalitySol K G x ↔ x ∈ K ∧ ∀ y ∈ K, 0 ≤ inner ℝ (G y) (y - x) := by
  refine ⟨fun ⟨hx, hvi⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩, fun ⟨hx, hminty⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
  · have hm := hmono y hy x hx
    rw [inner_sub_left] at hm
    linarith [hvi y hy]
  · let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let z : ℕ → E := fun n ↦ (1 - t n) • x + t n • y
    have ht_pos : ∀ n, 0 < t n := fun _ ↦ Nat.one_div_pos_of_nat
    have ht_le : ∀ n, t n ≤ 1 := fun n ↦
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hz_mem : ∀ n, z n ∈ K := fun n ↦
      hconv hx hy (sub_nonneg.mpr (ht_le n)) (ht_pos n).le (sub_add_cancel 1 (t n))
    have hnonneg : ∀ n, 0 ≤ inner ℝ (G (z n)) (y - x) := by
      intro n
      have hsub : z n - x = t n • (y - x) := by
        dsimp only [z]
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hm := hminty (z n) (hz_mem n)
      rw [hsub, real_inner_smul_right] at hm
      exact (mul_nonneg_iff_of_pos_left (ht_pos n)).mp hm
    have ht_lim : Filter.Tendsto t Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hz_lim : Filter.Tendsto z Filter.atTop (𝓝 x) := by
      have h1 : Filter.Tendsto (fun n ↦ (1 - t n) • x + t n • y) Filter.atTop
          (𝓝 ((1 - (0 : ℝ)) • x + (0 : ℝ) • y)) :=
        ((tendsto_const_nhds.sub ht_lim).smul_const x).add (ht_lim.smul_const y)
      simpa using h1
    have hz_within : Filter.Tendsto z Filter.atTop (𝓝[K] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hz_lim, Filter.Eventually.of_forall hz_mem⟩
    have hG_lim : Filter.Tendsto (fun n ↦ G (z n)) Filter.atTop (𝓝 (G x)) :=
      (hcont x hx).tendsto.comp hz_within
    exact ge_of_tendsto' (Filter.Tendsto.inner hG_lim tendsto_const_nhds) hnonneg

/-- **Hartman–Stampacchia theorem**: if `K` is a nonempty compact convex subset of a
finite-dimensional real inner product space `E` and `G : E → E` is continuous on `K`, then there
exists at least one solution `x` to `VI(K, G)`. -/
theorem exists_isVariationalInequalitySol_of_compact_convex [FiniteDimensional ℝ E] {K : Set E}
    (hne : K.Nonempty) (hcomp : IsCompact K) (hconv : Convex ℝ K) {G : E → E}
    (hG : ContinuousOn G K) : ∃ x, IsVariationalInequalitySol K G x := by
  have hcpl : IsComplete K := hcomp.isComplete
  let F : E → E := fun x ↦ hilbertProjection K hne hcpl hconv (x - (1 : ℝ) • G x)
  have hmaps : Set.MapsTo F K K := fun _ _ ↦ hilbertProjection_mem K hne hcpl hconv _
  have hF_cont : ContinuousOn F K :=
    (continuous_hilbertProjection K hne hcpl hconv).comp_continuousOn
      (continuousOn_id.sub (continuousOn_const.smul hG))
  obtain ⟨x, hx⟩ := TauCeti.brouwerFixedPoint_compactConvex hcomp hconv hne
    ⟨hmaps.restrict F K K, hF_cont.mapsToRestrict hmaps⟩
  exact ⟨x.val, (isVariationalInequalitySol_iff_hilbertProjection_eq hne hcpl hconv one_pos).mpr
    (congrArg Subtype.val hx)⟩

/-- For any compact subset `K` of a real inner product space `E` and any operator `G : E → E`
continuous on `K`, the solution set `{x : E | IsVariationalInequalitySol K G x}` is compact. -/
theorem isCompact_setOf_isVariationalInequalitySol {K : Set E} (hcomp : IsCompact K) {G : E → E}
    (hG : ContinuousOn G K) : IsCompact {x : E | IsVariationalInequalitySol K G x} := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hcomp
  let S : Set ↥K := ⋂ y : ↥K, {x : ↥K | 0 ≤ inner ℝ (G x.val) (y.val - x.val)}
  have hS_closed : IsClosed S := isClosed_iInter fun y ↦
    isClosed_le continuous_const
      ((continuousOn_iff_continuous_domRestrict.mp hG).inner
        (continuous_const.sub continuous_subtypeVal))
  have hS_img : Subtype.val '' S = {x : E | IsVariationalInequalitySol K G x} := by
    ext x
    simp only [S, Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq,
      isVariationalInequalitySol_iff, Subtype.exists]
    refine ⟨fun ⟨w, hw, hforall, hwx⟩ ↦ ?_, fun ⟨hxK, hvi⟩ ↦ ⟨x, hxK, fun y ↦ hvi y.val y.property,
      rfl⟩⟩
    subst hwx
    exact ⟨hw, fun y hy ↦ hforall ⟨y, hy⟩⟩
  rw [← hS_img]
  exact hS_closed.isCompact.image continuous_subtypeVal

/-- Uniqueness of variational inequality solutions for strictly monotone operators: if `G` is
strictly monotone on `K`, any two solutions `x₁, x₂` of `VI(K, G)` are equal. -/
theorem eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn {K : Set E} {G : E → E}
    (hstrict : IsStrictlyMonotoneOperatorOn K G) {x₁ x₂ : E}
    (hx₁ : IsVariationalInequalitySol K G x₁) (hx₂ : IsVariationalInequalitySol K G x₂) :
    x₁ = x₂ := by
  by_contra hne
  have hpos := hstrict x₁ hx₁.1 x₂ hx₂.1 hne
  have h₁ := hx₁.2 x₂ hx₂.1
  have h₂ := hx₂.2 x₁ hx₁.1
  have hneg : x₂ - x₁ = -(x₁ - x₂) := by abel
  rw [hneg, inner_neg_right] at h₁
  rw [inner_sub_left] at hpos
  linarith

/-- Contraction estimate for the projected forward-backward step on a nonempty complete convex set
`K`: if `G` is `α`-strongly monotone (`0 < α`) and `L`-Lipschitz (`α ≤ L`) on `K`, then the map
`x ↦ hilbertProjection K hne hcomp hconv (x - (α / L ^ 2) • G x)` contracts on `K` with factor
`Real.sqrt (1 - α ^ 2 / L ^ 2)`. -/
theorem norm_hilbertProjection_sub_smul_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {α L : ℝ} (hα : 0 < α) (hL : α ≤ L)
    (hstrong : IsStronglyMonotoneOperatorOn K α G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ‖hilbertProjection K hne hcomp hconv (x - (α / L ^ 2) • G x) -
        hilbertProjection K hne hcomp hconv (y - (α / L ^ 2) • G y)‖ ≤
      Real.sqrt (1 - α ^ 2 / L ^ 2) * ‖x - y‖ := by
  have hL_pos : 0 < L := lt_of_lt_of_le hα hL
  set γ := α / L ^ 2
  have hγ_nonneg : 0 ≤ γ := div_nonneg hα.le (sq_nonneg L)
  set d := ‖hilbertProjection K hne hcomp hconv (x - γ • G x) -
      hilbertProjection K hne hcomp hconv (y - γ • G y)‖
  have hd_le : d ≤ ‖(x - y) - γ • (G x - G y)‖ := by
    have h1 := (lipschitzWith_one_hilbertProjection K hne hcomp hconv).dist_le_mul
      (x - γ • G x) (y - γ • G y)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
    have hrew : (x - γ • G x) - (y - γ • G y) = (x - y) - γ • (G x - G y) := by
      rw [smul_sub]
      abel
    rwa [hrew] at h1
  have hG_sq : ‖G x - G y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
    have h0 := norm_nonneg (G x - G y)
    have h1 := hlip x hx y hy
    nlinarith
  have hd_sq : d ^ 2 ≤ (1 - α ^ 2 / L ^ 2) * ‖x - y‖ ^ 2 := by
    have h1 : d ^ 2 ≤ ‖(x - y) - γ • (G x - G y)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd_le 2
    have hexp : ‖(x - y) - γ • (G x - G y)‖ ^ 2 =
        ‖x - y‖ ^ 2 - 2 * (γ * inner ℝ (G x - G y) (x - y)) + γ ^ 2 * ‖G x - G y‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - y), norm_smul,
        Real.norm_of_nonneg hγ_nonneg, mul_pow]
    have hstr := hstrong x hx y hy
    have hcoef : (1 - 2 * γ * α + γ ^ 2 * L ^ 2) = 1 - α ^ 2 / L ^ 2 := by
      have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL_pos.ne'
      dsimp only [γ]
      field_simp
      ring
    nlinarith [sq_nonneg γ]
  have hrad_nonneg : 0 ≤ 1 - α ^ 2 / L ^ 2 := by
    have hαL : α ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hα.le hL 2
    have hdiv : α ^ 2 / L ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hL_pos)).mpr hαL
    linarith
  have hrhs_nonneg : 0 ≤ Real.sqrt (1 - α ^ 2 / L ^ 2) * ‖x - y‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hrhs_sq : (Real.sqrt (1 - α ^ 2 / L ^ 2) * ‖x - y‖) ^ 2 =
      (1 - α ^ 2 / L ^ 2) * ‖x - y‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_nonneg]
  nlinarith [norm_nonneg (hilbertProjection K hne hcomp hconv (x - γ • G x) -
    hilbertProjection K hne hcomp hconv (y - γ • G y))]

/-- **Lions–Stampacchia theorem** for strongly monotone Lipschitz operators: if `K` is a nonempty
complete convex subset of a real inner product space `E` and `G : E → E` is `α`-strongly monotone
(`0 < α`) and `L`-Lipschitz (`α ≤ L`) on `K`, then `VI(K, G)` admits a unique solution. -/
theorem existsUnique_isVariationalInequalitySol_of_stronglyMonotone {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {G : E → E} {α L : ℝ} (hα : 0 < α) (hL : α ≤ L)
    (hstrong : IsStronglyMonotoneOperatorOn K α G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖) :
    ∃! x, IsVariationalInequalitySol K G x := by
  have hL_pos : 0 < L := lt_of_lt_of_le hα hL
  set γ := α / L ^ 2
  have hγ : 0 < γ := div_pos hα (sq_pos_of_pos hL_pos)
  let T : E → E := fun x ↦ hilbertProjection K hne hcomp hconv (x - γ • G x)
  have hsf : Set.MapsTo T K K := fun _ _ ↦ hilbertProjection_mem K hne hcomp hconv _
  let c : NNReal := ⟨Real.sqrt (1 - α ^ 2 / L ^ 2), Real.sqrt_nonneg _⟩
  have hc_lt : c < 1 := by
    change Real.sqrt (1 - α ^ 2 / L ^ 2) < 1
    have hdiv_pos : 0 < α ^ 2 / L ^ 2 := div_pos (sq_pos_of_pos hα) (sq_pos_of_pos hL_pos)
    have hrad_nonneg : 0 ≤ 1 - α ^ 2 / L ^ 2 := by
      have hαL : α ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hα.le hL 2
      have hdiv : α ^ 2 / L ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hL_pos)).mpr hαL
      linarith
    calc Real.sqrt (1 - α ^ 2 / L ^ 2)
        < Real.sqrt 1 := Real.sqrt_lt_sqrt hrad_nonneg (by linarith)
      _ = 1 := Real.sqrt_one
  have hlip_T : LipschitzWith c (hsf.restrict T K K) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      Set.MapsTo.val_restrict_apply, Set.MapsTo.val_restrict_apply]
    dsimp only [T, c, γ]
    exact norm_hilbertProjection_sub_smul_le hne hcomp hconv hα hL hstrong hlip u.property
      v.property
  have hcontract : ContractingWith c (hsf.restrict T K K) := ⟨hc_lt, hlip_T⟩
  have ⟨x₀, hx₀⟩ := hne
  obtain ⟨x_star, -, hx_fix, -, -⟩ :=
    hcontract.exists_fixedPoint' hcomp hsf hx₀ (edist_ne_top x₀ (T x₀))
  have hx_vi : IsVariationalInequalitySol K G x_star :=
    (isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv hγ).mpr hx_fix
  exact ⟨x_star, hx_vi, fun y hy ↦
    eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
      (hstrong.isStrictlyMonotoneOperatorOn hα) hy hx_vi⟩

end HilbertProjectionAndVI

section SeparationWitnesses

/-- The planar skew-symmetric rotation operator `(x₀, x₁) ↦ (-x₁, x₀)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarSkew (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 1, x 0]

/-- Definitional unfolding of `GameTheory.planarSkew`. -/
lemma planarSkew_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarSkew x = WithLp.toLp 2 ![-x 1, x 0] :=
  rfl

/-- First coordinate of `GameTheory.planarSkew x`. -/
@[simp, grind =]
lemma planarSkew_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarSkew x 0 = -x 1 :=
  rfl

/-- Second coordinate of `GameTheory.planarSkew x`. -/
@[simp, grind =]
lemma planarSkew_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarSkew x 1 = x 0 :=
  rfl

private lemma inner_planarSkew (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (planarSkew x) y = -x 1 * y 0 + x 0 * y 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, planarSkew]
  ring

private lemma planarSkew_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    planarSkew x - planarSkew y = planarSkew (x - y) := by
  ext i
  fin_cases i
  · change -x 1 - -y 1 = -(x 1 - y 1)
    ring
  · rfl

/-- The planar skew-symmetric rotation `GameTheory.planarSkew` preserves Euclidean norms. -/
@[simp]
theorem norm_planarSkew (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarSkew x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.isValue, planarSkew_apply_zero,
    planarSkew_apply_one, Real.norm_eq_abs, sq_abs]
  congr 1
  ring

/-- The planar skew-symmetric rotation `GameTheory.planarSkew` is globally `1`-Lipschitz. -/
theorem lipschitzWith_one_planarSkew : LipschitzWith 1 planarSkew := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, planarSkew_sub, norm_planarSkew, le_rfl]

/-- The planar skew-symmetric rotation `GameTheory.planarSkew` is `1`-Lipschitz on every subset `K`
of `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzOnWith_one_planarSkew (K : Set (EuclideanSpace ℝ (Fin 2))) :
    LipschitzOnWith 1 planarSkew K :=
  lipschitzWith_one_planarSkew.lipschitzOnWith

private lemma norm_single_zero_one :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
  simp

private lemma single_zero_one_ne_zero :
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
  intro h
  have hval : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) 0 =
      (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) h
  simp at hval

/-- The skew-symmetric rotation `planarSkew` is monotone on every subset of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isMonotoneOperatorOn_planarSkew (K : Set (EuclideanSpace ℝ (Fin 2))) :
    IsMonotoneOperatorOn K planarSkew := by
  intro x _ y _
  rw [planarSkew_sub, inner_planarSkew]
  linarith

/-- On the unit closed ball in `EuclideanSpace ℝ (Fin 2)`, `planarSkew` is not strictly monotone
(separating monotone operators from strictly monotone operators). -/
theorem not_isStrictlyMonotoneOperatorOn_closedBall_planarSkew :
    ¬ IsStrictlyMonotoneOperatorOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        planarSkew := by
  intro hstrict
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_mem : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [e₀, Metric.mem_closedBall, dist_zero_right]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Metric.mem_closedBall_self zero_le_one
  have hpos := hstrict e₀ he₀_mem 0 h0_mem single_zero_one_ne_zero
  have hzero : planarSkew 0 = 0 := by
    ext i
    fin_cases i
    · exact neg_zero
    · rfl
  rw [hzero, sub_zero, sub_zero, inner_planarSkew] at hpos
  linarith

/-- On the unit closed ball in `EuclideanSpace ℝ (Fin 2)`, `planarSkew` is not `α`-strongly monotone
for any `0 < α`. -/
theorem not_isStronglyMonotoneOperatorOn_closedBall_planarSkew {α : ℝ} (hα : 0 < α) :
    ¬ IsStronglyMonotoneOperatorOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) α
        planarSkew :=
  fun hstrong ↦ not_isStrictlyMonotoneOperatorOn_closedBall_planarSkew
    (hstrong.isStrictlyMonotoneOperatorOn hα)

/-- Even though `planarSkew` is not strictly monotone on the unit closed ball in
`EuclideanSpace ℝ (Fin 2)`, `0` is its unique variational inequality solution on
`Metric.closedBall 0 1`. -/
theorem isVariationalInequalitySol_closedBall_planarSkew_iff
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsVariationalInequalitySol (Metric.closedBall 0 1) planarSkew x ↔ x = 0 := by
  refine ⟨fun ⟨hx, hvi⟩ ↦ ?_, ?_⟩
  · have hnorm_x : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hy_mem : -planarSkew x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_planarSkew] using hnorm_x
    have htest := hvi (-planarSkew x) hy_mem
    rw [inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq, inner_planarSkew] at htest
    have hsq0 : ‖planarSkew x‖ ^ 2 ≤ 0 := by linarith
    have hp0 : planarSkew x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (planarSkew x)])
    ext i
    fin_cases i
    · have h1 : planarSkew x 1 = 0 := by rw [hp0]; rfl
      simpa using h1
    · have h0 : planarSkew x 0 = 0 := by rw [hp0]; rfl
      simpa using h0
  · rintro rfl
    refine ⟨Metric.mem_closedBall_self zero_le_one, fun y _ ↦ ?_⟩
    rw [inner_planarSkew]
    simp

/-- The identity operator on `EuclideanSpace ℝ (Fin 2)` is `1`-strongly monotone on every subset
`K`, providing an active positive witness for `GameTheory.IsStronglyMonotoneOperatorOn`. -/
theorem isStronglyMonotoneOperatorOn_id (K : Set (EuclideanSpace ℝ (Fin 2))) :
    IsStronglyMonotoneOperatorOn K 1 id := by
  intro x _ y _
  simp

/-- The identity operator on `EuclideanSpace ℝ (Fin 2)` is strictly monotone on every subset `K`,
providing an active positive witness for `GameTheory.IsStrictlyMonotoneOperatorOn`. -/
theorem isStrictlyMonotoneOperatorOn_id (K : Set (EuclideanSpace ℝ (Fin 2))) :
    IsStrictlyMonotoneOperatorOn K id :=
  (isStronglyMonotoneOperatorOn_id K).isStrictlyMonotoneOperatorOn one_pos

/-- The constant drift `x ↦ -1` on `ℝ` is monotone on `Set.univ : Set ℝ`. -/
theorem isMonotoneOperatorOn_univ_const_neg_one :
    IsMonotoneOperatorOn (Set.univ : Set ℝ) (fun _ : ℝ ↦ -1) := by
  intro _ _ _ _
  simp

/-- The constant drift `x ↦ -1` on `ℝ` is `0`-Lipschitz continuous. -/
theorem lipschitzWith_zero_const_neg_one :
    LipschitzWith 0 (fun _ : ℝ ↦ (-1 : ℝ)) :=
  LipschitzWith.const (-1)

/-- Constant drift `x ↦ -1` on the complete convex set `Set.univ : Set ℝ` is monotone and
`0`-Lipschitz continuous yet admits no variational inequality solution, showing that neither
compactness in Hartman–Stampacchia nor `0 < α` strong monotonicity in Lions–Stampacchia can be
omitted. -/
theorem not_exists_isVariationalInequalitySol_real_univ_const_neg_one :
    ¬ ∃ x : ℝ, IsVariationalInequalitySol (Set.univ : Set ℝ) (fun _ : ℝ ↦ -1) x := by
  rintro ⟨x, -, hvi⟩
  have h := hvi (x + 1) (Set.mem_univ _)
  simp only [add_sub_cancel_left, RCLike.inner_apply, conj_trivial] at h
  linarith

/-- Constant unit drift `fun _ ↦ EuclideanSpace.single 0 1` on the unbounded complete convex set
`Set.univ : Set (EuclideanSpace ℝ (Fin 2))` admits no variational inequality solution. -/
theorem not_exists_isVariationalInequalitySol_univ_const :
    ¬ ∃ x : EuclideanSpace ℝ (Fin 2),
        IsVariationalInequalitySol Set.univ (fun _ ↦ EuclideanSpace.single 0 1) x := by
  rintro ⟨x, -, hvi⟩
  let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have h := hvi (x - c) (Set.mem_univ _)
  have hsub : (x - c) - x = -c := by abel
  rw [hsub, inner_neg_right, real_inner_self_eq_norm_sq, norm_single_zero_one] at h
  norm_num at h

/-- On `[-1, 1] ⊆ ℝ`, the continuous reflection operator `x ↦ -x` is not monotone. -/
theorem not_isMonotoneOperatorOn_Icc_neg :
    ¬ IsMonotoneOperatorOn (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ -x) := by
  intro hmono
  have hm := hmono 1 (by norm_num) 0 (by norm_num)
  simp only [neg_zero, sub_zero, RCLike.inner_apply, conj_trivial] at hm
  linarith

/-- On `[-1, 1] ⊆ ℝ`, the continuous non-monotone operator `y ↦ -y` has exact three-element
variational inequality solution set `{-1, 0, 1}`. -/
theorem isVariationalInequalitySol_Icc_neg_iff {x : ℝ} :
    IsVariationalInequalitySol (Set.Icc (-1 : ℝ) 1) (fun y : ℝ ↦ -y) x ↔
      x = -1 ∨ x = 0 ∨ x = 1 := by
  refine ⟨fun ⟨⟨hx_lo, hx_hi⟩, hvi⟩ ↦ ?_, ?_⟩
  · have h_neg_one : 0 ≤ (-1 - x) * -x := by
      simpa [RCLike.inner_apply] using hvi (-1) (by norm_num)
    have h_one : 0 ≤ (1 - x) * -x := by
      simpa [RCLike.inner_apply] using hvi 1 (by norm_num)
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · exact Or.inl (by nlinarith)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by nlinarith))
  · rintro (rfl | rfl | rfl)
    · refine ⟨by norm_num, fun y ⟨hy_lo, _⟩ ↦ ?_⟩
      simp only [RCLike.inner_apply, conj_trivial]
      linarith
    · refine ⟨by norm_num, fun y _ ↦ ?_⟩
      simp
    · refine ⟨by norm_num, fun y ⟨_, hy_hi⟩ ↦ ?_⟩
      simp only [RCLike.inner_apply, conj_trivial]
      linarith

/-- On the nonempty compact convex unit ball `Metric.closedBall 0 1` in
`EuclideanSpace ℝ (Fin 2)`, the continuous non-monotone operator `x ↦ -x` admits distinct
variational inequality solutions `0` and `EuclideanSpace.single 0 1`, showing that strict
monotonicity cannot be omitted from uniqueness. -/
theorem exists_ne_isVariationalInequalitySol_closedBall_neg :
    ¬ IsMonotoneOperatorOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun x ↦ -x) ∧
      ∃ x₁ x₂ : EuclideanSpace ℝ (Fin 2), x₁ ≠ x₂ ∧
        IsVariationalInequalitySol (Metric.closedBall 0 1) (fun x ↦ -x) x₁ ∧
        IsVariationalInequalitySol (Metric.closedBall 0 1) (fun x ↦ -x) x₂ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_mem : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [e₀, Metric.mem_closedBall, dist_zero_right]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Metric.mem_closedBall_self zero_le_one
  refine ⟨fun hmono ↦ ?_, 0, e₀, single_zero_one_ne_zero.symm,
    ⟨h0_mem, fun _ _ ↦ by simp⟩, ⟨he₀_mem, fun y hy ↦ ?_⟩⟩
  · have hm := hmono e₀ he₀_mem 0 h0_mem
    simp only [e₀, neg_zero, sub_zero, inner_neg_left, real_inner_self_eq_norm_sq,
      norm_single_zero_one] at hm
    norm_num at hm
  · have hy_norm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hcs : inner ℝ e₀ y ≤ 1 := by
      calc inner ℝ e₀ y ≤ ‖e₀‖ * ‖y‖ := real_inner_le_norm e₀ y
        _ ≤ 1 * 1 := by rw [show ‖e₀‖ = 1 from norm_single_zero_one]; linarith
        _ = 1 := one_mul 1
    rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
      show ‖e₀‖ = 1 from norm_single_zero_one]
    linarith

end SeparationWitnesses

end GameTheory

end
