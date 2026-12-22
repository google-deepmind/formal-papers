module

public import PaperLib.Algebra.Order.ConePart
public import PaperLib.Topology.MetricSpace.WeakMetric
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The Positive Orthant and Thompson Part Metric

This module develops the open positive orthant `Metric.PosOrthant`, its identification with the
interior Birkhoff–Thompson part of `PointedCone.positive ℝ (ι → ℝ)`, the Thompson part distance
`Metric.thompsonDist` built directly on `Metric.symLogSupRatio`, its logarithmic isometry with the
supremum norm on `ι → ℝ`, compactness of closed Thompson balls `Metric.closedThompsonBall`,
topological equivalence with the ambient `Pi` norm topology, and the Banach contraction principle
in the Thompson metric.

To avoid a diamond with `Subtype.metricSpace` on `{x : ι → ℝ // x ∈ PosOrthant ι}`,
`Metric.thompsonDist` is defined directly on `ι → ℝ` as a guarded metric function on
`PosOrthant ι` rather than via a competing `MetricSpace` instance.

## Main declarations

- `Metric.PosOrthant`, `Metric.posOrthant_def`, `Metric.mem_posOrthant_iff`: the open positive
  orthant $\{x : \iota \to \mathbb{R} \mid \forall i,\; 0 < x_i\}$, together with
  `Metric.one_mem_posOrthant`, `Metric.convex_posOrthant`, `Metric.isOpen_posOrthant`,
  `Metric.PosOrthant.smul_mem`, `Metric.PosOrthant.add_mem`, `Metric.exp_mem_posOrthant`,
  `Metric.exists_ball_subset_posOrthant`, `Metric.mem_posOrthant_iff_samePart_one`, and
  `Metric.PosOrthant.samePart`.
- `Metric.thompsonDist`, `Metric.thompsonDist_def`, `Metric.thompsonDist_comm`,
  `Metric.thompsonDist_self`, `Metric.thompsonDist_smul_left_right`: Thompson part distance
  $\max(\log\sup_i (x_i/z_i), \log\sup_i (z_i/x_i))$.
- `Metric.thompsonDist_eq_norm_log_div`, `Metric.thompsonDist_eq_norm_log_sub`,
  `Metric.thompsonDist_eq_dist_log`, `Metric.thompsonDist_eq_sup'_abs_log`,
  `Metric.thompsonDist_exp_eq_norm_sub`: finite-dimensional logarithmic isometry with the `Pi`
  supremum norm.
- `Metric.thompsonDist_nonneg`, `Metric.thompsonDist_triangle`,
  `Metric.thompsonDist_eq_zero_iff`, `Metric.thompsonDist_pos_iff`,
  `Metric.thompsonDist_le_iff`, `Metric.thompsonDist_lt_iff`,
  `Metric.thompsonDist_le_iff_exp_mul`, `Metric.thompsonDist_lt_iff_exp_mul`: guarded metric
  axioms and multiplicative exponential characterizations on `PosOrthant ι`.
- `Metric.closedThompsonBall`, `Metric.closedThompsonBall_def`,
  `Metric.mem_closedThompsonBall_iff`, `Metric.self_mem_closedThompsonBall`,
  `Metric.mem_closedThompsonBall_iff_exp_bounds`, `Metric.closedThompsonBall_eq_pi_Icc`,
  `Metric.isClosed_closedThompsonBall`, `Metric.isCompact_closedThompsonBall`,
  `Metric.continuousOn_thompsonDist_right`, `Metric.continuousOn_thompsonDist_left`: closed
  Thompson balls, compactness, and continuity of `thompsonDist`.
- `Metric.exists_thompsonDist_lt_of_dist_lt`, `Metric.exists_dist_lt_of_thompsonDist_lt`,
  `Metric.tendsto_thompsonDist_zero_iff`: equivalence between the Thompson metric and the ambient
  `Pi` norm topology on `PosOrthant ι`.
- `Metric.eq_of_isFixedPt_thompson_strictContraction`,
  `Metric.existsUnique_isFixedPt_of_thompson_contraction`,
  `Metric.existsUnique_isFixedPt_of_thompson_contraction_posOrthant`: fixed-point uniqueness for
  strict Thompson contractions and the Banach contraction principle in the Thompson metric.
- `Metric.thompsonDist_one_exp_one_finTwo`,
  `Metric.zero_notMem_posOrthant_and_thompsonDist_eq_zero_finTwo`,
  `Metric.existsUnique_isFixedPt_sqrt_mul_finTwo`: nontrivial positive and negative witnesses on
  `Fin 2`.

## References

* Eduardo D. Sontag, *Global stability of Michaelis-Menten networks*, arXiv:2610.24351 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Metric

/-! ### Open Positive Orthant -/

section PosOrthant

variable {ι : Type*}

/-- The open positive orthant $\{x : \iota \to \mathbb{R} \mid \forall i,\; 0 < x_i\}$ in
$\mathbb{R}^\iota$. -/
def PosOrthant (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, 0 < x i}

lemma posOrthant_def (ι : Type*) : PosOrthant ι = {x : ι → ℝ | ∀ i, 0 < x i} :=
  rfl

@[simp, grind =]
lemma mem_posOrthant_iff {x : ι → ℝ} : x ∈ PosOrthant ι ↔ ∀ i, 0 < x i :=
  Iff.rfl

/-- The constant-one vector lies in `Metric.PosOrthant ι`. -/
theorem one_mem_posOrthant : (1 : ι → ℝ) ∈ PosOrthant ι :=
  fun _ ↦ zero_lt_one

/-- `Metric.PosOrthant ι` is convex over $\mathbb{R}$. -/
theorem convex_posOrthant : Convex ℝ (PosOrthant ι) := by
  intro x hx y hy a b ha hb hab i
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab
    simpa [hab] using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx i)) (mul_nonneg hb (hy i).le)

/-- For a finite index type $\iota$, `Metric.PosOrthant ι` is open in the product topology on
$\mathbb{R}^\iota$. -/
theorem isOpen_posOrthant [Finite ι] : IsOpen (PosOrthant ι) := by
  have hpi : PosOrthant ι = Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ) := by
    ext x
    simp [mem_posOrthant_iff]
  rw [hpi]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi

/-- `Metric.PosOrthant ι` is closed under positive scalar multiplication. -/
theorem PosOrthant.smul_mem {x : ι → ℝ} (hx : x ∈ PosOrthant ι) {c : ℝ} (hc : 0 < c) :
    c • x ∈ PosOrthant ι :=
  fun i ↦ mul_pos hc (hx i)

/-- `Metric.PosOrthant ι` is closed under addition. -/
theorem PosOrthant.add_mem {x z : ι → ℝ} (hx : x ∈ PosOrthant ι)
    (hz : z ∈ PosOrthant ι) :
    x + z ∈ PosOrthant ι :=
  fun i ↦ add_pos (hx i) (hz i)

/-- Coordinatewise exponentiation maps every vector $y : \iota \to \mathbb{R}$ into
`Metric.PosOrthant ι`. -/
theorem exp_mem_posOrthant (y : ι → ℝ) : (fun i ↦ Real.exp (y i)) ∈ PosOrthant ι :=
  fun i ↦ Real.exp_pos (y i)

/-- Every point of `Metric.PosOrthant ι` (for `[Fintype ι]`) admits a positive-radius `Pi`-metric
open ball contained in `Metric.PosOrthant ι`. -/
theorem exists_ball_subset_posOrthant [Fintype ι] {x : ι → ℝ} (hx : x ∈ PosOrthant ι) :
    ∃ r > 0, Metric.ball x r ⊆ PosOrthant ι :=
  Metric.isOpen_iff.mp isOpen_posOrthant x hx

/-- For a finite index type $\iota$, a vector $x : \iota \to \mathbb{R}$ belongs to the open
positive orthant if and only if it lies in the same Birkhoff–Thompson part as $1$ in the
nonnegative orthant cone `PointedCone.positive ℝ (ι → ℝ)`. -/
theorem mem_posOrthant_iff_samePart_one [Finite ι] {x : ι → ℝ} :
    x ∈ PosOrthant ι ↔ PaperLib.PointedCone.SamePart (PointedCone.positive ℝ (ι → ℝ)) x 1 := by
  rw [PaperLib.PointedCone.samePart_iff]
  constructor
  · intro hx
    have hx_nonneg : x ∈ PointedCone.positive ℝ (ι → ℝ) :=
      (PointedCone.mem_positive ℝ (ι → ℝ)).mpr fun i ↦ (hx i).le
    have h1_nonneg : (1 : ι → ℝ) ∈ PointedCone.positive ℝ (ι → ℝ) :=
      (PointedCone.mem_positive ℝ (ι → ℝ)).mpr fun _ ↦ zero_le_one
    refine ⟨hx_nonneg, h1_nonneg, ?_⟩
    by_cases hne : Nonempty ι
    · have : Fintype ι := Fintype.ofFinite ι
      let m : ℝ := Finset.univ.inf' Finset.univ_nonempty x
      let M : ℝ := Finset.univ.sup' Finset.univ_nonempty x
      have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hx i
      have hM_pos : 0 < M :=
        lt_of_lt_of_le (hx (Classical.arbitrary ι)) (Finset.le_sup' x (Finset.mem_univ _))
      refine ⟨M, m⁻¹, hM_pos, inv_pos.mpr hm_pos, ?_, ?_⟩
      · refine (PointedCone.mem_positive ℝ (ι → ℝ)).mpr fun i ↦ ?_
        have hmi : m ≤ x i := Finset.inf'_le x (Finset.mem_univ i)
        have hmul : 1 ≤ m⁻¹ * x i := by
          have := mul_le_mul_of_nonneg_left hmi (inv_nonneg.mpr hm_pos.le)
          rwa [inv_mul_cancel₀ hm_pos.ne'] at this
        simpa [sub_nonneg] using hmul
      · refine (PointedCone.mem_positive ℝ (ι → ℝ)).mpr fun i ↦ ?_
        have hiM : x i ≤ M := Finset.le_sup' x (Finset.mem_univ i)
        simpa [sub_nonneg] using hiM
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_, ?_⟩
      · exact (PointedCone.mem_positive ℝ (ι → ℝ)).mpr fun i ↦ isEmptyElim i
      · exact (PointedCone.mem_positive ℝ (ι → ℝ)).mpr fun i ↦ isEmptyElim i
  · rintro ⟨_, _, _, b, _, hb, hbx, _⟩ i
    have hi : 0 ≤ b * x i - 1 := (PointedCone.mem_positive ℝ (ι → ℝ)).mp hbx i
    by_contra hle
    push Not at hle
    have : b * x i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le hle
    linarith

/-- Any two points of `Metric.PosOrthant ι` (for `[Finite ι]`) lie in the same Birkhoff–Thompson
part of `PointedCone.positive ℝ (ι → ℝ)`. -/
theorem PosOrthant.samePart [Finite ι] {x z : ι → ℝ} (hx : x ∈ PosOrthant ι)
    (hz : z ∈ PosOrthant ι) :
    PaperLib.PointedCone.SamePart (PointedCone.positive ℝ (ι → ℝ)) x z :=
  (mem_posOrthant_iff_samePart_one.mp hx).trans (mem_posOrthant_iff_samePart_one.mp hz).symm

end PosOrthant

/-! ### Thompson Part Metric and Logarithmic Isometry -/

section ThompsonDistGeneral

variable {ι : Type*}

/-- The Thompson part distance between $x, z : \iota \to \mathbb{R}$, defined via the symmetrized
logarithmic supremum ratio `Metric.symLogSupRatio x z Set.univ`. Callers should guard domain
membership in `Metric.PosOrthant ι` (and finiteness of $\iota$) to avoid totalized division and
logarithm defaults. -/
noncomputable def thompsonDist (x z : ι → ℝ) : ℝ :=
  symLogSupRatio x z Set.univ

lemma thompsonDist_def (x z : ι → ℝ) : thompsonDist x z = symLogSupRatio x z Set.univ :=
  rfl

private lemma thompsonDist_of_isEmpty [IsEmpty ι] (x z : ι → ℝ) : thompsonDist x z = 0 := by
  have h : ∀ u v : ι → ℝ, ratioSet u v Set.univ = ∅ := fun u v ↦ by
    rw [ratioSet_def, Set.eq_empty_of_isEmpty (Set.univ : Set ι), Set.image_empty]
  rw [thompsonDist_def, symLogSupRatio_eq_max_logSupRatio, logSupRatio_def, logSupRatio_def,
    supRatio_def, supRatio_def, h, h, Real.sSup_empty, Real.log_zero, max_self]

/-- Symmetry of the Thompson distance: `thompsonDist x z = thompsonDist z x`. -/
theorem thompsonDist_comm (x z : ι → ℝ) : thompsonDist x z = thompsonDist z x :=
  symLogSupRatio_comm x z Set.univ

/-- Self-distance vanishing on `Metric.PosOrthant ι`: `thompsonDist x x = 0`. -/
theorem thompsonDist_self {x : ι → ℝ} (hx : x ∈ PosOrthant ι) : thompsonDist x x = 0 := by
  by_cases hne : Nonempty ι
  · rw [thompsonDist_def, symLogSupRatio_eq_max_logSupRatio,
      logSupRatio_self Set.univ_nonempty (fun i _ ↦ (hx i).ne'), max_self]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    exact thompsonDist_of_isEmpty x x

/-- Positive homothety invariance of the Thompson distance: for $c > 0$,
`thompsonDist (c • x) (c • z) = thompsonDist x z`. -/
theorem thompsonDist_smul_left_right {c : ℝ} (hc : 0 < c) (x z : ι → ℝ) :
    thompsonDist (c • x) (c • z) = thompsonDist x z := by
  have hx : c • x = fun i ↦ c * x i := rfl
  have hz : c • z = fun i ↦ c * z i := rfl
  rw [thompsonDist_def, thompsonDist_def, symLogSupRatio_eq_max_logSupRatio,
    symLogSupRatio_eq_max_logSupRatio, hx, hz, logSupRatio_scale_invariance hc.ne',
    logSupRatio_scale_invariance hc.ne']

end ThompsonDistGeneral

section ThompsonDistNorm

variable {ι : Type*} [Fintype ι]

/-- On `Metric.PosOrthant ι` for `[Fintype ι]`, `Metric.thompsonDist x z` equals the `Pi` supremum
norm of the coordinatewise log-ratio $i \mapsto \log(x_i / z_i)$. -/
theorem thompsonDist_eq_norm_log_div {x z : ι → ℝ} (hx : x ∈ PosOrthant ι)
    (hz : z ∈ PosOrthant ι) :
    thompsonDist x z = ‖fun i ↦ Real.log (x i / z i)‖ := by
  by_cases hne : Nonempty ι
  · have hbdd₁ : BddAbove (ratioSet x z Set.univ) := (Set.finite_univ.image _).bddAbove
    have hbdd₂ : BddAbove (ratioSet z x Set.univ) := (Set.finite_univ.image _).bddAbove
    rw [thompsonDist_def,
      symLogSupRatio_eq_sSup_abs_log Set.univ_nonempty (fun i _ ↦ hx i) (fun i _ ↦ hz i) hbdd₁
        hbdd₂]
    have himg : ((fun i ↦ |Real.log (x i / z i)|) '' Set.univ) =
        Set.range (fun i ↦ ‖(fun j ↦ Real.log (x j / z j)) i‖) := by
      simp [Set.image_univ, Real.norm_eq_abs]
    rw [himg]
    exact (IsGreatest.pi_norm (fun i ↦ Real.log (x i / z i))).csSup_eq
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [thompsonDist_of_isEmpty]
    simp [Pi.norm_def]

/-- Logarithmic isometry on `Metric.PosOrthant ι`: `thompsonDist x z` equals the `Pi` supremum
norm of $\log(x) - \log(z)$. -/
theorem thompsonDist_eq_norm_log_sub {x z : ι → ℝ} (hx : x ∈ PosOrthant ι)
    (hz : z ∈ PosOrthant ι) :
    thompsonDist x z = ‖(fun i ↦ Real.log (x i)) - (fun i ↦ Real.log (z i))‖ := by
  rw [thompsonDist_eq_norm_log_div hx hz]
  congr 1
  ext i
  exact Real.log_div (hx i).ne' (hz i).ne'

/-- Distance form of the logarithmic isometry on `Metric.PosOrthant ι`:
`thompsonDist x z = dist (fun i ↦ Real.log (x i)) (fun i ↦ Real.log (z i))`. -/
theorem thompsonDist_eq_dist_log {x z : ι → ℝ} (hx : x ∈ PosOrthant ι)
    (hz : z ∈ PosOrthant ι) :
    thompsonDist x z = dist (fun i ↦ Real.log (x i)) (fun i ↦ Real.log (z i)) :=
  (thompsonDist_eq_norm_log_sub hx hz).trans (dist_eq_norm _ _).symm

/-- Finite-maximum formula on nonempty `[Fintype ι]`: `thompsonDist x z` equals
$\max_{i \in \iota} |\log(x_i / z_i)|$. -/
theorem thompsonDist_eq_sup'_abs_log [Nonempty ι] {x z : ι → ℝ} (hx : x ∈ PosOrthant ι)
    (hz : z ∈ PosOrthant ι) :
    thompsonDist x z =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Real.log (x i / z i)|) := by
  rw [thompsonDist_eq_norm_log_div hx hz]
  refine le_antisymm ?_ ?_
  · have hnonneg :
        0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Real.log (x i / z i)|) :=
      le_trans (abs_nonneg _)
        (Finset.le_sup' (f := fun i ↦ |Real.log (x i / z i)|)
          (Finset.mem_univ (Classical.arbitrary ι)))
    refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact Finset.le_sup' (f := fun j ↦ |Real.log (x j / z j)|) (Finset.mem_univ i)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun j ↦ Real.log (x j / z j)) i

/-- Exponential isometry from $(\mathbb{R}^\iota, \|\cdot\|_\infty)$ onto
`(Metric.PosOrthant ι, Metric.thompsonDist)`. -/
theorem thompsonDist_exp_eq_norm_sub (y w : ι → ℝ) :
    thompsonDist (fun i ↦ Real.exp (y i)) (fun i ↦ Real.exp (w i)) = ‖y - w‖ := by
  rw [thompsonDist_eq_norm_log_sub (exp_mem_posOrthant y) (exp_mem_posOrthant w)]
  congr 1
  ext i
  simp [Real.log_exp]

end ThompsonDistNorm

section ThompsonDistFinite

variable {ι : Type*} [Finite ι]

/-- Nonnegativity of `Metric.thompsonDist` on `Metric.PosOrthant ι`. -/
theorem thompsonDist_nonneg {x z : ι → ℝ} (hx : x ∈ PosOrthant ι)
    (hz : z ∈ PosOrthant ι) :
    0 ≤ thompsonDist x z := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [thompsonDist_eq_norm_log_div hx hz]
  exact norm_nonneg _

/-- Triangle inequality for `Metric.thompsonDist` on `Metric.PosOrthant ι`. -/
theorem thompsonDist_triangle {x y z : ι → ℝ} (hx : x ∈ PosOrthant ι)
    (hy : y ∈ PosOrthant ι) (hz : z ∈ PosOrthant ι) :
    thompsonDist x z ≤ thompsonDist x y + thompsonDist y z := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [thompsonDist_eq_dist_log hx hz, thompsonDist_eq_dist_log hx hy,
    thompsonDist_eq_dist_log hy hz]
  exact dist_triangle _ _ _

/-- Point separation for `Metric.thompsonDist` on `Metric.PosOrthant ι`:
`thompsonDist x z = 0 ↔ x = z`. -/
theorem thompsonDist_eq_zero_iff {x z : ι → ℝ} (hx : x ∈ PosOrthant ι)
    (hz : z ∈ PosOrthant ι) :
    thompsonDist x z = 0 ↔ x = z := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [thompsonDist_eq_dist_log hx hz, dist_eq_zero]
  constructor
  · intro h
    ext i
    have hi : Real.log (x i) = Real.log (z i) := congrFun h i
    exact Real.log_injOn_pos (hx i) (hz i) hi
  · rintro rfl
    rfl

/-- Positivity characterization for `Metric.thompsonDist` on `Metric.PosOrthant ι`:
`0 < thompsonDist x z ↔ x ≠ z`. -/
theorem thompsonDist_pos_iff {x z : ι → ℝ} (hx : x ∈ PosOrthant ι)
    (hz : z ∈ PosOrthant ι) :
    0 < thompsonDist x z ↔ x ≠ z := by
  rw [lt_iff_le_and_ne, and_iff_right (thompsonDist_nonneg hx hz), ne_comm, ne_eq, ne_eq,
    not_iff_not, thompsonDist_eq_zero_iff hx hz]

/-- Coordinatewise log-ratio characterization of `thompsonDist x z ≤ r` for $r \ge 0$. -/
theorem thompsonDist_le_iff {x z : ι → ℝ} (hx : x ∈ PosOrthant ι) (hz : z ∈ PosOrthant ι)
    {r : ℝ} (hr : 0 ≤ r) :
    thompsonDist x z ≤ r ↔ ∀ i, |Real.log (x i / z i)| ≤ r := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [thompsonDist_eq_norm_log_div hx hz, pi_norm_le_iff_of_nonneg hr]
  simp only [Real.norm_eq_abs]

/-- Coordinatewise strict log-ratio characterization of `thompsonDist x z < r` for $r > 0$. -/
theorem thompsonDist_lt_iff {x z : ι → ℝ} (hx : x ∈ PosOrthant ι) (hz : z ∈ PosOrthant ι)
    {r : ℝ} (hr : 0 < r) :
    thompsonDist x z < r ↔ ∀ i, |Real.log (x i / z i)| < r := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [thompsonDist_eq_norm_log_div hx hz, pi_norm_lt_iff hr]
  simp only [Real.norm_eq_abs]

/-- Multiplicative exponential sandwich characterization of `thompsonDist x z ≤ r` for $r \ge 0$.
-/
theorem thompsonDist_le_iff_exp_mul {x z : ι → ℝ} (hx : x ∈ PosOrthant ι)
    (hz : z ∈ PosOrthant ι) {r : ℝ} (hr : 0 ≤ r) :
    thompsonDist x z ≤ r ↔ ∀ i, Real.exp (-r) * z i ≤ x i ∧ x i ≤ Real.exp r * z i := by
  rw [thompsonDist_le_iff hx hz hr]
  refine forall_congr' fun i ↦ ?_
  have hdiv : 0 < x i / z i := div_pos (hx i) (hz i)
  rw [abs_le, Real.le_log_iff_exp_le hdiv, Real.log_le_iff_le_exp hdiv, le_div_iff₀ (hz i),
    div_le_iff₀ (hz i)]

/-- Strict multiplicative exponential sandwich characterization of `thompsonDist x z < r` for
$r > 0$. -/
theorem thompsonDist_lt_iff_exp_mul {x z : ι → ℝ} (hx : x ∈ PosOrthant ι)
    (hz : z ∈ PosOrthant ι) {r : ℝ} (hr : 0 < r) :
    thompsonDist x z < r ↔ ∀ i, Real.exp (-r) * z i < x i ∧ x i < Real.exp r * z i := by
  rw [thompsonDist_lt_iff hx hz hr]
  refine forall_congr' fun i ↦ ?_
  have hdiv : 0 < x i / z i := div_pos (hx i) (hz i)
  rw [abs_lt, Real.lt_log_iff_exp_lt hdiv, Real.log_lt_iff_lt_exp hdiv, lt_div_iff₀ (hz i),
    div_lt_iff₀ (hz i)]

end ThompsonDistFinite

/-! ### Closed Thompson Balls, Compactness, and Topological Equivalence -/

section ClosedThompsonBall

variable {ι : Type*}

/-- The closed Thompson ball $\{z \in \mathrm{PosOrthant}(\iota) \mid d_T(x, z) \le r\}$ of
center $x$ and radius $r$. -/
def closedThompsonBall (x : ι → ℝ) (r : ℝ) : Set (ι → ℝ) :=
  {z ∈ PosOrthant ι | thompsonDist x z ≤ r}

lemma closedThompsonBall_def (x : ι → ℝ) (r : ℝ) :
    closedThompsonBall x r = {z ∈ PosOrthant ι | thompsonDist x z ≤ r} :=
  rfl

@[simp, grind =]
lemma mem_closedThompsonBall_iff {x z : ι → ℝ} {r : ℝ} :
    z ∈ closedThompsonBall x r ↔ z ∈ PosOrthant ι ∧ thompsonDist x z ≤ r :=
  Iff.rfl

/-- Every point $x \in \mathrm{PosOrthant}(\iota)$ lies in its closed Thompson ball of radius
$r \ge 0$. -/
theorem self_mem_closedThompsonBall {x : ι → ℝ} (hx : x ∈ PosOrthant ι)
    {r : ℝ} (hr : 0 ≤ r) :
    x ∈ closedThompsonBall x r :=
  ⟨hx, (thompsonDist_self hx).trans_le hr⟩

end ClosedThompsonBall

section TopologyAndCompactness

variable {ι : Type*} [Finite ι]

/-- Coordinatewise exponential-interval characterization of `Metric.closedThompsonBall x r` for
$x \in \mathrm{PosOrthant}(\iota)$ and $r \ge 0$. -/
theorem mem_closedThompsonBall_iff_exp_bounds {x z : ι → ℝ} (hx : x ∈ PosOrthant ι)
    {r : ℝ} (hr : 0 ≤ r) :
    z ∈ closedThompsonBall x r ↔
      ∀ i, Real.exp (-r) * x i ≤ z i ∧ z i ≤ Real.exp r * x i := by
  constructor
  · rintro ⟨hz, hle⟩
    rw [thompsonDist_comm] at hle
    exact (thompsonDist_le_iff_exp_mul hz hx hr).mp hle
  · intro h
    have hz : z ∈ PosOrthant ι := fun i ↦
      lt_of_lt_of_le (mul_pos (Real.exp_pos (-r)) (hx i)) (h i).1
    refine ⟨hz, ?_⟩
    rw [thompsonDist_comm]
    exact (thompsonDist_le_iff_exp_mul hz hx hr).mpr h

/-- Box representation of `Metric.closedThompsonBall x r` as the coordinate product of closed
intervals $[e^{-r} x_i, e^r x_i]$ for $x \in \mathrm{PosOrthant}(\iota)$ and $r \ge 0$. -/
theorem closedThompsonBall_eq_pi_Icc {x : ι → ℝ} (hx : x ∈ PosOrthant ι)
    {r : ℝ} (hr : 0 ≤ r) :
    closedThompsonBall x r =
      Set.univ.pi fun i ↦ Set.Icc (Real.exp (-r) * x i) (Real.exp r * x i) := by
  ext z
  simp only [Set.mem_univ_pi, Set.mem_Icc, mem_closedThompsonBall_iff_exp_bounds hx hr]

/-- Every closed Thompson ball centered in `Metric.PosOrthant ι` is closed in $\mathbb{R}^\iota$.
-/
theorem isClosed_closedThompsonBall {x : ι → ℝ} (hx : x ∈ PosOrthant ι) (r : ℝ) :
    IsClosed (closedThompsonBall x r) := by
  rcases le_or_gt 0 r with hr | hr
  · rw [closedThompsonBall_eq_pi_Icc hx hr]
    exact isClosed_set_pi fun _ _ ↦ isClosed_Icc
  · have hempty : closedThompsonBall x r = ∅ := by
      ext z
      simp only [mem_closedThompsonBall_iff, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hz
      exact hr.trans_le (thompsonDist_nonneg hx hz)
    rw [hempty]
    exact isClosed_empty

/-- Every closed Thompson ball centered in `Metric.PosOrthant ι` is compact in $\mathbb{R}^\iota$.
-/
theorem isCompact_closedThompsonBall {x : ι → ℝ} (hx : x ∈ PosOrthant ι) (r : ℝ) :
    IsCompact (closedThompsonBall x r) := by
  rcases le_or_gt 0 r with hr | hr
  · rw [closedThompsonBall_eq_pi_Icc hx hr]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  · have hempty : closedThompsonBall x r = ∅ := by
      ext z
      simp only [mem_closedThompsonBall_iff, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hz
      exact hr.trans_le (thompsonDist_nonneg hx hz)
    rw [hempty]
    exact isCompact_empty

/-- For fixed $x \in \mathrm{PosOrthant}(\iota)$, $z \mapsto d_T(x, z)$ is continuous on
`Metric.PosOrthant ι`. -/
theorem continuousOn_thompsonDist_right {x : ι → ℝ} (hx : x ∈ PosOrthant ι) :
    ContinuousOn (fun z ↦ thompsonDist x z) (PosOrthant ι) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hlog : ContinuousOn (fun z : ι → ℝ ↦ fun i ↦ Real.log (z i)) (PosOrthant ι) :=
    continuousOn_pi.mpr fun i ↦
      Real.continuousOn_log.comp (continuous_apply i).continuousOn fun z hz ↦ (hz i).ne'
  have hdist :
      ContinuousOn
        (fun z : ι → ℝ ↦ dist (fun i ↦ Real.log (x i)) (fun i ↦ Real.log (z i)))
        (PosOrthant ι) :=
    (continuous_const.dist continuous_id).comp_continuousOn hlog
  exact hdist.congr fun z hz ↦ thompsonDist_eq_dist_log hx hz

/-- For fixed $z \in \mathrm{PosOrthant}(\iota)$, $x \mapsto d_T(x, z)$ is continuous on
`Metric.PosOrthant ι`. -/
theorem continuousOn_thompsonDist_left {z : ι → ℝ} (hz : z ∈ PosOrthant ι) :
    ContinuousOn (fun x ↦ thompsonDist x z) (PosOrthant ι) :=
  (continuousOn_thompsonDist_right hz).congr fun x _ ↦ thompsonDist_comm x z

end TopologyAndCompactness

section MetricEquivalence

variable {ι : Type*}

/-- Every positive Thompson ball around $x_0 \in \mathrm{PosOrthant}(\iota)$ contains a positive
ambient `Pi`-metric ball around $x_0$ lying inside `Metric.PosOrthant ι`. -/
theorem exists_thompsonDist_lt_of_dist_lt [Fintype ι] {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ PosOrthant ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, dist x x₀ < δ → x ∈ PosOrthant ι ∧ thompsonDist x x₀ < ε := by
  have hcont : ContinuousAt (fun x ↦ thompsonDist x x₀) x₀ :=
    (continuousOn_thompsonDist_left hx₀).continuousAt (isOpen_posOrthant.mem_nhds hx₀)
  have hmem_lt : {x | thompsonDist x x₀ < ε} ∈ 𝓝 x₀ :=
    hcont.preimage_mem_nhds (Iio_mem_nhds (by simpa [thompsonDist_self hx₀] using hε))
  have hmem : {x | x ∈ PosOrthant ι ∧ thompsonDist x x₀ < ε} ∈ 𝓝 x₀ :=
    Filter.inter_mem (isOpen_posOrthant.mem_nhds hx₀) hmem_lt
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  exact ⟨δ, hδ, fun x hx ↦ hball (Metric.mem_ball.mpr hx)⟩

/-- Every positive ambient `Pi`-metric ball around $x_0 \in \mathrm{PosOrthant}(\iota)$ contains a
positive Thompson ball around $x_0$ in `Metric.PosOrthant ι`. -/
theorem exists_dist_lt_of_thompsonDist_lt [Fintype ι] {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ PosOrthant ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ PosOrthant ι, thompsonDist x x₀ < δ → dist x x₀ < ε := by
  let expMap : (ι → ℝ) → (ι → ℝ) := fun y i ↦ Real.exp (y i)
  have hexp_cont : Continuous expMap :=
    continuous_pi fun i ↦ Real.continuous_exp.comp (continuous_apply i)
  let y₀ : ι → ℝ := fun i ↦ Real.log (x₀ i)
  have hexp_y₀ : expMap y₀ = x₀ := funext fun i ↦ Real.exp_log (hx₀ i)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hexp_cont.continuousAt ε hε
  refine ⟨δ, hδ, fun x hx hlt ↦ ?_⟩
  let y : ι → ℝ := fun i ↦ Real.log (x i)
  have hexp_y : expMap y = x := funext fun i ↦ Real.exp_log (hx i)
  have hdist_y : dist y y₀ < δ := by
    rwa [← thompsonDist_eq_dist_log hx hx₀]
  have := hball hdist_y
  rwa [hexp_y, hexp_y₀] at this

/-- Equivalence of convergence in the ambient `Pi` topology and Thompson convergence on
`Metric.PosOrthant ι`: $u_a \to x_0$ if and only if eventually $u_a \in \mathrm{PosOrthant}(\iota)$
and $d_T(u_a, x_0) \to 0$. -/
theorem tendsto_thompsonDist_zero_iff [Finite ι] {α : Type*} {l : Filter α}
    {u : α → ι → ℝ} {x₀ : ι → ℝ} (hx₀ : x₀ ∈ PosOrthant ι) :
    Tendsto u l (𝓝 x₀) ↔
      (∀ᶠ a in l, u a ∈ PosOrthant ι) ∧
        Tendsto (fun a ↦ thompsonDist (u a) x₀) l (𝓝 0) := by
  have : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro hu
    have hcont : ContinuousAt (fun x ↦ thompsonDist x x₀) x₀ :=
      (continuousOn_thompsonDist_left hx₀).continuousAt (isOpen_posOrthant.mem_nhds hx₀)
    refine ⟨hu (isOpen_posOrthant.mem_nhds hx₀), ?_⟩
    have hcomp : Tendsto (fun a ↦ thompsonDist (u a) x₀) l (𝓝 (thompsonDist x₀ x₀)) :=
      hcont.tendsto.comp hu
    rwa [thompsonDist_self hx₀] at hcomp
  · rintro ⟨hpos, htend⟩
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hsub⟩ := exists_dist_lt_of_thompsonDist_lt hx₀ hε
    filter_upwards [hpos, Metric.tendsto_nhds.mp htend δ hδ] with a ha hda
    have hnonneg : 0 ≤ thompsonDist (u a) x₀ := thompsonDist_nonneg ha hx₀
    have hlt : thompsonDist (u a) x₀ < δ := by
      simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hda
    exact hsub (u a) ha hlt

end MetricEquivalence

/-! ### Contraction Fixed-Point Theorems in the Thompson Metric -/

section FixedPoints

variable {ι : Type*}

/-- Uniqueness of fixed points for a strict contraction in `Metric.thompsonDist` on a subset $K$.
-/
theorem eq_of_isFixedPt_thompson_strictContraction {K : Set (ι → ℝ)}
    {P : (ι → ℝ) → (ι → ℝ)}
    (hstrict : ∀ x ∈ K, ∀ z ∈ K, x ≠ z → thompsonDist (P x) (P z) < thompsonDist x z)
    {x z : ι → ℝ} (hx : x ∈ K) (hz : z ∈ K)
    (hPx : Function.IsFixedPt P x) (hPz : Function.IsFixedPt P z) :
    x = z := by
  by_contra hne
  have hlt := hstrict x hx z hz hne
  rw [hPx.eq, hPz.eq] at hlt
  exact lt_irrefl _ hlt

private theorem existsUnique_isFixedPt_of_thompson_contraction_aux [Finite ι]
    {K : Set (ι → ℝ)} {P : (ι → ℝ) → (ι → ℝ)} {c : ℝ}
    (hK_nonempty : K.Nonempty) (hK_sub : K ⊆ PosOrthant ι)
    (hS_closed : IsClosed ((fun y : ι → ℝ ↦ fun i ↦ Real.exp (y i)) ⁻¹' K))
    (hP_maps : MapsTo P K K) (hc : c ∈ Set.Ico (0 : ℝ) 1)
    (hcontract : ∀ x ∈ K, ∀ z ∈ K, thompsonDist (P x) (P z) ≤ c * thompsonDist x z) :
    ∃! x ∈ K, P x = x := by
  have : Fintype ι := Fintype.ofFinite ι
  let expMap : (ι → ℝ) → (ι → ℝ) := fun y i ↦ Real.exp (y i)
  let logMap : (ι → ℝ) → (ι → ℝ) := fun x i ↦ Real.log (x i)
  let S : Set (ι → ℝ) := expMap ⁻¹' K
  let Q : (ι → ℝ) → (ι → ℝ) := fun y ↦ logMap (P (expMap y))
  have hexp_log : ∀ x ∈ PosOrthant ι, expMap (logMap x) = x := fun x hx ↦
    funext fun i ↦ Real.exp_log (hx i)
  have hQ_maps : MapsTo Q S S := by
    intro y hy
    have hPy : P (expMap y) ∈ K := hP_maps hy
    change expMap (logMap (P (expMap y))) ∈ K
    rwa [hexp_log (P (expMap y)) (hK_sub hPy)]
  let Knn : NNReal := ⟨c, hc.1⟩
  have hKnn_lt : Knn < 1 := hc.2
  have hQ_contract : ContractingWith Knn (hQ_maps.restrict Q S S) := by
    refine ⟨hKnn_lt, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
    have h1 : expMap y₁.val ∈ K := y₁.property
    have h2 : expMap y₂.val ∈ K := y₂.property
    have hP1 : P (expMap y₁.val) ∈ PosOrthant ι := hK_sub (hP_maps h1)
    have hP2 : P (expMap y₂.val) ∈ PosOrthant ι := hK_sub (hP_maps h2)
    change dist (logMap (P (expMap y₁.val))) (logMap (P (expMap y₂.val))) ≤ c * dist y₁.val y₂.val
    rw [← thompsonDist_eq_dist_log hP1 hP2]
    have hdist_eq : thompsonDist (expMap y₁.val) (expMap y₂.val) = dist y₁.val y₂.val :=
      (thompsonDist_exp_eq_norm_sub y₁.val y₂.val).trans (dist_eq_norm y₁.val y₂.val).symm
    rw [← hdist_eq]
    exact hcontract (expMap y₁.val) h1 (expMap y₂.val) h2
  obtain ⟨x₀, hx₀⟩ := hK_nonempty
  have hy₀ : logMap x₀ ∈ S := by
    change expMap (logMap x₀) ∈ K
    rwa [hexp_log x₀ (hK_sub hx₀)]
  obtain ⟨y_star, hy_star_mem, hy_star_fix, _, _⟩ :=
    hQ_contract.exists_fixedPoint' hS_closed.isComplete hQ_maps hy₀ (edist_ne_top _ _)
  let x_star : ι → ℝ := expMap y_star
  have hx_star_mem : x_star ∈ K := hy_star_mem
  have hx_star_fix : P x_star = x_star := by
    have hlog_eq : logMap (P x_star) = y_star := hy_star_fix
    have hPmem : P x_star ∈ PosOrthant ι := hK_sub (hP_maps hx_star_mem)
    calc
      P x_star = expMap (logMap (P x_star)) := (hexp_log (P x_star) hPmem).symm
      _ = x_star := congrArg expMap hlog_eq
  refine ⟨x_star, ⟨hx_star_mem, hx_star_fix⟩, ?_⟩
  rintro x ⟨hx_mem, hx_fix⟩
  exact eq_of_isFixedPt_thompson_strictContraction
    (fun u hu v hv huv ↦ by
      have hpos : 0 < thompsonDist u v :=
        (thompsonDist_pos_iff (hK_sub hu) (hK_sub hv)).mpr huv
      exact (hcontract u hu v hv).trans_lt (by nlinarith [hc.2]))
    hx_mem hx_star_mem hx_fix hx_star_fix

/-- Banach contraction principle in the Thompson metric: a self-map $P$ on a nonempty closed subset
$K \subseteq \mathrm{PosOrthant}(\iota)$ that contracts `Metric.thompsonDist` with constant
$c \in [0, 1)$ admits a unique fixed point in $K$. -/
theorem existsUnique_isFixedPt_of_thompson_contraction [Finite ι] {K : Set (ι → ℝ)}
    {P : (ι → ℝ) → (ι → ℝ)} {c : ℝ}
    (hK_nonempty : K.Nonempty) (hK_closed : IsClosed K) (hK_sub : K ⊆ PosOrthant ι)
    (hP_maps : MapsTo P K K) (hc : c ∈ Set.Ico (0 : ℝ) 1)
    (hcontract : ∀ x ∈ K, ∀ z ∈ K, thompsonDist (P x) (P z) ≤ c * thompsonDist x z) :
    ∃! x ∈ K, P x = x := by
  have hexp_cont : Continuous (fun y : ι → ℝ ↦ fun i ↦ Real.exp (y i)) :=
    continuous_pi fun i ↦ Real.continuous_exp.comp (continuous_apply i)
  exact existsUnique_isFixedPt_of_thompson_contraction_aux hK_nonempty hK_sub
    (hK_closed.preimage hexp_cont) hP_maps hc hcontract

/-- Global Banach contraction principle on `Metric.PosOrthant ι`: a self-map $P$ of
`Metric.PosOrthant ι` contracting `Metric.thompsonDist` with constant $c \in [0, 1)$ admits a
unique fixed point in `Metric.PosOrthant ι`. -/
theorem existsUnique_isFixedPt_of_thompson_contraction_posOrthant [Finite ι]
    {P : (ι → ℝ) → (ι → ℝ)} {c : ℝ}
    (hP_maps : MapsTo P (PosOrthant ι) (PosOrthant ι)) (hc : c ∈ Set.Ico (0 : ℝ) 1)
    (hcontract : ∀ x ∈ PosOrthant ι, ∀ z ∈ PosOrthant ι,
      thompsonDist (P x) (P z) ≤ c * thompsonDist x z) :
    ∃! x ∈ PosOrthant ι, P x = x := by
  have hpre :
      ((fun y : ι → ℝ ↦ fun i ↦ Real.exp (y i)) ⁻¹' PosOrthant ι) = Set.univ := by
    ext y
    simp [Real.exp_pos]
  exact existsUnique_isFixedPt_of_thompson_contraction_aux ⟨1, one_mem_posOrthant⟩ Subset.rfl
    (hpre ▸ isClosed_univ) hP_maps hc hcontract

end FixedPoints

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Concrete distance witness on `Fin 2`: both `![1, Real.exp 1]` and `![1, 1]` lie in
`Metric.PosOrthant (Fin 2)` and their Thompson distance equals $1$. -/
theorem thompsonDist_one_exp_one_finTwo :
    (![1, Real.exp 1] : Fin 2 → ℝ) ∈ PosOrthant (Fin 2) ∧
      (![1, 1] : Fin 2 → ℝ) ∈ PosOrthant (Fin 2) ∧
      thompsonDist (![1, Real.exp 1] : Fin 2 → ℝ) ![1, 1] = 1 := by
  have hx : (![1, Real.exp 1] : Fin 2 → ℝ) ∈ PosOrthant (Fin 2) := fun i ↦ by
    fin_cases i
    · exact zero_lt_one
    · exact Real.exp_pos 1
  have hz : (![1, 1] : Fin 2 → ℝ) ∈ PosOrthant (Fin 2) := fun i ↦ by
    fin_cases i <;> exact zero_lt_one
  refine ⟨hx, hz, ?_⟩
  rw [thompsonDist_eq_sup'_abs_log hx hz]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    fin_cases i
    · simp
    · simp [Real.log_exp]
  · have h1 :
        |Real.log ((![1, Real.exp 1] : Fin 2 → ℝ) 1 / (![1, 1] : Fin 2 → ℝ) 1)| ≤
          Finset.univ.sup' Finset.univ_nonempty
            (fun i : Fin 2 ↦ |Real.log ((![1, Real.exp 1] : Fin 2 → ℝ) i /
              (![1, 1] : Fin 2 → ℝ) i)|) :=
      Finset.le_sup' (f := fun i : Fin 2 ↦
        |Real.log ((![1, Real.exp 1] : Fin 2 → ℝ) i / (![1, 1] : Fin 2 → ℝ) i)|)
        (Finset.mem_univ (1 : Fin 2))
    exact le_trans (by simp [Real.log_exp]) h1

/-- Boundary obstruction and totalized-division witness on `Fin 2`: the zero vector does not belong
to `Metric.PosOrthant (Fin 2)`, differs from `![1, 1]`, yet satisfies
`thompsonDist 0 ![1, 1] = 0`, showing why `Metric.PosOrthant` membership is necessary for point
separation. -/
theorem zero_notMem_posOrthant_and_thompsonDist_eq_zero_finTwo :
    (0 : Fin 2 → ℝ) ∉ PosOrthant (Fin 2) ∧
      (0 : Fin 2 → ℝ) ≠ ![1, 1] ∧
      thompsonDist (0 : Fin 2 → ℝ) ![1, 1] = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    exact lt_irrefl (0 : ℝ) (h0 0)
  · intro h
    have h0 : (0 : ℝ) = 1 := by simpa using congrFun h 0
    exact zero_ne_one h0
  · have hr₁ : ratioSet (0 : Fin 2 → ℝ) ![1, 1] Set.univ = {0} := by
      ext r
      simp only [mem_ratioSet, Set.mem_univ, true_and, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simpa using hi.symm,
        fun hr ↦ ⟨0, by simp [hr]⟩⟩
    have hr₂ : ratioSet (![1, 1] : Fin 2 → ℝ) (0 : Fin 2 → ℝ) Set.univ = {0} := by
      ext r
      simp only [mem_ratioSet, Set.mem_univ, true_and, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simpa using hi.symm,
        fun hr ↦ ⟨0, by simp [hr]⟩⟩
    rw [thompsonDist_def, symLogSupRatio_eq_max_logSupRatio, logSupRatio_def, logSupRatio_def,
      supRatio_def, supRatio_def, hr₁, hr₂, csSup_singleton, Real.log_zero, max_self]

/-- Concrete Thompson contraction fixed-point witness on `Fin 2`: on the closed Thompson ball
`closedThompsonBall ![1, 4] 1`, the map $x_i \mapsto \sqrt{a_i x_i}$ with $a = (1, 4)$ is a
$\frac{1}{2}$-contraction in `Metric.thompsonDist` with unique fixed point `![1, 4]`. -/
theorem existsUnique_isFixedPt_sqrt_mul_finTwo :
    ∃! x ∈ closedThompsonBall (![1, 4] : Fin 2 → ℝ) 1,
      (fun i ↦ Real.sqrt ((![1, 4] : Fin 2 → ℝ) i * x i)) = x := by
  let a : Fin 2 → ℝ := ![1, 4]
  let P : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ Real.sqrt (a i * x i)
  have ha : a ∈ PosOrthant (Fin 2) := fun i ↦ by
    fin_cases i <;> norm_num [a]
  have hPa : P a = a := by
    ext i
    fin_cases i <;> norm_num [P, a]
  have hP_pos : ∀ x ∈ PosOrthant (Fin 2), P x ∈ PosOrthant (Fin 2) := fun x hx i ↦
    Real.sqrt_pos.mpr (mul_pos (ha i) (hx i))
  have hP_dist : ∀ x ∈ PosOrthant (Fin 2), ∀ z ∈ PosOrthant (Fin 2),
      thompsonDist (P x) (P z) = (1 / 2 : ℝ) * thompsonDist x z := by
    intro x hx z hz
    rw [thompsonDist_eq_norm_log_div (hP_pos x hx) (hP_pos z hz),
      thompsonDist_eq_norm_log_div hx hz]
    have hfun : (fun i : Fin 2 ↦ Real.log (P x i / P z i)) =
        (1 / 2 : ℝ) • (fun i : Fin 2 ↦ Real.log (x i / z i)) := by
      ext i
      simp only [P, Pi.smul_apply, smul_eq_mul]
      rw [← Real.sqrt_div (mul_pos (ha i) (hx i)).le, mul_div_mul_left _ _ (ha i).ne',
        Real.log_sqrt (div_pos (hx i) (hz i)).le]
      ring
    rw [hfun, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hK_nonempty : (closedThompsonBall a 1).Nonempty :=
    ⟨a, self_mem_closedThompsonBall ha zero_le_one⟩
  have hK_closed : IsClosed (closedThompsonBall a 1) := isClosed_closedThompsonBall ha 1
  have hK_sub : closedThompsonBall a 1 ⊆ PosOrthant (Fin 2) := fun _ hx ↦ hx.1
  have hP_maps : MapsTo P (closedThompsonBall a 1) (closedThompsonBall a 1) := by
    intro x hx
    refine ⟨hP_pos x hx.1, ?_⟩
    rw [← hPa, hP_dist a ha x hx.1]
    linarith [hx.2]
  exact existsUnique_isFixedPt_of_thompson_contraction hK_nonempty hK_closed hK_sub hP_maps
    ⟨by norm_num, by norm_num⟩ fun x hx z hz ↦ (hP_dist x hx.1 z hz.1).le

end Witnesses

end Metric

end
