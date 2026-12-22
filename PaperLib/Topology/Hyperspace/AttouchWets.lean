module

public import PaperLib.Topology.Hyperspace.HitMissTopology
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Topology.MetricSpace.Isometry

/-!
# The Attouch–Wets Metric and Hypertopology on Closed Subsets

This module develops the reusable Sakai–Yaguchi formulation of the Attouch–Wets (bounded-Hausdorff)
metric and hypertopology on `TopologicalSpace.NonemptyCloseds X` ($\mathrm{CL}(X)$) and its
subspace `TopologicalSpace.NonemptyCompacts X` ($\mathcal{K}^*(X)$).

For a pseudometric space $X$ with basepoint $x_0 \in X$, the $r$-ball uniform distance discrepancy
is
$$
  \Delta_r^{x_0}(A, B) = \sup_{x \in B(x_0, r)} \bigl|d(x, A) - d(x, B)\bigr|,
$$
and the truncated Attouch–Wets metric is
$$
  d_{\mathrm{AW}}^{x_0}(A, B)
  = \sup_{j \in \mathbb{N}_{\ge 1}} \min\Bigl\{\frac{1}{j},\; \Delta_j^{x_0}(A, B)\Bigr\}
  \in [0, 1].
$$
We establish the metric axioms and Hausdorff comparison, the sharp finite-ball criterion
characterizing open $d_{\mathrm{AW}}^{x_0}$-balls via a single ball $B(x_0, j)$, uniform and
topological independence of the basepoint $x_0$, canonical basepoint-free Attouch–Wets topologies
with neighborhood/limit/continuity criteria on `NonemptyCloseds X` and `NonemptyCompacts X`, and
localized distance invariance under open-ball truncation $C \cap B(x_0, L)$.

## Main declarations

- `Metric.ballInfDistSup`: uniform discrepancy $\Delta_r^{x_0}(A, B)$ of point-to-set distances
  on the open ball `Metric.ball x₀ r`, with boundedness, monotonicity, closure invariance, and the
  triangle inequality.
- `Metric.attouchWetsDist`: Sakai–Yaguchi Attouch–Wets distance $d_{\mathrm{AW}}^{x_0}(A, B)$ on
  `Set X`, with metric axioms, Hausdorff upper bound `Metric.attouchWetsDist_le_hausdorffDist`, and
  pointwise/ball extraction bounds.
- `Metric.exists_pnat_inv_lt_le`, `Metric.attouchWetsDist_lt_iff`,
  `Metric.attouchWetsDist_le_of_ballInfDistSup_le`: sharp single-ball characterization of
  $d_{\mathrm{AW}}^{x_0}(A, B) < \varepsilon$.
- `Metric.attouchWetsDist_lt_of_basepoint_lt`, `Metric.exists_delta_attouchWetsDist_lt`:
  quantitative uniform comparison of Attouch–Wets metrics across distinct basepoints.
- `TopologicalSpace.NonemptyCloseds.attouchWetsPseudoMetricSpace`,
  `TopologicalSpace.NonemptyCloseds.attouchWetsMetricSpace`,
  `TopologicalSpace.NonemptyCloseds.attouchWets`,
  `TopologicalSpace.NonemptyCompacts.attouchWetsMetricSpace`,
  `TopologicalSpace.NonemptyCompacts.attouchWets`: explicit non-instance Attouch–Wets metric spaces
  and canonical basepoint-free hypertopologies, with uniform/topological basepoint independence and
  convergence/continuity criteria.
- `Metric.inter_ball_nonempty_of_lt`, `Metric.infDist_eq_infDist_inter_ball`,
  `Metric.ballInfDistSup_inter_ball`: distance invariance under open-ball truncation
  $C \cap B(x_0, L)$ for $L > 2 j + d(x_0, C)$.
- `Metric.attouchWetsDist_singleton_zero_one_real`,
  `Metric.attouchWetsDist_singleton_zero_pair_five_real`,
  `TopologicalSpace.NonemptyCloseds.attouchWetsDist_singleton_pair_real`: concrete evaluations on
  `ℝ`.

## References

* Victor Donjuán, Natalia Jonard-Pérez, Ananda López-Poo, *Some notes on induced functions and
  group actions on hyperspaces*, arXiv:2104.12904 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped Topology

/-! ### Part 1: Ball Uniform Distance Discrepancy -/

namespace Metric

section BallInfDistSup

variable {X : Type*} [PseudoMetricSpace X]

/-- The uniform distance discrepancy $\Delta_r^{x_0}(A, B) =
\sup_{x \in B(x_0, r)} |d(x, A) - d(x, B)|$ on the open ball `Metric.ball x₀ r`. -/
noncomputable def ballInfDistSup (x₀ : X) (r : ℝ) (A B : Set X) : ℝ :=
  sSup ((fun x ↦ |Metric.infDist x A - Metric.infDist x B|) '' Metric.ball x₀ r)

/-- Definitional unfolding of `Metric.ballInfDistSup`. -/
theorem ballInfDistSup_def (x₀ : X) (r : ℝ) (A B : Set X) :
    ballInfDistSup x₀ r A B =
      sSup ((fun x ↦ |Metric.infDist x A - Metric.infDist x B|) '' Metric.ball x₀ r) := rfl

private lemma exists_infDist_bound_on_ball (x₀ : X) (r : ℝ) (A : Set X) :
    ∃ M ≥ 0, ∀ x ∈ Metric.ball x₀ r, Metric.infDist x A ≤ M := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, le_rfl, fun x _ ↦ by simp⟩
  · refine ⟨max r 0 + dist x₀ a, add_nonneg (le_max_right _ _) dist_nonneg, fun x hx ↦ ?_⟩
    have hxr : dist x x₀ < r := Metric.mem_ball.mp hx
    calc Metric.infDist x A ≤ dist x a := Metric.infDist_le_dist_of_mem ha
      _ ≤ dist x x₀ + dist x₀ a := dist_triangle x x₀ a
      _ ≤ max r 0 + dist x₀ a := by linarith [le_max_left r 0]

/-- The image of `Metric.ball x₀ r` under `x ↦ |infDist x A - infDist x B|` is bounded above. -/
theorem bddAbove_image_abs_infDist_sub (x₀ : X) (r : ℝ) (A B : Set X) :
    BddAbove ((fun x ↦ |Metric.infDist x A - Metric.infDist x B|) '' Metric.ball x₀ r) := by
  obtain ⟨MA, hMA0, hMA⟩ := exists_infDist_bound_on_ball x₀ r A
  obtain ⟨MB, hMB0, hMB⟩ := exists_infDist_bound_on_ball x₀ r B
  refine ⟨max MA MB, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hA0 : 0 ≤ Metric.infDist x A := Metric.infDist_nonneg
  have hB0 : 0 ≤ Metric.infDist x B := Metric.infDist_nonneg
  have hAx : Metric.infDist x A ≤ max MA MB := (hMA x hx).trans (le_max_left _ _)
  have hBx : Metric.infDist x B ≤ max MA MB := (hMB x hx).trans (le_max_right _ _)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- `Metric.ballInfDistSup` is always nonnegative. -/
theorem ballInfDistSup_nonneg (x₀ : X) (r : ℝ) (A B : Set X) :
    0 ≤ ballInfDistSup x₀ r A B :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)

@[simp, grind =] theorem ballInfDistSup_self (x₀ : X) (r : ℝ) (A : Set X) :
    ballInfDistSup x₀ r A A = 0 :=
  le_antisymm
    (Real.sSup_le (by rintro _ ⟨_, _, rfl⟩; simp) le_rfl)
    (ballInfDistSup_nonneg x₀ r A A)

/-- Symmetry of `Metric.ballInfDistSup` in the two set arguments. -/
theorem ballInfDistSup_comm (x₀ : X) (r : ℝ) (A B : Set X) :
    ballInfDistSup x₀ r A B = ballInfDistSup x₀ r B A := by
  simp only [ballInfDistSup, abs_sub_comm]

@[simp, grind =] theorem ballInfDistSup_closure_left (x₀ : X) (r : ℝ) (A B : Set X) :
    ballInfDistSup x₀ r (closure A) B = ballInfDistSup x₀ r A B := by
  simp only [ballInfDistSup, Metric.infDist_closure]

@[simp, grind =] theorem ballInfDistSup_closure_right (x₀ : X) (r : ℝ) (A B : Set X) :
    ballInfDistSup x₀ r A (closure B) = ballInfDistSup x₀ r A B := by
  simp only [ballInfDistSup, Metric.infDist_closure]

/-- Replacing both sets by their closures leaves `ballInfDistSup` unchanged. -/
theorem ballInfDistSup_closure (x₀ : X) (r : ℝ) (A B : Set X) :
    ballInfDistSup x₀ r (closure A) (closure B) = ballInfDistSup x₀ r A B := by
  simp only [ballInfDistSup, Metric.infDist_closure]

/-- Pointwise bound of `|infDist x A - infDist x B|` by `ballInfDistSup x₀ r A B` on
`Metric.ball x₀ r`. -/
theorem abs_infDist_sub_le_ballInfDistSup {x₀ x : X} {r : ℝ} (hx : x ∈ Metric.ball x₀ r)
    (A B : Set X) :
    |Metric.infDist x A - Metric.infDist x B| ≤ ballInfDistSup x₀ r A B :=
  le_csSup (bddAbove_image_abs_infDist_sub x₀ r A B) ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `Metric.ballInfDistSup` for nonnegative thresholds. -/
theorem ballInfDistSup_le_iff {x₀ : X} {r c : ℝ} (hc : 0 ≤ c) {A B : Set X} :
    ballInfDistSup x₀ r A B ≤ c ↔
      ∀ x ∈ Metric.ball x₀ r, |Metric.infDist x A - Metric.infDist x B| ≤ c :=
  ⟨fun h _ hx ↦ (abs_infDist_sub_le_ballInfDistSup hx A B).trans h,
   fun h ↦ Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hc⟩

/-- Upper-bound characterization of `Metric.ballInfDistSup` when the radius is positive. -/
theorem ballInfDistSup_le_iff_of_pos {x₀ : X} {r c : ℝ} (hr : 0 < r) {A B : Set X} :
    ballInfDistSup x₀ r A B ≤ c ↔
      ∀ x ∈ Metric.ball x₀ r, |Metric.infDist x A - Metric.infDist x B| ≤ c :=
  ⟨fun h _ hx ↦ (abs_infDist_sub_le_ballInfDistSup hx A B).trans h,
   fun h ↦ (ballInfDistSup_le_iff
     ((abs_nonneg _).trans (h x₀ (Metric.mem_ball_self hr)))).mpr h⟩

/-- Monotonicity of `Metric.ballInfDistSup` under inclusion of open balls. -/
theorem ballInfDistSup_mono_ball {x₀ x₁ : X} {r₁ r₂ : ℝ}
    (h : Metric.ball x₀ r₁ ⊆ Metric.ball x₁ r₂) (A B : Set X) :
    ballInfDistSup x₀ r₁ A B ≤ ballInfDistSup x₁ r₂ A B :=
  (ballInfDistSup_le_iff (ballInfDistSup_nonneg x₁ r₂ A B)).mpr fun _ hx ↦
    abs_infDist_sub_le_ballInfDistSup (h hx) A B

/-- Monotonicity of `Metric.ballInfDistSup` in the ball radius. -/
theorem ballInfDistSup_mono {x₀ : X} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (A B : Set X) :
    ballInfDistSup x₀ r₁ A B ≤ ballInfDistSup x₀ r₂ A B :=
  ballInfDistSup_mono_ball (Metric.ball_subset_ball h) A B

/-- Triangle inequality for `Metric.ballInfDistSup`. -/
theorem ballInfDistSup_triangle (x₀ : X) (r : ℝ) (A B C : Set X) :
    ballInfDistSup x₀ r A C ≤ ballInfDistSup x₀ r A B + ballInfDistSup x₀ r B C := by
  refine (ballInfDistSup_le_iff
    (add_nonneg (ballInfDistSup_nonneg x₀ r A B) (ballInfDistSup_nonneg x₀ r B C))).mpr ?_
  intro x hx
  exact (abs_sub_le (Metric.infDist x A) (Metric.infDist x B) (Metric.infDist x C)).trans
    (add_le_add (abs_infDist_sub_le_ballInfDistSup hx A B)
      (abs_infDist_sub_le_ballInfDistSup hx B C))

end BallInfDistSup

/-! ### Part 2: The Attouch–Wets Metric and Basic Estimates -/

section AttouchWetsDist

variable {X : Type*} [PseudoMetricSpace X]

/-- The Sakai–Yaguchi Attouch–Wets distance based at `x₀`:
$$d_{\mathrm{AW}}^{x_0}(A, B) =
\sup_{j \in \mathbb{N}_{\ge 1}} \min\{1 / j, \Delta_j^{x_0}(A, B)\}.$$ -/
noncomputable def attouchWetsDist (x₀ : X) (A B : Set X) : ℝ :=
  ⨆ j : ℕ+, min (1 / (j : ℝ)) (ballInfDistSup x₀ (j : ℝ) A B)

/-- Definitional unfolding of `Metric.attouchWetsDist`. -/
theorem attouchWetsDist_def (x₀ : X) (A B : Set X) :
    attouchWetsDist x₀ A B =
      ⨆ j : ℕ+, min (1 / (j : ℝ)) (ballInfDistSup x₀ (j : ℝ) A B) := rfl

/-- The truncated ball discrepancies `min (1 / j) (ballInfDistSup x₀ j A B)` are bounded above by
`1`. -/
theorem bddAbove_range_min_inv_ballInfDistSup (x₀ : X) (A B : Set X) :
    BddAbove (Set.range fun j : ℕ+ ↦ min (1 / (j : ℝ)) (ballInfDistSup x₀ (j : ℝ) A B)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨j, rfl⟩
  have hj : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr j.pos
  exact (min_le_left _ _).trans (div_le_one_of_le₀ hj (by positivity))

/-- `Metric.attouchWetsDist` is nonnegative. -/
theorem attouchWetsDist_nonneg (x₀ : X) (A B : Set X) : 0 ≤ attouchWetsDist x₀ A B :=
  Real.iSup_nonneg fun j ↦ le_min (by positivity) (ballInfDistSup_nonneg x₀ (j : ℝ) A B)

/-- `Metric.attouchWetsDist` is bounded above by `1`. -/
theorem attouchWetsDist_le_one (x₀ : X) (A B : Set X) : attouchWetsDist x₀ A B ≤ 1 := by
  refine ciSup_le fun j ↦ ?_
  have hj : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr j.pos
  exact (min_le_left _ _).trans (div_le_one_of_le₀ hj (by positivity))

@[simp, grind =] theorem attouchWetsDist_self (x₀ : X) (A : Set X) :
    attouchWetsDist x₀ A A = 0 := by
  refine le_antisymm ?_ (attouchWetsDist_nonneg x₀ A A)
  refine ciSup_le fun j ↦ ?_
  rw [ballInfDistSup_self]
  exact min_le_right _ _

/-- Symmetry of `Metric.attouchWetsDist`. -/
theorem attouchWetsDist_comm (x₀ : X) (A B : Set X) :
    attouchWetsDist x₀ A B = attouchWetsDist x₀ B A := by
  simp only [attouchWetsDist, ballInfDistSup_comm]

@[simp, grind =] theorem attouchWetsDist_closure_left (x₀ : X) (A B : Set X) :
    attouchWetsDist x₀ (closure A) B = attouchWetsDist x₀ A B := by
  simp only [attouchWetsDist, ballInfDistSup_closure_left]

@[simp, grind =] theorem attouchWetsDist_closure_right (x₀ : X) (A B : Set X) :
    attouchWetsDist x₀ A (closure B) = attouchWetsDist x₀ A B := by
  simp only [attouchWetsDist, ballInfDistSup_closure_right]

/-- Replacing both sets by their closures leaves `attouchWetsDist` unchanged. -/
theorem attouchWetsDist_closure (x₀ : X) (A B : Set X) :
    attouchWetsDist x₀ (closure A) (closure B) = attouchWetsDist x₀ A B := by
  simp only [attouchWetsDist, ballInfDistSup_closure]

/-- Lower bound on `Metric.attouchWetsDist` from any single radius `j : ℕ+`. -/
theorem min_inv_le_attouchWetsDist (x₀ : X) (j : ℕ+) (A B : Set X) :
    min (1 / (j : ℝ)) (ballInfDistSup x₀ (j : ℝ) A B) ≤ attouchWetsDist x₀ A B :=
  le_ciSup (bddAbove_range_min_inv_ballInfDistSup x₀ A B) j

/-- Upper-bound characterization of `Metric.attouchWetsDist`. -/
theorem attouchWetsDist_le_iff {x₀ : X} {A B : Set X} {c : ℝ} :
    attouchWetsDist x₀ A B ≤ c ↔
      ∀ j : ℕ+, min (1 / (j : ℝ)) (ballInfDistSup x₀ (j : ℝ) A B) ≤ c :=
  ciSup_le_iff (bddAbove_range_min_inv_ballInfDistSup x₀ A B)

/-- Triangle inequality for `Metric.attouchWetsDist`. -/
theorem attouchWetsDist_triangle (x₀ : X) (A B C : Set X) :
    attouchWetsDist x₀ A C ≤ attouchWetsDist x₀ A B + attouchWetsDist x₀ B C := by
  rw [attouchWetsDist_le_iff]
  intro j
  have htri : ballInfDistSup x₀ (j : ℝ) A C ≤
      ballInfDistSup x₀ (j : ℝ) A B + ballInfDistSup x₀ (j : ℝ) B C :=
    ballInfDistSup_triangle x₀ (j : ℝ) A B C
  have h1 : (0 : ℝ) ≤ 1 / (j : ℝ) := by positivity
  have h2 : 0 ≤ ballInfDistSup x₀ (j : ℝ) A B := ballInfDistSup_nonneg _ _ _ _
  have h3 : 0 ≤ ballInfDistSup x₀ (j : ℝ) B C := ballInfDistSup_nonneg _ _ _ _
  have hmin : min (1 / (j : ℝ)) (ballInfDistSup x₀ (j : ℝ) A C) ≤
      min (1 / (j : ℝ)) (ballInfDistSup x₀ (j : ℝ) A B) +
        min (1 / (j : ℝ)) (ballInfDistSup x₀ (j : ℝ) B C) := by
    rcases le_total (1 / (j : ℝ)) (ballInfDistSup x₀ (j : ℝ) A B) with hab | hab <;>
    rcases le_total (1 / (j : ℝ)) (ballInfDistSup x₀ (j : ℝ) B C) with hbc | hbc
    · rw [min_eq_left hab, min_eq_left hbc]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_left hab, min_eq_right hbc]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right hab, min_eq_left hbc]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right hab, min_eq_right hbc]; exact (min_le_right _ _).trans htri
  exact hmin.trans (add_le_add (min_inv_le_attouchWetsDist x₀ j A B)
    (min_inv_le_attouchWetsDist x₀ j B C))

/-- For nonempty sets, `attouchWetsDist x₀ A B = 0` iff `closure A = closure B`. -/
theorem attouchWetsDist_eq_zero_iff_closure {x₀ : X} {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    attouchWetsDist x₀ A B = 0 ↔ closure A = closure B := by
  constructor
  · intro h0
    have hsub : ∀ {C D : Set X}, C.Nonempty → D.Nonempty → attouchWetsDist x₀ C D = 0 →
        closure C ⊆ closure D := by
      intro C D hC hD hCD x hxC
      obtain ⟨n, hn⟩ := exists_nat_gt (dist x x₀)
      let j : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      have hxj : x ∈ Metric.ball x₀ (j : ℝ) := by
        rw [Metric.mem_ball]
        have : (n : ℝ) < (j : ℝ) := by exact_mod_cast Nat.lt_succ_self n
        linarith
      have hmin : min (1 / (j : ℝ)) (ballInfDistSup x₀ (j : ℝ) C D) ≤ 0 :=
        hCD ▸ min_inv_le_attouchWetsDist x₀ j C D
      have hjpos : (0 : ℝ) < 1 / (j : ℝ) := by positivity
      have hsup0 : ballInfDistSup x₀ (j : ℝ) C D ≤ 0 :=
        (min_le_iff.mp hmin).resolve_left (not_le.mpr hjpos)
      have habs : |Metric.infDist x C - Metric.infDist x D| ≤ 0 :=
        (abs_infDist_sub_le_ballInfDistSup hxj C D).trans hsup0
      have heq : Metric.infDist x C = Metric.infDist x D :=
        sub_eq_zero.mp (abs_nonpos_iff.mp habs)
      have hxC0 : Metric.infDist x C = 0 := (Metric.mem_closure_iff_infDist_zero hC).mp hxC
      exact (Metric.mem_closure_iff_infDist_zero hD).mpr (heq.symm.trans hxC0)
    exact Set.Subset.antisymm (hsub hA hB h0) (hsub hB hA (by rwa [attouchWetsDist_comm]))
  · intro hcl
    rw [← attouchWetsDist_closure, hcl, attouchWetsDist_self]

/-- Separation of closed nonempty subsets by `Metric.attouchWetsDist`. -/
theorem attouchWetsDist_eq_zero_iff {x₀ : X} {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    attouchWetsDist x₀ A B = 0 ↔ A = B := by
  rw [attouchWetsDist_eq_zero_iff_closure hAne hBne, hA.closure_eq, hB.closure_eq]

/-- A uniform global bound on `|infDist x A - infDist x B|` bounds `Metric.attouchWetsDist`. -/
theorem attouchWetsDist_le_of_forall_abs_infDist_sub_le {x₀ : X} {A B : Set X} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x : X, |Metric.infDist x A - Metric.infDist x B| ≤ c) :
    attouchWetsDist x₀ A B ≤ c :=
  attouchWetsDist_le_iff.mpr fun _ ↦
    (min_le_right _ _).trans ((ballInfDistSup_le_iff hc).mpr fun x _ ↦ h x)

/-- Whenever `Metric.hausdorffEDist A B ≠ ⊤`, `attouchWetsDist x₀ A B ≤ hausdorffDist A B`. -/
theorem attouchWetsDist_le_hausdorffDist {x₀ : X} {A B : Set X}
    (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    attouchWetsDist x₀ A B ≤ Metric.hausdorffDist A B := by
  refine attouchWetsDist_le_of_forall_abs_infDist_sub_le Metric.hausdorffDist_nonneg fun x ↦ ?_
  have h1 : Metric.infDist x B - Metric.infDist x A ≤ Metric.hausdorffDist A B := by
    linarith [Metric.infDist_le_infDist_add_hausdorffDist (x := x) hfin]
  have hfin' : Metric.hausdorffEDist B A ≠ ⊤ := by rwa [Metric.hausdorffEDist_comm]
  have h2 : Metric.infDist x A - Metric.infDist x B ≤ Metric.hausdorffDist A B := by
    have hle := Metric.infDist_le_infDist_add_hausdorffDist (x := x) hfin'
    rw [Metric.hausdorffDist_comm] at hle
    linarith
  exact abs_sub_le_iff.mpr ⟨h2, h1⟩

/-- If `ε ≤ 1 / j` and `attouchWetsDist x₀ A B < ε`, then `ballInfDistSup x₀ j A B < ε`. -/
theorem ballInfDistSup_lt_of_attouchWetsDist_lt {x₀ : X} {A B : Set X} {j : ℕ+} {ε : ℝ}
    (hε : ε ≤ 1 / (j : ℝ)) (h : attouchWetsDist x₀ A B < ε) :
    ballInfDistSup x₀ (j : ℝ) A B < ε := by
  have hmin : min (1 / (j : ℝ)) (ballInfDistSup x₀ (j : ℝ) A B) < ε :=
    (min_inv_le_attouchWetsDist x₀ j A B).trans_lt h
  exact (min_lt_iff.mp hmin).resolve_left (not_lt.mpr hε)

/-- If `ε < 1 / j` and `attouchWetsDist x₀ A B ≤ ε`, then `ballInfDistSup x₀ j A B ≤ ε`. -/
theorem ballInfDistSup_le_of_attouchWetsDist_le {x₀ : X} {A B : Set X} {j : ℕ+} {ε : ℝ}
    (hε : ε < 1 / (j : ℝ)) (h : attouchWetsDist x₀ A B ≤ ε) :
    ballInfDistSup x₀ (j : ℝ) A B ≤ ε := by
  have hmin : min (1 / (j : ℝ)) (ballInfDistSup x₀ (j : ℝ) A B) ≤ ε :=
    (min_inv_le_attouchWetsDist x₀ j A B).trans h
  exact (min_le_iff.mp hmin).resolve_left (not_le.mpr hε)

/-- If `r ≤ 1` and `attouchWetsDist x₀ A B < r`, then `|infDist x₀ A - infDist x₀ B| < r`. -/
theorem abs_infDist_sub_lt_of_attouchWetsDist_lt {x₀ : X} {A B : Set X} {r : ℝ}
    (hr : r ≤ 1) (h : attouchWetsDist x₀ A B < r) :
    |Metric.infDist x₀ A - Metric.infDist x₀ B| < r := by
  have h1 : ballInfDistSup x₀ ((1 : ℕ+) : ℝ) A B < r :=
    ballInfDistSup_lt_of_attouchWetsDist_lt (j := 1) (by simpa using hr) h
  have hx₀ : x₀ ∈ Metric.ball x₀ ((1 : ℕ+) : ℝ) := by simp
  exact (abs_infDist_sub_le_ballInfDistSup hx₀ A B).trans_lt h1

end AttouchWetsDist

/-! ### Part 3: Sharp Finite-Ball Criterion -/

section BallCriterion

/-- Every `ε ∈ (0, 1]` lies in `(1 / (j + 1), 1 / j]` for some `j : ℕ+` (namely `⌊1 / ε⌋₊`). -/
theorem exists_pnat_inv_lt_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ j : ℕ+, 1 / ((j : ℝ) + 1) < ε ∧ ε ≤ 1 / (j : ℝ) := by
  have h1 : ((1 : ℕ) : ℝ) ≤ 1 / ε := by simpa using one_le_one_div hε0 hε1
  have hpos : 0 < Nat.floor (1 / ε) :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor h1)
  let j : ℕ+ := ⟨Nat.floor (1 / ε), hpos⟩
  have hjcast : (j : ℝ) = (Nat.floor (1 / ε) : ℝ) := rfl
  refine ⟨j, ?_, ?_⟩
  · rw [hjcast]
    have hlt : 1 / ε < (Nat.floor (1 / ε) : ℝ) + 1 := Nat.lt_floor_add_one (1 / ε)
    have hden : (0 : ℝ) < (Nat.floor (1 / ε) : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hden]
    have hmul : 1 < ((Nat.floor (1 / ε) : ℝ) + 1) * ε := by
      have := (div_lt_iff₀ hε0).mp hlt
      linarith
    simpa [mul_comm] using hmul
  · rw [hjcast]
    have hle : (Nat.floor (1 / ε) : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
    have hden : (0 : ℝ) < (Nat.floor (1 / ε) : ℝ) := Nat.cast_pos.mpr hpos
    rw [le_div_iff₀ hden]
    have hmul : (Nat.floor (1 / ε) : ℝ) * ε ≤ 1 := (le_div_iff₀ hε0).mp hle
    simpa [mul_comm] using hmul

/-- Uniqueness of `j : ℕ+` satisfying `1 / (j + 1) < ε ≤ 1 / j`. -/
theorem pnat_inv_lt_le_unique {ε : ℝ} {j k : ℕ+}
    (hj1 : 1 / ((j : ℝ) + 1) < ε) (hj2 : ε ≤ 1 / (j : ℝ))
    (hk1 : 1 / ((k : ℝ) + 1) < ε) (hk2 : ε ≤ 1 / (k : ℝ)) : j = k := by
  have hle : ∀ {a b : ℕ+}, 1 / ((a : ℝ) + 1) < 1 / (b : ℝ) → (b : ℕ) ≤ (a : ℕ) := by
    intro a b hab
    have hlt : (b : ℝ) < (a : ℝ) + 1 := by
      have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      have hb : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr b.pos
      have := (one_div_lt_one_div ha hb).mp hab
      exact this
    have hnat : (b : ℕ) < (a : ℕ) + 1 := by exact_mod_cast hlt
    exact Nat.lt_succ_iff.mp hnat
  exact PNat.eq (le_antisymm (hle (hk1.trans_le hj2)) (hle (hj1.trans_le hk2)))

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- If `1 / (j + 1) < ε` and `ballInfDistSup x₀ j A B ≤ ε`, then `attouchWetsDist x₀ A B ≤ ε`. -/
theorem attouchWetsDist_le_of_ballInfDistSup_le {x₀ : X} {A B : Set X} {j : ℕ+} {ε : ℝ}
    (hε : 1 / ((j : ℝ) + 1) < ε) (h : ballInfDistSup x₀ (j : ℝ) A B ≤ ε) :
    attouchWetsDist x₀ A B ≤ ε := by
  rw [attouchWetsDist_le_iff]
  intro k
  rcases le_or_gt k j with hkj | hjk
  · refine (min_le_right _ _).trans ?_
    have hkj' : (k : ℕ) ≤ (j : ℕ) := hkj
    exact (ballInfDistSup_mono (Nat.cast_le.mpr hkj') A B).trans h
  · refine (min_le_left _ _).trans ?_
    have hjk' : (j : ℕ) < (k : ℕ) := hjk
    have hkj1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjk'
    exact (one_div_le_one_div_of_le (by positivity) hkj1).trans hε.le

/-- **Sharp finite-ball criterion**: for `j : ℕ+` with `1 / (j + 1) < ε ≤ 1 / j`,
`attouchWetsDist x₀ A B < ε ↔ ballInfDistSup x₀ j A B < ε`. -/
theorem attouchWetsDist_lt_iff {x₀ : X} {A B : Set X} {j : ℕ+} {ε : ℝ}
    (hε1 : 1 / ((j : ℝ) + 1) < ε) (hε2 : ε ≤ 1 / (j : ℝ)) :
    attouchWetsDist x₀ A B < ε ↔ ballInfDistSup x₀ (j : ℝ) A B < ε := by
  constructor
  · exact ballInfDistSup_lt_of_attouchWetsDist_lt hε2
  · intro hlt
    let M : ℝ := max (ballInfDistSup x₀ (j : ℝ) A B) (1 / ((j : ℝ) + 1))
    have hMlt : M < ε := max_lt hlt hε1
    have hle : attouchWetsDist x₀ A B ≤ M := by
      rw [attouchWetsDist_le_iff]
      intro k
      rcases le_or_gt k j with hkj | hjk
      · refine (min_le_right _ _).trans ?_
        have hkj' : (k : ℕ) ≤ (j : ℕ) := hkj
        exact (ballInfDistSup_mono (Nat.cast_le.mpr hkj') A B).trans (le_max_left _ _)
      · refine (min_le_left _ _).trans ?_
        have hjk' : (j : ℕ) < (k : ℕ) := hjk
        have hkj1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjk'
        exact (one_div_le_one_div_of_le (by positivity) hkj1).trans (le_max_right _ _)
    exact hle.trans_lt hMlt

/-- Quantitative basepoint-change bound: if `1 / (N + 1) < ε ≤ 1 / N` and
`(N : ℝ) + dist x₀ x₁ ≤ M`, then `attouchWetsDist x₁ A B < min ε (1 / M)` implies
`attouchWetsDist x₀ A B < ε`. -/
theorem attouchWetsDist_lt_of_basepoint_lt {x₀ x₁ : X} {ε : ℝ} {N M : ℕ+}
    (hN1 : 1 / ((N : ℝ) + 1) < ε) (hN2 : ε ≤ 1 / (N : ℝ))
    (hM : (N : ℝ) + dist x₀ x₁ ≤ (M : ℝ)) {A B : Set X}
    (h : attouchWetsDist x₁ A B < min ε (1 / (M : ℝ))) :
    attouchWetsDist x₀ A B < ε := by
  set δ : ℝ := min ε (1 / (M : ℝ))
  have hε0 : 0 < ε := lt_trans (by positivity) hN1
  have hδ0 : 0 < δ := lt_min hε0 (by positivity)
  have hδ1 : δ ≤ 1 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr M.pos
    exact (min_le_right _ _).trans (div_le_one_of_le₀ hM1 (by positivity))
  obtain ⟨k, hk1, hk2⟩ := exists_pnat_inv_lt_le hδ0 hδ1
  have hMk : (M : ℝ) ≤ (k : ℝ) := by
    have hlt : 1 / ((k : ℝ) + 1) < 1 / (M : ℝ) := hk1.trans_le (min_le_right _ _)
    have hlt' : (M : ℝ) < (k : ℝ) + 1 :=
      (one_div_lt_one_div (by positivity) (by positivity)).mp hlt
    have hnat : (M : ℕ) < (k : ℕ) + 1 := by exact_mod_cast hlt'
    exact_mod_cast Nat.lt_succ_iff.mp hnat
  have hball : Metric.ball x₀ (N : ℝ) ⊆ Metric.ball x₁ (k : ℝ) := by
    intro x hx
    rw [Metric.mem_ball] at hx ⊢
    calc dist x x₁ ≤ dist x x₀ + dist x₀ x₁ := dist_triangle x x₀ x₁
      _ < (N : ℝ) + dist x₀ x₁ := by linarith
      _ ≤ (M : ℝ) := hM
      _ ≤ (k : ℝ) := hMk
  have hklt : ballInfDistSup x₁ (k : ℝ) A B < δ :=
    ballInfDistSup_lt_of_attouchWetsDist_lt hk2 h
  have hNlt : ballInfDistSup x₀ (N : ℝ) A B < ε :=
    (ballInfDistSup_mono_ball hball A B).trans_lt (hklt.trans_le (min_le_left _ _))
  exact (attouchWetsDist_lt_iff hN1 hN2).mpr hNlt

/-- Uniform basepoint comparison: for any two basepoints `x₀, x₁` and any `ε > 0`, there exists
`δ > 0` (independent of `A, B`) such that `attouchWetsDist x₁ A B < δ → attouchWetsDist x₀ A B < ε`.
-/
theorem exists_delta_attouchWetsDist_lt (x₀ x₁ : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A B : Set X, attouchWetsDist x₁ A B < δ → attouchWetsDist x₀ A B < ε := by
  set ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε zero_lt_one
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  obtain ⟨N, hN1, hN2⟩ := exists_pnat_inv_lt_le hε'0 hε'1
  let M : ℕ+ := ⟨(N : ℕ) + Nat.ceil (dist x₀ x₁), Nat.add_pos_left N.pos _⟩
  have hM : (N : ℝ) + dist x₀ x₁ ≤ (M : ℝ) := by
    have hceil : dist x₀ x₁ ≤ (Nat.ceil (dist x₀ x₁) : ℝ) := Nat.le_ceil _
    have hcast : ((M : ℕ) : ℝ) = (N : ℝ) + (Nat.ceil (dist x₀ x₁) : ℝ) := by
      simp [M]
    linarith
  refine ⟨min ε' (1 / (M : ℝ)), lt_min hε'0 (by positivity), fun A B hAB ↦ ?_⟩
  exact (attouchWetsDist_lt_of_basepoint_lt hN1 hN2 hM hAB).trans_le (min_le_left _ _)

end PseudoMetric

end BallCriterion

end Metric

/-! ### Part 4: Attouch–Wets Metric Spaces and Canonical Hypertopologies -/

namespace TopologicalSpace

namespace NonemptyCloseds

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Explicit pseudometric space structure on `NonemptyCloseds X` induced by the Attouch–Wets
distance based at `x₀`. Declared `@[instance_reducible]` (not a global `instance`) to avoid
diamonds with other hypertopologies. -/
@[instance_reducible]
noncomputable def attouchWetsPseudoMetricSpace (x₀ : X) :
    PseudoMetricSpace (NonemptyCloseds X) where
  dist A B := Metric.attouchWetsDist x₀ (A : Set X) (B : Set X)
  dist_self A := Metric.attouchWetsDist_self x₀ (A : Set X)
  dist_comm A B := Metric.attouchWetsDist_comm x₀ (A : Set X) (B : Set X)
  dist_triangle A B C := Metric.attouchWetsDist_triangle x₀ (A : Set X) (B : Set X) (C : Set X)

@[simp] theorem attouchWetsPseudoMetricSpace_dist (x₀ : X) (A B : NonemptyCloseds X) :
    @dist _ (attouchWetsPseudoMetricSpace x₀).toDist A B =
      Metric.attouchWetsDist x₀ (A : Set X) (B : Set X) := rfl

/-- The Attouch–Wets uniform structure on `NonemptyCloseds X` is independent of the basepoint. -/
theorem attouchWetsPseudoMetricSpace_toUniformSpace_eq (x₀ x₁ : X) :
    (attouchWetsPseudoMetricSpace x₀).toUniformSpace =
      (attouchWetsPseudoMetricSpace x₁).toUniformSpace := by
  have hle : ∀ a b : X,
      (attouchWetsPseudoMetricSpace b).toUniformSpace.uniformity ≤
        (attouchWetsPseudoMetricSpace a).toUniformSpace.uniformity := by
    intro a b s hs
    obtain ⟨ε, hε, hball⟩ :=
      (@Metric.mem_uniformity_dist _ (attouchWetsPseudoMetricSpace a) s).mp hs
    obtain ⟨δ, hδ, hδ_imp⟩ := Metric.exists_delta_attouchWetsDist_lt a b hε
    exact (@Metric.mem_uniformity_dist _ (attouchWetsPseudoMetricSpace b) s).mpr
      ⟨δ, hδ, fun {A B} hAB ↦ hball (hδ_imp (A : Set X) (B : Set X) hAB)⟩
  exact UniformSpace.ext (le_antisymm (hle x₁ x₀) (hle x₀ x₁))

/-- The Attouch–Wets topology on `NonemptyCloseds X` is independent of the basepoint. -/
theorem attouchWetsPseudoMetricSpace_toTopologicalSpace_eq (x₀ x₁ : X) :
    (attouchWetsPseudoMetricSpace x₀).toUniformSpace.toTopologicalSpace =
      (attouchWetsPseudoMetricSpace x₁).toUniformSpace.toTopologicalSpace := by
  rw [attouchWetsPseudoMetricSpace_toUniformSpace_eq x₀ x₁]

end PseudoMetric

section AttouchWetsTopology

variable (X : Type*) [PseudoMetricSpace X]

/-- The canonical basepoint-free **Attouch–Wets topology** on `NonemptyCloseds X`. -/
@[instance_reducible]
noncomputable def attouchWets : TopologicalSpace (NonemptyCloseds X) :=
  @dite _ (Nonempty X) (Classical.propDecidable _)
    (fun h ↦ (attouchWetsPseudoMetricSpace h.some).toUniformSpace.toTopologicalSpace)
    (fun _ ↦ ⊥)

variable {X}

/-- For any basepoint `x₀ : X`, `NonemptyCloseds.attouchWets X` coincides with the topology of
`NonemptyCloseds.attouchWetsPseudoMetricSpace x₀`. -/
theorem attouchWets_eq_pseudoMetric (x₀ : X) :
    attouchWets X = (attouchWetsPseudoMetricSpace x₀).toUniformSpace.toTopologicalSpace := by
  have hne : Nonempty X := ⟨x₀⟩
  rw [attouchWets, dite_eq_left_of_eq_true (eq_true hne)]
  exact attouchWetsPseudoMetricSpace_toTopologicalSpace_eq hne.some x₀

/-- Neighborhood characterization in `NonemptyCloseds.attouchWets X` via `Metric.attouchWetsDist`.
-/
theorem mem_nhds_attouchWets_iff (x₀ : X) {A : NonemptyCloseds X} {N : Set (NonemptyCloseds X)} :
    N ∈ @nhds _ (attouchWets X) A ↔
      ∃ ε > 0, ∀ B : NonemptyCloseds X,
        Metric.attouchWetsDist x₀ (A : Set X) (B : Set X) < ε → B ∈ N := by
  rw [attouchWets_eq_pseudoMetric x₀]
  let _ := attouchWetsPseudoMetricSpace x₀
  rw [@Metric.mem_nhds_iff _ (attouchWetsPseudoMetricSpace x₀)]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h B hB
    exact h (by
      change Metric.attouchWetsDist x₀ (B : Set X) (A : Set X) < ε
      rwa [Metric.attouchWetsDist_comm])
  · intro h B hB
    exact h B (by
      change Metric.attouchWetsDist x₀ (B : Set X) (A : Set X) < ε at hB
      rwa [Metric.attouchWetsDist_comm] at hB)

/-- Filter convergence criterion in `NonemptyCloseds.attouchWets X` via `Metric.attouchWetsDist`.
-/
theorem tendsto_attouchWets_iff {ι : Type*} {l : Filter ι} (x₀ : X)
    {f : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto f l (@nhds _ (attouchWets X) A) ↔
      ∀ ε > 0, ∀ᶠ i in l, Metric.attouchWetsDist x₀ (f i : Set X) (A : Set X) < ε := by
  rw [attouchWets_eq_pseudoMetric x₀]
  let _ := attouchWetsPseudoMetricSpace x₀
  exact Metric.tendsto_nhds

/-- Filter convergence criterion in `NonemptyCloseds.attouchWets X` via uniform convergence of
point-to-set distances on bounded balls `Metric.ball x₀ j`. -/
theorem tendsto_attouchWets_iff_ballInfDistSup {ι : Type*} {l : Filter ι} (x₀ : X)
    {f : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto f l (@nhds _ (attouchWets X) A) ↔
      ∀ (j : ℕ+) (ε : ℝ), 0 < ε →
        ∀ᶠ i in l, Metric.ballInfDistSup x₀ (j : ℝ) (f i : Set X) (A : Set X) < ε := by
  rw [tendsto_attouchWets_iff x₀]
  constructor
  · intro h j ε hε
    have hδ : 0 < min ε (1 / (j : ℝ)) := lt_min hε (by positivity)
    filter_upwards [h _ hδ] with i hi
    exact (Metric.ballInfDistSup_lt_of_attouchWetsDist_lt (min_le_right _ _) hi).trans_le
      (min_le_left _ _)
  · intro h ε hε
    set ε' : ℝ := min ε 1
    have hε'0 : 0 < ε' := lt_min hε zero_lt_one
    have hε'1 : ε' ≤ 1 := min_le_right _ _
    obtain ⟨j, hj1, hj2⟩ := Metric.exists_pnat_inv_lt_le hε'0 hε'1
    filter_upwards [h j ε' hε'0] with i hi
    exact ((Metric.attouchWetsDist_lt_iff hj1 hj2).mpr hi).trans_le (min_le_left _ _)

/-- Continuity criterion into `NonemptyCloseds.attouchWets X` via `Metric.attouchWetsDist`. -/
theorem continuous_attouchWets_iff {Z : Type*} [TopologicalSpace Z] (x₀ : X)
    {φ : Z → NonemptyCloseds X} :
    Continuous[‹TopologicalSpace Z›, attouchWets X] φ ↔
      ∀ z : Z, ∀ ε > 0, ∀ᶠ w in 𝓝 z,
        Metric.attouchWetsDist x₀ (φ w : Set X) (φ z : Set X) < ε := by
  let t : TopologicalSpace (NonemptyCloseds X) := attouchWets X
  rw [@continuous_iff_continuousAt _ _ _ t]
  exact forall_congr' fun z ↦ tendsto_attouchWets_iff x₀

end AttouchWetsTopology

section Metric

variable {X : Type*} [MetricSpace X]

/-- Explicit metric space structure on `NonemptyCloseds X` induced by the Attouch–Wets metric
based at `x₀`. Declared `@[instance_reducible]` (not a global `instance`) to avoid diamonds with
other hypertopologies. -/
@[instance_reducible]
noncomputable def attouchWetsMetricSpace (x₀ : X) : MetricSpace (NonemptyCloseds X) :=
  { attouchWetsPseudoMetricSpace x₀ with
    eq_of_dist_eq_zero := fun {A B} h ↦ NonemptyCloseds.ext <|
      (Metric.attouchWetsDist_eq_zero_iff A.isClosed B.isClosed A.nonempty B.nonempty).mp h }

@[simp] theorem attouchWetsMetricSpace_dist (x₀ : X) (A B : NonemptyCloseds X) :
    @dist _ (attouchWetsMetricSpace x₀).toDist A B =
      Metric.attouchWetsDist x₀ (A : Set X) (B : Set X) := rfl

/-- The uniform structure of `NonemptyCloseds.attouchWetsMetricSpace` is independent of the
basepoint. -/
theorem attouchWetsMetricSpace_toUniformSpace_eq (x₀ x₁ : X) :
    (attouchWetsMetricSpace x₀).toUniformSpace = (attouchWetsMetricSpace x₁).toUniformSpace :=
  attouchWetsPseudoMetricSpace_toUniformSpace_eq x₀ x₁

/-- The topology of `NonemptyCloseds.attouchWetsMetricSpace` is independent of the basepoint. -/
theorem attouchWetsMetricSpace_toTopologicalSpace_eq (x₀ x₁ : X) :
    (attouchWetsMetricSpace x₀).toUniformSpace.toTopologicalSpace =
      (attouchWetsMetricSpace x₁).toUniformSpace.toTopologicalSpace :=
  attouchWetsPseudoMetricSpace_toTopologicalSpace_eq x₀ x₁

/-- For any basepoint `x₀ : X`, `NonemptyCloseds.attouchWets X` coincides with the topology of
`NonemptyCloseds.attouchWetsMetricSpace x₀`. -/
theorem attouchWets_eq_metric (x₀ : X) :
    attouchWets X = (attouchWetsMetricSpace x₀).toUniformSpace.toTopologicalSpace :=
  attouchWets_eq_pseudoMetric x₀

/-- For any metric space `X`, `NonemptyCloseds.attouchWets X` is Hausdorff. -/
theorem t2Space_attouchWets : @T2Space (NonemptyCloseds X) (attouchWets X) := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    rw [attouchWets_eq_metric x₀]
    let _ := attouchWetsMetricSpace x₀
    infer_instance
  · let _ := attouchWets X
    exact ⟨fun A _ _ ↦ (hne ⟨A.nonempty.some⟩).elim⟩

end Metric

end NonemptyCloseds

namespace NonemptyCompacts

section Metric

variable {X : Type*} [MetricSpace X]

/-- Explicit metric space structure on `NonemptyCompacts X` induced from
`NonemptyCloseds.attouchWetsMetricSpace x₀` along `toNonemptyCloseds`. Declared
`@[instance_reducible]` (not a global `instance`) to avoid diamonds with the Vietoris/Hausdorff
topology on `NonemptyCompacts X`. -/
@[instance_reducible]
noncomputable def attouchWetsMetricSpace (x₀ : X) : MetricSpace (NonemptyCompacts X) :=
  MetricSpace.induced toNonemptyCloseds toNonemptyCloseds_injective
    (NonemptyCloseds.attouchWetsMetricSpace x₀)

@[simp] theorem attouchWetsMetricSpace_dist (x₀ : X) (K L : NonemptyCompacts X) :
    @dist _ (attouchWetsMetricSpace x₀).toDist K L =
      Metric.attouchWetsDist x₀ (K : Set X) (L : Set X) := rfl

/-- `NonemptyCompacts.toNonemptyCloseds` is an isometry for the Attouch–Wets metrics based at any
`x₀ : X`. -/
theorem isometry_toNonemptyCloseds_attouchWets (x₀ : X) :
    @Isometry (NonemptyCompacts X) (NonemptyCloseds X)
      (attouchWetsMetricSpace x₀).toPseudoEMetricSpace
      (NonemptyCloseds.attouchWetsMetricSpace x₀).toPseudoEMetricSpace
      toNonemptyCloseds :=
  (@isometry_iff_dist_eq _ _ (attouchWetsMetricSpace x₀).toPseudoMetricSpace
    (NonemptyCloseds.attouchWetsMetricSpace x₀).toPseudoMetricSpace _).mpr fun _ _ ↦ rfl

/-- The uniform structure of `NonemptyCompacts.attouchWetsMetricSpace` is independent of the
basepoint. -/
theorem attouchWetsMetricSpace_toUniformSpace_eq (x₀ x₁ : X) :
    (attouchWetsMetricSpace x₀).toUniformSpace = (attouchWetsMetricSpace x₁).toUniformSpace := by
  change (NonemptyCloseds.attouchWetsMetricSpace x₀).toUniformSpace.comap toNonemptyCloseds =
    (NonemptyCloseds.attouchWetsMetricSpace x₁).toUniformSpace.comap toNonemptyCloseds
  rw [NonemptyCloseds.attouchWetsMetricSpace_toUniformSpace_eq x₀ x₁]

/-- The topology of `NonemptyCompacts.attouchWetsMetricSpace` is independent of the basepoint. -/
theorem attouchWetsMetricSpace_toTopologicalSpace_eq (x₀ x₁ : X) :
    (attouchWetsMetricSpace x₀).toUniformSpace.toTopologicalSpace =
      (attouchWetsMetricSpace x₁).toUniformSpace.toTopologicalSpace := by
  rw [attouchWetsMetricSpace_toUniformSpace_eq x₀ x₁]

end Metric

section AttouchWetsTopology

variable (X : Type*) [MetricSpace X]

/-- The canonical basepoint-free **Attouch–Wets topology** on `NonemptyCompacts X`, induced from
`NonemptyCloseds.attouchWets X` along `toNonemptyCloseds`. -/
@[instance_reducible]
noncomputable def attouchWets : TopologicalSpace (NonemptyCompacts X) :=
  (NonemptyCloseds.attouchWets X).induced toNonemptyCloseds

variable {X}

/-- `NonemptyCompacts.attouchWets X` is the subspace topology induced from
`NonemptyCloseds.attouchWets X` along `toNonemptyCloseds`. -/
theorem attouchWets_eq_induced_toNonemptyCloseds :
    attouchWets X = (NonemptyCloseds.attouchWets X).induced toNonemptyCloseds := rfl

/-- For any basepoint `x₀ : X`, `NonemptyCompacts.attouchWets X` coincides with the topology of
`NonemptyCompacts.attouchWetsMetricSpace x₀`. -/
theorem attouchWets_eq_metric (x₀ : X) :
    attouchWets X = (attouchWetsMetricSpace x₀).toUniformSpace.toTopologicalSpace := by
  rw [attouchWets, NonemptyCloseds.attouchWets_eq_metric x₀]
  exact (UniformSpace.toTopologicalSpace_comap
    (u := (NonemptyCloseds.attouchWetsMetricSpace x₀).toUniformSpace)
    (f := toNonemptyCloseds)).symm

/-- Neighborhood characterization in `NonemptyCompacts.attouchWets X` via
`Metric.attouchWetsDist`. -/
theorem mem_nhds_attouchWets_iff (x₀ : X) {K : NonemptyCompacts X}
    {N : Set (NonemptyCompacts X)} :
    N ∈ @nhds _ (attouchWets X) K ↔
      ∃ ε > 0, ∀ L : NonemptyCompacts X,
        Metric.attouchWetsDist x₀ (K : Set X) (L : Set X) < ε → L ∈ N := by
  rw [attouchWets_eq_metric x₀]
  let _ := attouchWetsMetricSpace x₀
  rw [@Metric.mem_nhds_iff _ (attouchWetsMetricSpace x₀).toPseudoMetricSpace]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h L hL
    exact h (by
      change Metric.attouchWetsDist x₀ (L : Set X) (K : Set X) < ε
      rwa [Metric.attouchWetsDist_comm])
  · intro h L hL
    exact h L (by
      change Metric.attouchWetsDist x₀ (L : Set X) (K : Set X) < ε at hL
      rwa [Metric.attouchWetsDist_comm] at hL)

/-- Filter convergence criterion in `NonemptyCompacts.attouchWets X` via `Metric.attouchWetsDist`.
-/
theorem tendsto_attouchWets_iff {ι : Type*} {l : Filter ι} (x₀ : X)
    {f : ι → NonemptyCompacts X} {K : NonemptyCompacts X} :
    Tendsto f l (@nhds _ (attouchWets X) K) ↔
      ∀ ε > 0, ∀ᶠ i in l, Metric.attouchWetsDist x₀ (f i : Set X) (K : Set X) < ε := by
  rw [attouchWets_eq_metric x₀]
  let _ := attouchWetsMetricSpace x₀
  exact Metric.tendsto_nhds

/-- Continuity criterion into `NonemptyCompacts.attouchWets X` via `Metric.attouchWetsDist`. -/
theorem continuous_attouchWets_iff {Z : Type*} [TopologicalSpace Z] (x₀ : X)
    {φ : Z → NonemptyCompacts X} :
    Continuous[‹TopologicalSpace Z›, attouchWets X] φ ↔
      ∀ z : Z, ∀ ε > 0, ∀ᶠ w in 𝓝 z,
        Metric.attouchWetsDist x₀ (φ w : Set X) (φ z : Set X) < ε := by
  let t : TopologicalSpace (NonemptyCompacts X) := attouchWets X
  rw [@continuous_iff_continuousAt _ _ _ t]
  exact forall_congr' fun z ↦ tendsto_attouchWets_iff x₀

end AttouchWetsTopology

end NonemptyCompacts

end TopologicalSpace

/-! ### Part 5: Distance Invariance Under Open-Ball Truncation -/

namespace Metric

section BallTruncation

variable {X : Type*} [PseudoMetricSpace X]

/-- If `C` is nonempty and `infDist x₀ C < L`, then `C ∩ Metric.ball x₀ L` is nonempty. -/
theorem inter_ball_nonempty_of_lt {x₀ : X} {L : ℝ} {C : Set X}
    (hC : C.Nonempty) (hL : Metric.infDist x₀ C < L) :
    (C ∩ Metric.ball x₀ L).Nonempty := by
  obtain ⟨z, hzC, hzL⟩ := (Metric.infDist_lt_iff hC).mp hL
  exact ⟨z, hzC, by rwa [Metric.mem_ball, dist_comm]⟩

/-- **Distance invariance under bounded-ball truncation**: if `C` is nonempty and
`2 * j + infDist x₀ C < L`, then for every `x ∈ Metric.ball x₀ j`, the point-to-set distance
`infDist x C` coincides with `infDist x (C ∩ Metric.ball x₀ L)`. -/
theorem infDist_eq_infDist_inter_ball {x₀ x : X} {j L : ℝ} {C : Set X}
    (hC : C.Nonempty) (hL : 2 * j + Metric.infDist x₀ C < L) (hx : x ∈ Metric.ball x₀ j) :
    Metric.infDist x C = Metric.infDist x (C ∩ Metric.ball x₀ L) := by
  have hj : 0 < j := dist_nonneg.trans_lt (Metric.mem_ball.mp hx)
  have hne : (C ∩ Metric.ball x₀ L).Nonempty := inter_ball_nonempty_of_lt hC (by linarith)
  refine le_antisymm (Metric.infDist_le_infDist_of_subset Set.inter_subset_left hne) ?_
  by_contra hlt
  push Not at hlt
  have hxr : Metric.infDist x C < j + Metric.infDist x₀ C := by
    have htri : Metric.infDist x C ≤ Metric.infDist x₀ C + dist x x₀ :=
      Metric.infDist_le_infDist_add_dist
    have hdx : dist x x₀ < j := Metric.mem_ball.mp hx
    linarith
  have hmin : Metric.infDist x C < min (Metric.infDist x (C ∩ Metric.ball x₀ L))
      (j + Metric.infDist x₀ C) := lt_min hlt hxr
  obtain ⟨z, hzC, hxz⟩ := (Metric.infDist_lt_iff hC).mp hmin
  have hxz1 : dist x z < Metric.infDist x (C ∩ Metric.ball x₀ L) :=
    lt_of_lt_of_le hxz (min_le_left _ _)
  have hxz2 : dist x z < j + Metric.infDist x₀ C :=
    lt_of_lt_of_le hxz (min_le_right _ _)
  have hzL : z ∈ Metric.ball x₀ L := by
    rw [Metric.mem_ball]
    have hdx : dist x x₀ < j := Metric.mem_ball.mp hx
    calc dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle z x x₀
      _ = dist x z + dist x x₀ := by rw [dist_comm]
      _ < (j + Metric.infDist x₀ C) + j := add_lt_add hxz2 hdx
      _ = 2 * j + Metric.infDist x₀ C := by ring
      _ < L := hL
  exact hxz1.not_ge (Metric.infDist_le_dist_of_mem ⟨hzC, hzL⟩)

/-- Ball-discrepancy invariance under bounded-ball truncation: when `A, B` are nonempty and
`L > 2 * j + max (infDist x₀ A) (infDist x₀ B)`, replacing `A, B` by `A ∩ ball x₀ L` and
`B ∩ ball x₀ L` preserves `ballInfDistSup x₀ j A B`. -/
theorem ballInfDistSup_inter_ball {x₀ : X} {j L : ℝ} {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hLA : 2 * j + Metric.infDist x₀ A < L) (hLB : 2 * j + Metric.infDist x₀ B < L) :
    ballInfDistSup x₀ j A B =
      ballInfDistSup x₀ j (A ∩ Metric.ball x₀ L) (B ∩ Metric.ball x₀ L) := by
  simp only [ballInfDistSup]
  congr 1
  refine Set.image_congr fun x hx ↦ ?_
  rw [infDist_eq_infDist_inter_ball hA hLA hx, infDist_eq_infDist_inter_ball hB hLB hx]

end BallTruncation

end Metric

/-! ### Part 6: Concrete Witnesses on ℝ -/

namespace Metric

/-- Concrete evaluation on `ℝ`: `attouchWetsDist 0 {0} {1} = 1`. -/
theorem attouchWetsDist_singleton_zero_one_real :
    attouchWetsDist (0 : ℝ) ({0} : Set ℝ) {1} = 1 := by
  refine le_antisymm (attouchWetsDist_le_one _ _ _) ?_
  have hx₀ : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ((1 : ℕ+) : ℝ) := by simp
  have h1 : (1 : ℝ) ≤ ballInfDistSup (0 : ℝ) ((1 : ℕ+) : ℝ) ({0} : Set ℝ) {1} := by
    have hpt := abs_infDist_sub_le_ballInfDistSup hx₀ ({0} : Set ℝ) {1}
    simpa [Metric.infDist_singleton, Real.dist_eq] using hpt
  have hmin := min_inv_le_attouchWetsDist (0 : ℝ) (1 : ℕ+) ({0} : Set ℝ) {1}
  have h1div : (1 : ℝ) / ((1 : ℕ+) : ℝ) = 1 := by simp
  rw [h1div, min_eq_left h1] at hmin
  exact hmin

/-- Concrete evaluation on `ℝ`: `attouchWetsDist 0 {0} {0, 5} = 1 / 3` (whereas
`hausdorffDist {0} {0, 5} = 5`). -/
theorem attouchWetsDist_singleton_zero_pair_five_real :
    attouchWetsDist (0 : ℝ) ({0} : Set ℝ) {0, 5} = 1 / 3 := by
  refine le_antisymm ?_ ?_
  · rw [attouchWetsDist_le_iff]
    intro j
    by_cases hj : (j : ℕ) ≤ 2
    · refine (min_le_right _ _).trans ?_
      refine (ballInfDistSup_le_iff (by norm_num)).mpr fun x hx ↦ ?_
      have hxabs : |x| < 2 := by
        have hball : |x - 0| < (j : ℝ) := by simpa [Metric.mem_ball, Real.dist_eq] using hx
        have hjr : (j : ℝ) ≤ 2 := by exact_mod_cast hj
        linarith [show |x - 0| = |x| by simp]
      have hdist_le : dist x 0 ≤ Metric.infDist x ({0, 5} : Set ℝ) := by
        by_contra hlt
        obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff (Set.insert_nonempty 0 {5})).mp
          (not_le.mp hlt)
        rcases hy with rfl | rfl
        · exact hxy.false
        · rw [Real.dist_eq, Real.dist_eq, sub_zero] at hxy
          have h5 : |x| < |x - 5| := by
            have ⟨hlo, hhi⟩ := abs_lt.mp hxabs
            rw [abs_of_neg (by linarith : x - 5 < 0)]
            rcases abs_cases x with ⟨hx1, _⟩ | ⟨hx1, _⟩ <;> linarith
          linarith
      have hdist_ge : Metric.infDist x ({0, 5} : Set ℝ) ≤ dist x 0 :=
        Metric.infDist_le_dist_of_mem (Set.mem_insert 0 {5})
      have heq : Metric.infDist x ({0} : Set ℝ) = Metric.infDist x ({0, 5} : Set ℝ) := by
        rw [Metric.infDist_singleton]
        exact le_antisymm hdist_le hdist_ge
      rw [heq, sub_self, abs_zero]
      norm_num
    · refine (min_le_left _ _).trans ?_
      have hj3 : (3 : ℝ) ≤ (j : ℝ) := by
        have : 3 ≤ (j : ℕ) := Nat.succ_le_of_lt (Nat.lt_of_not_ge hj)
        exact_mod_cast this
      exact one_div_le_one_div_of_le (by norm_num) hj3
  · have hx : (14 / 5 : ℝ) ∈ Metric.ball (0 : ℝ) ((3 : ℕ+) : ℝ) := by
      rw [Metric.mem_ball, Real.dist_eq]
      norm_num
    have h0 : Metric.infDist (14 / 5 : ℝ) ({0} : Set ℝ) = 14 / 5 := by
      rw [Metric.infDist_singleton, Real.dist_eq]
      norm_num
    have h05 : Metric.infDist (14 / 5 : ℝ) ({0, 5} : Set ℝ) ≤ 11 / 5 := by
      have hle := Metric.infDist_le_dist_of_mem (x := (14 / 5 : ℝ))
        (Set.mem_insert_of_mem 0 (Set.mem_singleton 5))
      rw [Real.dist_eq] at hle
      norm_num at hle
      exact hle
    have hpt : (1 / 3 : ℝ) ≤
        |Metric.infDist (14 / 5 : ℝ) ({0} : Set ℝ) -
          Metric.infDist (14 / 5 : ℝ) ({0, 5} : Set ℝ)| := by
      have hdiff : (3 / 5 : ℝ) ≤
          Metric.infDist (14 / 5 : ℝ) ({0} : Set ℝ) -
            Metric.infDist (14 / 5 : ℝ) ({0, 5} : Set ℝ) := by linarith
      exact (by norm_num : (1 / 3 : ℝ) ≤ 3 / 5).trans (hdiff.trans (le_abs_self _))
    have hsup : (1 / 3 : ℝ) ≤ ballInfDistSup (0 : ℝ) ((3 : ℕ+) : ℝ) ({0} : Set ℝ) {0, 5} :=
      hpt.trans (abs_infDist_sub_le_ballInfDistSup hx _ _)
    have hmin := min_inv_le_attouchWetsDist (0 : ℝ) (3 : ℕ+) ({0} : Set ℝ) {0, 5}
    have h3 : (1 : ℝ) / ((3 : ℕ+) : ℝ) = 1 / 3 := by norm_num
    rw [h3, min_eq_left hsup] at hmin
    exact hmin

end Metric

namespace TopologicalSpace.NonemptyCloseds

/-- Concrete witness on `NonemptyCloseds ℝ`: under `attouchWetsMetricSpace (0 : ℝ)`, the distance
between `singleton 0` and `pair 0 5` is `1 / 3`, witnessing nontriviality and exact evaluation. -/
theorem attouchWetsDist_singleton_pair_real :
    @dist _ (attouchWetsMetricSpace (0 : ℝ)).toDist (singleton 0) (pair 0 5) = 1 / 3 :=
  Metric.attouchWetsDist_singleton_zero_pair_five_real

end TopologicalSpace.NonemptyCloseds

