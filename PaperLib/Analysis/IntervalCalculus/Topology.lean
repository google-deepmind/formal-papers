/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.IntervalCalculus.Dominance
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.ProperSpace

import TauCeti.Analysis.Convex.Caratheodory

/-!
# Metric Topology, Isometric Embeddings, and Convex Hulls on Intervals

Metric, topological, and convex-geometric foundations for generalized-Hukuhara ($gH$) interval
calculus on `NonemptyInterval ℝ` ($I(\mathbb{R})$) and `ι → NonemptyInterval ℝ`
($I(\mathbb{R})^\iota$).

## Main declarations

* `NonemptyInterval.mooreNorm`, `NonemptyInterval.mooreNorm_eq_zero_iff`,
  `NonemptyInterval.mooreNorm_smulReal`, `NonemptyInterval.mooreNorm_add_le`,
  `NonemptyInterval.mooreNorm_mulReal_le`, `NonemptyInterval.ghDist`,
  `NonemptyInterval.ghDist_eq_max`, `NonemptyInterval.ghDist_triangle`,
  `NonemptyInterval.ghDist_eq_zero_iff`, `NonemptyInterval.dist_toProd`,
  `NonemptyInterval.instMetricSpaceNonemptyInterval`,
  `NonemptyInterval.instProperSpaceNonemptyInterval`, `NonemptyInterval.isometry_toProd`,
  `NonemptyInterval.isClosed_range_toProd`, `NonemptyInterval.isClosedEmbedding_toProd`,
  `NonemptyInterval.completeSpace_nonemptyInterval`.
* `NonemptyInterval.piMooreNorm`, `NonemptyInterval.piGhDist`, `NonemptyInterval.piToProd`,
  `NonemptyInterval.isometry_piToProd`, `NonemptyInterval.isClosedEmbedding_piToProd`,
  `NonemptyInterval.completeSpace_pi`, `NonemptyInterval.dist_le_piGhDist`,
  `NonemptyInterval.piGhDist_le_card_mul_dist`, `NonemptyInterval.mooreNorm_piDotInterval_le`,
  `NonemptyInterval.ghDist_piDotInterval_left_le`, `NonemptyInterval.ghDist_piDotInterval_right_le`,
  `NonemptyInterval.ghDist_piDotInterval_le`.
* `NonemptyInterval.tendsto_ghDist_iff_tendsto_endpoints`, `NonemptyInterval.tendsto_pi_iff`,
  `NonemptyInterval.tendsto_piGhDist_iff_tendsto`,
  `NonemptyInterval.tendsto_piGhDist_iff_tendsto_endpoints`, `NonemptyInterval.continuous_ghSub`,
  `NonemptyInterval.continuous_smulReal`, `NonemptyInterval.continuous_mulReal`,
  `NonemptyInterval.continuous_piDotInterval`, `NonemptyInterval.domLe_of_tendsto`,
  `NonemptyInterval.piDomLe_of_tendsto`.
* `NonemptyInterval.IsDomBounded`, `NonemptyInterval.IsNormBounded`,
  `NonemptyInterval.IsIntervalConvex`, `NonemptyInterval.intervalConvexHull`,
  `NonemptyInterval.IsPiDomBounded`, `NonemptyInterval.IsPiNormBounded`,
  `NonemptyInterval.IsPiIntervalConvex`, `NonemptyInterval.piIntervalConvexHull`,
  `NonemptyInterval.isPiDomBounded_iff_nonempty_isBounded`, `NonemptyInterval.isPiDomBounded_union`,
  `NonemptyInterval.isPiDomBounded_biUnion`, `NonemptyInterval.image_piToProd_piIntervalConvexHull`,
  `NonemptyInterval.isPiDomBounded_piIntervalConvexHull`,
  `NonemptyInterval.isCompact_piIntervalConvexHull`,
  `NonemptyInterval.isClosed_piIntervalConvexHull`.

## References

* Anshika, Debdas Ghosh, Ram Surat Chauhan, Radko Mesiar, *Generalized-Hukuhara Subdifferential
  Analysis and Its Application in Nonconvex Composite Optimization Problems with Interval-valued
  Functions*, arXiv:2109.14586 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace NonemptyInterval

/-! ### 1. Moore norm on `NonemptyInterval ℝ` -/

section MooreNorm

private theorem max_abs_min_max (a b : ℝ) : max |min a b| |max a b| = max |a| |b| := by
  rcases le_total a b with h | h <;> simp [h, max_comm]

private theorem abs_min_max_le {a b c d M : ℝ}
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M) :
    |min (min a b) (min c d)| ≤ M ∧ |max (max a b) (max c d)| ≤ M := by
  rw [abs_le] at ha hb hc hd; rw [abs_le, abs_le]
  exact ⟨⟨le_min (le_min ha.1 hb.1) (le_min hc.1 hd.1), (min_le_left _ _).trans <|
    (min_le_left _ _).trans ha.2⟩, ⟨(le_max_left _ _).trans' <| (le_max_left _ _).trans' ha.1,
    max_le (max_le ha.2 hb.2) (max_le hc.2 hd.2)⟩⟩

/-- Moore norm `‖X‖_{I(ℝ)} = max |X.fst| |X.snd|` on `NonemptyInterval ℝ`. -/
def mooreNorm (X : NonemptyInterval ℝ) : ℝ := max |X.fst| |X.snd|

theorem mooreNorm_def (X : NonemptyInterval ℝ) : X.mooreNorm = max |X.fst| |X.snd| := rfl

@[simp] theorem mooreNorm_nonneg (X : NonemptyInterval ℝ) : 0 ≤ X.mooreNorm :=
  le_max_of_le_left (abs_nonneg X.fst)

theorem abs_fst_le_mooreNorm (X : NonemptyInterval ℝ) : |X.fst| ≤ X.mooreNorm := le_max_left _ _

theorem abs_snd_le_mooreNorm (X : NonemptyInterval ℝ) : |X.snd| ≤ X.mooreNorm := le_max_right _ _

theorem abs_le_mooreNorm {X : NonemptyInterval ℝ} {x : ℝ} (hx : x ∈ X) : |x| ≤ X.mooreNorm := by
  rw [abs_le]; exact ⟨(neg_le_of_abs_le X.abs_fst_le_mooreNorm).trans hx.1,
    hx.2.trans (le_of_abs_le X.abs_snd_le_mooreNorm)⟩

theorem mooreNorm_le_iff {X : NonemptyInterval ℝ} {r : ℝ} :
    X.mooreNorm ≤ r ↔ |X.fst| ≤ r ∧ |X.snd| ≤ r := max_le_iff

@[simp, grind =] theorem mooreNorm_eq_zero_iff (X : NonemptyInterval ℝ) :
    X.mooreNorm = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [mooreNorm_def]⟩
  obtain ⟨h1, h2⟩ := mooreNorm_le_iff.1 h.le
  ext <;> [exact abs_nonpos_iff.1 h1; exact abs_nonpos_iff.1 h2]

@[simp, grind =] theorem mooreNorm_zero :
    (0 : NonemptyInterval ℝ).mooreNorm = 0 := by simp [mooreNorm_def]

@[simp, grind =] theorem mooreNorm_pure (a : ℝ) :
    (pure a).mooreNorm = |a| := by simp [mooreNorm_def]

@[simp, grind =] theorem mooreNorm_neg (X : NonemptyInterval ℝ) :
    (-X).mooreNorm = X.mooreNorm := by simp [mooreNorm_def, max_comm]

@[simp, grind =] theorem mooreNorm_smulReal (r : ℝ) (X : NonemptyInterval ℝ) :
    (X.smulReal r).mooreNorm = |r| * X.mooreNorm := by
  rw [mooreNorm_def, fst_smulReal, snd_smulReal, max_abs_min_max, abs_mul, abs_mul,
    ← mul_max_of_nonneg _ _ (abs_nonneg r), mooreNorm_def]

/-- Triangle inequality for `mooreNorm` under Minkowski addition. -/
theorem mooreNorm_add_le (X Y : NonemptyInterval ℝ) :
    (X + Y).mooreNorm ≤ X.mooreNorm + Y.mooreNorm := by
  rw [mooreNorm_le_iff, fst_add, snd_add]
  exact ⟨(abs_add_le _ _).trans (add_le_add X.abs_fst_le_mooreNorm Y.abs_fst_le_mooreNorm),
    (abs_add_le _ _).trans (add_le_add X.abs_snd_le_mooreNorm Y.abs_snd_le_mooreNorm)⟩

theorem mooreNorm_sub_le (X Y : NonemptyInterval ℝ) :
    (X - Y).mooreNorm ≤ X.mooreNorm + Y.mooreNorm := by
  rw [sub_eq_add_neg]; exact (mooreNorm_add_le X (-Y)).trans_eq (by rw [mooreNorm_neg])

theorem mooreNorm_sum_le {κ : Type*} (s : Finset κ) (f : κ → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).mooreNorm ≤ ∑ i ∈ s, (f i).mooreNorm := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]
                        exact (mooreNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Submultiplicativity of `mooreNorm` under Moore interval multiplication. -/
theorem mooreNorm_mulReal_le (X Y : NonemptyInterval ℝ) :
    (X.mulReal Y).mooreNorm ≤ X.mooreNorm * Y.mooreNorm := by
  have hm {u v : ℝ} (hu : |u| ≤ X.mooreNorm) (hv : |v| ≤ Y.mooreNorm) :
      |u * v| ≤ X.mooreNorm * Y.mooreNorm :=
    (abs_mul u v).le.trans (mul_le_mul hu hv (abs_nonneg _) X.mooreNorm_nonneg)
  rw [mooreNorm_le_iff, fst_mulReal, snd_mulReal]
  exact abs_min_max_le (hm X.abs_fst_le_mooreNorm Y.abs_fst_le_mooreNorm)
    (hm X.abs_fst_le_mooreNorm Y.abs_snd_le_mooreNorm)
    (hm X.abs_snd_le_mooreNorm Y.abs_fst_le_mooreNorm)
    (hm X.abs_snd_le_mooreNorm Y.abs_snd_le_mooreNorm)

theorem mooreNorm_eq_norm_toProd (X : NonemptyInterval ℝ) : X.mooreNorm = ‖X.toProd‖ := by
  rw [mooreNorm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]

theorem mooreNorm_le_of_domLe {A X B : NonemptyInterval ℝ}
    (hAX : A.domLe X) (hXB : X.domLe B) : X.mooreNorm ≤ max A.mooreNorm B.mooreNorm := by
  rw [domLe_iff] at hAX hXB
  have hlo : -max A.mooreNorm B.mooreNorm ≤ X.fst :=
    (neg_le_neg (le_max_of_le_left A.abs_fst_le_mooreNorm)).trans ((neg_abs_le A.fst).trans hAX.1)
  have hhi : X.snd ≤ max A.mooreNorm B.mooreNorm :=
    hXB.2.trans ((le_abs_self B.snd).trans (le_max_of_le_right B.abs_snd_le_mooreNorm))
  rw [mooreNorm_le_iff, abs_le, abs_le]
  exact ⟨⟨hlo, X.fst_le_snd.trans hhi⟩, ⟨hlo.trans X.fst_le_snd, hhi⟩⟩

theorem domLe_pure_mooreNorm (X : NonemptyInterval ℝ) :
    (pure (-X.mooreNorm)).domLe X ∧ X.domLe (pure X.mooreNorm) := by
  rw [domLe_iff, domLe_iff, pure_fst, pure_snd]
  have h1 := abs_le.1 X.abs_fst_le_mooreNorm; have h2 := abs_le.1 X.abs_snd_le_mooreNorm
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

end MooreNorm

/-! ### 2. Generalized-Hukuhara metric, isometric embedding into `ℝ × ℝ`, and properness -/

section GhMetric

/-- Generalized Hukuhara ($gH$) metric `d_{I(ℝ)}(X, Y) = ‖X ⊖_{gH} Y‖_{I(ℝ)}`. -/
def ghDist (X Y : NonemptyInterval ℝ) : ℝ := (X.ghSub Y).mooreNorm

theorem ghDist_def (X Y : NonemptyInterval ℝ) : X.ghDist Y = (X.ghSub Y).mooreNorm := rfl

theorem ghDist_eq_max (X Y : NonemptyInterval ℝ) :
    X.ghDist Y = max |X.fst - Y.fst| |X.snd - Y.snd| := by
  rw [ghDist_def, mooreNorm_def, fst_ghSub, snd_ghSub, max_abs_min_max]

@[simp] theorem ghDist_nonneg (X Y : NonemptyInterval ℝ) : 0 ≤ X.ghDist Y :=
  (X.ghSub Y).mooreNorm_nonneg

@[simp, grind =] theorem ghDist_self (X : NonemptyInterval ℝ) :
    X.ghDist X = 0 := by simp [ghDist_def]

theorem ghDist_comm (X Y : NonemptyInterval ℝ) : X.ghDist Y = Y.ghDist X := by
  rw [ghDist_def, ghDist_def, ← neg_ghSub, mooreNorm_neg]

/-- Triangle inequality for the $gH$-metric `ghDist`. -/
theorem ghDist_triangle (X Y Z : NonemptyInterval ℝ) : X.ghDist Z ≤ X.ghDist Y + Y.ghDist Z := by
  rw [ghDist_eq_max, ghDist_eq_max, ghDist_eq_max, max_le_iff]
  exact ⟨(abs_sub_le X.fst Y.fst Z.fst).trans (add_le_add (le_max_left _ _) (le_max_left _ _)),
    (abs_sub_le X.snd Y.snd Z.snd).trans (add_le_add (le_max_right _ _) (le_max_right _ _))⟩

@[simp, grind =] theorem ghDist_eq_zero_iff (X Y : NonemptyInterval ℝ) :
    X.ghDist Y = 0 ↔ X = Y := by
  rw [ghDist_eq_max]; refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  obtain ⟨h1, h2⟩ := max_le_iff.1 h.le
  ext <;> [exact sub_eq_zero.1 (abs_nonpos_iff.1 h1); exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)]

@[simp, grind =] theorem ghDist_zero_right (X : NonemptyInterval ℝ) : X.ghDist 0 = X.mooreNorm := by
  simp [ghDist_def]

@[simp, grind =] theorem ghDist_zero_left (X : NonemptyInterval ℝ) :
    (0 : NonemptyInterval ℝ).ghDist X = X.mooreNorm := by simp [ghDist_def]

@[simp, grind =] theorem ghDist_pure_pure (a b : ℝ) : (pure a).ghDist (pure b) = |a - b| := by
  simp [ghDist_def]

@[simp, grind =] theorem ghDist_neg_neg (X Y : NonemptyInterval ℝ) :
    (-X).ghDist (-Y) = X.ghDist Y := by rw [ghDist_def, ghSub_neg, mooreNorm_neg, ghDist_def]

@[simp, grind =] theorem ghDist_smulReal (r : ℝ) (X Y : NonemptyInterval ℝ) :
    (X.smulReal r).ghDist (Y.smulReal r) = |r| * X.ghDist Y := by
  rw [ghDist_def, ← smulReal_ghSub, mooreNorm_smulReal, ghDist_def]

@[simp, grind =] theorem ghDist_add_cancel_right (X Y Z : NonemptyInterval ℝ) :
    (X + Z).ghDist (Y + Z) = X.ghDist Y := by simp [ghDist_def]

@[simp, grind =] theorem ghDist_add_cancel_left (Z X Y : NonemptyInterval ℝ) :
    (Z + X).ghDist (Z + Y) = X.ghDist Y := by simp [ghDist_def]

theorem ghDist_smulReal_left_le (r s : ℝ) (X : NonemptyInterval ℝ) :
    (X.smulReal r).ghDist (X.smulReal s) ≤ |r - s| * X.mooreNorm := by
  have hopp {u v : ℝ} (hu : u ≤ 0) (hv : 0 ≤ v) :
      (X.smulReal u).ghDist (X.smulReal v) ≤ |u - v| * X.mooreNorm := by
    have htri := ghDist_triangle (X.smulReal u) 0 (X.smulReal v)
    rw [ghDist_zero_right, ghDist_zero_left, mooreNorm_smulReal, mooreNorm_smulReal] at htri
    have habs : |u| + |v| = |u - v| := by
      rw [abs_of_nonpos hu, abs_of_nonneg hv, abs_of_nonpos (sub_nonpos.2 (hu.trans hv))]; ring
    exact htri.trans_eq (by rw [← add_mul, habs])
  rcases le_total 0 r with hr | hr <;> rcases le_total 0 s with hs | hs
  · rw [ghDist_eq_max, fst_smulReal_of_nonneg hr, fst_smulReal_of_nonneg hs,
      snd_smulReal_of_nonneg hr, snd_smulReal_of_nonneg hs, ← sub_mul, ← sub_mul,
      abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg (r - s)), ← mooreNorm_def]
  · rw [ghDist_comm, abs_sub_comm]; exact hopp hs hr
  · exact hopp hr hs
  · rw [ghDist_eq_max, fst_smulReal_of_nonpos hr, fst_smulReal_of_nonpos hs,
      snd_smulReal_of_nonpos hr, snd_smulReal_of_nonpos hs, ← sub_mul, ← sub_mul,
      abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg (r - s)), max_comm, ← mooreNorm_def]

theorem ghDist_add_add_le (X₁ X₂ Y₁ Y₂ : NonemptyInterval ℝ) :
    (X₁ + X₂).ghDist (Y₁ + Y₂) ≤ X₁.ghDist Y₁ + X₂.ghDist Y₂ := by
  rw [ghDist_eq_max, ghDist_eq_max, ghDist_eq_max, max_le_iff]
  simp only [fst_add, snd_add, add_sub_add_comm]
  exact ⟨(abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)),
    (abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))⟩

theorem ghDist_sum_le {κ : Type*} (s : Finset κ) (f g : κ → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).ghDist (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (f i).ghDist (g i) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
                        exact (ghDist_add_add_le _ _ _ _).trans (add_le_add le_rfl ih)

theorem abs_fst_sub_le_ghDist (X Y : NonemptyInterval ℝ) : |X.fst - Y.fst| ≤ X.ghDist Y := by
  rw [ghDist_eq_max]; exact le_max_left _ _

theorem abs_snd_sub_le_ghDist (X Y : NonemptyInterval ℝ) : |X.snd - Y.snd| ≤ X.ghDist Y := by
  rw [ghDist_eq_max]; exact le_max_right _ _

/-- The supremum distance on `ℝ × ℝ` agrees with `ghDist` under `toProd`. -/
theorem dist_toProd (X Y : NonemptyInterval ℝ) : dist X.toProd Y.toProd = X.ghDist Y := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, ghDist_eq_max]

theorem dist_fst_snd_eq_ghDist (X Y : NonemptyInterval ℝ) :
    dist (X.fst, X.snd) (Y.fst, Y.snd) = X.ghDist Y := dist_toProd X Y

/-- Metric space structure on `NonemptyInterval ℝ` induced by `ghDist`, sharing the
induced topology, uniformity, and bornology of `toProd : NonemptyInterval ℝ → ℝ × ℝ`. -/
noncomputable scoped instance instMetricSpaceNonemptyInterval : MetricSpace (NonemptyInterval ℝ) :=
  (MetricSpace.induced (fun X : NonemptyInterval ℝ ↦ X.toProd)
    toProd_injective inferInstance).replaceDist
    ghDist (funext fun X ↦ funext fun Y ↦ (dist_toProd X Y).symm)

theorem dist_eq_ghDist (X Y : NonemptyInterval ℝ) : dist X Y = X.ghDist Y := rfl

/-- The endpoint map `toProd : NonemptyInterval ℝ → ℝ × ℝ` is an isometry. -/
theorem isometry_toProd : Isometry (toProd : NonemptyInterval ℝ → ℝ × ℝ) :=
  Isometry.of_dist_eq dist_toProd

theorem range_toProd_eq :
    Set.range (toProd : NonemptyInterval ℝ → ℝ × ℝ) = {p : ℝ × ℝ | p.1 ≤ p.2} := by
  ext p; exact ⟨by rintro ⟨X, rfl⟩; exact X.fst_le_snd, fun hp ↦ ⟨⟨p, hp⟩, rfl⟩⟩

/-- The image cone `Set.range (toProd : NonemptyInterval ℝ → ℝ × ℝ)` is closed in `ℝ × ℝ`. -/
theorem isClosed_range_toProd : IsClosed (Set.range (toProd : NonemptyInterval ℝ → ℝ × ℝ)) := by
  rw [range_toProd_eq]; exact isClosed_le continuous_fst continuous_snd

/-- The image cone `Set.range (toProd : NonemptyInterval ℝ → ℝ × ℝ)` is convex in `ℝ × ℝ`. -/
theorem convex_range_toProd : Convex ℝ (Set.range (toProd : NonemptyInterval ℝ → ℝ × ℝ)) := by
  rw [range_toProd_eq]; intro p hp q hq a b ha hb _
  exact add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)

/-- The endpoint map `toProd : NonemptyInterval ℝ → ℝ × ℝ` is a closed embedding. -/
theorem isClosedEmbedding_toProd :
    Topology.IsClosedEmbedding (toProd : NonemptyInterval ℝ → ℝ × ℝ) :=
  ⟨isometry_toProd.isEmbedding, isClosed_range_toProd⟩

/-- Closed balls in `(NonemptyInterval ℝ, ghDist)` are compact, making `NonemptyInterval ℝ`
a proper (and hence complete) metric space. -/
scoped instance instProperSpaceNonemptyInterval : ProperSpace (NonemptyInterval ℝ) where
  isCompact_closedBall X r := by
    have himg : toProd '' Metric.closedBall X r =
        Metric.closedBall X.toProd r ∩ Set.range (toProd : NonemptyInterval ℝ → ℝ × ℝ) := by
      ext p; refine ⟨fun ⟨Y, hY, hy⟩ ↦ ⟨?_, Y, hy⟩, fun ⟨hp, Y, hy⟩ ↦ ⟨Y, ?_, hy⟩⟩
      · subst hy; simpa [Metric.mem_closedBall, dist_eq_ghDist, dist_toProd] using hY
      · simpa [← hy, Metric.mem_closedBall, dist_eq_ghDist, dist_toProd] using hp
    rw [isClosedEmbedding_toProd.isCompact_iff, himg]
    exact (isCompact_closedBall X.toProd r).inter_right isClosed_range_toProd

/-- `(NonemptyInterval ℝ, ghDist)` is a complete metric space. -/
theorem completeSpace_nonemptyInterval : CompleteSpace (NonemptyInterval ℝ) := inferInstance

end GhMetric

/-! ### 3. Product space `ι → NonemptyInterval ℝ`, `piMooreNorm`, `piGhDist`, and dot bounds -/

section ProductSpace

section FiniteProduct

variable {ι : Type*} [Fintype ι]

/-- $\ell_1$ product Moore norm `‖X‖₁ = ∑ i, (X i).mooreNorm` on `ι → NonemptyInterval ℝ`. -/
def piMooreNorm (X : ι → NonemptyInterval ℝ) : ℝ := ∑ i : ι, (X i).mooreNorm

theorem piMooreNorm_def (X : ι → NonemptyInterval ℝ) :
    piMooreNorm X = ∑ i : ι, (X i).mooreNorm := rfl

@[simp] theorem piMooreNorm_nonneg (X : ι → NonemptyInterval ℝ) : 0 ≤ piMooreNorm X :=
  Finset.sum_nonneg fun i _ ↦ (X i).mooreNorm_nonneg

@[simp, grind =] theorem piMooreNorm_eq_zero_iff (X : ι → NonemptyInterval ℝ) :
    piMooreNorm X = 0 ↔ X = 0 := by
  rw [piMooreNorm_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ (X i).mooreNorm_nonneg)]
  simp [funext_iff]

@[simp, grind =] theorem piMooreNorm_zero : piMooreNorm (0 : ι → NonemptyInterval ℝ) = 0 := by
  simp [piMooreNorm_def]

@[simp, grind =] theorem piMooreNorm_neg (X : ι → NonemptyInterval ℝ) :
    piMooreNorm (-X) = piMooreNorm X := by simp [piMooreNorm_def]

@[simp, grind =] theorem piMooreNorm_piSmulReal (r : ℝ) (X : ι → NonemptyInterval ℝ) :
    piMooreNorm (piSmulReal r X) = |r| * piMooreNorm X := by
  simp [piMooreNorm_def, piSmulReal_apply, Finset.mul_sum]

theorem piMooreNorm_add_le (X Y : ι → NonemptyInterval ℝ) :
    piMooreNorm (X + Y) ≤ piMooreNorm X + piMooreNorm Y := by
  simp only [piMooreNorm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ mooreNorm_add_le (X i) (Y i)

theorem mooreNorm_apply_le_piMooreNorm (X : ι → NonemptyInterval ℝ) (i : ι) :
    (X i).mooreNorm ≤ piMooreNorm X :=
  Finset.single_le_sum (fun j _ ↦ (X j).mooreNorm_nonneg) (Finset.mem_univ i)

theorem piMooreNorm_sum_le {κ : Type*} (s : Finset κ) (f : κ → ι → NonemptyInterval ℝ) :
    piMooreNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, piMooreNorm (f k) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk]
                        exact (piMooreNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- $\ell_1$ product $gH$-metric `d₁(X, Y) = ∑ i, (X i).ghDist (Y i)`. -/
def piGhDist (X Y : ι → NonemptyInterval ℝ) : ℝ := ∑ i : ι, (X i).ghDist (Y i)

theorem piGhDist_def (X Y : ι → NonemptyInterval ℝ) :
    piGhDist X Y = ∑ i : ι, (X i).ghDist (Y i) := rfl

theorem piGhDist_eq_piMooreNorm_piGhSub (X Y : ι → NonemptyInterval ℝ) :
    piGhDist X Y = piMooreNorm (piGhSub X Y) := by
  simp [piGhDist_def, piMooreNorm_def, piGhSub_apply, ghDist_def]

@[simp] theorem piGhDist_nonneg (X Y : ι → NonemptyInterval ℝ) : 0 ≤ piGhDist X Y :=
  Finset.sum_nonneg fun i _ ↦ (X i).ghDist_nonneg (Y i)

@[simp, grind =] theorem piGhDist_self (X : ι → NonemptyInterval ℝ) :
    piGhDist X X = 0 := by simp [piGhDist_def]

theorem piGhDist_comm (X Y : ι → NonemptyInterval ℝ) : piGhDist X Y = piGhDist Y X :=
  Finset.sum_congr rfl fun i _ ↦ ghDist_comm (X i) (Y i)

theorem piGhDist_triangle (X Y Z : ι → NonemptyInterval ℝ) :
    piGhDist X Z ≤ piGhDist X Y + piGhDist Y Z := by
  simp only [piGhDist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ ghDist_triangle (X i) (Y i) (Z i)

@[simp, grind =] theorem piGhDist_eq_zero_iff (X Y : ι → NonemptyInterval ℝ) :
    piGhDist X Y = 0 ↔ X = Y := by
  rw [piGhDist_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ (X i).ghDist_nonneg (Y i))]
  simp [funext_iff]

@[simp, grind =] theorem piGhDist_zero_right (X : ι → NonemptyInterval ℝ) :
    piGhDist X 0 = piMooreNorm X := by simp [piGhDist_def, piMooreNorm_def]

@[simp, grind =] theorem piGhDist_zero_left (X : ι → NonemptyInterval ℝ) :
    piGhDist 0 X = piMooreNorm X := by simp [piGhDist_def, piMooreNorm_def]

@[simp, grind =] theorem piGhDist_piSmulReal (r : ℝ) (X Y : ι → NonemptyInterval ℝ) :
    piGhDist (piSmulReal r X) (piSmulReal r Y) = |r| * piGhDist X Y := by
  simp [piGhDist_def, piSmulReal_apply, Finset.mul_sum]

theorem piGhDist_add_add_le (X₁ X₂ Y₁ Y₂ : ι → NonemptyInterval ℝ) :
    piGhDist (X₁ + X₂) (Y₁ + Y₂) ≤ piGhDist X₁ Y₁ + piGhDist X₂ Y₂ := by
  simp only [piGhDist_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ ghDist_add_add_le (X₁ i) (X₂ i) (Y₁ i) (Y₂ i)

theorem ghDist_apply_le_piGhDist (X Y : ι → NonemptyInterval ℝ) (i : ι) :
    (X i).ghDist (Y i) ≤ piGhDist X Y :=
  Finset.single_le_sum (fun j _ ↦ (X j).ghDist_nonneg (Y j)) (Finset.mem_univ i)

/-- Lower Lipschitz bound comparing the sup metric `dist` to the $\ell_1$ metric `piGhDist`. -/
theorem dist_le_piGhDist (X Y : ι → NonemptyInterval ℝ) : dist X Y ≤ piGhDist X Y :=
  (dist_pi_le_iff (piGhDist_nonneg X Y)).2 fun i ↦ ghDist_apply_le_piGhDist X Y i

/-- Upper Lipschitz bound comparing the $\ell_1$ metric `piGhDist` to the sup metric `dist`. -/
theorem piGhDist_le_card_mul_dist (X Y : ι → NonemptyInterval ℝ) :
    piGhDist X Y ≤ (Fintype.card ι : ℝ) * dist X Y := by
  rw [piGhDist_def]; exact (Finset.sum_le_sum fun i _ ↦ dist_le_pi_dist X Y i).trans_eq (by simp)

/-- Moore norm bound for interval dot pairing: `‖vᵀ ⊙ G‖ ≤ ‖v‖ * piMooreNorm G`. -/
theorem mooreNorm_piDotInterval_le (v : ι → ℝ) (G : ι → NonemptyInterval ℝ) :
    (piDotInterval v G).mooreNorm ≤ ‖v‖ * piMooreNorm G := by
  rw [piDotInterval_def, piMooreNorm_def, Finset.mul_sum]
  refine (mooreNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [mooreNorm_smulReal, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v i) (G i).mooreNorm_nonneg

/-- Left Lipschitz bound for `piDotInterval`. -/
theorem ghDist_piDotInterval_left_le (v w : ι → ℝ) (G : ι → NonemptyInterval ℝ) :
    (piDotInterval v G).ghDist (piDotInterval w G) ≤ ‖v - w‖ * piMooreNorm G := by
  rw [piDotInterval_def, piDotInterval_def, piMooreNorm_def, Finset.mul_sum]
  refine (ghDist_sum_le Finset.univ _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (ghDist_smulReal_left_le (v i) (w i) (G i)).trans ?_
  rw [← Pi.sub_apply, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (v - w) i) (G i).mooreNorm_nonneg

/-- Right Lipschitz bound for `piDotInterval`. -/
theorem ghDist_piDotInterval_right_le (v : ι → ℝ) (G H : ι → NonemptyInterval ℝ) :
    (piDotInterval v G).ghDist (piDotInterval v H) ≤ ‖v‖ * piGhDist G H := by
  rw [piDotInterval_def, piDotInterval_def, piGhDist_def, Finset.mul_sum]
  refine (ghDist_sum_le Finset.univ _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [ghDist_smulReal, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v i) ((G i).ghDist_nonneg (H i))

/-- Joint Lipschitz estimate for `piDotInterval`. -/
theorem ghDist_piDotInterval_le (v w : ι → ℝ) (G H : ι → NonemptyInterval ℝ) :
    (piDotInterval v G).ghDist (piDotInterval w H) ≤ ‖v - w‖ * piMooreNorm G + ‖w‖ * piGhDist G H :=
  (ghDist_triangle _ (piDotInterval w G) _).trans
    (add_le_add (ghDist_piDotInterval_left_le v w G) (ghDist_piDotInterval_right_le w G H))

end FiniteProduct

section PiToProd

variable {ι : Type*}

/-- Endpoint embedding `Φ_ι : (ι → NonemptyInterval ℝ) → (ι → ℝ × ℝ)`. -/
def piToProd (X : ι → NonemptyInterval ℝ) : ι → ℝ × ℝ := fun i ↦ (X i).toProd

theorem piToProd_def (X : ι → NonemptyInterval ℝ) : piToProd X = fun i ↦ (X i).toProd := rfl

@[simp, grind =] theorem piToProd_apply (X : ι → NonemptyInterval ℝ) (i : ι) :
    piToProd X i = (X i).toProd := rfl

theorem piToProd_injective :
    Function.Injective (piToProd : (ι → NonemptyInterval ℝ) → (ι → ℝ × ℝ)) :=
  fun _ _ h ↦ funext fun i ↦ toProd_injective (congrFun h i)

@[simp, grind =] theorem piToProd_zero : piToProd (0 : ι → NonemptyInterval ℝ) = 0 := rfl

@[simp, grind =] theorem piToProd_add (X Y : ι → NonemptyInterval ℝ) :
    piToProd (X + Y) = piToProd X + piToProd Y := rfl

private theorem toProd_finset_sum {κ : Type*} (s : Finset κ) (f : κ → NonemptyInterval ℝ) :
    (∑ k ∈ s, f k).toProd = ∑ k ∈ s, (f k).toProd := by
  classical induction s using Finset.induction with
  | empty => simp | insert k s hk ih => simp [Finset.sum_insert hk, ih]

theorem piToProd_sum {κ : Type*} (s : Finset κ) (f : κ → ι → NonemptyInterval ℝ) :
    piToProd (∑ k ∈ s, f k) = ∑ k ∈ s, piToProd (f k) := by
  funext i; simp only [piToProd_apply, Finset.sum_apply, toProd_finset_sum]

private theorem toProd_smulReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) (X : NonemptyInterval ℝ) :
    (X.smulReal r).toProd = r • X.toProd := by
  ext <;> [exact fst_smulReal_of_nonneg hr X; exact snd_smulReal_of_nonneg hr X]

theorem piToProd_piSmulReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) (X : ι → NonemptyInterval ℝ) :
    piToProd (piSmulReal r X) = r • piToProd X := by
  funext i; exact toProd_smulReal_of_nonneg hr (X i)

theorem piGhDist_eq_sum_dist_piToProd [Fintype ι] (X Y : ι → NonemptyInterval ℝ) :
    piGhDist X Y = ∑ i : ι, dist (piToProd X i) (piToProd Y i) := by
  simp only [piGhDist_def, piToProd_apply, dist_toProd]

theorem piMooreNorm_eq_sum_norm_piToProd [Fintype ι] (X : ι → NonemptyInterval ℝ) :
    piMooreNorm X = ∑ i : ι, ‖piToProd X i‖ := by
  simp only [piMooreNorm_def, mooreNorm_eq_norm_toProd]; rfl

/-- The endpoint embedding `piToProd` is an isometry for finite `ι`. -/
theorem isometry_piToProd [Fintype ι] :
    Isometry (piToProd : (ι → NonemptyInterval ℝ) → (ι → ℝ × ℝ)) :=
  Isometry.postcomp_pi isometry_toProd

theorem range_piToProd_eq : Set.range (piToProd : (ι → NonemptyInterval ℝ) → (ι → ℝ × ℝ)) =
    Set.univ.pi fun _ ↦ {p : ℝ × ℝ | p.1 ≤ p.2} := by
  ext f; exact ⟨by rintro ⟨X, rfl⟩ i _; exact (X i).fst_le_snd,
    fun hf ↦ ⟨fun i ↦ ⟨f i, hf i (Set.mem_univ i)⟩, rfl⟩⟩

theorem isClosed_range_piToProd :
    IsClosed (Set.range (piToProd : (ι → NonemptyInterval ℝ) → (ι → ℝ × ℝ))) := by
  rw [range_piToProd_eq]; exact isClosed_set_pi fun _ _ ↦ isClosed_le continuous_fst continuous_snd

theorem convex_range_piToProd :
    Convex ℝ (Set.range (piToProd : (ι → NonemptyInterval ℝ) → (ι → ℝ × ℝ))) := by
  rw [range_piToProd_eq]; exact convex_pi fun _ _ p hp q hq a b ha hb _ ↦
    add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)

/-- The endpoint embedding `piToProd` is a closed topological embedding. -/
theorem isClosedEmbedding_piToProd :
    Topology.IsClosedEmbedding (piToProd : (ι → NonemptyInterval ℝ) → (ι → ℝ × ℝ)) :=
  Topology.IsClosedEmbedding.piMap fun _ ↦ isClosedEmbedding_toProd

/-- The product space `ι → NonemptyInterval ℝ` is complete. -/
theorem completeSpace_pi : CompleteSpace (ι → NonemptyInterval ℝ) := inferInstance

end PiToProd

end ProductSpace

/-! ### 4. Convergence, continuity of operations, and limit preservation of dominance -/

section ContinuityAndLimits

section TendstoLimits

variable {α ι : Type*} {l : Filter α}

theorem tendsto_ghDist_iff_tendsto {f : α → NonemptyInterval ℝ} {X : NonemptyInterval ℝ} :
    Tendsto (fun a ↦ (f a).ghDist X) l (𝓝 0) ↔ Tendsto f l (𝓝 X) := by
  simpa only [dist_eq_ghDist] using (tendsto_iff_dist_tendsto_zero (f := f) (a := X)).symm

theorem tendsto_iff_tendsto_endpoints {f : α → NonemptyInterval ℝ} {X : NonemptyInterval ℝ} :
    Tendsto f l (𝓝 X) ↔
      Tendsto (fun a ↦ (f a).fst) l (𝓝 X.fst) ∧ Tendsto (fun a ↦ (f a).snd) l (𝓝 X.snd) := by
  rw [isometry_toProd.tendsto_nhds_iff, Function.comp_def,
    show 𝓝 X.toProd = 𝓝 (X.fst, X.snd) from rfl, nhds_prod_eq, tendsto_prod_iff']

theorem tendsto_ghDist_iff_tendsto_endpoints {f : α → NonemptyInterval ℝ} {X : NonemptyInterval ℝ} :
    Tendsto (fun a ↦ (f a).ghDist X) l (𝓝 0) ↔
      Tendsto (fun a ↦ (f a).fst) l (𝓝 X.fst) ∧ Tendsto (fun a ↦ (f a).snd) l (𝓝 X.snd) :=
  tendsto_ghDist_iff_tendsto.trans tendsto_iff_tendsto_endpoints

/-- Filter convergence in `ι → NonemptyInterval ℝ` holds iff each coordinate converges. -/
theorem tendsto_pi_iff {f : α → ι → NonemptyInterval ℝ} {X : ι → NonemptyInterval ℝ} :
    Tendsto f l (𝓝 X) ↔ ∀ i, Tendsto (fun a ↦ f a i) l (𝓝 (X i)) := tendsto_pi_nhds

theorem tendsto_pi_iff_tendsto_endpoints {f : α → ι → NonemptyInterval ℝ}
    {X : ι → NonemptyInterval ℝ} : Tendsto f l (𝓝 X) ↔ ∀ i,
      Tendsto (fun a ↦ (f a i).fst) l (𝓝 (X i).fst) ∧
        Tendsto (fun a ↦ (f a i).snd) l (𝓝 (X i).snd) :=
  tendsto_pi_iff.trans (forall_congr' fun _ ↦ tendsto_iff_tendsto_endpoints)

theorem tendsto_piGhDist_iff_tendsto [Fintype ι] {f : α → ι → NonemptyInterval ℝ}
    {X : ι → NonemptyInterval ℝ} :
    Tendsto (fun a ↦ piGhDist (f a) X) l (𝓝 0) ↔ Tendsto f l (𝓝 X) := by
  rw [tendsto_iff_dist_tendsto_zero (f := f)]
  refine ⟨fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ dist_nonneg) (fun a ↦ dist_le_piGhDist (f a) X), fun h ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun a ↦ piGhDist_nonneg (f a) X) (fun a ↦ piGhDist_le_card_mul_dist (f a) X)
  simpa only [mul_zero] using h.const_mul (Fintype.card ι : ℝ)

theorem tendsto_piGhDist_iff_tendsto_endpoints [Fintype ι] {f : α → ι → NonemptyInterval ℝ}
    {X : ι → NonemptyInterval ℝ} : Tendsto (fun a ↦ piGhDist (f a) X) l (𝓝 0) ↔ ∀ i,
      Tendsto (fun a ↦ (f a i).fst) l (𝓝 (X i).fst) ∧
        Tendsto (fun a ↦ (f a i).snd) l (𝓝 (X i).snd) :=
  tendsto_piGhDist_iff_tendsto.trans tendsto_pi_iff_tendsto_endpoints

end TendstoLimits

private lemma continuous_of_endpoints {X : Type*} [TopologicalSpace X]
    {f : X → NonemptyInterval ℝ} (h1 : Continuous fun x ↦ (f x).fst)
    (h2 : Continuous fun x ↦ (f x).snd) : Continuous f :=
  isometry_toProd.comp_continuous_iff.1 (h1.prodMk h2)

@[scoped fun_prop] theorem ghContinuous_toProd :
    Continuous (toProd : NonemptyInterval ℝ → ℝ × ℝ) := isometry_toProd.continuous

@[scoped fun_prop] theorem ghContinuous_fst :
    Continuous (fun X : NonemptyInterval ℝ ↦ X.fst) :=
  _root_.continuous_fst.comp ghContinuous_toProd

@[scoped fun_prop] theorem ghContinuous_snd :
    Continuous (fun X : NonemptyInterval ℝ ↦ X.snd) :=
  _root_.continuous_snd.comp ghContinuous_toProd

@[scoped fun_prop] theorem ghContinuous_pure : Continuous (pure : ℝ → NonemptyInterval ℝ) :=
  continuous_of_endpoints continuous_id continuous_id

@[scoped fun_prop] theorem ghContinuous_length :
    Continuous (fun X : NonemptyInterval ℝ ↦ X.length) := ghContinuous_snd.sub ghContinuous_fst

@[scoped fun_prop] theorem continuous_mooreNorm : Continuous mooreNorm := by
  change Continuous (fun X : NonemptyInterval ℝ ↦ max |X.fst| |X.snd|); fun_prop

@[scoped fun_prop] theorem continuous_ghDist :
    Continuous (fun p : NonemptyInterval ℝ × NonemptyInterval ℝ ↦ p.1.ghDist p.2) :=
  _root_.continuous_dist

theorem continuousAt_iff_continuousAt_endpoints {α : Type*} [TopologicalSpace α]
    {f : α → NonemptyInterval ℝ} {x₀ : α} : ContinuousAt f x₀ ↔
      ContinuousAt (fun x ↦ (f x).fst) x₀ ∧ ContinuousAt (fun x ↦ (f x).snd) x₀ :=
  tendsto_iff_tendsto_endpoints

theorem continuous_iff_continuous_endpoints {α : Type*} [TopologicalSpace α]
    {f : α → NonemptyInterval ℝ} :
    Continuous f ↔ Continuous (fun x ↦ (f x).fst) ∧ Continuous (fun x ↦ (f x).snd) := by
  simp_rw [continuous_iff_continuousAt, continuousAt_iff_continuousAt_endpoints, forall_and]

scoped instance instContinuousAdd : ContinuousAdd (NonemptyInterval ℝ) where
  continuous_add := continuous_of_endpoints (by simp only [fst_add]; fun_prop)
    (by simp only [snd_add]; fun_prop)

scoped instance instContinuousNeg : ContinuousNeg (NonemptyInterval ℝ) where
  continuous_neg := continuous_of_endpoints (by simp only [fst_neg]; fun_prop)
    (by simp only [snd_neg]; fun_prop)

scoped instance instContinuousSub : ContinuousSub (NonemptyInterval ℝ) where
  continuous_sub := by simp_rw [sub_eq_add_neg]; fun_prop

/-- Joint continuity of `ghSub`. -/
@[scoped fun_prop] theorem continuous_ghSub :
    Continuous (fun p : NonemptyInterval ℝ × NonemptyInterval ℝ ↦ p.1.ghSub p.2) :=
  continuous_of_endpoints (by simp only [fst_ghSub]; fun_prop) (by simp only [snd_ghSub]; fun_prop)

/-- Joint continuity of real scalar multiplication `smulReal`. -/
@[scoped fun_prop] theorem continuous_smulReal :
    Continuous (fun p : ℝ × NonemptyInterval ℝ ↦ p.2.smulReal p.1) :=
  continuous_of_endpoints (by simp only [fst_smulReal]; fun_prop)
    (by simp only [snd_smulReal]; fun_prop)

/-- Joint continuity of Moore interval multiplication `mulReal`. -/
@[scoped fun_prop] theorem continuous_mulReal :
    Continuous (fun p : NonemptyInterval ℝ × NonemptyInterval ℝ ↦ p.1.mulReal p.2) :=
  continuous_of_endpoints (by simp only [fst_mulReal]; fun_prop)
    (by simp only [snd_mulReal]; fun_prop)
section ContinuousPi
variable {ι : Type*}
@[scoped fun_prop] theorem continuous_piToProd :
    Continuous (piToProd : (ι → NonemptyInterval ℝ) → (ι → ℝ × ℝ)) :=
  continuous_pi fun i ↦ ghContinuous_toProd.comp (continuous_apply i)

@[scoped fun_prop] theorem continuous_piMooreNorm [Fintype ι] :
    Continuous (piMooreNorm : (ι → NonemptyInterval ℝ) → ℝ) := by
  change Continuous (fun X : ι → NonemptyInterval ℝ ↦ ∑ i : ι, (X i).mooreNorm); fun_prop

@[scoped fun_prop] theorem continuous_piGhDist [Fintype ι] :
    Continuous (fun p : (ι → NonemptyInterval ℝ) × (ι → NonemptyInterval ℝ) ↦
      piGhDist p.1 p.2) := by
  change Continuous (fun p : (ι → NonemptyInterval ℝ) × (ι → NonemptyInterval ℝ) ↦
    ∑ i : ι, (p.1 i).ghDist (p.2 i)); fun_prop

@[scoped fun_prop] theorem continuous_piGhSub :
    Continuous (fun p : (ι → NonemptyInterval ℝ) × (ι → NonemptyInterval ℝ) ↦ piGhSub p.1 p.2) :=
  continuous_pi fun i ↦ by simp only [piGhSub_apply]; fun_prop

@[scoped fun_prop] theorem continuous_piSmulReal :
    Continuous (fun p : ℝ × (ι → NonemptyInterval ℝ) ↦ piSmulReal p.1 p.2) :=
  continuous_pi fun i ↦ by simp only [piSmulReal_apply]; fun_prop

/-- Joint continuity of the interval dot pairing `piDotInterval`. -/
@[scoped fun_prop] theorem continuous_piDotInterval [Fintype ι] :
    Continuous (fun p : (ι → ℝ) × (ι → NonemptyInterval ℝ) ↦ piDotInterval p.1 p.2) := by
  change Continuous (fun p : (ι → ℝ) × (ι → NonemptyInterval ℝ) ↦
    ∑ i : ι, (p.2 i).smulReal (p.1 i)); fun_prop
end ContinuousPi

section TendstoOps

variable {α ι : Type*} {l : Filter α}

theorem Tendsto.ghSub {f g : α → NonemptyInterval ℝ} {X Y : NonemptyInterval ℝ}
    (hf : Tendsto f l (𝓝 X)) (hg : Tendsto g l (𝓝 Y)) :
    Tendsto (fun a ↦ (f a).ghSub (g a)) l (𝓝 (X.ghSub Y)) :=
  (continuous_ghSub.tendsto (X, Y)).comp (hf.prodMk_nhds hg)

theorem Tendsto.smulReal {r : α → ℝ} {f : α → NonemptyInterval ℝ} {r₀ : ℝ} {X : NonemptyInterval ℝ}
    (hr : Tendsto r l (𝓝 r₀)) (hf : Tendsto f l (𝓝 X)) :
    Tendsto (fun a ↦ (f a).smulReal (r a)) l (𝓝 (X.smulReal r₀)) :=
  (continuous_smulReal.tendsto (r₀, X)).comp (hr.prodMk_nhds hf)

theorem Tendsto.mulReal {f g : α → NonemptyInterval ℝ} {X Y : NonemptyInterval ℝ}
    (hf : Tendsto f l (𝓝 X)) (hg : Tendsto g l (𝓝 Y)) :
    Tendsto (fun a ↦ (f a).mulReal (g a)) l (𝓝 (X.mulReal Y)) :=
  (continuous_mulReal.tendsto (X, Y)).comp (hf.prodMk_nhds hg)

theorem Tendsto.piGhSub {f g : α → ι → NonemptyInterval ℝ} {X Y : ι → NonemptyInterval ℝ}
    (hf : Tendsto f l (𝓝 X)) (hg : Tendsto g l (𝓝 Y)) :
    Tendsto (fun a ↦ piGhSub (f a) (g a)) l (𝓝 (piGhSub X Y)) :=
  (continuous_piGhSub.tendsto (X, Y)).comp (hf.prodMk_nhds hg)

theorem Tendsto.piSmulReal {r : α → ℝ} {f : α → ι → NonemptyInterval ℝ} {r₀ : ℝ}
    {X : ι → NonemptyInterval ℝ} (hr : Tendsto r l (𝓝 r₀)) (hf : Tendsto f l (𝓝 X)) :
    Tendsto (fun a ↦ piSmulReal (r a) (f a)) l (𝓝 (piSmulReal r₀ X)) :=
  (continuous_piSmulReal.tendsto (r₀, X)).comp (hr.prodMk_nhds hf)

theorem Tendsto.piDotInterval [Fintype ι] {v : α → ι → ℝ} {G : α → ι → NonemptyInterval ℝ}
    {v₀ : ι → ℝ} {G₀ : ι → NonemptyInterval ℝ} (hv : Tendsto v l (𝓝 v₀)) (hG : Tendsto G l (𝓝 G₀)) :
    Tendsto (fun a ↦ piDotInterval (v a) (G a)) l (𝓝 (piDotInterval v₀ G₀)) :=
  (continuous_piDotInterval.tendsto (v₀, G₀)).comp (hv.prodMk_nhds hG)

end TendstoOps

/-- Limit preservation of interval dominance in `NonemptyInterval ℝ`. -/
theorem domLe_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {f g : α → NonemptyInterval ℝ} {X Y : NonemptyInterval ℝ}
    (hf : Tendsto f l (𝓝 X)) (hg : Tendsto g l (𝓝 Y))
    (h : ∀ᶠ a in l, (f a).domLe (g a)) : X.domLe Y := by
  rw [tendsto_iff_tendsto_endpoints] at hf hg; rw [domLe_iff]
  exact ⟨le_of_tendsto_of_tendsto hf.1 hg.1 (h.mono fun _ ha ↦ ((domLe_iff _ _).1 ha).1),
    le_of_tendsto_of_tendsto hf.2 hg.2 (h.mono fun _ ha ↦ ((domLe_iff _ _).1 ha).2)⟩

theorem isClosed_domLe_prod :
    IsClosed {p : NonemptyInterval ℝ × NonemptyInterval ℝ | p.1.domLe p.2} := by
  have h : {p : NonemptyInterval ℝ × NonemptyInterval ℝ | p.1.domLe p.2} =
      {p | p.1.fst ≤ p.2.fst} ∩ {p | p.1.snd ≤ p.2.snd} := by ext p; simp [domLe_iff]
  rw [h]; exact (isClosed_le (ghContinuous_fst.comp _root_.continuous_fst)
    (ghContinuous_fst.comp _root_.continuous_snd)).inter (isClosed_le
    (ghContinuous_snd.comp _root_.continuous_fst) (ghContinuous_snd.comp _root_.continuous_snd))

theorem isClosed_domLe_left (X : NonemptyInterval ℝ) : IsClosed {Y | X.domLe Y} :=
  isClosed_domLe_prod.preimage (continuous_const.prodMk continuous_id)

theorem isClosed_domLe_right (Y : NonemptyInterval ℝ) :
    IsClosed {X : NonemptyInterval ℝ | X.domLe Y} :=
  isClosed_domLe_prod.preimage (continuous_id.prodMk continuous_const)

/-- Limit preservation of componentwise interval dominance in `ι → NonemptyInterval ℝ`. -/
theorem piDomLe_of_tendsto {α ι : Type*} {l : Filter α} [l.NeBot]
    {f g : α → ι → NonemptyInterval ℝ} {X Y : ι → NonemptyInterval ℝ}
    (hf : Tendsto f l (𝓝 X)) (hg : Tendsto g l (𝓝 Y))
    (h : ∀ᶠ a in l, piDomLe (f a) (g a)) : piDomLe X Y := by
  rw [tendsto_pi_iff] at hf hg; exact fun i ↦ domLe_of_tendsto (hf i) (hg i) (h.mono fun _ h ↦ h i)

theorem isClosed_piDomLe_left {ι : Type*} (X : ι → NonemptyInterval ℝ) :
    IsClosed {Y | piDomLe X Y} := by
  rw [show {Y | piDomLe X Y} = ⋂ i : ι, (fun Y ↦ Y i) ⁻¹' {y | (X i).domLe y} from by
    ext Y; simp [piDomLe_iff]]
  exact isClosed_iInter fun i ↦ (isClosed_domLe_left (X i)).preimage (continuous_apply i)

theorem isClosed_piDomLe_right {ι : Type*} (Y : ι → NonemptyInterval ℝ) :
    IsClosed {X : ι → NonemptyInterval ℝ | piDomLe X Y} := by
  rw [show {X : ι → NonemptyInterval ℝ | piDomLe X Y} =
      ⋂ i : ι, (fun X ↦ X i) ⁻¹' {x | x.domLe (Y i)} from by ext X; simp [piDomLe_iff]]
  exact isClosed_iInter fun i ↦ (isClosed_domLe_right (Y i)).preimage (continuous_apply i)

end ContinuityAndLimits

/-! ### 5. Order-boundedness, interval convexity, convex hulls, and compactness -/

section BoundedAndConvexHulls

private theorem smulReal_finset_sum_of_nonneg {κ : Type*} (s : Finset κ) {δ : κ → ℝ}
    (hδ : ∀ j ∈ s, 0 ≤ δ j) (A : NonemptyInterval ℝ) :
    A.smulReal (∑ j ∈ s, δ j) = ∑ j ∈ s, A.smulReal (δ j) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    have hs0 : ∀ k ∈ s, 0 ≤ δ k := fun k hk ↦ hδ k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, add_smulReal_of_mul_nonneg
      (mul_nonneg (hδ j (Finset.mem_insert_self j s)) (Finset.sum_nonneg hs0)), ih hs0]

private theorem image_hull_eq_convexHull {C E : Type*} [AddCommMonoid C] [AddCommGroup E]
    [Module ℝ E] (Φ : C → E) (smul : ℝ → C → C)
    (hsum : ∀ (n : ℕ) (f : Fin n → C), Φ (∑ j, f j) = ∑ j, Φ (f j))
    (hsmul : ∀ ⦃r : ℝ⦄, 0 ≤ r → ∀ X : C, Φ (smul r X) = r • Φ X) (S : Set C) :
    Φ '' {Y | ∃ (m : ℕ) (δ : Fin (m + 1) → ℝ) (X : Fin (m + 1) → C),
      (∀ j, X j ∈ S) ∧ (∀ j, 0 ≤ δ j) ∧ ∑ j, δ j = 1 ∧ Y = ∑ j, smul (δ j) (X j)} =
      convexHull ℝ (Φ '' S) := by
  refine subset_antisymm ?_ fun p hp ↦ ?_
  · rintro _ ⟨Y, ⟨m, δ, X, hXS, hδ0, hδ1, rfl⟩, rfl⟩
    rw [hsum]; simp_rw [fun j ↦ hsmul (hδ0 j) (X j)]
    exact (convex_convexHull ℝ (Φ '' S)).sum_mem (fun j _ ↦ hδ0 j) hδ1
      fun j _ ↦ subset_convexHull ℝ (Φ '' S) ⟨X j, hXS j, rfl⟩
  · rw [mem_convexHull_iff_exists_fintype] at hp; obtain ⟨κ, _, w, z, hw0, hw1, hz, rfl⟩ := hp
    have hne : Nonempty κ := by by_contra h; rw [not_nonempty_iff] at h; simp at hw1
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (@Fintype.card_pos κ _ hne).ne'
    let e : κ ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
    choose X hXS hXz using hz
    refine ⟨∑ j : Fin (m + 1), smul (w (e.symm j)) (X (e.symm j)), ⟨m, fun j ↦ w (e.symm j),
      fun j ↦ X (e.symm j), fun j ↦ hXS _, fun j ↦ hw0 _, by rw [e.symm.sum_comp, hw1], rfl⟩, ?_⟩
    rw [hsum]; simp_rw [fun j ↦ hsmul (hw0 (e.symm j)) (X (e.symm j)), fun j ↦ hXz (e.symm j)]
    exact e.symm.sum_comp (fun k ↦ w k • z k)

private theorem convex_image_iff {C E : Type*} [AddCommGroup E] [Module ℝ E]
    (Φ : C → E) (hΦ : Function.Injective Φ) (smul : ℝ → C → C) (add : C → C → C)
    (hsmul : ∀ ⦃r : ℝ⦄, 0 ≤ r → ∀ X : C, Φ (smul r X) = r • Φ X)
    (hadd : ∀ X Y : C, Φ (add X Y) = Φ X + Φ Y) (S : Set C) :
    (∀ ⦃X Y : C⦄, X ∈ S → Y ∈ S → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 → add (smul (1 - t) X) (smul t Y) ∈ S) ↔
      Convex ℝ (Φ '' S) := by
  rw [convex_iff_add_mem]; refine ⟨?_, fun h X Y hX hY t ht0 ht1 ↦ ?_⟩
  · rintro h _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ a b ha hb hab; have hle : b ≤ 1 := by linarith
    rw [show a = 1 - b by linarith, ← hsmul (sub_nonneg.2 hle), ← hsmul hb, ← hadd]
    exact ⟨_, h hX hY hb hle, rfl⟩
  · have hmem := h ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩ (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 t)
    rw [← hsmul (sub_nonneg.2 ht1), ← hsmul ht0, ← hadd] at hmem
    obtain ⟨Z, hZ, hZeq⟩ := hmem; rwa [← hΦ hZeq]

section OneD

variable (S : Set (NonemptyInterval ℝ))

/-- Order-boundedness in `NonemptyInterval ℝ`: nonempty and enclosed by a dominance box. -/
def IsDomBounded : Prop :=
  S.Nonempty ∧ ∃ A B : NonemptyInterval ℝ, ∀ X ∈ S, A.domLe X ∧ X.domLe B

@[simp, grind =] theorem isDomBounded_iff : IsDomBounded S ↔
    S.Nonempty ∧ ∃ A B : NonemptyInterval ℝ, ∀ X ∈ S, A.domLe X ∧ X.domLe B := Iff.rfl

/-- Norm-boundedness in `NonemptyInterval ℝ` with respect to `mooreNorm`. -/
def IsNormBounded : Prop := ∃ R ≥ 0, ∀ X ∈ S, X.mooreNorm ≤ R

@[simp, grind =] theorem isNormBounded_iff :
    IsNormBounded S ↔ ∃ R ≥ 0, ∀ X ∈ S, X.mooreNorm ≤ R := Iff.rfl

theorem exists_domLe_bounds_iff_isNormBounded :
    (∃ A B : NonemptyInterval ℝ, ∀ X ∈ S, A.domLe X ∧ X.domLe B) ↔ IsNormBounded S :=
  ⟨fun ⟨A, B, hAB⟩ ↦ ⟨max A.mooreNorm B.mooreNorm, le_max_of_le_left A.mooreNorm_nonneg,
      fun X hX ↦ mooreNorm_le_of_domLe (hAB X hX).1 (hAB X hX).2⟩,
    fun ⟨R, _, hSR⟩ ↦ ⟨pure (-R), pure R, fun X hX ↦ ⟨domLe_trans ((pure_domLe_pure _ _).2
      (neg_le_neg (hSR X hX))) (domLe_pure_mooreNorm X).1,
      domLe_trans (domLe_pure_mooreNorm X).2 ((pure_domLe_pure _ _).2 (hSR X hX))⟩⟩⟩

theorem isNormBounded_iff_isBounded : IsNormBounded S ↔ Bornology.IsBounded S := by
  rw [isNormBounded_iff, Metric.isBounded_iff_subset_closedBall (0 : NonemptyInterval ℝ)]
  exact ⟨fun ⟨R, _, hR⟩ ↦ ⟨R, fun X hX ↦ by
      simpa [Metric.mem_closedBall, dist_eq_ghDist] using hR X hX⟩, fun ⟨R, hR⟩ ↦ ⟨max R 0,
    le_max_right R 0, fun X hX ↦ (le_max_left R 0).trans'
      (by simpa [Metric.mem_closedBall, dist_eq_ghDist] using hR hX)⟩⟩

theorem isDomBounded_iff_nonempty_isNormBounded :
    IsDomBounded S ↔ S.Nonempty ∧ IsNormBounded S := by
  rw [isDomBounded_iff, exists_domLe_bounds_iff_isNormBounded]

theorem isDomBounded_iff_nonempty_isBounded :
    IsDomBounded S ↔ S.Nonempty ∧ Bornology.IsBounded S := by
  rw [isDomBounded_iff_nonempty_isNormBounded, isNormBounded_iff_isBounded]

theorem isCompact_iff_isClosed_and_isNormBounded : IsCompact S ↔ IsClosed S ∧ IsNormBounded S := by
  rw [Metric.isCompact_iff_isClosed_bounded, isNormBounded_iff_isBounded]

theorem isCompact_of_isClosed_of_isDomBounded {S : Set (NonemptyInterval ℝ)}
    (hc : IsClosed S) (hb : IsDomBounded S) : IsCompact S :=
  (isCompact_iff_isClosed_and_isNormBounded S).2
    ⟨hc, ((isDomBounded_iff_nonempty_isNormBounded S).1 hb).2⟩

theorem isCompact_iff_isClosed_and_isDomBounded {S : Set (NonemptyInterval ℝ)} (hS : S.Nonempty) :
    IsCompact S ↔ IsClosed S ∧ IsDomBounded S :=
  (isCompact_iff_isClosed_and_isNormBounded S).trans <| by
    rw [isDomBounded_iff_nonempty_isNormBounded]
    exact ⟨fun ⟨c, b⟩ ↦ ⟨c, hS, b⟩, fun ⟨c, _, b⟩ ↦ ⟨c, b⟩⟩

/-- Interval convexity of a subset `S ⊆ NonemptyInterval ℝ`. -/
def IsIntervalConvex : Prop := ∀ ⦃X Y : NonemptyInterval ℝ⦄, X ∈ S → Y ∈ S →
    ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 → X.smulReal (1 - t) + Y.smulReal t ∈ S

@[simp, grind =] theorem isIntervalConvex_iff : IsIntervalConvex S ↔ ∀ ⦃X Y : NonemptyInterval ℝ⦄,
    X ∈ S → Y ∈ S → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 → X.smulReal (1 - t) + Y.smulReal t ∈ S := Iff.rfl

/-- Interval convex hull of `S : Set (NonemptyInterval ℝ)`. -/
def intervalConvexHull : Set (NonemptyInterval ℝ) :=
  {Y | ∃ (m : ℕ) (δ : Fin (m + 1) → ℝ) (X : Fin (m + 1) → NonemptyInterval ℝ),
    (∀ j, X j ∈ S) ∧ (∀ j, 0 ≤ δ j) ∧ ∑ j, δ j = 1 ∧ Y = ∑ j, (X j).smulReal (δ j)}

theorem intervalConvexHull_def : intervalConvexHull S = {Y | ∃ (m : ℕ) (δ : Fin (m + 1) → ℝ)
    (X : Fin (m + 1) → NonemptyInterval ℝ), (∀ j, X j ∈ S) ∧ (∀ j, 0 ≤ δ j) ∧
      ∑ j, δ j = 1 ∧ Y = ∑ j, (X j).smulReal (δ j)} := rfl

theorem isIntervalConvex_iff_convex_image : IsIntervalConvex S ↔ Convex ℝ (toProd '' S) :=
  convex_image_iff toProd toProd_injective (fun r X ↦ X.smulReal r) (· + ·)
    (fun _ hr X ↦ toProd_smulReal_of_nonneg hr X) toProd_add S

theorem image_toProd_intervalConvexHull :
    toProd '' intervalConvexHull S = convexHull ℝ (toProd '' S) :=
  image_hull_eq_convexHull toProd (fun r X ↦ X.smulReal r)
    (fun _ f ↦ toProd_finset_sum Finset.univ f) (fun _ hr X ↦ toProd_smulReal_of_nonneg hr X) S

theorem subset_intervalConvexHull : S ⊆ intervalConvexHull S :=
  fun X hX ↦ ⟨0, fun _ ↦ 1, fun _ ↦ X, fun _ ↦ hX, fun _ ↦ zero_le_one, by simp, by simp⟩

theorem isDomBounded_intervalConvexHull {S : Set (NonemptyInterval ℝ)} (hS : IsDomBounded S) :
    IsDomBounded (intervalConvexHull S) := by
  obtain ⟨⟨X₀, hX₀⟩, A, B, hAB⟩ := (isDomBounded_iff S).1 hS
  refine ⟨⟨X₀, subset_intervalConvexHull S hX₀⟩, A, B, ?_⟩
  rintro _ ⟨m, δ, X, hXS, hδ0, hδ1, rfl⟩
  have hsum (Z : NonemptyInterval ℝ) : Z = ∑ j : Fin (m + 1), Z.smulReal (δ j) := by
    rw [← smulReal_finset_sum_of_nonneg Finset.univ (fun j _ ↦ hδ0 j), hδ1, smulReal_one]
  refine ⟨?_, ?_⟩ <;> [rw [hsum A]; rw [hsum B]]
  · exact sum_domLe_sum Finset.univ fun j _ ↦ smulReal_domLe_of_nonneg (hδ0 j) (hAB _ (hXS j)).1
  · exact sum_domLe_sum Finset.univ fun j _ ↦ smulReal_domLe_of_nonneg (hδ0 j) (hAB _ (hXS j)).2

theorem isCompact_intervalConvexHull_of_isCompact {S : Set (NonemptyInterval ℝ)}
    (hS : IsCompact S) : IsCompact (intervalConvexHull S) := by
  rw [isClosedEmbedding_toProd.isCompact_iff, image_toProd_intervalConvexHull]
  exact (hS.image ghContinuous_toProd).convexHull

theorem isCompact_intervalConvexHull {S : Set (NonemptyInterval ℝ)}
    (hc : IsClosed S) (hb : IsDomBounded S) : IsCompact (intervalConvexHull S) :=
  isCompact_intervalConvexHull_of_isCompact (isCompact_of_isClosed_of_isDomBounded hc hb)

theorem isClosed_intervalConvexHull {S : Set (NonemptyInterval ℝ)}
    (hc : IsClosed S) (hb : IsDomBounded S) : IsClosed (intervalConvexHull S) :=
  (isCompact_intervalConvexHull hc hb).isClosed

end OneD

section PiBounded

variable {ι : Type*} (S : Set (ι → NonemptyInterval ℝ))

/-- Order-boundedness in `ι → NonemptyInterval ℝ`: nonempty and enclosed by a dominance box. -/
def IsPiDomBounded : Prop :=
  S.Nonempty ∧ ∃ A B : ι → NonemptyInterval ℝ, ∀ X ∈ S, piDomLe A X ∧ piDomLe X B

@[simp, grind =] theorem isPiDomBounded_iff : IsPiDomBounded S ↔
    S.Nonempty ∧ ∃ A B : ι → NonemptyInterval ℝ, ∀ X ∈ S, piDomLe A X ∧ piDomLe X B := Iff.rfl

/-- Order-boundedness on `ι → NonemptyInterval ℝ` agrees with nonemptiness and boundedness. -/
theorem isPiDomBounded_iff_nonempty_isBounded :
    IsPiDomBounded S ↔ S.Nonempty ∧ Bornology.IsBounded S := by
  rw [isPiDomBounded_iff, ← Bornology.forall_isBounded_image_eval_iff]
  simp_rw [← isNormBounded_iff_isBounded, ← exists_domLe_bounds_iff_isNormBounded]
  refine ⟨fun ⟨hS, A, B, hAB⟩ ↦ ⟨hS, fun i ↦ ⟨A i, B i,
      by rintro _ ⟨X, hX, rfl⟩; exact ⟨(hAB X hX).1 i, (hAB X hX).2 i⟩⟩⟩, fun ⟨hS, hc⟩ ↦ ?_⟩
  choose A B hAB using hc; exact ⟨hS, A, B, fun X hX ↦
    ⟨fun i ↦ (hAB i (X i) ⟨X, hX, rfl⟩).1, fun i ↦ (hAB i (X i) ⟨X, hX, rfl⟩).2⟩⟩

theorem isCompact_of_isClosed_of_isPiDomBounded {S : Set (ι → NonemptyInterval ℝ)}
    (hc : IsClosed S) (hb : IsPiDomBounded S) : IsCompact S := by
  obtain ⟨_, A, B, hAB⟩ := (isPiDomBounded_iff S).1 hb
  refine (isCompact_univ_pi fun i ↦ isCompact_closedBall (0 : NonemptyInterval ℝ)
    (max (A i).mooreNorm (B i).mooreNorm)).of_isClosed_subset hc fun X hX i _ ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_ghDist, ghDist_zero_right]
  exact mooreNorm_le_of_domLe ((hAB X hX).1 i) ((hAB X hX).2 i)

theorem isCompact_iff_isClosed_and_isPiDomBounded {S : Set (ι → NonemptyInterval ℝ)}
    (hS : S.Nonempty) : IsCompact S ↔ IsClosed S ∧ IsPiDomBounded S :=
  ⟨fun hK ↦ ⟨hK.isClosed, (isPiDomBounded_iff_nonempty_isBounded S).2 ⟨hS,
      Bornology.forall_isBounded_image_eval_iff.1 fun i ↦
        (hK.image (continuous_apply i)).isBounded⟩⟩,
    fun ⟨hc, hb⟩ ↦ isCompact_of_isClosed_of_isPiDomBounded hc hb⟩

/-- Binary union of order-bounded subsets is order-bounded. -/
theorem isPiDomBounded_union {S T : Set (ι → NonemptyInterval ℝ)}
    (hS : IsPiDomBounded S) (hT : IsPiDomBounded T) : IsPiDomBounded (S ∪ T) := by
  obtain ⟨⟨X₀, hX₀⟩, A₁, B₁, hAB₁⟩ := (isPiDomBounded_iff S).1 hS
  obtain ⟨_, A₂, B₂, hAB₂⟩ := (isPiDomBounded_iff T).1 hT
  refine ⟨⟨X₀, Or.inl hX₀⟩, fun i ↦ ⟨(min (A₁ i).fst (A₂ i).fst, min (A₁ i).snd (A₂ i).snd),
      min_le_min (A₁ i).fst_le_snd (A₂ i).fst_le_snd⟩, fun i ↦ ⟨(max (B₁ i).fst (B₂ i).fst,
      max (B₁ i).snd (B₂ i).snd), max_le_max (B₁ i).fst_le_snd (B₂ i).fst_le_snd⟩, ?_⟩
  rintro X (hXS | hXT)
  · exact ⟨fun i ↦ domLe_trans ⟨min_le_left _ _, min_le_left _ _⟩ ((hAB₁ X hXS).1 i),
      fun i ↦ domLe_trans ((hAB₁ X hXS).2 i) ⟨le_max_left _ _, le_max_left _ _⟩⟩
  · exact ⟨fun i ↦ domLe_trans ⟨min_le_right _ _, min_le_right _ _⟩ ((hAB₂ X hXT).1 i),
      fun i ↦ domLe_trans ((hAB₂ X hXT).2 i) ⟨le_max_right _ _, le_max_right _ _⟩⟩

/-- Nonempty finite union of order-bounded subsets is order-bounded. -/
theorem isPiDomBounded_biUnion {κ : Type*} {s : Finset κ} (hs : s.Nonempty)
    {S : κ → Set (ι → NonemptyInterval ℝ)} (hS : ∀ k ∈ s, IsPiDomBounded (S k)) :
    IsPiDomBounded (⋃ k ∈ s, S k) := by
  classical induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert k t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hS k (Finset.mem_insert_self k ∅)
    · simpa [Finset.set_biUnion_insert] using isPiDomBounded_union
        (hS k (Finset.mem_insert_self k t)) (ih ht fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))

/-- Interval convexity of a subset `S ⊆ (ι → NonemptyInterval ℝ)`. -/
def IsPiIntervalConvex : Prop := ∀ ⦃X Y : ι → NonemptyInterval ℝ⦄, X ∈ S → Y ∈ S →
    ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 → piSmulReal (1 - t) X + piSmulReal t Y ∈ S

@[simp, grind =] theorem isPiIntervalConvex_iff : IsPiIntervalConvex S ↔
    ∀ ⦃X Y : ι → NonemptyInterval ℝ⦄, X ∈ S → Y ∈ S → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
      piSmulReal (1 - t) X + piSmulReal t Y ∈ S := Iff.rfl

/-- The interval convex hull of `S : Set (ι → NonemptyInterval ℝ)`: the set of all finite
nonempty convex combinations `∑ j, piSmulReal (δ j) (X j)` with `X j ∈ S`, `0 ≤ δ j`, and
`∑ j, δ j = 1`. -/
def piIntervalConvexHull : Set (ι → NonemptyInterval ℝ) :=
  {Y | ∃ (m : ℕ) (δ : Fin (m + 1) → ℝ) (X : Fin (m + 1) → ι → NonemptyInterval ℝ),
    (∀ j, X j ∈ S) ∧ (∀ j, 0 ≤ δ j) ∧ ∑ j, δ j = 1 ∧ Y = ∑ j, piSmulReal (δ j) (X j)}

theorem piIntervalConvexHull_def : piIntervalConvexHull S = {Y | ∃ (m : ℕ) (δ : Fin (m + 1) → ℝ)
    (X : Fin (m + 1) → ι → NonemptyInterval ℝ), (∀ j, X j ∈ S) ∧ (∀ j, 0 ≤ δ j) ∧
      ∑ j, δ j = 1 ∧ Y = ∑ j, piSmulReal (δ j) (X j)} := rfl

theorem mem_piIntervalConvexHull_iff {S : Set (ι → NonemptyInterval ℝ)}
    {Y : ι → NonemptyInterval ℝ} : Y ∈ piIntervalConvexHull S ↔
      ∃ (m : ℕ) (δ : Fin (m + 1) → ℝ) (X : Fin (m + 1) → ι → NonemptyInterval ℝ),
        (∀ j, X j ∈ S) ∧ (∀ j, 0 ≤ δ j) ∧ ∑ j, δ j = 1 ∧ Y = ∑ j, piSmulReal (δ j) (X j) := Iff.rfl

theorem isPiIntervalConvex_iff_convex_image : IsPiIntervalConvex S ↔ Convex ℝ (piToProd '' S) :=
  convex_image_iff piToProd piToProd_injective piSmulReal (· + ·)
    (fun _ hr X ↦ piToProd_piSmulReal_of_nonneg hr X) piToProd_add S

/-- Under `piToProd`, the interval convex hull of `S` maps onto `convexHull ℝ (piToProd '' S)`. -/
theorem image_piToProd_piIntervalConvexHull :
    piToProd '' piIntervalConvexHull S = convexHull ℝ (piToProd '' S) :=
  image_hull_eq_convexHull piToProd piSmulReal
    (fun _ f ↦ piToProd_sum Finset.univ f) (fun _ hr X ↦ piToProd_piSmulReal_of_nonneg hr X) S

theorem subset_piIntervalConvexHull : S ⊆ piIntervalConvexHull S := fun X hX ↦
  ⟨0, fun _ ↦ 1, fun _ ↦ X, fun _ ↦ hX, fun _ ↦ zero_le_one, by simp,
    by funext i; simp [piSmulReal_apply]⟩

theorem isPiIntervalConvex_piIntervalConvexHull : IsPiIntervalConvex (piIntervalConvexHull S) := by
  rw [isPiIntervalConvex_iff_convex_image, image_piToProd_piIntervalConvexHull]
  exact convex_convexHull ℝ _

theorem piIntervalConvexHull_min {S T : Set (ι → NonemptyInterval ℝ)}
    (hST : S ⊆ T) (hT : IsPiIntervalConvex T) : piIntervalConvexHull S ⊆ T := by
  intro Y hY
  have hmem : piToProd Y ∈ convexHull ℝ (piToProd '' S) := by
    rw [← image_piToProd_piIntervalConvexHull]; exact ⟨Y, hY, rfl⟩
  obtain ⟨Z, hZT, hZeq⟩ := convexHull_min (Set.image_mono hST)
    ((isPiIntervalConvex_iff_convex_image T).1 hT) hmem
  rwa [← piToProd_injective hZeq]

theorem piIntervalConvexHull_eq_self {S : Set (ι → NonemptyInterval ℝ)} :
    piIntervalConvexHull S = S ↔ IsPiIntervalConvex S :=
  ⟨fun h ↦ h ▸ isPiIntervalConvex_piIntervalConvexHull S,
    fun h ↦ subset_antisymm (piIntervalConvexHull_min Subset.rfl h) (subset_piIntervalConvexHull S)⟩

theorem piIntervalConvexHull_mono {S T : Set (ι → NonemptyInterval ℝ)}
    (hST : S ⊆ T) : piIntervalConvexHull S ⊆ piIntervalConvexHull T :=
  piIntervalConvexHull_min (hST.trans (subset_piIntervalConvexHull T))
    (isPiIntervalConvex_piIntervalConvexHull T)

@[simp] theorem piIntervalConvexHull_empty :
    piIntervalConvexHull (∅ : Set (ι → NonemptyInterval ℝ)) = ∅ := by
  ext Y; simp [mem_piIntervalConvexHull_iff]

theorem piIntervalConvexHull_nonempty {S : Set (ι → NonemptyInterval ℝ)} :
    (piIntervalConvexHull S).Nonempty ↔ S.Nonempty :=
  ⟨fun ⟨_, _, _, X, hXS, _⟩ ↦ ⟨X 0, hXS 0⟩, fun ⟨X, hX⟩ ↦ ⟨X, subset_piIntervalConvexHull S hX⟩⟩

theorem piDomLe_bounds_piIntervalConvexHull {S : Set (ι → NonemptyInterval ℝ)}
    {A B : ι → NonemptyInterval ℝ} (h : ∀ X ∈ S, piDomLe A X ∧ piDomLe X B) :
    ∀ Y ∈ piIntervalConvexHull S, piDomLe A Y ∧ piDomLe Y B := by
  rintro _ ⟨m, δ, X, hXS, hδ0, hδ1, rfl⟩
  have hs (Z : ι → NonemptyInterval ℝ) (i : ι) : Z i = ∑ j : Fin (m + 1), (Z i).smulReal (δ j) := by
    rw [← smulReal_finset_sum_of_nonneg Finset.univ (fun j _ ↦ hδ0 j), hδ1, smulReal_one]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> simp only [Finset.sum_apply, piSmulReal_apply]
  · rw [hs A i]
    exact sum_domLe_sum Finset.univ fun j _ ↦ smulReal_domLe_of_nonneg (hδ0 j) ((h _ (hXS j)).1 i)
  · rw [hs B i]
    exact sum_domLe_sum Finset.univ fun j _ ↦ smulReal_domLe_of_nonneg (hδ0 j) ((h _ (hXS j)).2 i)

/-- The interval convex hull of an order-bounded subset is order-bounded with the same bounds. -/
theorem isPiDomBounded_piIntervalConvexHull {S : Set (ι → NonemptyInterval ℝ)}
    (hS : IsPiDomBounded S) : IsPiDomBounded (piIntervalConvexHull S) := by
  obtain ⟨⟨X₀, hX₀⟩, A, B, hAB⟩ := (isPiDomBounded_iff S).1 hS
  exact ⟨⟨X₀, subset_piIntervalConvexHull S hX₀⟩, A, B, piDomLe_bounds_piIntervalConvexHull hAB⟩
section FiniteConvexHull
variable [Finite ι] {S : Set (ι → NonemptyInterval ℝ)}
/-- Compactness of the interval convex hull of a compact subset (finite `ι`). -/
theorem isCompact_piIntervalConvexHull_of_isCompact (hS : IsCompact S) :
    IsCompact (piIntervalConvexHull S) := by
  rw [isClosedEmbedding_piToProd.isCompact_iff, image_piToProd_piIntervalConvexHull]
  exact (hS.image continuous_piToProd).convexHull

/-- Closedness of the interval convex hull of a compact subset (finite `ι`). -/
theorem isClosed_piIntervalConvexHull_of_isCompact (hS : IsCompact S) :
    IsClosed (piIntervalConvexHull S) := (isCompact_piIntervalConvexHull_of_isCompact hS).isClosed

/-- Compactness of the interval convex hull of a closed, order-bounded subset (finite `ι`). -/
theorem isCompact_piIntervalConvexHull (hc : IsClosed S) (hb : IsPiDomBounded S) :
    IsCompact (piIntervalConvexHull S) :=
  isCompact_piIntervalConvexHull_of_isCompact (isCompact_of_isClosed_of_isPiDomBounded hc hb)

/-- Closedness of the interval convex hull of a closed, order-bounded subset (finite `ι`). -/
theorem isClosed_piIntervalConvexHull (hc : IsClosed S) (hb : IsPiDomBounded S) :
    IsClosed (piIntervalConvexHull S) := (isCompact_piIntervalConvexHull hc hb).isClosed
end FiniteConvexHull
end PiBounded

section PiNormBounded

variable {ι : Type*} [Fintype ι] (S : Set (ι → NonemptyInterval ℝ))

/-- Norm-boundedness in `ι → NonemptyInterval ℝ` with respect to `piMooreNorm`. -/
def IsPiNormBounded : Prop := ∃ R ≥ 0, ∀ X ∈ S, piMooreNorm X ≤ R

@[simp, grind =] theorem isPiNormBounded_iff :
    IsPiNormBounded S ↔ ∃ R ≥ 0, ∀ X ∈ S, piMooreNorm X ≤ R := Iff.rfl

theorem exists_piDomLe_bounds_iff_isPiNormBounded :
    (∃ A B : ι → NonemptyInterval ℝ, ∀ X ∈ S, piDomLe A X ∧ piDomLe X B) ↔ IsPiNormBounded S := by
  refine ⟨fun ⟨A, B, hAB⟩ ↦ ⟨∑ i : ι, max (A i).mooreNorm (B i).mooreNorm,
      Finset.sum_nonneg fun i _ ↦ le_max_of_le_left (A i).mooreNorm_nonneg, fun X hX ↦
      Finset.sum_le_sum fun i _ ↦ mooreNorm_le_of_domLe ((hAB X hX).1 i) ((hAB X hX).2 i)⟩,
    fun ⟨R, _, hSR⟩ ↦ ⟨fun _ ↦ pure (-R), fun _ ↦ pure R, fun X hX ↦ ?_⟩⟩
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    have hle : (X i).mooreNorm ≤ R := (mooreNorm_apply_le_piMooreNorm X i).trans (hSR X hX)
  · exact domLe_trans ((pure_domLe_pure _ _).2 (neg_le_neg hle)) (X i).domLe_pure_mooreNorm.1
  · exact domLe_trans (X i).domLe_pure_mooreNorm.2 ((pure_domLe_pure _ _).2 hle)

theorem isPiNormBounded_iff_isBounded : IsPiNormBounded S ↔ Bornology.IsBounded S := by
  rw [isPiNormBounded_iff, Metric.isBounded_iff_subset_closedBall (0 : ι → NonemptyInterval ℝ)]
  refine ⟨fun ⟨R, _, hR⟩ ↦ ⟨R, fun X hX ↦ by
      rw [Metric.mem_closedBall]; exact (dist_le_piGhDist X 0).trans (by simpa using hR X hX)⟩,
    fun ⟨R, hR⟩ ↦ ⟨(Fintype.card ι : ℝ) * max R 0,
      mul_nonneg (Nat.cast_nonneg _) (le_max_right R 0), fun X hX ↦ ?_⟩⟩
  calc piMooreNorm X = piGhDist X 0 := (piGhDist_zero_right X).symm
    _ ≤ (Fintype.card ι : ℝ) * dist X 0 := piGhDist_le_card_mul_dist X 0
    _ ≤ (Fintype.card ι : ℝ) * max R 0 := mul_le_mul_of_nonneg_left
        ((Metric.mem_closedBall.1 (hR hX)).trans (le_max_left R 0)) (Nat.cast_nonneg _)

theorem isPiDomBounded_iff_nonempty_isPiNormBounded :
    IsPiDomBounded S ↔ S.Nonempty ∧ IsPiNormBounded S := by
  rw [isPiDomBounded_iff, exists_piDomLe_bounds_iff_isPiNormBounded]

theorem isCompact_iff_isClosed_and_isPiNormBounded :
    IsCompact S ↔ IsClosed S ∧ IsPiNormBounded S := by
  rw [Metric.isCompact_iff_isClosed_bounded, isPiNormBounded_iff_isBounded]

theorem isPiNormBounded_union {S T : Set (ι → NonemptyInterval ℝ)}
    (hS : IsPiNormBounded S) (hT : IsPiNormBounded T) : IsPiNormBounded (S ∪ T) := by
  rw [isPiNormBounded_iff_isBounded] at hS hT ⊢; exact hS.union hT

theorem isPiNormBounded_biUnion {κ : Type*} (s : Finset κ)
    {S : κ → Set (ι → NonemptyInterval ℝ)} (hS : ∀ k ∈ s, IsPiNormBounded (S k)) :
    IsPiNormBounded (⋃ k ∈ s, S k) := by
  simp_rw [isPiNormBounded_iff_isBounded] at hS ⊢; exact (Bornology.isBounded_biUnion_finset s).2 hS

theorem piMooreNorm_le_of_mem_piIntervalConvexHull {S : Set (ι → NonemptyInterval ℝ)}
    {R : ℝ} (hS : ∀ X ∈ S, piMooreNorm X ≤ R) :
    ∀ Y ∈ piIntervalConvexHull S, piMooreNorm Y ≤ R := fun Y hY ↦ by
  obtain ⟨m, δ, X, hXS, hδ0, hδ1, rfl⟩ := hY
  refine (piMooreNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum (fun j _ ↦ ?_) |>.trans_eq
    (by rw [← Finset.sum_mul, hδ1, one_mul]))
  rw [piMooreNorm_piSmulReal, abs_of_nonneg (hδ0 j)]
  exact mul_le_mul_of_nonneg_left (hS (X j) (hXS j)) (hδ0 j)

theorem isPiNormBounded_piIntervalConvexHull {S : Set (ι → NonemptyInterval ℝ)}
    (hS : IsPiNormBounded S) : IsPiNormBounded (piIntervalConvexHull S) := by
  obtain ⟨R, hR, hSR⟩ := (isPiNormBounded_iff S).1 hS
  exact ⟨R, hR, piMooreNorm_le_of_mem_piIntervalConvexHull hSR⟩

end PiNormBounded
end BoundedAndConvexHulls
end NonemptyInterval
