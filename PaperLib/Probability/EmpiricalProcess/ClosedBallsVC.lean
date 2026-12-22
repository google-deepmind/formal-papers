module

public import PaperLib.Probability.EmpiricalProcess.RelativeVCConcentration
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Radon

/-!
# Vapnik–Chervonenkis Dimension and Relative Bounds for Euclidean Closed Balls

Vapnik–Chervonenkis (VC) dimension and distribution-free relative-VC uniform convergence bounds
for the family of all closed balls in finite-dimensional real inner product spaces and Euclidean
spaces $\mathbb{R}^d$ (under standard Lean axioms):

1. All-balls and countable rational-center/rational-radius ball families
   `ProbabilityTheory.allClosedBalls` and `ProbabilityTheory.rationalAllClosedBalls`.
2. Upper VC bound `ProbabilityTheory.hasVCDimLe_allClosedBalls` (`HasVCDimLe (allClosedBalls E)
   (Module.finrank ℝ E + 1)`) via Radon's convex partition theorem and squared-norm inner-product
   linearization, together with the matching `d + 1` shattering witness
   `ProbabilityTheory.shattersSet_zero_basis_allClosedBalls` and lower bound
   `ProbabilityTheory.not_hasVCDimLe_allClosedBalls_euclidean`.
3. Reduction of the uncountable `allClosedBalls E` relative-VC bad event to
   `rationalAllClosedBalls E` in separable `OpensMeasurableSpace` pseudo-metric spaces
   (`ProbabilityTheory.measureReal_relative_allClosedBalls_gt_le`), yielding the polynomial-growth
   Euclidean relative-VC tail
   `ProbabilityTheory.measureReal_relative_allClosedBalls_euclidean_gt_le`.
4. Explicit `[Nontrivial]` planar (`d = 2`) exact VC-dimension and concentration witness.

## Main declarations

- `ProbabilityTheory.allClosedBalls`, `ProbabilityTheory.rationalAllClosedBalls`,
  `ProbabilityTheory.countable_rationalAllClosedBalls`: closed-ball families and rational subfamily.
- `ProbabilityTheory.hasVCDimLe_allClosedBalls`,
  `ProbabilityTheory.hasVCDimLe_allClosedBalls_euclidean`,
  `ProbabilityTheory.hasVCDimLe_rationalAllClosedBalls`,
  `ProbabilityTheory.shattersSet_zero_basis_allClosedBalls`,
  `ProbabilityTheory.not_hasVCDimLe_allClosedBalls_euclidean`: exact VC dimension $d + 1$.
- `ProbabilityTheory.measureReal_relative_allClosedBalls_gt_le`,
  `ProbabilityTheory.measureReal_relative_allClosedBalls_euclidean_gt_le`,
  `ProbabilityTheory.exists_nontrivial_euclidean_ball_vc_witness`: relative-VC bounds and witness.

## References

* Xiaoyi Gu, Leman Akoglu, Alessandro Rinaldo, *Statistical Analysis of Nearest Neighbor Methods
  for Anomaly Detection*, arXiv:1907.03813 (2019) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Closed-Ball Families and Countable Rational Subfamily -/

section BallFamilies

/-- Family of all closed balls $\overline{B}(x, r)$ ($x \in E$, $r \in \mathbb{R}$) in a
pseudo-metric space `E`. -/
def allClosedBalls (E : Type*) [PseudoMetricSpace E] : Set (Set E) :=
  {C : Set E | ∃ (x : E) (r : ℝ), Metric.closedBall x r = C}

/-- Definitional unfolding of `ProbabilityTheory.allClosedBalls`. -/
theorem allClosedBalls_def (E : Type*) [PseudoMetricSpace E] :
    allClosedBalls E = {C : Set E | ∃ (x : E) (r : ℝ), Metric.closedBall x r = C} := by
  rw [allClosedBalls]

/-- Membership characterization for `ProbabilityTheory.allClosedBalls`. -/
@[simp, grind =] theorem mem_allClosedBalls_iff {E : Type*} [PseudoMetricSpace E] {C : Set E} :
    C ∈ allClosedBalls E ↔ ∃ (x : E) (r : ℝ), Metric.closedBall x r = C := by
  rw [allClosedBalls_def]; rfl

/-- Every closed ball `Metric.closedBall x r` belongs to `allClosedBalls E`. -/
theorem closedBall_mem_allClosedBalls {E : Type*} [PseudoMetricSpace E] (x : E) (r : ℝ) :
    Metric.closedBall x r ∈ allClosedBalls E :=
  mem_allClosedBalls_iff.mpr ⟨x, r, rfl⟩

/-- Countable family of closed balls with centers from `TopologicalSpace.denseSeq E` and rational
radii in a separable nonempty pseudo-metric space `E`. -/
def rationalAllClosedBalls (E : Type*) [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E]
    [Nonempty E] : Set (Set E) :=
  Set.range fun p : ℕ × ℚ ↦ Metric.closedBall (TopologicalSpace.denseSeq E p.1) (p.2 : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.rationalAllClosedBalls`. -/
theorem rationalAllClosedBalls_def (E : Type*) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] :
    rationalAllClosedBalls E =
      Set.range fun p : ℕ × ℚ ↦ Metric.closedBall (TopologicalSpace.denseSeq E p.1) (p.2 : ℝ) := by
  rw [rationalAllClosedBalls]

/-- Membership characterization for `ProbabilityTheory.rationalAllClosedBalls`. -/
@[simp, grind =] theorem mem_rationalAllClosedBalls_iff {E : Type*} [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] {C : Set E} :
    C ∈ rationalAllClosedBalls E ↔
      ∃ p : ℕ × ℚ, Metric.closedBall (TopologicalSpace.denseSeq E p.1) (p.2 : ℝ) = C := by
  rw [rationalAllClosedBalls_def]; rfl

/-- `rationalAllClosedBalls E` is a subfamily of `allClosedBalls E`. -/
theorem rationalAllClosedBalls_subset (E : Type*) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] :
    rationalAllClosedBalls E ⊆ allClosedBalls E := by
  rintro _ hC
  obtain ⟨p, rfl⟩ := mem_rationalAllClosedBalls_iff.mp hC
  exact closedBall_mem_allClosedBalls _ _

/-- Countability of `rationalAllClosedBalls E`. -/
theorem countable_rationalAllClosedBalls (E : Type*) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] :
    (rationalAllClosedBalls E).Countable := by
  rw [rationalAllClosedBalls_def]; exact Set.countable_range _

end BallFamilies

/-! ### 2. Exact VC Dimension $d + 1$ of Closed Euclidean Balls -/

section BallVCDimension

private lemma convex_combination_norm_sub_sq_diff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Finset E} {wA wB : E → ℝ} (hwA1 : ∑ a ∈ A, wA a = 1)
    (hwB1 : ∑ b ∈ B, wB b = 1) (hz : ∑ a ∈ A, wA a • a = ∑ b ∈ B, wB b • b) (c : E) :
    ∑ a ∈ A, wA a * ‖a - c‖ ^ 2 - ∑ b ∈ B, wB b * ‖b - c‖ ^ 2 =
      ∑ a ∈ A, wA a * ‖a‖ ^ 2 - ∑ b ∈ B, wB b * ‖b‖ ^ 2 := by
  have hsum : ∀ (S : Finset E) (w : E → ℝ), ∑ x ∈ S, w x = 1 →
      ∑ x ∈ S, w x * ‖x - c‖ ^ 2 =
        ∑ x ∈ S, w x * ‖x‖ ^ 2 - 2 * inner ℝ (∑ x ∈ S, w x • x) c + ‖c‖ ^ 2 := fun S w hw ↦ by
    calc ∑ x ∈ S, w x * ‖x - c‖ ^ 2
        = ∑ x ∈ S, (w x * ‖x‖ ^ 2 - 2 * inner ℝ (w x • x) c + w x * ‖c‖ ^ 2) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [norm_sub_sq_real, real_inner_smul_left]; ring
      _ = ∑ x ∈ S, w x * ‖x‖ ^ 2 - 2 * ∑ x ∈ S, inner ℝ (w x • x) c + (∑ x ∈ S, w x) * ‖c‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul]
      _ = ∑ x ∈ S, w x * ‖x‖ ^ 2 - 2 * inner ℝ (∑ x ∈ S, w x • x) c + ‖c‖ ^ 2 := by
          rw [← sum_inner, hw, one_mul]
  rw [hsum A wA hwA1, hsum B wB hwB1, hz]; ring

private lemma not_closedBall_separates_of_convex_combination {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Finset E} {wA wB : E → ℝ} (hwA0 : ∀ a ∈ A, 0 ≤ wA a)
    (hwA1 : ∑ a ∈ A, wA a = 1) (hwB0 : ∀ b ∈ B, 0 ≤ wB b) (hwB1 : ∑ b ∈ B, wB b = 1)
    (hdiff : 0 ≤ ∑ a ∈ A, wA a * ‖a‖ ^ 2 - ∑ b ∈ B, wB b * ‖b‖ ^ 2)
    (hz : ∑ a ∈ A, wA a • a = ∑ b ∈ B, wB b • b) (c : E) (r : ℝ)
    (hA : ∀ a ∈ A, a ∈ Metric.closedBall c r) :
    ∃ b ∈ B, b ∈ Metric.closedBall c r := by
  have hr0 : 0 ≤ r := by
    by_contra! hr
    have hne : A.Nonempty := Finset.nonempty_of_ne_empty fun hE ↦ by
      rw [hE, Finset.sum_empty] at hwA1; exact zero_ne_one hwA1
    obtain ⟨a, ha⟩ := hne
    have hdist := Metric.mem_closedBall.mp (hA a ha)
    linarith [dist_nonneg (x := a) (y := c)]
  have hleA : ∑ a ∈ A, wA a * ‖a - c‖ ^ 2 ≤ r ^ 2 := by
    calc ∑ a ∈ A, wA a * ‖a - c‖ ^ 2
        ≤ ∑ a ∈ A, wA a * r ^ 2 := Finset.sum_le_sum fun a ha ↦
          mul_le_mul_of_nonneg_left (by
            rw [← dist_eq_norm]
            exact pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall.mp (hA a ha)) 2) (hwA0 a ha)
      _ = r ^ 2 := by rw [← Finset.sum_mul, hwA1, one_mul]
  have hleB : ∑ b ∈ B, wB b * ‖b - c‖ ^ 2 ≤ r ^ 2 := by
    linarith [convex_combination_norm_sub_sq_diff hwA1 hwB1 hz c]
  by_contra! hnone
  have hgtB : ∀ b ∈ B, r ^ 2 < ‖b - c‖ ^ 2 := fun b hb ↦ by
    have hgt : r < ‖b - c‖ := by
      have := hnone b hb; rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at this
    exact sq_lt_sq' (by linarith) hgt
  have hstrict : r ^ 2 < ∑ b ∈ B, wB b * ‖b - c‖ ^ 2 := by
    rw [show r ^ 2 = ∑ b ∈ B, wB b * r ^ 2 by rw [← Finset.sum_mul, hwB1, one_mul]]
    have hmem : ∃ b ∈ B, wB b * r ^ 2 < wB b * ‖b - c‖ ^ 2 := by
      by_contra! hle
      have hpos_b : ∃ b ∈ B, 0 < wB b := by
        by_contra! hzero
        have hsum0 : ∑ b ∈ B, wB b = 0 :=
          Finset.sum_eq_zero fun b hb ↦ le_antisymm (hzero b hb) (hwB0 b hb)
        linarith
      obtain ⟨b, hb, hwb⟩ := hpos_b
      exact absurd (hle b hb) (not_le_of_gt (mul_lt_mul_of_pos_left (hgtB b hb) hwb))
    exact Finset.sum_lt_sum (fun b hb ↦ mul_le_mul_of_nonneg_left (hgtB b hb).le (hwB0 b hb)) hmem
  linarith

/-- **VC dimension upper bound for closed balls**: in any finite-dimensional real inner product
space `E`, the family `allClosedBalls E` has VC dimension at most `Module.finrank ℝ E + 1`. -/
theorem hasVCDimLe_allClosedBalls {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : HasVCDimLe (allClosedBalls E) (Module.finrank ℝ E + 1) := by
  classical
  intro S hS hshat
  let f : S → E := Subtype.val
  have h_not_ind : ¬ AffineIndependent ℝ f := by
    rw [← finrank_vectorSpan_le_iff_not_affineIndependent ℝ f (n := Module.finrank ℝ E)]
    · exact Submodule.finrank_le (vectorSpan ℝ (Set.range f))
    · simp [hS]
  obtain ⟨I, z, hzI, hzIc⟩ := Convex.radon_partition h_not_ind
  let If : Finset S := I.toFinset
  let A : Finset E := If.image f
  let B : Finset E := Ifᶜ.image f
  have hAB_disj : Disjoint A B := Finset.disjoint_iff_ne.mpr fun x₁ ha x₂ hb heq ↦ by
    obtain ⟨a, haI, hae⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hbIc, hbe⟩ := Finset.mem_image.mp hb
    have hab : a = b := Subtype.ext (hae.trans (heq.trans hbe.symm))
    exact (Finset.mem_compl.mp hbIc) (hab ▸ haI)
  have hA_sub : (A : Set E) ⊆ (S : Set E) := fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact a.property
  have hB_sub : (B : Set E) ⊆ (S : Set E) := fun x hx ↦ by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact b.property
  have hzA : z ∈ convexHull ℝ (A : Set E) := by
    have hA_eq : (A : Set E) = f '' I := by
      simp [A, If, Finset.coe_image, Set.coe_toFinset]
    rwa [hA_eq]
  have hzB : z ∈ convexHull ℝ (B : Set E) := by
    have hB_eq : (B : Set E) = f '' Iᶜ := by
      simp [B, If, Finset.coe_image, Finset.coe_compl, Set.coe_toFinset]
    rwa [hB_eq]
  obtain ⟨wA, hwA0, hwA1, hzwA⟩ := Finset.mem_convexHull'.mp hzA
  obtain ⟨wB, hwB0, hwB1, hzwB⟩ := Finset.mem_convexHull'.mp hzB
  rcases le_total 0 (∑ a ∈ A, wA a * ‖a‖ ^ 2 - ∑ b ∈ B, wB b * ‖b‖ ^ 2) with hge | hle
  · obtain ⟨C, hC, hSC⟩ := hshat hA_sub
    obtain ⟨c, r, rfl⟩ := mem_allClosedBalls_iff.mp hC
    have hA_in : ∀ a ∈ A, a ∈ Metric.closedBall c r := fun a ha ↦
      (hSC.symm ▸ Finset.mem_coe.mpr ha).2
    obtain ⟨b, hbB, hb_ball⟩ := not_closedBall_separates_of_convex_combination hwA0 hwA1 hwB0 hwB1
      hge (hzwA.trans hzwB.symm) c r hA_in
    have hb_in : b ∈ (S : Set E) ∩ Metric.closedBall c r := ⟨hB_sub hbB, hb_ball⟩
    rw [hSC] at hb_in
    exact Finset.disjoint_left.mp hAB_disj hb_in hbB
  · have hge' : 0 ≤ ∑ b ∈ B, wB b * ‖b‖ ^ 2 - ∑ a ∈ A, wA a * ‖a‖ ^ 2 := by linarith
    obtain ⟨C, hC, hSC⟩ := hshat hB_sub
    obtain ⟨c, r, rfl⟩ := mem_allClosedBalls_iff.mp hC
    have hB_in : ∀ b ∈ B, b ∈ Metric.closedBall c r := fun b hb ↦
      (hSC.symm ▸ Finset.mem_coe.mpr hb).2
    obtain ⟨a, haA, ha_ball⟩ := not_closedBall_separates_of_convex_combination hwB0 hwB1 hwA0 hwA1
      hge' (hzwB.trans hzwA.symm) c r hB_in
    have ha_in : a ∈ (S : Set E) ∩ Metric.closedBall c r := ⟨hA_sub haA, ha_ball⟩
    rw [hSC] at ha_in
    exact Finset.disjoint_left.mp hAB_disj haA ha_in

/-- Specialization of `hasVCDimLe_allClosedBalls` to `EuclideanSpace ℝ (Fin d)`. -/
theorem hasVCDimLe_allClosedBalls_euclidean (d : ℕ) :
    HasVCDimLe (allClosedBalls (EuclideanSpace ℝ (Fin d))) (d + 1) := by
  simpa [finrank_euclideanSpace_fin] using hasVCDimLe_allClosedBalls (E := EuclideanSpace ℝ (Fin d))

/-- Every rational closed-ball family in a finite-dimensional real inner product space has VC
dimension at most `Module.finrank ℝ E + 1`. -/
theorem hasVCDimLe_rationalAllClosedBalls {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    HasVCDimLe (rationalAllClosedBalls E) (Module.finrank ℝ E + 1) :=
  hasVCDimLe_allClosedBalls.mono_left (rationalAllClosedBalls_subset E)

/-- Explicit `(d + 1)`-point shattering witness in `EuclideanSpace ℝ (Fin d)`: the origin and the
`d` standard coordinate basis vectors are shattered by
`allClosedBalls (EuclideanSpace ℝ (Fin d))`. -/
theorem shattersSet_zero_basis_allClosedBalls (d : ℕ) :
    ShattersSet (allClosedBalls (EuclideanSpace ℝ (Fin d)))
      (insert (0 : EuclideanSpace ℝ (Fin d))
        (Set.range fun i : Fin d ↦
          WithLp.toLp 2 (fun j : Fin d ↦ if j = i then (1 : ℝ) else 0))) := by
  classical
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦
    WithLp.toLp 2 (fun j : Fin d ↦ if j = i then (1 : ℝ) else 0)
  intro T hT
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ T
  · let c : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun j : Fin d ↦ if e j ∈ T then (1 / 2 : ℝ) else -1)
    refine ⟨Metric.closedBall c ‖c‖, closedBall_mem_allClosedBalls _ _, Subset.antisymm ?_ ?_⟩
    · rintro y ⟨hyS, hyB⟩
      rcases Set.mem_insert_iff.mp hyS with rfl | ⟨i, rfl⟩
      · exact h0
      · by_contra hiT
        have hdist : ‖e i - c‖ ^ 2 ≤ ‖c‖ ^ 2 := by
          have := Metric.mem_closedBall.mp hyB
          rw [dist_eq_norm] at this
          exact pow_le_pow_left₀ (norm_nonneg _) this 2
        have hsq_diff : ‖e i - c‖ ^ 2 - ‖c‖ ^ 2 =
            ((1 : ℝ) - (-1 : ℝ)) ^ 2 - (-1 : ℝ) ^ 2 := by
          simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hji ↦ ?_)
            (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
          · simp [e, c, hiT]
          · simp only [e, c, hji, ↓reduceIte, zero_sub, neg_sq, sub_self]
        linarith
    · intro y hyT
      refine ⟨hT hyT, ?_⟩
      rcases Set.mem_insert_iff.mp (hT hyT) with rfl | ⟨i, rfl⟩
      · simp [Metric.mem_closedBall, dist_zero_left]
      · have hsq : ‖e i - c‖ ^ 2 = ‖c‖ ^ 2 := by
          rw [← sub_eq_zero]
          simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hji : j = i
          · subst hji
            have hei : e j ∈ T := by simpa [e] using hyT
            simp only [e, c, ↓reduceIte, hei]; norm_num
          · simp only [e, c, hji, ↓reduceIte, zero_sub, neg_sq, sub_self]
        have hnorm_eq : ‖e i - c‖ = ‖c‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hsq]
        rw [Metric.mem_closedBall, dist_eq_norm, hnorm_eq]
  · let c : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun j : Fin d ↦ if e j ∈ T then (1 : ℝ) else 0)
    let k : ℕ := (Finset.univ.filter fun j : Fin d ↦ e j ∈ T).card
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · have hT_empty : T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
        rcases Set.mem_insert_iff.mp (hT hy) with rfl | ⟨i, rfl⟩
        · exact h0 hy
        · have hmem : i ∈ Finset.univ.filter fun j : Fin d ↦ e j ∈ T :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hy⟩
          have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
      subst hT_empty
      refine ⟨Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (-1),
        closedBall_mem_allClosedBalls _ _,
        Set.eq_empty_iff_forall_notMem.mpr fun y ⟨_, hyB⟩ ↦ ?_⟩
      have := Metric.mem_closedBall.mp hyB
      linarith [dist_nonneg (x := y) (y := 0)]
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
      let r : ℝ := √((k : ℝ) - 1)
      have hr0 : 0 ≤ (k : ℝ) - 1 := by linarith
      refine ⟨Metric.closedBall c r, closedBall_mem_allClosedBalls _ _, Subset.antisymm ?_ ?_⟩
      · rintro y ⟨hyS, hyB⟩
        have hy_sq : ‖y - c‖ ^ 2 ≤ (k : ℝ) - 1 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hyB) 2
          rwa [Real.sq_sqrt hr0] at this
        have hc_sq : ‖c‖ ^ 2 = k := by
          simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, k, Finset.card_filter]
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [c]; split_ifs <;> norm_num
        rcases Set.mem_insert_iff.mp hyS with rfl | ⟨i, rfl⟩
        · simp only [zero_sub, norm_neg] at hy_sq; linarith
        · by_contra hiT
          have hei : e i ∉ T := fun h ↦ hiT (by simpa [e] using h)
          have he_sq : ‖e i - c‖ ^ 2 = (k : ℝ) + 1 := by
            have hdiff : ‖e i - c‖ ^ 2 - ‖c‖ ^ 2 = 1 := by
              simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
              rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hji ↦ ?_)
                (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
              · simp [e, c, hei]
              · simp only [e, c, hji, ↓reduceIte, zero_sub, neg_sq, sub_self]
            linarith
          linarith
      · intro y hyT
        refine ⟨hT hyT, ?_⟩
        rcases Set.mem_insert_iff.mp (hT hyT) with rfl | ⟨i, rfl⟩
        · exact (h0 hyT).elim
        · have hei : e i ∈ T := by simpa [e] using hyT
          have hc_sq : ‖c‖ ^ 2 = k := by
            simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, k, Finset.card_filter]
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [c]; split_ifs <;> norm_num
          have he_sq : ‖e i - c‖ ^ 2 = (k : ℝ) - 1 := by
            have hdiff : ‖e i - c‖ ^ 2 - ‖c‖ ^ 2 = -1 := by
              simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
              rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hji ↦ ?_)
                (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
              · simp [e, c, hei]
              · simp only [e, c, hji, ↓reduceIte, zero_sub, neg_sq, sub_self]
            linarith
          rw [Metric.mem_closedBall, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), he_sq]

/-- Exact lower bound on VC dimension: `allClosedBalls (EuclideanSpace ℝ (Fin d))` does not have
VC dimension at most `d` for any `d : ℕ`. -/
theorem not_hasVCDimLe_allClosedBalls_euclidean (d : ℕ) :
    ¬ HasVCDimLe (allClosedBalls (EuclideanSpace ℝ (Fin d))) d := by
  classical
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦
    WithLp.toLp 2 (fun j : Fin d ↦ if j = i then (1 : ℝ) else 0)
  have he_inj : Function.Injective e := fun i₁ i₂ heq ↦ by
    have hval := congrFun (congrArg WithLp.ofLp heq) i₁
    by_contra hne
    have h1 : (e i₁) i₁ = (1 : ℝ) := by simp [e]
    have h2 : (e i₂) i₁ = (0 : ℝ) := by simp [e, hne]
    linarith
  have he_ne0 : ∀ i : Fin d, e i ≠ 0 := fun i heq ↦ by
    have hval := congrFun (congrArg WithLp.ofLp heq) i
    simp [e] at hval
  let S : Finset (EuclideanSpace ℝ (Fin d)) := insert 0 (Finset.univ.image e)
  have hcard : S.card = d + 1 := by
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i hi ↦ he_ne0 i hi), Finset.card_image_of_injective _ he_inj, Finset.card_univ,
      Fintype.card_fin]
  have hS_coe : (S : Set (EuclideanSpace ℝ (Fin d))) = insert 0 (Set.range e) := by
    ext x; simp [S]
  intro hvc
  exact hvc S hcard (hS_coe ▸ shattersSet_zero_basis_allClosedBalls d)

end BallVCDimension

/-! ### 3. Relative-VC Uniform Bounds for All Closed Balls -/

section RelativeVCForBalls

private lemma ball_tendsto_measureReal {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P] (x : E) (r : ℝ) :
    Tendsto (fun m : ℕ ↦ P.real (Metric.closedBall x (r + 1 / ((m : ℝ) + 1)))) atTop
      (𝓝 (P.real (Metric.closedBall x r))) := by
  have hs_anti : Antitone fun m : ℕ ↦ Metric.closedBall x (r + 1 / ((m : ℝ) + 1)) :=
    fun _ _ hmk ↦ Metric.closedBall_subset_closedBall (by gcongr)
  have hinter : (⋂ m : ℕ, Metric.closedBall x (r + 1 / ((m : ℝ) + 1))) = Metric.closedBall x r := by
    ext y; simp only [Set.mem_iInter, Metric.mem_closedBall]
    refine ⟨fun hy ↦ le_of_forall_pos_le_add fun η hη ↦ ?_, fun hy m ↦ ?_⟩
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη; exact (hy m).trans (by linarith)
    · linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp (hinter ▸
    MeasureTheory.tendsto_measure_iInter_atTop
      (fun _ ↦ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet) hs_anti
      ⟨0, measure_ne_top P _⟩)

/-- **Relative-VC Uniform Deviation Bound for All Closed Balls** on any separable nonempty
pseudo-metric space `E` with `[OpensMeasurableSpace E]` whose closed balls satisfy
`HasVCDimLe (allClosedBalls E) k`: for $n \ge 1$ and $\varepsilon > 0$ with $n \varepsilon^2 \ge 5$,
$$P^{\otimes n}\!\left(\left\{S : \exists B \in \mathcal{B}(E),\;
  \text{relative-VC deviation holds on } B\right\}\right)
  \le 4 \left(\sum_{j=0}^{k} \binom{2n}{j}\right)
  \exp\!\left(-\frac{n \varepsilon^2}{4}\right).$$ -/
theorem measureReal_relative_allClosedBalls_gt_le {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace.SeparableSpace E] [Nonempty E] (P : Measure E)
    [IsProbabilityMeasure P] {k n : ℕ} (hn : 1 ≤ n) (hvc : HasVCDimLe (allClosedBalls E) k)
    {ε : ℝ} (hε : 0 < ε) (h5 : 5 ≤ (n : ℝ) * ε ^ 2) :
    (Measure.pi fun _ : Fin n ↦ P).real {S : Fin n → E |
        (∃ C ∈ allClosedBalls E,
          ε ^ 2 + ε * √(empSetProb S C) < P.real C - empSetProb S C) ∨
        (∃ C ∈ allClosedBalls E,
          ε ^ 2 + ε * √(P.real C) < empSetProb S C - P.real C)} ≤
      4 * (∑ j ∈ Finset.range (k + 1), ((2 * n).choose j : ℝ)) *
        Real.exp (-(n : ℝ) * ε ^ 2 / 4) := by
  classical
  have heq : {S : Fin n → E |
        (∃ C ∈ allClosedBalls E,
          ε ^ 2 + ε * √(empSetProb S C) < P.real C - empSetProb S C) ∨
        (∃ C ∈ allClosedBalls E,
          ε ^ 2 + ε * √(P.real C) < empSetProb S C - P.real C)} =
      {S : Fin n → E |
        (∃ C ∈ rationalAllClosedBalls E,
          ε ^ 2 + ε * √(empSetProb S C) < P.real C - empSetProb S C) ∨
        (∃ C ∈ rationalAllClosedBalls E,
          ε ^ 2 + ε * √(P.real C) < empSetProb S C - P.real C)} := by
    refine Set.Subset.antisymm ?_ (fun S hS ↦ hS.elim
      (fun ⟨C, hC, h⟩ ↦ Or.inl ⟨C, rationalAllClosedBalls_subset E hC, h⟩)
      (fun ⟨C, hC, h⟩ ↦ Or.inr ⟨C, rationalAllClosedBalls_subset E hC, h⟩))
    intro S hS; rcases hS with ⟨C, hC, hlow⟩ | ⟨C, hC, hup⟩
    · obtain ⟨x, r, rfl⟩ := mem_allClosedBalls_iff.mp hC
      left
      let gaps := (Finset.univ.image fun i : Fin n ↦ dist (S i) x - r).filter fun t ↦ 0 < t
      let δ₁ : ℝ := if h : gaps.Nonempty then gaps.min' h else 1
      have hδ₁_pos : 0 < δ₁ := by
        dsimp only [δ₁]; split_ifs with h
        · exact (Finset.mem_filter.mp (Finset.min'_mem gaps h)).2
        · exact zero_lt_one
      obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq E) x
        (δ₁ / 3) (by positivity)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r + δ₁ / 3 < r + 2 * δ₁ / 3 by linarith)
      let C' : Set E := Metric.closedBall (TopologicalSpace.denseSeq E m) (q : ℝ)
      have hsub_C' : Metric.closedBall x r ⊆ C' := fun y hy ↦ by
        rw [Metric.mem_closedBall] at hy ⊢
        have hd : dist y (TopologicalSpace.denseSeq E m) ≤
            dist y x + dist x (TopologicalSpace.denseSeq E m) := dist_triangle _ _ _
        linarith
      have hemp_eq : empSetProb S C' = empSetProb S (Metric.closedBall x r) := by
        rw [empSetProb_def, empSetProb_def]; congr 3; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hiC' ↦ by_contra fun hi_not ↦ ?_, fun hi ↦ hsub_C' hi⟩
        have hgt : r < dist (S i) x := by simpa [Metric.mem_closedBall] using hi_not
        have hgap : dist (S i) x - r ∈ gaps := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, sub_pos.mpr hgt⟩
        have hmin : δ₁ ≤ dist (S i) x - r := by
          simpa only [δ₁, show gaps.Nonempty from ⟨_, hgap⟩, ↓reduceDIte] using
            Finset.min'_le gaps _ hgap
        have hi_ball : dist (S i) (TopologicalSpace.denseSeq E m) ≤ (q : ℝ) :=
          Metric.mem_closedBall.mp hiC'
        have htri : dist (S i) x ≤
            dist (S i) (TopologicalSpace.denseSeq E m) + dist (TopologicalSpace.denseSeq E m) x :=
          dist_triangle _ _ _
        rw [dist_comm (TopologicalSpace.denseSeq E m) x] at htri
        linarith
      have hP_le : P.real (Metric.closedBall x r) ≤ P.real C' := measureReal_mono hsub_C'
      exact ⟨C', mem_rationalAllClosedBalls_iff.mpr ⟨(m, q), rfl⟩, by rw [hemp_eq]; linarith⟩
    · obtain ⟨x, r, rfl⟩ := mem_allClosedBalls_iff.mp hC
      right
      let φ : ℝ → ℝ := fun t ↦ t + ε ^ 2 + ε * √t
      have hφ_cont : Continuous φ :=
        (continuous_id.add continuous_const).add (continuous_const.mul continuous_sqrt)
      obtain ⟨k₀, hk₀⟩ := (((hφ_cont.continuousAt.tendsto).comp
        (ball_tendsto_measureReal P x r)).eventually
        (gt_mem_nhds (by dsimp only [φ]; linarith :
          φ (P.real (Metric.closedBall x r)) < empSetProb S (Metric.closedBall x r)))).exists
      let η : ℝ := 1 / ((k₀ : ℝ) + 1)
      have hη_pos : 0 < η := by positivity
      obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq E) x
        (η / 3) (by positivity)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r + η / 3 < r + 2 * η / 3 by linarith)
      let C' : Set E := Metric.closedBall (TopologicalSpace.denseSeq E m) (q : ℝ)
      have hsub_C' : Metric.closedBall x r ⊆ C' := fun y hy ↦ by
        rw [Metric.mem_closedBall] at hy ⊢
        have hd : dist y (TopologicalSpace.denseSeq E m) ≤
            dist y x + dist x (TopologicalSpace.denseSeq E m) := dist_triangle _ _ _
        linarith
      have hC'_sub : C' ⊆ Metric.closedBall x (r + η) := fun y hy ↦ by
        rw [Metric.mem_closedBall] at hy ⊢
        have hd : dist y x ≤ dist y (TopologicalSpace.denseSeq E m) +
            dist (TopologicalSpace.denseSeq E m) x := dist_triangle _ _ _
        rw [dist_comm (TopologicalSpace.denseSeq E m) x] at hd
        linarith
      have hP_le : P.real C' ≤ P.real (Metric.closedBall x (r + η)) := measureReal_mono hC'_sub
      have hmul := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hP_le) hε.le
      have hemp_le := empSetProb_mono S hsub_C'
      exact ⟨C', mem_rationalAllClosedBalls_iff.mpr ⟨(m, q), rfl⟩, by
        dsimp only [φ, Function.comp_apply] at hk₀; linarith⟩
  rw [heq]
  exact (hvc.mono_left (rationalAllClosedBalls_subset E)).measureReal_relative_vc_gt_le P hn
    (countable_rationalAllClosedBalls E) (fun _ hC ↦ by
      obtain ⟨_, rfl⟩ := mem_rationalAllClosedBalls_iff.mp hC
      exact Metric.isClosed_closedBall.measurableSet) hε h5

/-- **Euclidean Polynomial Relative-VC Bound for All Closed Balls**: in `EuclideanSpace ℝ (Fin d)`
with $d \ge 1$, $n \ge 1$, and $\varepsilon > 0$ satisfying $n \varepsilon^2 \ge 5$,
$$P^{\otimes n}\!\left(\left\{S : \exists B \in \mathcal{B}(\mathbb{R}^d),\;
  \text{relative-VC deviation holds on } B\right\}\right)
  \le 4 (2n)^{d + 1} \exp\!\left(-\frac{n \varepsilon^2}{4}\right).$$ -/
theorem measureReal_relative_allClosedBalls_euclidean_gt_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε)
    (h5 : 5 ≤ (n : ℝ) * ε ^ 2) :
    (Measure.pi fun _ : Fin n ↦ P).real {S : Fin n → EuclideanSpace ℝ (Fin d) |
        (∃ C ∈ allClosedBalls (EuclideanSpace ℝ (Fin d)),
          ε ^ 2 + ε * √(empSetProb S C) < P.real C - empSetProb S C) ∨
        (∃ C ∈ allClosedBalls (EuclideanSpace ℝ (Fin d)),
          ε ^ 2 + ε * √(P.real C) < empSetProb S C - P.real C)} ≤
      4 * (2 * (n : ℝ)) ^ (d + 1) * Real.exp (-(n : ℝ) * ε ^ 2 / 4) := by
  have hbase :=
    measureReal_relative_allClosedBalls_gt_le P hn (hasVCDimLe_allClosedBalls_euclidean d) hε h5
  have hsum_le : ∑ j ∈ Finset.range (d + 1 + 1), ((2 * n).choose j : ℝ) ≤
      (2 * (n : ℝ)) ^ (d + 1) := by
    exact_mod_cast sum_choose_le_pow (by omega : 2 ≤ 2 * n) (by omega : 2 ≤ d + 1)
  exact hbase.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (Real.exp_pos _).le)

end RelativeVCForBalls

/-! ### 4. Planar (`d = 2`) Exact VC-Dimension and Relative-VC Witness -/

section Witnesses

/-- `[Nontrivial]` planar (`d = 2`) exact VC-dimension and relative-VC concentration witness:
1. `allClosedBalls (EuclideanSpace ℝ (Fin 2))` fails `HasVCDimLe _ 2` and satisfies
   `HasVCDimLe _ 3`.
2. For `n = 600` and `ε = 1 / 2` under any probability measure `P` on `ℝ²`, the relative-VC bad
   event probability is strictly bounded above by $4 (2n)^3 e^{-n \varepsilon^2 / 4} < 1$. -/
theorem exists_nontrivial_euclidean_ball_vc_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ¬ HasVCDimLe (allClosedBalls (EuclideanSpace ℝ (Fin 2))) 2 ∧
      HasVCDimLe (allClosedBalls (EuclideanSpace ℝ (Fin 2))) 3 ∧
      ∀ (P : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure P],
        (Measure.pi fun _ : Fin 600 ↦ P).real {S : Fin 600 → EuclideanSpace ℝ (Fin 2) |
          (∃ C ∈ allClosedBalls (EuclideanSpace ℝ (Fin 2)),
            (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) * √(empSetProb S C) < P.real C - empSetProb S C) ∨
          (∃ C ∈ allClosedBalls (EuclideanSpace ℝ (Fin 2)),
            (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) * √(P.real C) < empSetProb S C - P.real C)} ≤
          4 * (2 * (600 : ℝ)) ^ (2 + 1) * Real.exp (-(600 : ℝ) * (1 / 2 : ℝ) ^ 2 / 4) ∧
        4 * (2 * (600 : ℝ)) ^ (2 + 1) * Real.exp (-(600 : ℝ) * (1 / 2 : ℝ) ^ 2 / 4) < 1 := by
  refine ⟨inferInstance, not_hasVCDimLe_allClosedBalls_euclidean 2,
    hasVCDimLe_allClosedBalls_euclidean 2, fun P _ ↦ ⟨?_, ?_⟩⟩
  · exact measureReal_relative_allClosedBalls_euclidean_gt_le (by omega) (by omega) P
      (by norm_num) (by norm_num)
  · have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp_gt : (2 : ℝ) ^ (37 : ℕ) < Real.exp ((37 : ℕ) : ℝ) :=
      (pow_lt_pow_left₀ he2 zero_le_two (by norm_num)).trans_eq
        (by rw [← exp_natCast_mul, mul_one])
    have hinv_lt := inv_strictAnti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (37 : ℕ)) hexp_gt
    have hexp_le : Real.exp (-(600 : ℝ) * (1 / 2 : ℝ) ^ 2 / 4) ≤ (Real.exp ((37 : ℕ) : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by norm_num)
    have hcoeff : 4 * (2 * (600 : ℝ)) ^ (2 + 1) = 6912000000 := by norm_num
    have hnum : (6912000000 : ℝ) * ((2 : ℝ) ^ (37 : ℕ))⁻¹ < 1 := by norm_num
    nlinarith [hcoeff, hinv_lt, hexp_le, hnum]

end Witnesses

end ProbabilityTheory
