module

public import PaperLib.Order.Dimension.Containment.Defs

import PaperLib.Order.Dimension.Containment.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Euclidean Dual Obstruction Certificates for Sphere Orders

This module develops general SDP-dual vector obstructions, perturbation stability, and radius-
transformation invariances for closed-ball inclusion representations
(`PaperLib.Order.IsInclusionRep`) in finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin k)`
(`1 ≤ k`), together with parameterized 10-point dual certificates on the canonical 10-element
subposet `PaperLib.Order.Pts10` of `Fin 3 × Fin 3 × Fin 2`, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Order.pts10Set`, `PaperLib.Order.Pts10`, `PaperLib.Order.pts10OrderEmbedding`,
  `PaperLib.Order.pts10Pivot`: canonical 10-element two-layer subposet of `Fin 3 × Fin 3 × Fin 2`
  and its minimal upper-layer pivot `(2, 0, 1)`.

## Main results

- `PaperLib.Order.not_inclusionRep_closedBall_of_dual`: general Euclidean dual vector obstruction
  for finite posets embedded in a closed-ball representation.
- `PaperLib.Order.not_inclusionRep_closedBall_of_perturbed_dual`: general dual-certificate
  perturbation criterion parameterized by coefficient bounds, perturbation tolerance, pivot
  determinant lower bound, and comparable/incomparable inner-product margins.
- `PaperLib.Order.isInclusionRep_closedBall_sub`: invariance of closed-ball inclusion
  representations under constant radius shifts.
- `PaperLib.Order.isInclusionRep_closedBall_orderDual`: order-dual invariance of closed-ball
  inclusion representations under radius reflection `r ↦ Rmax - r`.
- `PaperLib.Order.not_inclusionRep_pts10_of_flat`: parameterized 10-point dual obstruction ruling
  out flat upper-layer radius regimes on `PaperLib.Order.Pts10`.
- `PaperLib.Order.not_inclusionRep_pts10_of_separated`: parameterized 10-point dual obstruction
  ruling out separated upper-layer radius regimes on `PaperLib.Order.Pts10`.

## References

* S. Felsner, P. C. Fishburn, and W. T. Trotter, *Finite three dimensional partial orders which are
  not sphere orders*, Discrete Mathematics **201** (1999), no. 1–3, 101–132,
  doi:10.1016/S0012-365X(98)00314-8.
* Kira Adaricheva, Arav Agarwal, Na'ama Nevo, *Representation of convex geometries of convex
  dimension 3 by spheres*, arXiv:2308.07384 (2023) (source licensed under CC BY 4.0).
-/

public section

open Function Metric Set Order

namespace PaperLib.Order

/-! ### 1. Euclidean Dual Witness Criterion, Perturbation, and Radius Transformations -/

section DualCriterion

private lemma sum_dotProduct_sq_sub_eq {m d : ℕ} (v : Fin m → Fin d → ℝ)
    (hv0 : ∀ s : Fin d, ∑ i : Fin m, v i s = 0) (f : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, (∑ s : Fin d, v i s * v j s) * (f i - f j) ^ 2 =
      -2 * ∑ s : Fin d, (∑ i : Fin m, f i * v i s) ^ 2 := by
  have h1 : ∀ s : Fin d,
      ∑ i : Fin m, ∑ j : Fin m, v i s * v j s * (f i - f j) ^ 2 =
        -2 * (∑ i : Fin m, f i * v i s) ^ 2 := by
    intro s
    have hsplit : ∀ i j : Fin m, v i s * v j s * (f i - f j) ^ 2 =
        (f i ^ 2 * v i s) * v j s + v i s * (f j ^ 2 * v j s) -
          2 * ((f i * v i s) * (f j * v j s)) := fun i j ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hv0 s, mul_zero, zero_mul, add_zero, zero_sub]
    ring
  calc
    ∑ i : Fin m, ∑ j : Fin m, (∑ s : Fin d, v i s * v j s) * (f i - f j) ^ 2
        = ∑ i : Fin m, ∑ j : Fin m, ∑ s : Fin d, v i s * v j s * (f i - f j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
    _ = ∑ i : Fin m, ∑ s : Fin d, ∑ j : Fin m, v i s * v j s * (f i - f j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ s : Fin d, ∑ i : Fin m, ∑ j : Fin m, v i s * v j s * (f i - f j) ^ 2 :=
          Finset.sum_comm
    _ = ∑ s : Fin d, (-2 * (∑ i : Fin m, f i * v i s) ^ 2) := by
          refine Finset.sum_congr rfl fun s _ ↦ h1 s
    _ = -2 * ∑ s : Fin d, (∑ i : Fin m, f i * v i s) ^ 2 := by
          rw [← Finset.mul_sum]

private lemma sq_sub_lt_dist_sq_of_incomp {k : ℕ} (hk : 1 ≤ k) {P : Type*} [Preorder P]
    {c : P → EuclideanSpace ℝ (Fin k)} {r : P → ℝ} (hrpos : ∀ x, 0 ≤ r x)
    (hrep : IsInclusionRep (fun x ↦ closedBall (c x) (r x))) {a b : P}
    (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) :
    (r a - r b) ^ 2 < dist (c a) (c b) ^ 2 := by
  have hn1 : ¬ closedBall (c a) (r a) ⊆ closedBall (c b) (r b) :=
    fun h ↦ hab (hrep.le_of_subset h)
  have hn2 : ¬ closedBall (c b) (r b) ⊆ closedBall (c a) (r a) :=
    fun h ↦ hba (hrep.le_of_subset h)
  rw [PaperLib.EuclideanSpace.closedBall_subset_closedBall_iff hk (hrpos a), not_le] at hn1
  rw [PaperLib.EuclideanSpace.closedBall_subset_closedBall_iff hk (hrpos b), not_le,
    dist_comm] at hn2
  nlinarith [dist_nonneg (x := c a) (y := c b)]

/-- **Euclidean Dual Obstruction Criterion**: a closed-ball inclusion representation `(c, r)` of a
partial order `P` in `EuclideanSpace ℝ (Fin k)` (`1 ≤ k`) cannot support a family of dual vectors
`v : Fin m → Fin d → ℝ` satisfying `∑ i, v i s = 0`, `∑ i, r (x i) * v i s = 0`, nonpositive inner
products on comparable pairs `x i < x j`, and strictly positive inner products on incomparable pairs
`x i ∥ x j` (provided at least one incomparable pair exists). -/
theorem not_inclusionRep_closedBall_of_dual {k m d : ℕ} (hk : 1 ≤ k) {P : Type*} [PartialOrder P]
    {c : P → EuclideanSpace ℝ (Fin k)} {r : P → ℝ} (hrpos : ∀ x, 0 ≤ r x)
    (hrep : IsInclusionRep (fun x ↦ closedBall (c x) (r x))) (x : Fin m → P)
    (v : Fin m → Fin d → ℝ) (hv0 : ∀ s, ∑ i, v i s = 0)
    (hvR : ∀ s, ∑ i, r (x i) * v i s = 0)
    (hC : ∀ i j, x i < x j → ∑ s, v i s * v j s ≤ 0)
    (hI : ∀ i j, ¬ x i ≤ x j → ¬ x j ≤ x i → 0 < ∑ s, v i s * v j s)
    (hexI : ∃ i j, ¬ x i ≤ x j ∧ ¬ x j ≤ x i) : False := by
  have hdist_sq : ∀ p q : P,
      dist (c p) (c q) ^ 2 = ∑ t : Fin k, ((c p).ofLp t - (c q).ofLp t) ^ 2 := by
    intro p q
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Real.dist_eq, sq_abs]
  have hdist_le :
      ∑ i : Fin m, ∑ j : Fin m, (∑ s, v i s * v j s) * dist (c (x i)) (c (x j)) ^ 2 ≤ 0 := by
    have hrew :
        (∑ i : Fin m, ∑ j : Fin m,
          (∑ s, v i s * v j s) * dist (c (x i)) (c (x j)) ^ 2) =
          ∑ t : Fin k, ∑ i : Fin m, ∑ j : Fin m,
            (∑ s, v i s * v j s) * ((c (x i)).ofLp t - (c (x j)).ofLp t) ^ 2 := by
      calc
        ∑ i : Fin m, ∑ j : Fin m, (∑ s, v i s * v j s) * dist (c (x i)) (c (x j)) ^ 2
            = ∑ i : Fin m, ∑ j : Fin m, ∑ t : Fin k,
                (∑ s, v i s * v j s) * ((c (x i)).ofLp t - (c (x j)).ofLp t) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hdist_sq, Finset.mul_sum]
        _ = ∑ i : Fin m, ∑ t : Fin k, ∑ j : Fin m,
              (∑ s, v i s * v j s) * ((c (x i)).ofLp t - (c (x j)).ofLp t) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ t : Fin k, ∑ i : Fin m, ∑ j : Fin m,
              (∑ s, v i s * v j s) * ((c (x i)).ofLp t - (c (x j)).ofLp t) ^ 2 :=
              Finset.sum_comm
    rw [hrew]
    refine Finset.sum_nonpos fun t _ ↦ ?_
    rw [sum_dotProduct_sq_sub_eq v hv0]
    have hsq : 0 ≤ ∑ s : Fin d, (∑ i : Fin m, (c (x i)).ofLp t * v i s) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hrad_eq :
      ∑ i : Fin m, ∑ j : Fin m, (∑ s, v i s * v j s) * (r (x i) - r (x j)) ^ 2 = 0 := by
    rw [sum_dotProduct_sq_sub_eq v hv0 (fun i ↦ r (x i))]
    simp [hvR]
  have hdiff_le :
      ∑ i : Fin m, ∑ j : Fin m,
        (∑ s, v i s * v j s) * (dist (c (x i)) (c (x j)) ^ 2 - (r (x i) - r (x j)) ^ 2) ≤ 0 := by
    have hrew :
        (∑ i : Fin m, ∑ j : Fin m,
          (∑ s, v i s * v j s) * (dist (c (x i)) (c (x j)) ^ 2 - (r (x i) - r (x j)) ^ 2)) =
          (∑ i : Fin m, ∑ j : Fin m,
            (∑ s, v i s * v j s) * dist (c (x i)) (c (x j)) ^ 2) -
            (∑ i : Fin m, ∑ j : Fin m,
              (∑ s, v i s * v j s) * (r (x i) - r (x j)) ^ 2) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hrew, hrad_eq, sub_zero]
    exact hdist_le
  have hterm_nonneg : ∀ i j : Fin m,
      0 ≤ (∑ s, v i s * v j s) * (dist (c (x i)) (c (x j)) ^ 2 - (r (x i) - r (x j)) ^ 2) := by
    intro i j
    by_cases hij : x i ≤ x j
    · by_cases heq : x i = x j
      · simp [heq]
      · have hlt : x i < x j := lt_of_le_of_ne hij heq
        have hsub : closedBall (c (x i)) (r (x i)) ⊆ closedBall (c (x j)) (r (x j)) :=
          hrep.subset_of_le hij
        rw [PaperLib.EuclideanSpace.closedBall_subset_closedBall_iff hk (hrpos (x i))] at hsub
        have hsq : dist (c (x i)) (c (x j)) ^ 2 ≤ (r (x i) - r (x j)) ^ 2 := by
          nlinarith [dist_nonneg (x := c (x i)) (y := c (x j))]
        exact mul_nonneg_of_nonpos_of_nonpos (hC i j hlt) (sub_nonpos.mpr hsq)
    · by_cases hji : x j ≤ x i
      · have hlt : x j < x i := lt_of_le_of_ne hji fun h ↦ hij (le_of_eq h.symm)
        have hsub : closedBall (c (x j)) (r (x j)) ⊆ closedBall (c (x i)) (r (x i)) :=
          hrep.subset_of_le hji
        rw [PaperLib.EuclideanSpace.closedBall_subset_closedBall_iff hk (hrpos (x j))] at hsub
        have hsq : dist (c (x i)) (c (x j)) ^ 2 ≤ (r (x i) - r (x j)) ^ 2 := by
          rw [dist_comm]
          nlinarith [dist_nonneg (x := c (x j)) (y := c (x i))]
        have hdot : ∑ s, v i s * v j s ≤ 0 := by
          simpa [mul_comm] using hC j i hlt
        exact mul_nonneg_of_nonpos_of_nonpos hdot (sub_nonpos.mpr hsq)
      · have hsq := sq_sub_lt_dist_sq_of_incomp hk hrpos hrep hij hji
        exact mul_nonneg (hI i j hij hji).le (sub_nonneg.mpr hsq.le)
  obtain ⟨i₀, j₀, hij₀, hji₀⟩ := hexI
  have hpos_pair : 0 < (∑ s, v i₀ s * v j₀ s) *
      (dist (c (x i₀)) (c (x j₀)) ^ 2 - (r (x i₀) - r (x j₀)) ^ 2) :=
    mul_pos (hI i₀ j₀ hij₀ hji₀)
      (sub_pos.mpr (sq_sub_lt_dist_sq_of_incomp hk hrpos hrep hij₀ hji₀))
  have hsum_pos : 0 < ∑ i : Fin m, ∑ j : Fin m,
      (∑ s, v i s * v j s) * (dist (c (x i)) (c (x j)) ^ 2 - (r (x i) - r (x j)) ^ 2) := by
    refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nonneg i j)
      ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ hterm_nonneg i₀ j)
        ⟨j₀, Finset.mem_univ j₀, hpos_pair⟩⟩
  linarith

private lemma exists_perturbed_dualVectors {m d : ℕ}
    (w : Fin m → Fin d → ℝ) (a₁ a₂ a₁Ref a₂Ref : Fin m → ℝ)
    {M ε B δ₀ η : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hδ₀ : 0 < δ₀)
    (hw_bound : ∀ i s, |w i s| ≤ M)
    (hw_sum1 : ∀ s, ∑ i, a₁Ref i * w i s = 0)
    (hw_sum2 : ∀ s, ∑ i, a₂Ref i * w i s = 0)
    (ha₁_diff : ∀ i, |a₁ i - a₁Ref i| ≤ ε)
    (ha₂_diff : ∀ i, |a₂ i - a₂Ref i| ≤ ε)
    (i₀ i₁ : Fin m) (hi_ne : i₀ ≠ i₁)
    (hB₁₀ : |a₁ i₀| ≤ B) (hB₁₁ : |a₁ i₁| ≤ B)
    (hB₂₀ : |a₂ i₀| ≤ B) (hB₂₁ : |a₂ i₁| ≤ B)
    (hdet : δ₀ ≤ |a₁ i₀ * a₂ i₁ - a₁ i₁ * a₂ i₀|)
    (hη : 2 * B * (m : ℝ) * M * ε ≤ η * δ₀) :
    ∃ wTilde : Fin m → Fin d → ℝ,
      (∀ s, ∑ i, a₁ i * wTilde i s = 0) ∧
      (∀ s, ∑ i, a₂ i * wTilde i s = 0) ∧
      (∀ i j, |∑ s, wTilde i s * wTilde j s - ∑ s, w i s * w j s| ≤
        (d : ℝ) * (2 * M * η + η ^ 2)) := by
  have hη0 : 0 ≤ η := by
    have hnonneg : 0 ≤ 2 * B * (m : ℝ) * M * ε := by positivity
    exact nonneg_of_mul_nonneg_left (hnonneg.trans hη) hδ₀
  let S₁ : Fin d → ℝ := fun s ↦ ∑ i : Fin m, a₁ i * w i s
  let S₂ : Fin d → ℝ := fun s ↦ ∑ i : Fin m, a₂ i * w i s
  have hS₁ : ∀ s, |S₁ s| ≤ (m : ℝ) * M * ε := by
    intro s
    have hsub : S₁ s = ∑ i : Fin m, (a₁ i - a₁Ref i) * w i s := by
      dsimp only [S₁]
      simp_rw [sub_mul, Finset.sum_sub_distrib, hw_sum1 s, sub_zero]
    rw [hsub]
    calc
      |∑ i : Fin m, (a₁ i - a₁Ref i) * w i s|
          ≤ ∑ i : Fin m, |(a₁ i - a₁Ref i) * w i s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, ε * M := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (ha₁_diff i) (hw_bound i s) (abs_nonneg _) hε
      _ = (m : ℝ) * M * ε := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hS₂ : ∀ s, |S₂ s| ≤ (m : ℝ) * M * ε := by
    intro s
    have hsub : S₂ s = ∑ i : Fin m, (a₂ i - a₂Ref i) * w i s := by
      dsimp only [S₂]
      simp_rw [sub_mul, Finset.sum_sub_distrib, hw_sum2 s, sub_zero]
    rw [hsub]
    calc
      |∑ i : Fin m, (a₂ i - a₂Ref i) * w i s|
          ≤ ∑ i : Fin m, |(a₂ i - a₂Ref i) * w i s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, ε * M := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (ha₂_diff i) (hw_bound i s) (abs_nonneg _) hε
      _ = (m : ℝ) * M * ε := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  let det : ℝ := a₁ i₀ * a₂ i₁ - a₁ i₁ * a₂ i₀
  have hdet_pos : 0 < |det| := hδ₀.trans_le hdet
  have hdet_ne : det ≠ 0 := abs_pos.mp hdet_pos
  let delta0 : Fin d → ℝ := fun s ↦ (-a₂ i₁ * S₁ s + a₁ i₁ * S₂ s) / det
  let delta1 : Fin d → ℝ := fun s ↦ (a₂ i₀ * S₁ s - a₁ i₀ * S₂ s) / det
  let delta : Fin m → Fin d → ℝ := fun i s ↦
    if i = i₀ then delta0 s else if i = i₁ then delta1 s else 0
  have hdelta0 : ∀ s, |delta0 s| ≤ η := by
    intro s
    have hnum : |-a₂ i₁ * S₁ s + a₁ i₁ * S₂ s| ≤ 2 * B * (m : ℝ) * M * ε := by
      calc
        |-a₂ i₁ * S₁ s + a₁ i₁ * S₂ s|
            ≤ |-a₂ i₁ * S₁ s| + |a₁ i₁ * S₂ s| := abs_add_le _ _
        _ = |a₂ i₁| * |S₁ s| + |a₁ i₁| * |S₂ s| := by rw [abs_mul, abs_neg, abs_mul]
        _ ≤ B * ((m : ℝ) * M * ε) + B * ((m : ℝ) * M * ε) := add_le_add
            (mul_le_mul hB₂₁ (hS₁ s) (abs_nonneg _) hB)
            (mul_le_mul hB₁₁ (hS₂ s) (abs_nonneg _) hB)
        _ = 2 * B * (m : ℝ) * M * ε := by ring
    dsimp only [delta0]
    rw [abs_div, div_le_iff₀ hdet_pos]
    exact hnum.trans (hη.trans (mul_le_mul_of_nonneg_left hdet hη0))
  have hdelta1 : ∀ s, |delta1 s| ≤ η := by
    intro s
    have hnum : |a₂ i₀ * S₁ s - a₁ i₀ * S₂ s| ≤ 2 * B * (m : ℝ) * M * ε := by
      calc
        |a₂ i₀ * S₁ s - a₁ i₀ * S₂ s|
            ≤ |a₂ i₀ * S₁ s| + |a₁ i₀ * S₂ s| := abs_sub _ _
        _ = |a₂ i₀| * |S₁ s| + |a₁ i₀| * |S₂ s| := by rw [abs_mul, abs_mul]
        _ ≤ B * ((m : ℝ) * M * ε) + B * ((m : ℝ) * M * ε) := add_le_add
            (mul_le_mul hB₂₀ (hS₁ s) (abs_nonneg _) hB)
            (mul_le_mul hB₁₀ (hS₂ s) (abs_nonneg _) hB)
        _ = 2 * B * (m : ℝ) * M * ε := by ring
    dsimp only [delta1]
    rw [abs_div, div_le_iff₀ hdet_pos]
    exact hnum.trans (hη.trans (mul_le_mul_of_nonneg_left hdet hη0))
  have hdelta : ∀ i s, |delta i s| ≤ η := by
    intro i s
    dsimp only [delta]
    split_ifs
    · exact hdelta0 s
    · exact hdelta1 s
    · rw [abs_zero]; exact hη0
  let wTilde : Fin m → Fin d → ℝ := fun i s ↦ w i s + delta i s
  have hsum_delta : ∀ (g : Fin m → ℝ) (s : Fin d),
      ∑ i : Fin m, g i * delta i s = g i₀ * delta0 s + g i₁ * delta1 s := by
    intro g s
    have hsplit : ∀ i : Fin m, g i * delta i s =
        (if i = i₀ then g i₀ * delta0 s else 0) +
        (if i = i₁ then g i₁ * delta1 s else 0) := by
      intro i
      by_cases hi0 : i = i₀
      · subst hi0; simp [delta, hi_ne]
      · by_cases hi1 : i = i₁
        · subst hi1; simp [delta, hi0]
        · simp [delta, hi0, hi1]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
  refine ⟨wTilde, ?_, ?_, ?_⟩
  · intro s
    have hrew : ∑ i : Fin m, a₁ i * wTilde i s =
        S₁ s + ∑ i : Fin m, a₁ i * delta i s := by
      dsimp only [wTilde, S₁]
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hrew, hsum_delta]
    dsimp only [delta0, delta1]
    field_simp [hdet_ne]
    dsimp only [det]
    ring
  · intro s
    have hrew : ∑ i : Fin m, a₂ i * wTilde i s =
        S₂ s + ∑ i : Fin m, a₂ i * delta i s := by
      dsimp only [wTilde, S₂]
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hrew, hsum_delta]
    dsimp only [delta0, delta1]
    field_simp [hdet_ne]
    dsimp only [det]
    ring
  · intro i j
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ s : Fin d, (wTilde i s * wTilde j s - w i s * w j s)|
          ≤ ∑ s : Fin d, |wTilde i s * wTilde j s - w i s * w j s| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : Fin d, (2 * M * η + η ^ 2) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have heq : wTilde i s * wTilde j s - w i s * w j s =
              w i s * delta j s + delta i s * w j s + delta i s * delta j s := by
            dsimp only [wTilde]; ring
          rw [heq]
          have h1 : |w i s * delta j s| ≤ M * η := by
            rw [abs_mul]; exact mul_le_mul (hw_bound i s) (hdelta j s) (abs_nonneg _) hM
          have h2 : |delta i s * w j s| ≤ η * M := by
            rw [abs_mul]; exact mul_le_mul (hdelta i s) (hw_bound j s) (abs_nonneg _) hη0
          have h3 : |delta i s * delta j s| ≤ η * η := by
            rw [abs_mul]; exact mul_le_mul (hdelta i s) (hdelta j s) (abs_nonneg _) hη0
          have h4 : |w i s * delta j s + delta i s * w j s + delta i s * delta j s| ≤
              |w i s * delta j s| + |delta i s * w j s| + |delta i s * delta j s| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          linarith only [h1, h2, h3, h4]
      _ = (d : ℝ) * (2 * M * η + η ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Perturbed Euclidean Dual Obstruction Criterion**: a closed-ball inclusion representation
`(c, r)` of a partial order `P` in `EuclideanSpace ℝ (Fin k)` (`1 ≤ k`) cannot support a family
of reference dual vectors `w : Fin m → Fin d → ℝ` (bounded entrywise by `M`) orthogonal to
reference weights `a₁Ref, a₂Ref : Fin m → ℝ`, whenever positive rescaling weights `a₁` and
radius-linked weights `a₂` (`a₂ i * R₀ = a₁ i * r (x i)`) lie within tolerance `ε` of
`a₁Ref, a₂Ref`, two pivot indices `i₀ ≠ i₁` satisfy `|a₁ i₀|, |a₁ i₁|, |a₂ i₀|, |a₂ i₁| ≤ B`
and `δ₀ ≤ |a₁ i₀ * a₂ i₁ - a₁ i₁ * a₂ i₀|` (`δ₀ > 0`), and the inner-product perturbation bound
`(d : ℝ) * (2 * M * η + η ^ 2)` (with `2 * B * (m : ℝ) * M * ε ≤ η * δ₀`) is at most the
comparable margin `μC` and strictly below the incomparable margin `μI`. -/
theorem not_inclusionRep_closedBall_of_perturbed_dual {k m d : ℕ} (hk : 1 ≤ k)
    {P : Type*} [PartialOrder P]
    {c : P → EuclideanSpace ℝ (Fin k)} {r : P → ℝ} (hrpos : ∀ p, 0 ≤ r p)
    (hrep : IsInclusionRep (fun p ↦ closedBall (c p) (r p))) (x : Fin m → P)
    (w : Fin m → Fin d → ℝ) (a₁ a₂ a₁Ref a₂Ref : Fin m → ℝ)
    {M ε B δ₀ η μC μI : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hδ₀ : 0 < δ₀)
    (hw_bound : ∀ i s, |w i s| ≤ M)
    (hw_sum1 : ∀ s, ∑ i, a₁Ref i * w i s = 0)
    (hw_sum2 : ∀ s, ∑ i, a₂Ref i * w i s = 0)
    (ha₁_pos : ∀ i, 0 < a₁ i)
    (R₀ : ℝ) (ha₂_rel : ∀ i, a₂ i * R₀ = a₁ i * r (x i))
    (ha₁_diff : ∀ i, |a₁ i - a₁Ref i| ≤ ε)
    (ha₂_diff : ∀ i, |a₂ i - a₂Ref i| ≤ ε)
    (i₀ i₁ : Fin m) (hi_ne : i₀ ≠ i₁)
    (hB₁₀ : |a₁ i₀| ≤ B) (hB₁₁ : |a₁ i₁| ≤ B)
    (hB₂₀ : |a₂ i₀| ≤ B) (hB₂₁ : |a₂ i₁| ≤ B)
    (hdet : δ₀ ≤ |a₁ i₀ * a₂ i₁ - a₁ i₁ * a₂ i₀|)
    (hη : 2 * B * (m : ℝ) * M * ε ≤ η * δ₀)
    (hC : ∀ i j, x i < x j → ∑ s, w i s * w j s ≤ -μC)
    (hI : ∀ i j, ¬ x i ≤ x j → ¬ x j ≤ x i → μI ≤ ∑ s, w i s * w j s)
    (hexI : ∃ i j, ¬ x i ≤ x j ∧ ¬ x j ≤ x i)
    (hmarginC : (d : ℝ) * (2 * M * η + η ^ 2) ≤ μC)
    (hmarginI : (d : ℝ) * (2 * M * η + η ^ 2) < μI) : False := by
  obtain ⟨wTilde, hwT1, hwT2, hdiff⟩ := exists_perturbed_dualVectors w a₁ a₂ a₁Ref a₂Ref
    hM hε hB hδ₀ hw_bound hw_sum1 hw_sum2 ha₁_diff ha₂_diff i₀ i₁ hi_ne hB₁₀ hB₁₁ hB₂₀ hB₂₁
    hdet hη
  let v : Fin m → Fin d → ℝ := fun i s ↦ a₁ i * wTilde i s
  have hv0 : ∀ s, ∑ i, v i s = 0 := hwT1
  have hvR : ∀ s, ∑ i, r (x i) * v i s = 0 := by
    intro s
    have heq : (∑ i, r (x i) * v i s) = R₀ * ∑ i, a₂ i * wTilde i s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [v]
      calc
        r (x i) * (a₁ i * wTilde i s) = (a₁ i * r (x i)) * wTilde i s := by ring
        _ = (a₂ i * R₀) * wTilde i s := by rw [ha₂_rel i]
        _ = R₀ * (a₂ i * wTilde i s) := by ring
    rw [heq, hwT2 s, mul_zero]
  have hdot_eq : ∀ i j, ∑ s, v i s * v j s = (a₁ i * a₁ j) * ∑ s, wTilde i s * wTilde j s := by
    intro i j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [v]; ring
  have hv_C : ∀ i j, x i < x j → ∑ s, v i s * v j s ≤ 0 := by
    intro i j hij
    rw [hdot_eq]
    refine mul_nonpos_of_nonneg_of_nonpos (mul_pos (ha₁_pos i) (ha₁_pos j)).le ?_
    have hd := (abs_le.mp (hdiff i j)).2
    linarith [hC i j hij]
  have hv_I : ∀ i j, ¬ x i ≤ x j → ¬ x j ≤ x i → 0 < ∑ s, v i s * v j s := by
    intro i j hij hji
    rw [hdot_eq]
    refine mul_pos (mul_pos (ha₁_pos i) (ha₁_pos j)) ?_
    have hd := (abs_le.mp (hdiff i j)).1
    linarith [hI i j hij hji]
  exact not_inclusionRep_closedBall_of_dual hk hrpos hrep x v hv0 hvR hv_C hv_I hexI

/-- Shifting all radii by a constant `c₀` preserves closed-ball inclusion representations
provided `c₀ ≤ r x` for all `x : P`. -/
theorem isInclusionRep_closedBall_sub {k : ℕ} (hk : 1 ≤ k) {P : Type*} [LE P]
    {c : P → EuclideanSpace ℝ (Fin k)} {r : P → ℝ}
    (hr0 : ∀ x, 0 ≤ r x)
    (hrep : IsInclusionRep (fun x ↦ closedBall (c x) (r x)))
    (c₀ : ℝ) (hc₀ : ∀ x : P, c₀ ≤ r x) :
    IsInclusionRep (fun x ↦ closedBall (c x) (r x - c₀)) := by
  intro x y
  rw [PaperLib.EuclideanSpace.closedBall_subset_closedBall_iff hk (sub_nonneg.mpr (hc₀ x)),
    hrep.le_iff_subset, PaperLib.EuclideanSpace.closedBall_subset_closedBall_iff hk (hr0 x)]
  constructor <;> intro h <;> linarith

/-- Reflecting radii via `x ↦ Rmax - r (OrderDual.ofDual x)` turns a closed-ball inclusion
representation of `P` with `0 ≤ r x ≤ Rmax` into a closed-ball inclusion representation of the
order dual `Pᵒᵈ`. -/
theorem isInclusionRep_closedBall_orderDual {k : ℕ} (hk : 1 ≤ k) {P : Type*} [LE P]
    {c : P → EuclideanSpace ℝ (Fin k)} {r : P → ℝ}
    (hr0 : ∀ x, 0 ≤ r x)
    (hrep : IsInclusionRep (fun x ↦ closedBall (c x) (r x)))
    (Rmax : ℝ) (hRmax : ∀ x, r x ≤ Rmax) :
    IsInclusionRep (fun x : Pᵒᵈ ↦
      closedBall (c (OrderDual.ofDual x)) (Rmax - r (OrderDual.ofDual x))) := by
  intro x y
  have hdual : x ≤ y ↔ OrderDual.ofDual y ≤ OrderDual.ofDual x := Iff.rfl
  rw [PaperLib.EuclideanSpace.closedBall_subset_closedBall_iff hk
      (sub_nonneg.mpr (hRmax (OrderDual.ofDual x))),
    hdual, hrep.le_iff_subset,
    PaperLib.EuclideanSpace.closedBall_subset_closedBall_iff hk (hr0 (OrderDual.ofDual y)),
    dist_comm]
  constructor <;> intro h <;> linarith

end DualCriterion

/-! ### 2. Canonical 10-Point Subposet and Perturbed Dual Certificates -/

section TenPointDual

/-- Canonical 10-element witness subset of `Fin 3 × Fin 3 × Fin 2` spanning two layers
`k = 0` (`1 ≤ i + j ≤ 2`) and `k = 1` (`2 ≤ i + j ≤ 3`). -/
@[expose]
def pts10Set : Finset (Fin 3 × Fin 3 × Fin 2) :=
  { (0, 1, 0), (0, 2, 0), (1, 0, 0), (1, 1, 0), (2, 0, 0),
    (0, 2, 1), (1, 1, 1), (1, 2, 1), (2, 0, 1), (2, 1, 1) }

/-- The canonical 10-point subposet of `Fin 3 × Fin 3 × Fin 2` spanning layers `k = 0`
(`1 ≤ i + j ≤ 2`) and `k = 1` (`2 ≤ i + j ≤ 3`), equipped with the induced product partial
order. -/
@[ext]
structure Pts10 : Type where
  /-- First grid coordinate `i ∈ Fin 3`. -/
  fst : Fin 3
  /-- Second grid coordinate `j ∈ Fin 3`. -/
  snd : Fin 3
  /-- Layer coordinate `k ∈ Fin 2`. -/
  layer : Fin 2
  /-- Membership in the 10-element configuration `PaperLib.Order.pts10Set`. -/
  mem : (fst, snd, layer) ∈ pts10Set

/-- Decidability of equality on `PaperLib.Order.Pts10`. -/
instance instDecidableEqPts10 (p q : Pts10) : Decidable (p = q) :=
  if h : p.fst = q.fst ∧ p.snd = q.snd ∧ p.layer = q.layer then
    isTrue (Pts10.ext h.1 h.2.1 h.2.2)
  else
    isFalse fun heq ↦ h (heq ▸ ⟨rfl, rfl, rfl⟩)

/-- Induced coordinatewise partial order on `PaperLib.Order.Pts10`. -/
instance instPartialOrderPts10 : PartialOrder Pts10 :=
  PartialOrder.lift (fun p : Pts10 ↦ (p.fst, p.snd, p.layer)) fun a b h ↦ by
    rcases a with ⟨a₁, a₂, a₃, _⟩
    rcases b with ⟨b₁, b₂, b₃, _⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl

/-- Decidability of `(· ≤ ·)` on `PaperLib.Order.Pts10`. -/
instance instDecidableLEPts10 (p q : Pts10) : Decidable (p ≤ q) :=
  inferInstanceAs (Decidable ((p.fst, p.snd, p.layer) ≤ (q.fst, q.snd, q.layer)))

/-- Finiteness of `PaperLib.Order.Pts10`. -/
instance instFintypePts10 : Fintype Pts10 :=
  Fintype.ofEquiv {p : Fin 3 × Fin 3 × Fin 2 // p ∈ pts10Set}
    { toFun := fun p ↦ ⟨p.val.1, p.val.2.1, p.val.2.2, p.property⟩
      invFun := fun p ↦ ⟨(p.fst, p.snd, p.layer), p.mem⟩
      left_inv := fun p ↦ by rcases p with ⟨⟨_, _, _⟩, _⟩; rfl
      right_inv := fun p ↦ by rcases p with ⟨_, _, _, _⟩; rfl }

/-- Canonical order embedding of `PaperLib.Order.Pts10` into `Fin 3 × Fin 3 × Fin 2`. -/
@[expose]
def pts10OrderEmbedding : Pts10 ↪o Fin 3 × Fin 3 × Fin 2 where
  toFun p := (p.fst, p.snd, p.layer)
  inj' a b h := by
    rcases a with ⟨a₁, a₂, a₃, _⟩
    rcases b with ⟨b₁, b₂, b₃, _⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  map_rel_iff' := Iff.rfl

/-- Evaluation of `PaperLib.Order.pts10OrderEmbedding`. -/
@[simp]
theorem pts10OrderEmbedding_apply (p : Pts10) :
    pts10OrderEmbedding p = (p.fst, p.snd, p.layer) :=
  rfl

/-- The minimal element `(2, 0, 1)` of the upper layer (`k = 1`) in `PaperLib.Order.Pts10`. -/
@[expose]
def pts10Pivot : Pts10 := ⟨2, 0, 1, by decide⟩

/-- First coordinate of `PaperLib.Order.pts10Pivot`. -/
@[simp]
theorem pts10Pivot_fst : pts10Pivot.fst = 2 :=
  rfl

/-- Second coordinate of `PaperLib.Order.pts10Pivot`. -/
@[simp]
theorem pts10Pivot_snd : pts10Pivot.snd = 0 :=
  rfl

/-- Layer coordinate of `PaperLib.Order.pts10Pivot`. -/
@[simp]
theorem pts10Pivot_layer : pts10Pivot.layer = 1 :=
  rfl

private def pts10Vec : Fin 10 → Pts10 :=
  ![ ⟨0, 1, 0, by decide⟩, ⟨0, 2, 0, by decide⟩, ⟨1, 0, 0, by decide⟩,
     ⟨1, 1, 0, by decide⟩, ⟨2, 0, 0, by decide⟩,
     ⟨0, 2, 1, by decide⟩, ⟨1, 1, 1, by decide⟩, ⟨1, 2, 1, by decide⟩,
     ⟨2, 0, 1, by decide⟩, ⟨2, 1, 1, by decide⟩ ]

private def pts10Coords (x : Fin 10) : ℕ × ℕ × ℕ :=
  match x with
  | 0 => (0, 1, 0) | 1 => (0, 2, 0) | 2 => (1, 0, 0) | 3 => (1, 1, 0) | 4 => (2, 0, 0)
  | 5 => (0, 2, 1) | 6 => (1, 1, 1) | 7 => (1, 2, 1) | 8 => (2, 0, 1) | 9 => (2, 1, 1)

private def pts10LeBool (x y : Fin 10) : Bool :=
  let a := pts10Coords x
  let b := pts10Coords y
  decide (a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2)

private lemma pts10_c1 (x : Fin 10) : ((pts10Vec x).fst : ℕ) = (pts10Coords x).1 := by
  fin_cases x <;> rfl

private lemma pts10_c2 (x : Fin 10) : ((pts10Vec x).snd : ℕ) = (pts10Coords x).2.1 := by
  fin_cases x <;> rfl

private lemma pts10_c3 (x : Fin 10) : ((pts10Vec x).layer : ℕ) = (pts10Coords x).2.2 := by
  fin_cases x <;> rfl

private lemma pts10LeBool_iff (x y : Fin 10) :
    pts10LeBool x y = true ↔ pts10Vec x ≤ pts10Vec y := by
  have hrel : pts10Vec x ≤ pts10Vec y ↔
      ((pts10Vec x).fst : ℕ) ≤ (pts10Vec y).fst ∧
        ((pts10Vec x).snd : ℕ) ≤ (pts10Vec y).snd ∧
        ((pts10Vec x).layer : ℕ) ≤ (pts10Vec y).layer := Iff.rfl
  rw [hrel, pts10_c1 x, pts10_c1 y, pts10_c2 x, pts10_c2 y, pts10_c3 x, pts10_c3 y]
  exact decide_eq_true_iff

private def pts10LtBool (x y : Fin 10) : Bool :=
  pts10LeBool x y && !pts10LeBool y x

private def pts10IncompBool (x y : Fin 10) : Bool :=
  !pts10LeBool x y && !pts10LeBool y x

private lemma pts10LtBool_of_lt {x y : Fin 10} (h : pts10Vec x < pts10Vec y) :
    pts10LtBool x y = true := by
  rw [lt_iff_le_not_ge, ← pts10LeBool_iff, ← pts10LeBool_iff] at h
  simp [pts10LtBool, h.1, h.2]

private lemma pts10IncompBool_of_incomp {x y : Fin 10} (h1 : ¬ pts10Vec x ≤ pts10Vec y)
    (h2 : ¬ pts10Vec y ≤ pts10Vec x) : pts10IncompBool x y = true := by
  rw [← pts10LeBool_iff] at h1 h2
  simp [pts10IncompBool, h1, h2]

private lemma pts10Vec_lo_k : ∀ x : Fin 10, (x : ℕ) < 5 → (pts10Vec x).layer = 0 := by
  decide

private lemma pts10Vec_hi_k : ∀ x : Fin 10, 5 ≤ (x : ℕ) → (pts10Vec x).layer = 1 := by
  decide

private lemma pts10Vec_eight : pts10Vec 8 = pts10Pivot :=
  rfl

private lemma pts10Vec_ne_pivot :
    ∀ x : Fin 10, 5 ≤ (x : ℕ) → x ≠ 8 → pts10Vec x ≠ pts10Pivot := by
  decide

private lemma pts10Vec_incomp_ex : ¬ pts10Vec 1 ≤ pts10Vec 9 ∧ ¬ pts10Vec 9 ≤ pts10Vec 1 := by
  rw [← pts10LeBool_iff, ← pts10LeBool_iff]
  decide

private def w5Int : Fin 10 → Fin 7 → ℤ :=
  ![ ![8, 9, -11, 34, -35, 34, -34],
     ![17, -18, 22, -17, 18, -8, 9],
     ![-8, 9, -11, -34, 35, 34, -35],
     ![0, 18, -22, 0, 0, -52, 51],
     ![-17, -18, 22, 17, -18, -8, 9],
     ![-17, -18, -22, 17, 18, -8, -10],
     ![0, 18, 22, 0, 0, -52, -51],
     ![-8, 9, 11, -34, -35, 34, 35],
     ![17, -18, -22, -17, -18, -8, -9],
     ![8, 9, 11, 34, 35, 34, 35] ]

private def w1Int : Fin 10 → Fin 7 → ℤ :=
  ![ ![-6, 20, -9, 13, -109, 1, -108],
     ![-24, 6, 64, -9, 58, 5, 25],
     ![16, 6, -46, -6, 101, 1, -99],
     ![7, 17, -46, 8, -16, -4, 168],
     ![34, -47, 39, -1, -27, 0, 13],
     ![-12, -44, -29, 66, 9, -32, -4],
     ![15, 20, 15, -45, -2, -146, -1],
     ![3, -9, -13, -92, -12, 108, 2],
     ![-27, -2, -2, -5, -7, -3, 1],
     ![21, 35, 29, 76, 12, 73, 2] ]

private lemma w5Int_sum1 : ∀ s : Fin 7, ∑ x : Fin 10, w5Int x s = 0 := by decide

private lemma w5Int_sum2 :
    ∀ s : Fin 7, ∑ x : Fin 10, (if (x : ℕ) < 5 then 0 else (1 : ℤ)) * w5Int x s = 0 := by
  decide

private lemma w5Int_bound : ∀ (x : Fin 10) (s : Fin 7), |w5Int x s| ≤ 200 := by decide

private lemma w5Int_C_bool :
    ∀ x y : Fin 10, pts10LtBool x y = true → ∑ s : Fin 7, w5Int x s * w5Int y s ≤ -40 := by
  decide

private lemma w5Int_I_bool :
    ∀ x y : Fin 10, pts10IncompBool x y = true → 31 ≤ ∑ s : Fin 7, w5Int x s * w5Int y s := by
  decide

private lemma w1Int_sum1 :
    ∀ s : Fin 7, ∑ x : Fin 10, (if (x : ℕ) < 5 ∨ x = 8 then (1 : ℤ) else 0) * w1Int x s = 0 := by
  decide

private lemma w1Int_sum2 :
    ∀ s : Fin 7, ∑ x : Fin 10, (if (x : ℕ) < 5 then 0 else (1 : ℤ)) * w1Int x s = 0 := by
  decide

private lemma w1Int_bound : ∀ (x : Fin 10) (s : Fin 7), |w1Int x s| ≤ 200 := by decide

private lemma w1Int_C_bool :
    ∀ x y : Fin 10, pts10LtBool x y = true → ∑ s : Fin 7, w1Int x s * w1Int y s ≤ -77 := by
  decide

private lemma w1Int_I_bool :
    ∀ x y : Fin 10, pts10IncompBool x y = true → 31 ≤ ∑ s : Fin 7, w1Int x s * w1Int y s := by
  decide

private lemma not_inclusionRep_pts10_aux {k : ℕ} (hk : 1 ≤ k)
    {c : Pts10 → EuclideanSpace ℝ (Fin k)} {r : Pts10 → ℝ}
    (hrpos : ∀ p : Pts10, 0 < r p)
    (hrep : IsInclusionRep (fun p ↦ closedBall (c p) (r p)))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 800000)
    (hL : ∀ p : Pts10, p.layer = 0 → r p ≤ ε * r pts10Pivot)
    (wInt : Fin 10 → Fin 7 → ℤ) (a₁Ref : Fin 10 → ℝ)
    (hw_bound : ∀ i s, |wInt i s| ≤ 200)
    (hw_sum1 : ∀ s, ∑ i : Fin 10, a₁Ref i * (wInt i s : ℝ) = 0)
    (hw_sum2 : ∀ s, ∑ i : Fin 10, (if (i : ℕ) < 5 then (0 : ℝ) else 1) * (wInt i s : ℝ) = 0)
    (hw_C : ∀ i j : Fin 10, pts10LtBool i j = true → ∑ s : Fin 7, wInt i s * wInt j s ≤ -40)
    (hw_I : ∀ i j : Fin 10, pts10IncompBool i j = true → 31 ≤ ∑ s : Fin 7, wInt i s * wInt j s)
    (ha₁_ref_lo : ∀ i : Fin 10, (i : ℕ) < 5 ∨ i = 8 → a₁Ref i = 1)
    (ha₁_ref_bound : ∀ i : Fin 10, |a₁Ref i| ≤ 1)
    (hupper_diff : ∀ i : Fin 10, 5 ≤ (i : ℕ) → i ≠ 8 →
      |r pts10Pivot / r (pts10Vec i) - a₁Ref i| ≤ ε) : False := by
  let w : Fin 10 → Fin 7 → ℝ := fun i s ↦ (wInt i s : ℝ)
  let r₀ : ℝ := r pts10Pivot
  have hr₀ : 0 < r₀ := hrpos pts10Pivot
  let a₁ : Fin 10 → ℝ := fun i ↦ if (i : ℕ) < 5 then 1 else r₀ / r (pts10Vec i)
  let a₂ : Fin 10 → ℝ := fun i ↦ if (i : ℕ) < 5 then r (pts10Vec i) / r₀ else 1
  let a₂Ref : Fin 10 → ℝ := fun i ↦ if (i : ℕ) < 5 then 0 else 1
  have ha₁_pos : ∀ i, 0 < a₁ i := fun i ↦ by
    dsimp only [a₁]
    split_ifs
    · exact zero_lt_one
    · exact div_pos hr₀ (hrpos _)
  have ha₂_rel : ∀ i, a₂ i * r₀ = a₁ i * r (pts10Vec i) := fun i ↦ by
    dsimp only [a₁, a₂]
    split_ifs <;> field_simp [(hrpos _).ne', hr₀.ne']
  have ha₁_diff : ∀ i, |a₁ i - a₁Ref i| ≤ ε := by
    intro i
    by_cases hi5 : (i : ℕ) < 5
    · simp [a₁, hi5, ha₁_ref_lo i (Or.inl hi5), hε0]
    · by_cases hi8 : i = 8
      · subst hi8
        have hpiv : r (pts10Vec 8) = r₀ := by rw [pts10Vec_eight]
        simp [a₁, hpiv, hr₀.ne', ha₁_ref_lo 8 (Or.inr rfl), hε0]
      · have h5 : 5 ≤ (i : ℕ) := by omega
        simpa [a₁, hi5, r₀] using hupper_diff i h5 hi8
  have ha₂_diff : ∀ i, |a₂ i - a₂Ref i| ≤ ε := by
    intro i
    by_cases hi5 : (i : ℕ) < 5
    · have ha2i : a₂ i = r (pts10Vec i) / r₀ := by simp [a₂, hi5]
      have ha2r : a₂Ref i = 0 := by simp [a₂Ref, hi5]
      rw [ha2i, ha2r, sub_zero, abs_of_pos (div_pos (hrpos _) hr₀)]
      exact (div_le_iff₀ hr₀).mpr (hL (pts10Vec i) (pts10Vec_lo_k i hi5))
    · simp [a₂, a₂Ref, hi5, hε0]
  have ha₁_0 : a₁ 0 = 1 := by simp [a₁]
  have ha₂_7 : a₂ 7 = 1 := by simp [a₂]
  have hB10 : |a₁ 0| ≤ 1 + ε := by rw [ha₁_0, abs_one]; linarith
  have hB11 : |a₁ 7| ≤ 1 + ε := by
    calc
      |a₁ 7| = |(a₁ 7 - a₁Ref 7) + a₁Ref 7| := by ring_nf
      _ ≤ |a₁ 7 - a₁Ref 7| + |a₁Ref 7| := abs_add_le _ _
      _ ≤ ε + 1 := add_le_add (ha₁_diff 7) (ha₁_ref_bound 7)
      _ = 1 + ε := add_comm _ _
  have hB20 : |a₂ 0| ≤ 1 + ε := by
    have h0 : a₂Ref 0 = 0 := by simp [a₂Ref]
    have h := ha₂_diff 0
    rw [h0, sub_zero] at h
    linarith
  have hB21 : |a₂ 7| ≤ 1 + ε := by rw [ha₂_7, abs_one]; linarith
  have hdet : (1 / 2 : ℝ) ≤ |a₁ 0 * a₂ 7 - a₁ 7 * a₂ 0| := by
    have ha17_nonneg : 0 ≤ a₁ 7 := (ha₁_pos 7).le
    have ha17_abs : |a₁ 7| ≤ 1 + ε := hB11
    have ha17_le : a₁ 7 ≤ 1 + ε := (abs_le.mp ha17_abs).2
    have ha20_nonneg : 0 ≤ a₂ 0 := by
      dsimp only [a₂]; simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.ofNat_pos, ↓reduceIte]
      exact (div_pos (hrpos _) hr₀).le
    have ha20_le : a₂ 0 ≤ ε := by
      have h := ha₂_diff 0
      have h0 : a₂Ref 0 = 0 := by simp [a₂Ref]
      rw [h0, sub_zero, abs_of_nonneg ha20_nonneg] at h
      exact h
    have hprod : a₁ 7 * a₂ 0 ≤ (1 + ε) * ε :=
      mul_le_mul ha17_le ha20_le ha20_nonneg (by linarith)
    have hsub_ge : (1 / 2 : ℝ) ≤ 1 - a₁ 7 * a₂ 0 := by nlinarith
    rw [ha₁_0, ha₂_7, one_mul]
    exact hsub_ge.trans (le_abs_self _)
  let η : ℝ := 8000 * ε * (1 + ε)
  have hη : 2 * (1 + ε) * (10 : ℝ) * 200 * ε ≤ η * (1 / 2) := by
    have h : 2 * (1 + ε) * (10 : ℝ) * 200 * ε = η * (1 / 2) := by dsimp only [η]; ring
    exact h.le
  have hη_le : η ≤ 800001 / 80000000 := by
    dsimp only [η]
    nlinarith
  have hη_nonneg : 0 ≤ η := by dsimp only [η]; positivity
  have hmarginI : (7 : ℝ) * (2 * 200 * η + η ^ 2) < 31 := by nlinarith
  have hmarginC : (7 : ℝ) * (2 * 200 * η + η ^ 2) ≤ 40 := by linarith
  refine not_inclusionRep_closedBall_of_perturbed_dual hk (fun p ↦ (hrpos p).le) hrep pts10Vec
    w a₁ a₂ a₁Ref a₂Ref (by norm_num) hε0 (by linarith) (by norm_num)
    (fun i s ↦ show |(wInt i s : ℝ)| ≤ 200 by exact_mod_cast hw_bound i s)
    hw_sum1 hw_sum2 ha₁_pos r₀ ha₂_rel ha₁_diff ha₂_diff 0 7 (by decide)
    hB10 hB11 hB20 hB21 hdet hη
    (fun i j hij ↦ show ∑ s : Fin 7, (wInt i s : ℝ) * (wInt j s : ℝ) ≤ -40 by
      exact_mod_cast hw_C i j (pts10LtBool_of_lt hij))
    (fun i j h1 h2 ↦ show (31 : ℝ) ≤ ∑ s : Fin 7, (wInt i s : ℝ) * (wInt j s : ℝ) by
      exact_mod_cast hw_I i j (pts10IncompBool_of_incomp h1 h2))
    ⟨1, 9, pts10Vec_incomp_ex⟩ hmarginC hmarginI

/-- **10-Point Dual Obstruction (Flat Upper Layer)**: for `0 ≤ ε ≤ 1 / 800000`, the canonical
10-point subposet `PaperLib.Order.Pts10` admits no positive-radius closed-ball inclusion
representation `(c, r)` in `ℝ^k` (`1 ≤ k`) whose lower-layer radii (`k = 0`) are at most
`ε * r pts10Pivot` and whose upper-layer radii (`k = 1`) satisfy
`|r pts10Pivot / r p - 1| ≤ ε` for `p ≠ pts10Pivot`. -/
theorem not_inclusionRep_pts10_of_flat {k : ℕ} (hk : 1 ≤ k)
    {c : Pts10 → EuclideanSpace ℝ (Fin k)} {r : Pts10 → ℝ}
    (hrpos : ∀ p : Pts10, 0 < r p)
    (hrep : IsInclusionRep (fun p ↦ closedBall (c p) (r p)))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 800000)
    (hL : ∀ p : Pts10, p.layer = 0 → r p ≤ ε * r pts10Pivot)
    (hflat : ∀ p : Pts10, p.layer = 1 → p ≠ pts10Pivot →
      |r pts10Pivot / r p - 1| ≤ ε) : False := by
  refine not_inclusionRep_pts10_aux hk hrpos hrep hε0 hε1 hL w5Int (fun _ ↦ 1) w5Int_bound
    (fun s ↦ by simpa using (show (∑ x : Fin 10, (w5Int x s : ℝ)) = 0 from
      by exact_mod_cast w5Int_sum1 s))
    (fun s ↦ by exact_mod_cast w5Int_sum2 s)
    w5Int_C_bool w5Int_I_bool (fun _ _ ↦ rfl) (fun _ ↦ by norm_num)
    (fun i hi5 hi8 ↦ hflat (pts10Vec i) (pts10Vec_hi_k i hi5) (pts10Vec_ne_pivot i hi5 hi8))

/-- **10-Point Dual Obstruction (Separated Upper Layer)**: for `0 ≤ ε ≤ 1 / 800000`, the
canonical 10-point subposet `PaperLib.Order.Pts10` admits no positive-radius closed-ball inclusion
representation `(c, r)` in `ℝ^k` (`1 ≤ k`) whose lower-layer radii (`k = 0`) are at most
`ε * r pts10Pivot` and whose upper-layer radii (`k = 1`) satisfy
`r pts10Pivot / r p ≤ ε` for `p ≠ pts10Pivot`. -/
theorem not_inclusionRep_pts10_of_separated {k : ℕ} (hk : 1 ≤ k)
    {c : Pts10 → EuclideanSpace ℝ (Fin k)} {r : Pts10 → ℝ}
    (hrpos : ∀ p : Pts10, 0 < r p)
    (hrep : IsInclusionRep (fun p ↦ closedBall (c p) (r p)))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 800000)
    (hL : ∀ p : Pts10, p.layer = 0 → r p ≤ ε * r pts10Pivot)
    (hsep : ∀ p : Pts10, p.layer = 1 → p ≠ pts10Pivot →
      r pts10Pivot / r p ≤ ε) : False := by
  let a₁Ref : Fin 10 → ℝ := fun i ↦ if (i : ℕ) < 5 ∨ i = 8 then 1 else 0
  refine not_inclusionRep_pts10_aux hk hrpos hrep hε0 hε1 hL w1Int a₁Ref w1Int_bound
    (fun s ↦ by
      have hcast : (∑ x : Fin 10, ((if (x : ℕ) < 5 ∨ x = 8 then (1 : ℤ) else 0) : ℝ) *
          (w1Int x s : ℝ)) = 0 := by exact_mod_cast w1Int_sum1 s
      refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_) hcast
      dsimp only [a₁Ref]; split_ifs <;> simp)
    (fun s ↦ by exact_mod_cast w1Int_sum2 s)
    (fun i j h ↦ (w1Int_C_bool i j h).trans (by norm_num)) w1Int_I_bool
    (fun i hi ↦ by simp [a₁Ref, hi])
    (fun i ↦ by dsimp only [a₁Ref]; split_ifs <;> norm_num)
    (fun i hi5 hi8 ↦ by
      have ha1 : a₁Ref i = 0 := by
        dsimp only [a₁Ref]
        split_ifs with h
        · exact absurd h (not_or.mpr ⟨not_lt.mpr hi5, hi8⟩)
        · rfl
      rw [ha1, sub_zero, abs_of_pos (div_pos (hrpos _) (hrpos _))]
      exact hsep (pts10Vec i) (pts10Vec_hi_k i hi5) (pts10Vec_ne_pivot i hi5 hi8))

end TenPointDual

end PaperLib.Order
