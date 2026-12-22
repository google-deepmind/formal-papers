module

public import PaperLib.Geometry.SpherePacking.KissingNumber

/-!
# Solymosi--Wong Closed-Ball Kissing Bound and Unit-Sphere Kissing Reductions

Develops `Fintype`/`Finset` unit-sphere upper and lower bound interfaces for
`EuclideanGeometry.kissingNumber` (`le_kissingNumber_of_unitSphere`,
`kissingNumber_le_of_unitSphere`), finiteness of kissing configurations
(`IsKissingConfiguration.finite`), and the Solymosi--Wong closed-ball kissing lemma
(`card_closedBalls_le_kissingNumber_of_ne`, `card_closedBalls_le_kissingNumber_add_one`,
`card_closedBalls_le_kissingNumber_add_one_of_pairwise_ne`) together with sharpness witnesses.

## Main declarations

- **Unit-sphere reductions and finiteness**: `IsKissingConfiguration.finite`,
  `mem_unitSphere_dist_ge_one_iff_inner_le_half`, `le_kissingNumber_of_unitSphere`,
  `kissingNumber_le_of_unitSphere`.
- **Solymosi--Wong closed-ball kissing lemma**: `card_closedBalls_le_kissingNumber_of_ne`,
  `card_closedBalls_le_kissingNumber_add_one`,
  `card_closedBalls_le_kissingNumber_add_one_of_pairwise_ne`,
  `exists_closedBalls_eq_kissingNumber_add_one`,
  `exists_closedBalls_gt_kissingNumber_add_one_of_not_injective`,
  `exists_closedBalls_gt_kissingNumber_add_one_of_ball_mem`.

## References

* Andrew Mendelsohn, *Sum-Product Bounds & an Inequality for the Kissing Number in Dimension
  16*, arXiv:2303.03515 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace EuclideanGeometry

open scoped InnerProductSpace

/-! ### Unit-sphere kissing reductions -/

section UnitSphereReductions

/-- Every kissing configuration in `EuclideanSpace ℝ (Fin d)` is finite. -/
theorem IsKissingConfiguration.finite {d : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} (h : IsKissingConfiguration r x S) : S.Finite :=
  h.finite_and_ncard_le_three_pow.1

/-- On the unit sphere in `EuclideanSpace ℝ (Fin d)`, `1 ≤ dist u v` is equivalent to
`⟪u, v⟫_ℝ ≤ 1 / 2`. -/
theorem mem_unitSphere_dist_ge_one_iff_inner_le_half {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    1 ≤ dist u v ↔ ⟪u, v⟫_ℝ ≤ 1 / 2 := by
  have hnu : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  have hnv : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
  have hsq : dist u v ^ 2 = 2 - 2 * ⟪u, v⟫_ℝ := by
    rw [dist_eq_norm, norm_sub_sq_real, hnu, hnv]; ring
  constructor <;> intro h
  · have : 1 ≤ dist u v ^ 2 := by nlinarith [dist_nonneg (x := u) (y := v)]
    linarith
  · have : 1 ≤ dist u v ^ 2 := by linarith
    nlinarith [dist_nonneg (x := u) (y := v)]

/-- Any finite indexed family of unit vectors in `EuclideanSpace ℝ (Fin d)` with pairwise inner
products at most `1 / 2` has cardinality at most `kissingNumber d`. -/
theorem le_kissingNumber_of_unitSphere {d : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → EuclideanSpace ℝ (Fin d)) (hnorm : ∀ i, ‖f i‖ = 1)
    (hinner : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ ≤ 1 / 2) :
    Fintype.card ι ≤ kissingNumber d := by
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne; have hle := hinner i j hne
    rw [hij, real_inner_self_eq_norm_sq, hnorm j] at hle; norm_num at hle
  have hcode : IsSphericalCode d (1 / 2) (Set.range f) := by
    rw [isSphericalCode_iff]
    exact ⟨by rintro _ ⟨i, rfl⟩; exact hnorm i,
      by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; exact hinner i j fun h ↦ hne (congrArg f h)⟩
  rw [kissingNumber_eq_sphericalCodeMaxCard_half, Fintype.card_eq_nat_card,
    ← Set.ncard_range_of_injective hinj]
  exact hcode.ncard_le_sphericalCodeMaxCard (by norm_num)

/-- Upper-bound reduction for `kissingNumber d`: if every `Finset` of unit vectors in `ℝ^d` with
pairwise inner products at most `1 / 2` has cardinality at most `N`, then `kissingNumber d ≤ N`. -/
theorem kissingNumber_le_of_unitSphere {d N : ℕ}
    (h : ∀ F : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ u ∈ F, ‖u‖ = 1) → (∀ u ∈ F, ∀ v ∈ F, u ≠ v → ⟪u, v⟫_ℝ ≤ 1 / 2) → F.card ≤ N) :
    kissingNumber d ≤ N := by
  classical
  obtain ⟨C, hfin, hcard, hcode⟩ :=
    exists_isSphericalCode_ncard_eq_sphericalCodeMaxCard d (c := 1 / 2) (by norm_num)
  rw [isSphericalCode_iff] at hcode
  rw [kissingNumber_eq_sphericalCodeMaxCard_half, ← hcard, ← hfin.coe_toFinset,
    Set.ncard_coe_finset]
  exact h hfin.toFinset (fun u hu ↦ hcode.1 u (hfin.mem_toFinset.mp hu))
    (fun u hu v hv huv ↦ hcode.2 (hfin.mem_toFinset.mp hu) (hfin.mem_toFinset.mp hv) huv)

end UnitSphereReductions

/-! ### Solymosi--Wong closed-ball kissing lemma -/

section ClosedBallKissing

/-- If closed balls `closedBall (Q i) (r i)` with centers `Q i ≠ P` all contain `P` and no
center `Q i` lies in the open ball `ball (Q j) (r j)` for `i ≠ j`, then the number of balls is
at most `kissingNumber d`. -/
theorem card_closedBalls_le_kissingNumber_of_ne {d : ℕ} {ι : Type*} [Fintype ι]
    (P : EuclideanSpace ℝ (Fin d)) (Q : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ)
    (hne : ∀ i, Q i ≠ P) (hP : ∀ i, P ∈ Metric.closedBall (Q i) (r i))
    (hball : ∀ i j, i ≠ j → Q i ∉ Metric.ball (Q j) (r j)) :
    Fintype.card ι ≤ kissingNumber d := by
  let a : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ Q i - P
  have ha_ne : ∀ i, a i ≠ 0 := fun i ↦ sub_ne_zero.mpr (hne i)
  let u : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ ‖a i‖⁻¹ • a i
  refine le_kissingNumber_of_unitSphere u (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ha_ne i))]
  · have hni : ‖a i‖ ≤ r i := by simpa [a, dist_eq_norm, norm_sub_rev] using hP i
    have hnj : ‖a j‖ ≤ r j := by simpa [a, dist_eq_norm, norm_sub_rev] using hP j
    have hji : r i ≤ ‖a i - a j‖ := by
      have := hball j i hij.symm; rw [Metric.mem_ball, not_lt, dist_eq_norm] at this
      simpa [a, sub_sub_sub_cancel_right, norm_sub_rev] using this
    have hij' : r j ≤ ‖a i - a j‖ := by
      have := hball i j hij; rw [Metric.mem_ball, not_lt, dist_eq_norm] at this
      simpa [a, sub_sub_sub_cancel_right] using this
    have hpi : 0 < ‖a i‖ := norm_pos_iff.mpr (ha_ne i)
    have hpj : 0 < ‖a j‖ := norm_pos_iff.mpr (ha_ne j)
    have hsub_sq := norm_sub_sq_real (a i) (a j)
    have hinner2 : 2 * ⟪a i, a j⟫_ℝ ≤ ‖a i‖ * ‖a j‖ := by
      rcases le_total ‖a i‖ ‖a j‖ with hcmp | hcmp
      · have hsq : ‖a j‖ ^ 2 ≤ ‖a i - a j‖ ^ 2 := by nlinarith [hnj.trans hij']
        nlinarith [mul_le_mul_of_nonneg_left hcmp hpi.le]
      · have hsq : ‖a i‖ ^ 2 ≤ ‖a i - a j‖ ^ 2 := by nlinarith [hni.trans hji]
        nlinarith [mul_le_mul_of_nonneg_left hcmp hpj.le]
    rw [show ⟪u i, u j⟫_ℝ = (‖a i‖ * ‖a j‖)⁻¹ * ⟪a i, a j⟫_ℝ by
      simp only [u, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring]
    rw [← div_eq_inv_mul, div_le_iff₀ (mul_pos hpi hpj)]; linarith

/-- **Solymosi--Wong Closed-Ball Kissing Lemma**: if closed balls `closedBall (Q i) (r i)` with
pairwise distinct centers `Q i` all contain `P` and no center `Q i` lies in the open ball
`ball (Q j) (r j)` for `i ≠ j`, then `Fintype.card ι ≤ kissingNumber d + 1`. -/
theorem card_closedBalls_le_kissingNumber_add_one {d : ℕ} {ι : Type*} [Fintype ι]
    (P : EuclideanSpace ℝ (Fin d)) (Q : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ)
    (hQ : Function.Injective Q) (hP : ∀ i, P ∈ Metric.closedBall (Q i) (r i))
    (hball : ∀ i j, i ≠ j → Q i ∉ Metric.ball (Q j) (r j)) :
    Fintype.card ι ≤ kissingNumber d + 1 := by
  classical
  let s₀ : Finset ι := Finset.univ.filter fun i ↦ Q i = P
  let s₁ : Finset ι := Finset.univ.filter fun i ↦ Q i ≠ P
  have hpart : Finset.univ = s₀ ∪ s₁ := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, s₀, s₁,
      true_iff]; exact em (Q i = P)
  have hdisj : Disjoint s₀ s₁ := Finset.disjoint_left.mpr fun i h0 h1 ↦
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
  have hs0 : s₀.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦
    hQ ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have hs1 : s₁.card ≤ kissingNumber d := by
    rw [← Fintype.card_coe s₁]
    exact card_closedBalls_le_kissingNumber_of_ne P (fun i : s₁ ↦ Q i.val) (fun i : s₁ ↦ r i.val)
      (fun i ↦ (Finset.mem_filter.mp i.property).2) (fun i ↦ hP i.val)
      (fun i j hij ↦ hball i.val j.val (fun h ↦ hij (Subtype.ext h)))
  rw [← Finset.card_univ, hpart, Finset.card_union_of_disjoint hdisj]; omega

/-- Closed-ball kissing bound replacing `Function.Injective Q` by pairwise distinct closed balls
and nonnegative radii `0 ≤ r i`. -/
theorem card_closedBalls_le_kissingNumber_add_one_of_pairwise_ne {d : ℕ} {ι : Type*} [Fintype ι]
    (P : EuclideanSpace ℝ (Fin d)) (Q : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (hdist : Pairwise fun i j ↦ Metric.closedBall (Q i) (r i) ≠ Metric.closedBall (Q j) (r j))
    (hP : ∀ i, P ∈ Metric.closedBall (Q i) (r i))
    (hball : ∀ i j, i ≠ j → Q i ∉ Metric.ball (Q j) (r j)) :
    Fintype.card ι ≤ kissingNumber d + 1 := by
  refine card_closedBalls_le_kissingNumber_add_one P Q r (fun i j hQeq ↦ ?_) hP hball
  by_contra hij
  have hri : r i = 0 := le_antisymm (by
    have := hball j i (Ne.symm hij); rw [Metric.mem_ball, not_lt, hQeq, dist_self] at this
    exact this) (hr i)
  have hrj : r j = 0 := le_antisymm (by
    have := hball i j hij; rw [Metric.mem_ball, not_lt, hQeq, dist_self] at this
    exact this) (hr j)
  exact hdist hij (by rw [hQeq, hri, hrj])

/-- Positive sharpness witness for the closed-ball kissing bound in `ℝ^1`: three distinct-center
closed balls achieve `kissingNumber 1 + 1 = 3`. -/
theorem exists_closedBalls_eq_kissingNumber_add_one :
    ∃ (P : EuclideanSpace ℝ (Fin 1)) (Q : Fin 3 → EuclideanSpace ℝ (Fin 1)) (r : Fin 3 → ℝ),
      Function.Injective Q ∧ (∀ i, P ∈ Metric.closedBall (Q i) (r i)) ∧
      (∀ i j, i ≠ j → Q i ∉ Metric.ball (Q j) (r j)) ∧
      Fintype.card (Fin 3) = kissingNumber 1 + 1 := by
  let Q : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun i ↦ match i with
    | 0 => 0 | 1 => EuclideanSpace.single 0 1 | 2 => EuclideanSpace.single 0 (-1)
  have h01 : dist (0 : EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 1) = 1 := by
    rw [dist_zero_left, PiLp.norm_single, norm_one]
  have h02 : dist (0 : EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 (-1)) = 1 := by
    rw [dist_zero_left, PiLp.norm_single, norm_neg, norm_one]
  have h12 : dist (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace.single 0 (-1 : ℝ)) = 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs]; norm_num
  refine ⟨0, Q, fun _ ↦ 1, ?_, ?_, ?_, by simp⟩
  · intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [Q, PiLp.single_apply] at h0)
  · intro i; fin_cases i
    · simp [Q]
    · simp [Q, Metric.mem_closedBall, dist_comm]
    · simp [Q, Metric.mem_closedBall, dist_comm]
  · intro i j hij; rw [Metric.mem_ball, not_lt]
    fin_cases i <;> fin_cases j <;> dsimp only [Q]
    · exact absurd rfl hij
    · rw [h01]
    · rw [h02]
    · rw [dist_comm, h01]
    · exact absurd rfl hij
    · rw [h12]; norm_num
    · rw [dist_comm, h02]
    · rw [dist_comm, h12]; norm_num
    · exact absurd rfl hij

/-- Negative sharpness witness: dropping distinct centers (`Function.Injective Q`) violates the
`kissingNumber 1 + 1 = 3` bound. -/
theorem exists_closedBalls_gt_kissingNumber_add_one_of_not_injective :
    ∃ (P : EuclideanSpace ℝ (Fin 1)) (Q : Fin 4 → EuclideanSpace ℝ (Fin 1)) (r : Fin 4 → ℝ),
      (∀ i, P ∈ Metric.closedBall (Q i) (r i)) ∧
      (∀ i j, i ≠ j → Q i ∉ Metric.ball (Q j) (r j)) ∧
      kissingNumber 1 + 1 < Fintype.card (Fin 4) :=
  ⟨0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ by simp, fun _ _ _ ↦ by simp, by simp⟩

/-- Negative sharpness witness: dropping the open-ball exclusion `Q i ∉ ball (Q j) (r j)`
violates the `kissingNumber 1 + 1 = 3` bound even for injective centers. -/
theorem exists_closedBalls_gt_kissingNumber_add_one_of_ball_mem :
    ∃ (P : EuclideanSpace ℝ (Fin 1)) (Q : Fin 4 → EuclideanSpace ℝ (Fin 1)) (r : Fin 4 → ℝ),
      Function.Injective Q ∧ (∀ i, P ∈ Metric.closedBall (Q i) (r i)) ∧
      kissingNumber 1 + 1 < Fintype.card (Fin 4) := by
  let Q : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun i ↦ EuclideanSpace.single 0 ((i.val : ℝ) + 1)
  refine ⟨0, Q, fun _ ↦ 10, fun i j hij ↦ Fin.ext ?_, fun i ↦ ?_, by simp⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij
    simp only [Q, PiLp.single_apply, Fin.isValue, ↓reduceIte] at h0
    exact_mod_cast (by linarith : (i.val : ℝ) = j.val)
  · simp only [Q, Metric.mem_closedBall, dist_zero_left, PiLp.norm_single, Real.norm_eq_abs]
    have hi : (i.val : ℝ) < 4 := by exact_mod_cast i.isLt
    rw [abs_of_nonneg (by positivity)]; linarith

end ClosedBallKissing

end EuclideanGeometry
