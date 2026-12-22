module

public import PaperLib.Analysis.EllipticCriticalSet.PlaneTilt

/-!
# Discrete Mass, Jones `β`-Numbers, Non-Degenerate Plane Tilts, and Tube Packings

This module builds the geometric-measure-theoretic layer between the linear-algebraic plane-tilt
primitives in `PlaneTilt.lean` and the discrete Reifenberg theorem in `DiscreteReifenberg.lean`:

1. **Discrete `k`-mass** (`discreteMass`) and **affine `k`-plane energy** (`planeEnergy`) on a
   ball, with monotonicity and Chebyshev off-plane bounds.
2. **Jones `β²`-number** (`jonesBetaSq`) and **exact minimizer existence**
   (`exists_minimizing_plane`) via center-of-mass reduction and compactness of the orthonormal
   Stiefel frame set.
3. **Affine `(k - 1)`-degeneracy** (`IsPlaneDegenerate`) and **non-degenerate plane tilt**
   (`plane_tilt_of_not_degenerate`) connecting `planeEnergy` directly to
   `PlaneTilt.plane_tilt_of_separated_points`.
4. **Finite maximal separated nets** (`exists_maximal_separated_subset`), **Euclidean `m`-ball
   volume packing** (`sum_pow_le_of_disjoint_balls`), **degenerate-tube covering**
   (`exists_tube_net_cover`), and **large-ball packing inside a `(k - 1)`-tube**
   (`sum_pow_le_in_tube_large`).
-/

open scoped InnerProductSpace BigOperators
open Metric Set MeasureTheory

public section

/-- Discrete `k`-dimensional mass of the subset `J` of balls `(x i, r i)` whose centers lie in
`S`. -/
noncomputable def discreteMass {d : ℕ} (k : ℕ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
    (J : Finset (Fin n)) (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ i ∈ J, S.indicator (fun _ ↦ r i ^ k) (x i)

/-- Normalized mean-square distance of the balls `(x i, r i)` (`i ∈ J`, `x i ∈ ball z s`) from
the affine `k`-plane `(p, w)`. -/
noncomputable def planeEnergy {d : ℕ} (k : ℕ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
    (J : Finset (Fin n)) (z : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (w : Fin (d - k) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  s⁻¹ ^ (k + 2) * ∑ i ∈ J,
    (ball z s).indicator (fun _ ↦ r i ^ k * ‖normalProjCLM w (x i - p)‖ ^ 2) (x i)

/-- Discrete Jones `β²`-number at `(z, s)` relative to `k`-planes. -/
noncomputable def jonesBetaSq {d : ℕ} (k : ℕ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
    (J : Finset (Fin n)) (z : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  sInf {e : ℝ | ∃ (p : EuclideanSpace ℝ (Fin d))
    (w : Fin (d - k) → EuclideanSpace ℝ (Fin d)),
    Orthonormal ℝ w ∧ e = planeEnergy k x r J z s p w}

/-- A ball `ball z s` is `(γ, θ)`-degenerate with respect to `(k - 1)`-planes if all but
`< θ s^k` of the discrete mass lies within `γ s` of some affine `(k - 1)`-plane. -/
def IsPlaneDegenerate {d : ℕ} (k : ℕ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
    (J : Finset (Fin n)) (z : EuclideanSpace ℝ (Fin d)) (s γ θ : ℝ) : Prop :=
  ∃ (p₀ : EuclideanSpace ℝ (Fin d)) (u : Fin (d - (k - 1)) → EuclideanSpace ℝ (Fin d)),
    Orthonormal ℝ u ∧
    discreteMass k x r J
      {y | y ∈ ball z s ∧ γ * s < ‖normalProjCLM u (y - p₀)‖} < θ * s ^ k

theorem discreteMass_nonneg {d k n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hr : ∀ i ∈ J, 0 ≤ r i) :
    0 ≤ discreteMass k x r J S := by
  unfold discreteMass
  refine Finset.sum_nonneg fun i hi ↦ ?_
  exact Set.indicator_nonneg (fun _ _ ↦ pow_nonneg (hr i hi) k) (x i)

theorem discreteMass_mono_set {d k n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hr : ∀ i ∈ J, 0 ≤ r i) (hST : S ⊆ T) :
    discreteMass k x r J S ≤ discreteMass k x r J T := by
  unfold discreteMass
  refine Finset.sum_le_sum fun i hi ↦ ?_
  exact Set.indicator_le_indicator_of_subset hST (fun _ ↦ pow_nonneg (hr i hi) k) (x i)

theorem discreteMass_mono_index {d k n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {I J : Finset (Fin n)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hr : ∀ i ∈ J, 0 ≤ r i) (hIJ : I ⊆ J) :
    discreteMass k x r I S ≤ discreteMass k x r J S := by
  unfold discreteMass
  exact Finset.sum_le_sum_of_subset_of_nonneg hIJ fun i hi _ ↦
    Set.indicator_nonneg (fun _ _ ↦ pow_nonneg (hr i hi) k) (x i)

theorem discreteMass_eq_sum_filter {d k n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (r : Fin n → ℝ) (J : Finset (Fin n)) (S : Set (EuclideanSpace ℝ (Fin d)))
    [DecidablePred (· ∈ S)] :
    discreteMass k x r J S = ∑ i ∈ J.filter (fun i ↦ x i ∈ S), r i ^ k := by
  unfold discreteMass
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : x i ∈ S <;> simp [hi]

theorem discreteMass_union_le {d k n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hr : ∀ i ∈ J, 0 ≤ r i) :
    discreteMass k x r J (S ∪ T) ≤ discreteMass k x r J S + discreteMass k x r J T := by
  unfold discreteMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  by_cases h1 : x i ∈ S <;> by_cases h2 : x i ∈ T
  · rw [Set.indicator_of_mem (Or.inl h1), Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    linarith [pow_nonneg (hr i hi) k]
  · rw [Set.indicator_of_mem (Or.inl h1), Set.indicator_of_mem h1,
      Set.indicator_of_notMem h2, add_zero]
  · rw [Set.indicator_of_mem (Or.inr h2), Set.indicator_of_notMem h1,
      Set.indicator_of_mem h2, zero_add]
  · have h12 : x i ∉ S ∪ T := by rintro (h | h) <;> contradiction
    rw [Set.indicator_of_notMem h12, Set.indicator_of_notMem h1,
      Set.indicator_of_notMem h2, add_zero]

theorem discreteMass_biUnion_le {d k n : ℕ} {ι : Type*}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} {A : Finset ι} {F : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hr : ∀ i ∈ J, 0 ≤ r i) :
    discreteMass k x r J (⋃ a ∈ (A : Set ι), F a) ≤
      ∑ a ∈ A, discreteMass k x r J (F a) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp [discreteMass]
  | insert a A ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    exact (discreteMass_union_le hr).trans (add_le_add le_rfl ih)

theorem discreteMass_univ_eq {d k n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ) (J : Finset (Fin n)) :
    discreteMass k x r J Set.univ = ∑ i ∈ J, r i ^ k := by
  simp [discreteMass]

theorem planeEnergy_nonneg {d k n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} {z p : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    {w : Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hs : 0 ≤ s) (hr : ∀ i ∈ J, 0 ≤ r i) :
    0 ≤ planeEnergy k x r J z s p w := by
  unfold planeEnergy
  refine mul_nonneg (pow_nonneg (inv_nonneg.mpr hs) _) (Finset.sum_nonneg fun i hi ↦ ?_)
  exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (pow_nonneg (hr i hi) k) (sq_nonneg _)) (x i)

theorem planeEnergy_mono_index {d k n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {I J : Finset (Fin n)} {z p : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    {w : Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hs : 0 ≤ s) (hr : ∀ i ∈ J, 0 ≤ r i) (hIJ : I ⊆ J) :
    planeEnergy k x r I z s p w ≤ planeEnergy k x r J z s p w := by
  unfold planeEnergy
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr hs) _)
  exact Finset.sum_le_sum_of_subset_of_nonneg hIJ fun i hi _ ↦
    Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (pow_nonneg (hr i hi) k) (sq_nonneg _)) (x i)

theorem planeEnergy_ball_mono {d k n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} {z₁ z₂ p : EuclideanSpace ℝ (Fin d)} {s₁ s₂ : ℝ}
    {w : Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hr : ∀ i ∈ J, 0 ≤ r i)
    (hsub : ball z₁ s₁ ⊆ ball z₂ s₂) :
    s₁ ^ (k + 2) * planeEnergy k x r J z₁ s₁ p w ≤
      s₂ ^ (k + 2) * planeEnergy k x r J z₂ s₂ p w := by
  unfold planeEnergy
  have h1 : s₁ ^ (k + 2) * s₁⁻¹ ^ (k + 2) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hs₁.ne', one_pow]
  have h2 : s₂ ^ (k + 2) * s₂⁻¹ ^ (k + 2) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hs₂.ne', one_pow]
  rw [← mul_assoc, h1, one_mul, ← mul_assoc, h2, one_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  exact Set.indicator_le_indicator_of_subset hsub
    (fun _ ↦ mul_nonneg (pow_nonneg (hr i hi) k) (sq_nonneg _)) (x i)

theorem exists_orthonormal_frame {d m : ℕ} (hm : m ≤ d) :
    ∃ w : Fin m → EuclideanSpace ℝ (Fin d), Orthonormal ℝ w := by
  let w : Fin m → EuclideanSpace ℝ (Fin d) :=
    fun a ↦ EuclideanSpace.basisFun (Fin d) ℝ ⟨a.val, Nat.lt_of_lt_of_le a.isLt hm⟩
  refine ⟨w, fun a ↦ ?_, fun a b hab ↦ ?_⟩
  · exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 _
  · refine (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.2 ?_
    intro heq
    exact hab (Fin.ext (congrArg (Fin.val (n := d)) heq))

private lemma isCompact_orthonormal_frame {d m : ℕ} :
    IsCompact {w : Fin m → EuclideanSpace ℝ (Fin d) | Orthonormal ℝ w} := by
  let S : Set (Fin m → EuclideanSpace ℝ (Fin d)) := {w | Orthonormal ℝ w}
  have hclosed : IsClosed S := by
    have heq : S = (⋂ a : Fin m, {w | ‖w a‖ = 1}) ∩
        (⋂ a : Fin m, ⋂ b : Fin m, ⋂ (_ : a ≠ b), {w | ⟪w a, w b⟫_ℝ = 0}) := by
      ext w
      simp [S, Orthonormal, Pairwise]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun a ↦ ?_
      exact isClosed_eq ((continuous_apply a).norm) continuous_const
    · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦ ?_
      exact isClosed_eq ((continuous_apply a).inner (continuous_apply b)) continuous_const
  have hbdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun w hw ↦ ?_⟩
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro a
    rw [hw.1 a]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma sum_weighted_sq_centerOfMass_le {d k : ℕ} {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (x : ι → EuclideanSpace ℝ (Fin d))
    (w : Fin (d - k) → EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d))
    (hsum : 0 < ∑ i ∈ s, a i) :
    let c : EuclideanSpace ℝ (Fin d) := (∑ i ∈ s, a i)⁻¹ • ∑ i ∈ s, a i • x i
    ∑ i ∈ s, a i * ‖normalProjCLM w (x i - c)‖ ^ 2 ≤
      ∑ i ∈ s, a i * ‖normalProjCLM w (x i - p)‖ ^ 2 := by
  intro c
  set M := ∑ i ∈ s, a i
  have hc_sum : ∑ i ∈ s, a i • (x i - c) = 0 := by
    calc ∑ i ∈ s, a i • (x i - c)
        = (∑ i ∈ s, a i • x i) - (∑ i ∈ s, a i) • c := by
            simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      _ = (∑ i ∈ s, a i • x i) - M • (M⁻¹ • ∑ i ∈ s, a i • x i) := rfl
      _ = 0 := by rw [smul_smul, mul_inv_cancel₀ hsum.ne', one_smul, sub_self]
  have hcross :
      ∑ i ∈ s, a i * ⟪normalProjCLM w (x i - c), normalProjCLM w (c - p)⟫_ℝ = 0 := by
    have h1 : ∑ i ∈ s, a i * ⟪normalProjCLM w (x i - c), normalProjCLM w (c - p)⟫_ℝ =
        ⟪normalProjCLM w (∑ i ∈ s, a i • (x i - c)), normalProjCLM w (c - p)⟫_ℝ := by
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, real_inner_smul_left]
    rw [h1, hc_sum, map_zero, inner_zero_left]
  have hexp : ∑ i ∈ s, a i * ‖normalProjCLM w (x i - p)‖ ^ 2 =
      (∑ i ∈ s, a i * ‖normalProjCLM w (x i - c)‖ ^ 2) +
        M * ‖normalProjCLM w (c - p)‖ ^ 2 := by
    have hterm : ∀ i ∈ s, a i * ‖normalProjCLM w (x i - p)‖ ^ 2 =
        a i * ‖normalProjCLM w (x i - c)‖ ^ 2 +
          2 * (a i * ⟪normalProjCLM w (x i - c), normalProjCLM w (c - p)⟫_ℝ) +
          a i * ‖normalProjCLM w (c - p)‖ ^ 2 := fun i _ ↦ by
      have hsplit : normalProjCLM w (x i - p) =
          normalProjCLM w (x i - c) + normalProjCLM w (c - p) := by
        rw [← map_add]; congr 1; abel
      rw [hsplit, norm_add_sq_real]
      ring
    calc ∑ i ∈ s, a i * ‖normalProjCLM w (x i - p)‖ ^ 2
        = ∑ i ∈ s, (a i * ‖normalProjCLM w (x i - c)‖ ^ 2 +
            2 * (a i * ⟪normalProjCLM w (x i - c), normalProjCLM w (c - p)⟫_ℝ) +
            a i * ‖normalProjCLM w (c - p)‖ ^ 2) := Finset.sum_congr rfl hterm
      _ = (∑ i ∈ s, a i * ‖normalProjCLM w (x i - c)‖ ^ 2) +
            2 * (∑ i ∈ s, a i * ⟪normalProjCLM w (x i - c), normalProjCLM w (c - p)⟫_ℝ) +
            (∑ i ∈ s, a i) * ‖normalProjCLM w (c - p)‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul]
      _ = (∑ i ∈ s, a i * ‖normalProjCLM w (x i - c)‖ ^ 2) +
            M * ‖normalProjCLM w (c - p)‖ ^ 2 := by rw [hcross, mul_zero, add_zero]
  have hnn : 0 ≤ M * ‖normalProjCLM w (c - p)‖ ^ 2 := mul_nonneg hsum.le (sq_nonneg _)
  have _ := ha
  linarith

private lemma centerOfMass_mem_ball {d : ℕ} {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (x : ι → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (hx : ∀ i ∈ s, x i ∈ ball z R) (hsum : 0 < ∑ i ∈ s, a i) :
    (∑ i ∈ s, a i)⁻¹ • ∑ i ∈ s, a i • x i ∈ ball z R := by
  set M := ∑ i ∈ s, a i
  rw [mem_ball, dist_eq_norm]
  have hdiff :
      M⁻¹ • (∑ i ∈ s, a i • x i) - z = M⁻¹ • ∑ i ∈ s, a i • (x i - z) := by
    calc M⁻¹ • (∑ i ∈ s, a i • x i) - z
        = M⁻¹ • (∑ i ∈ s, a i • x i) - M⁻¹ • (M • z) := by
            rw [smul_smul, inv_mul_cancel₀ hsum.ne', one_smul]
      _ = M⁻¹ • ((∑ i ∈ s, a i • x i) - (∑ i ∈ s, a i) • z) := by rw [smul_sub]
      _ = M⁻¹ • ∑ i ∈ s, a i • (x i - z) := by
            congr 1; simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsum)]
  have hpos_mem : ∃ i ∈ s, 0 < a i := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ i ∈ s, a i ≤ 0 := Finset.sum_nonpos hnone
    linarith
  obtain ⟨i₀, hi₀, hai₀⟩ := hpos_mem
  have hlt : ∑ i ∈ s, a i * ‖x i - z‖ < ∑ i ∈ s, a i * R := by
    refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, hi₀, ?_⟩
    · have hxi : ‖x i - z‖ < R := by simpa only [mem_ball, dist_eq_norm] using hx i hi
      exact mul_le_mul_of_nonneg_left hxi.le (ha i hi)
    · have hxi : ‖x i₀ - z‖ < R := by simpa only [mem_ball, dist_eq_norm] using hx i₀ hi₀
      exact mul_lt_mul_of_pos_left hxi hai₀
  have hnorm : ‖∑ i ∈ s, a i • (x i - z)‖ ≤ ∑ i ∈ s, a i * ‖x i - z‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i hi ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha i hi)]
  rw [← Finset.sum_mul] at hlt
  have hbound : ‖∑ i ∈ s, a i • (x i - z)‖ < M * R := hnorm.trans_lt hlt
  calc M⁻¹ * ‖∑ i ∈ s, a i • (x i - z)‖ < M⁻¹ * (M * R) :=
        mul_lt_mul_of_pos_left hbound (inv_pos.mpr hsum)
    _ = R := by field_simp [hsum.ne']

/-- Exact minimizer existence for `jonesBetaSq`: for `k ≤ d`, `s > 0`, and nonnegative radii,
there exists an affine `k`-plane `(p, w)` achieving `jonesBetaSq` with `p ∈ ball z s`. -/
theorem exists_minimizing_plane {d k n : ℕ} (_hk : k ≤ d)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} {z : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hs : 0 < s) (hr : ∀ i ∈ J, 0 ≤ r i) :
    ∃ (p : EuclideanSpace ℝ (Fin d)) (w : Fin (d - k) → EuclideanSpace ℝ (Fin d)),
      Orthonormal ℝ w ∧ p ∈ ball z s ∧
      planeEnergy k x r J z s p w = jonesBetaSq k x r J z s := by
  classical
  let JB := J.filter (fun i ↦ x i ∈ ball z s)
  have hmass_eq : discreteMass k x r J (ball z s) = ∑ i ∈ JB, r i ^ k :=
    discreteMass_eq_sum_filter x r J (ball z s)
  have hmass_nn : 0 ≤ ∑ i ∈ JB, r i ^ k :=
    Finset.sum_nonneg fun i hi ↦ pow_nonneg (hr i (Finset.mem_of_mem_filter _ hi)) k
  let c : EuclideanSpace ℝ (Fin d) :=
    if 0 < ∑ i ∈ JB, r i ^ k then
      (∑ i ∈ JB, r i ^ k)⁻¹ • ∑ i ∈ JB, (r i ^ k) • x i
    else z
  have hc_mem : c ∈ ball z s := by
    by_cases hpos : 0 < ∑ i ∈ JB, r i ^ k
    · simp only [c, hpos, ↓reduceIte]
      exact centerOfMass_mem_ball JB (fun i ↦ r i ^ k)
        (fun i hi ↦ pow_nonneg (hr i (Finset.mem_of_mem_filter _ hi)) k) x z s
        (fun i hi ↦ (Finset.mem_filter.mp hi).2) hpos
    · simp only [c, hpos, ↓reduceIte]
      exact mem_ball_self hs
  have hc_le : ∀ (p : EuclideanSpace ℝ (Fin d))
      (w : Fin (d - k) → EuclideanSpace ℝ (Fin d)),
      planeEnergy k x r J z s c w ≤ planeEnergy k x r J z s p w := by
    intro p w
    have hrew : ∀ q : EuclideanSpace ℝ (Fin d),
        planeEnergy k x r J z s q w =
          s⁻¹ ^ (k + 2) *
            ∑ i ∈ JB, r i ^ k * ‖normalProjCLM w (x i - q)‖ ^ 2 := fun q ↦ by
      unfold planeEnergy
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : x i ∈ ball z s <;> simp [hi]
    rw [hrew c, hrew p]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr hs.le) _)
    by_cases hpos : 0 < ∑ i ∈ JB, r i ^ k
    · simp only [c, hpos, ↓reduceIte]
      exact sum_weighted_sq_centerOfMass_le JB (fun i ↦ r i ^ k)
        (fun i hi ↦ pow_nonneg (hr i (Finset.mem_of_mem_filter _ hi)) k) x w p hpos
    · have hzero : ∑ i ∈ JB, r i ^ k = 0 := le_antisymm (not_lt.mp hpos) hmass_nn
      have hall0 : ∀ i ∈ JB, r i ^ k = 0 := fun i hi ↦
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun j hj ↦ pow_nonneg (hr j (Finset.mem_of_mem_filter _ hj)) k)).mp hzero i hi
      have hl : ∑ i ∈ JB, r i ^ k * ‖normalProjCLM w (x i - c)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hall0 i hi, zero_mul]
      have hr' : ∑ i ∈ JB, r i ^ k * ‖normalProjCLM w (x i - p)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hall0 i hi, zero_mul]
      rw [hl, hr']
  let S : Set (Fin (d - k) → EuclideanSpace ℝ (Fin d)) := {w | Orthonormal ℝ w}
  have hS_ne : S.Nonempty := exists_orthonormal_frame (Nat.sub_le d k)
  have hcont_sum : ∀ {α β γ : Type} [TopologicalSpace α] [AddCommMonoid β]
      [TopologicalSpace β] [ContinuousAdd β] (t : Finset γ) (f : γ → α → β),
      (∀ i ∈ t, Continuous (f i)) → Continuous (fun a ↦ ∑ i ∈ t, f i a) := by
    intro α β γ _ _ _ _ t f hf
    induction t using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have hrew :
          (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hcont : Continuous fun w : Fin (d - k) → EuclideanSpace ℝ (Fin d) ↦
      planeEnergy k x r J z s c w := by
    have hrew : (fun w : Fin (d - k) → EuclideanSpace ℝ (Fin d) ↦
        planeEnergy k x r J z s c w) =
        fun w ↦ s⁻¹ ^ (k + 2) *
          ∑ i ∈ JB, r i ^ k * ‖normalProjCLM w (x i - c)‖ ^ 2 := by
      ext w
      unfold planeEnergy
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : x i ∈ ball z s <;> simp [hi]
    rw [hrew]
    refine continuous_const.mul (hcont_sum JB
      (fun i w ↦ r i ^ k * ‖normalProjCLM w (x i - c)‖ ^ 2) fun i _ ↦ ?_)
    refine continuous_const.mul (Continuous.pow (Continuous.norm ?_) 2)
    have hnorm : (fun w : Fin (d - k) → EuclideanSpace ℝ (Fin d) ↦
        normalProjCLM w (x i - c)) =
        fun w ↦ ∑ a : Fin (d - k), ⟪w a, x i - c⟫_ℝ • w a := by
      funext w; exact normalProjCLM_apply w (x i - c)
    rw [hnorm]
    exact hcont_sum Finset.univ
      (fun (a : Fin (d - k)) (w : Fin (d - k) → EuclideanSpace ℝ (Fin d)) ↦
        ⟪w a, x i - c⟫_ℝ • w a) fun a _ ↦
      Continuous.smul
        (f := fun w : Fin (d - k) → EuclideanSpace ℝ (Fin d) ↦ ⟪w a, x i - c⟫_ℝ)
        (g := fun w ↦ w a) ((continuous_apply a).inner continuous_const) (continuous_apply a)
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
    isCompact_orthonormal_frame.exists_isMinOn hS_ne hcont.continuousOn
  refine ⟨c, w₀, hw₀_mem, hc_mem, ?_⟩
  apply le_antisymm
  · refine le_csInf ?_ ?_
    · exact ⟨_, c, w₀, hw₀_mem, rfl⟩
    · rintro e ⟨p, w, hw, rfl⟩
      exact (hw₀_min hw).trans (hc_le p w)
  · refine csInf_le ⟨0, ?_⟩ ⟨c, w₀, hw₀_mem, rfl⟩
    rintro e ⟨p, w, _, rfl⟩
    exact planeEnergy_nonneg hs.le hr

theorem jonesBetaSq_nonneg {d k n : ℕ} (hk : k ≤ d)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} {z : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hs : 0 < s) (hr : ∀ i ∈ J, 0 ≤ r i) :
    0 ≤ jonesBetaSq k x r J z s := by
  obtain ⟨p, w, _, _, heq⟩ := exists_minimizing_plane hk hs hr
  rw [← heq]
  exact planeEnergy_nonneg hs.le hr

theorem jonesBetaSq_le_planeEnergy {d k n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} {z p : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    {w : Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hs : 0 ≤ s) (hr : ∀ i ∈ J, 0 ≤ r i) (hw : Orthonormal ℝ w) :
    jonesBetaSq k x r J z s ≤ planeEnergy k x r J z s p w := by
  refine csInf_le ⟨0, ?_⟩ ⟨p, w, hw, rfl⟩
  rintro e ⟨p', w', _, rfl⟩
  exact planeEnergy_nonneg hs hr

theorem jonesBetaSq_mono_index {d k n : ℕ} (hk : k ≤ d)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {I J : Finset (Fin n)} {z : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hs : 0 < s) (hr : ∀ i ∈ J, 0 ≤ r i) (hIJ : I ⊆ J) :
    jonesBetaSq k x r I z s ≤ jonesBetaSq k x r J z s := by
  obtain ⟨p, w, hw, _, heq⟩ := exists_minimizing_plane hk hs hr
  rw [← heq]
  exact (jonesBetaSq_le_planeEnergy hs.le (fun i hi ↦ hr i (hIJ hi)) hw).trans
    (planeEnergy_mono_index hs.le hr hIJ)

theorem jonesBetaSq_ball_mono {d k n : ℕ} (hk : k ≤ d)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} {z₁ z₂ : EuclideanSpace ℝ (Fin d)} {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hr : ∀ i ∈ J, 0 ≤ r i)
    (hsub : ball z₁ s₁ ⊆ ball z₂ s₂) :
    s₁ ^ (k + 2) * jonesBetaSq k x r J z₁ s₁ ≤
      s₂ ^ (k + 2) * jonesBetaSq k x r J z₂ s₂ := by
  obtain ⟨p, w, hw, _, heq⟩ := exists_minimizing_plane hk hs₂ hr
  rw [← heq]
  calc s₁ ^ (k + 2) * jonesBetaSq k x r J z₁ s₁
      ≤ s₁ ^ (k + 2) * planeEnergy k x r J z₁ s₁ p w :=
        mul_le_mul_of_nonneg_left (jonesBetaSq_le_planeEnergy hs₁.le hr hw) (by positivity)
    _ ≤ s₂ ^ (k + 2) * planeEnergy k x r J z₂ s₂ p w :=
        planeEnergy_ball_mono hs₁ hs₂ hr hsub

/-- Chebyshev off-plane mass bound from `planeEnergy`. -/
theorem discreteMass_offPlane_le {d k n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} {z p : EuclideanSpace ℝ (Fin d)} {s η : ℝ}
    {w : Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hs : 0 < s) (hη : 0 < η) (hr : ∀ i ∈ J, 0 ≤ r i) :
    discreteMass k x r J {y | y ∈ ball z s ∧ η * s < ‖normalProjCLM w (y - p)‖} ≤
      η⁻¹ ^ 2 * s ^ k * planeEnergy k x r J z s p w := by
  unfold discreteMass planeEnergy
  have hcoef : η⁻¹ ^ 2 * s ^ k * s⁻¹ ^ (k + 2) = (η * s)⁻¹ ^ 2 := by
    rw [mul_inv, mul_pow, pow_add]
    have hsk : s ^ k * s⁻¹ ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hs.ne', one_pow]
    calc η⁻¹ ^ 2 * s ^ k * (s⁻¹ ^ k * s⁻¹ ^ 2)
        = (s ^ k * s⁻¹ ^ k) * (η⁻¹ ^ 2 * s⁻¹ ^ 2) := by ring
      _ = η⁻¹ ^ 2 * s⁻¹ ^ 2 := by rw [hsk, one_mul]
  rw [← mul_assoc, hcoef, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  by_cases hmem : x i ∈ ball z s ∧ η * s < ‖normalProjCLM w (x i - p)‖
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem.1]
    have hsq : (η * s) ^ 2 ≤ ‖normalProjCLM w (x i - p)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmem.2.le 2
    have hmul : (η * s)⁻¹ ^ 2 * (r i ^ k * (η * s) ^ 2) ≤
        (η * s)⁻¹ ^ 2 * (r i ^ k * ‖normalProjCLM w (x i - p)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsq (pow_nonneg (hr i hi) k)) (by positivity)
    have hsimp : (η * s)⁻¹ ^ 2 * (r i ^ k * (η * s) ^ 2) = r i ^ k := by
      have hne : η * s ≠ 0 := mul_ne_zero hη.ne' hs.ne'
      field_simp [hne]
    linarith
  · rw [Set.indicator_of_notMem hmem]
    refine mul_nonneg (by positivity) ?_
    exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (pow_nonneg (hr i hi) k) (sq_nonneg _)) (x i)

private lemma exists_orthonormal_orthogonal_to_span {d k m : ℕ}
    (_hk1 : 1 ≤ k) (_hkd : k ≤ d) (hm : m ≤ k - 1)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∃ (w : Fin (d - (k - 1)) → EuclideanSpace ℝ (Fin d)),
      Orthonormal ℝ w ∧
      ∀ v ∈ Submodule.span ℝ (Set.range u), normalProjCLM w v = 0 := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range u)
  have hW_le : Module.finrank ℝ W ≤ k - 1 := by
    have h1 : Module.finrank ℝ W ≤ (Set.range u).toFinset.card :=
      finrank_span_le_card (Set.range u)
    have h2 : (Set.range u).toFinset.card ≤ m := by
      have hsub : (Set.range u).toFinset ⊆ Finset.univ.image u := by
        intro y hy
        rcases Set.mem_toFinset.mp hy with ⟨i, rfl⟩
        exact Finset.mem_image_of_mem u (Finset.mem_univ i)
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    omega
  have hdim_sum : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = d := by
    have h := Submodule.finrank_add_finrank_orthogonal W
    simpa only [E, finrank_euclideanSpace_fin] using h
  have hperp_ge : d - (k - 1) ≤ Module.finrank ℝ Wᗮ := by omega
  let b := stdOrthonormalBasis ℝ Wᗮ
  let w : Fin (d - (k - 1)) → E :=
    fun a ↦ (b ⟨a.val, Nat.lt_of_lt_of_le a.isLt hperp_ge⟩ : E)
  have hw_orth : Orthonormal ℝ w := by
    refine ⟨fun a ↦ ?_, fun a₁ a₂ hne ↦ ?_⟩
    · dsimp only [w]
      exact b.orthonormal.1 _
    · dsimp only [w]
      have hne' :
          (⟨a₁.val, Nat.lt_of_lt_of_le a₁.isLt hperp_ge⟩ : Fin (Module.finrank ℝ Wᗮ)) ≠
          ⟨a₂.val, Nat.lt_of_lt_of_le a₂.isLt hperp_ge⟩ := fun h ↦
        hne (Fin.ext (congrArg (Fin.val (n := Module.finrank ℝ Wᗮ)) h))
      exact b.orthonormal.2 hne'
  refine ⟨w, hw_orth, fun v hv ↦ ?_⟩
  rw [normalProjCLM_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hmem : w a ∈ Wᗮ := (b ⟨a.val, Nat.lt_of_lt_of_le a.isLt hperp_ge⟩).property
  have h0 : ⟪w a, v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal W (w a)).mp hmem v hv
  rw [h0, zero_smul]

/-- Greedy extraction of `k + 1` points in `G ⊆ ball z s` that are `γ s`-affinely independent,
assuming `ball z s` is not `(γ, θ)`-degenerate and the complement of `G` in `ball z s` has mass
strictly below `θ s^k`. -/
theorem exists_affine_indep_in_subset {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J G : Finset (Fin n)} {z : EuclideanSpace ℝ (Fin d)} {s γ θ : ℝ}
    (_hs : 0 < s) (hr : ∀ i ∈ J, 0 ≤ r i)
    (hGJ : G ⊆ J)
    (_hG_ball : ∀ i ∈ G, x i ∈ ball z s)
    (hnondeg : ¬ IsPlaneDegenerate k x r J z s γ θ)
    (hcomp : discreteMass k x r (J \ G) (ball z s) < θ * s ^ k) :
    ∃ q : Fin (k + 1) → EuclideanSpace ℝ (Fin d),
      (∀ j : Fin (k + 1), ∃ i ∈ G, x i = q j) ∧
      (∀ j : Fin k, ∀ v ∈ Submodule.span ℝ
        (Set.range fun i : Fin j.val ↦ q ⟨i.val + 1, by omega⟩ - q 0),
        γ * s ≤ ‖(q j.succ - q 0) - v‖) := by
  classical
  have hstep : ∀ (p₀ : EuclideanSpace ℝ (Fin d))
      (u : Fin (d - (k - 1)) → EuclideanSpace ℝ (Fin d)),
      Orthonormal ℝ u →
      ∃ i ∈ G, γ * s < ‖normalProjCLM u (x i - p₀)‖ := by
    intro p₀ u hu
    have hge : θ * s ^ k ≤ discreteMass k x r J
        {y | y ∈ ball z s ∧ γ * s < ‖normalProjCLM u (y - p₀)‖} := by
      by_contra hlt
      push Not at hlt
      exact hnondeg ⟨p₀, u, hu, hlt⟩
    let S := {y | y ∈ ball z s ∧ γ * s < ‖normalProjCLM u (y - p₀)‖}
    have hsplit : discreteMass k x r J S =
        discreteMass k x r G S + discreteMass k x r (J \ G) S := by
      unfold discreteMass
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hGJ]
    have hcomp_S : discreteMass k x r (J \ G) S ≤ discreteMass k x r (J \ G) (ball z s) :=
      discreteMass_mono_set (fun i hi ↦ hr i (Finset.sdiff_subset hi)) (fun _ hy ↦ hy.1)
    have hG_pos : 0 < discreteMass k x r G S := by linarith
    by_contra hnone
    push Not at hnone
    have hG_zero : discreteMass k x r G S = 0 := by
      unfold discreteMass
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hnot : x i ∉ S := fun hmem ↦ not_lt_of_ge (hnone i hi) hmem.2
      exact Set.indicator_of_notMem hnot _
    linarith
  have hbuild : ∀ m : ℕ, m ≤ k + 1 →
      ∃ q : Fin m → EuclideanSpace ℝ (Fin d),
        (∀ j : Fin m, ∃ i ∈ G, x i = q j) ∧
        (∀ (j : Fin m) (hj : 0 < j.val), ∀ v ∈ Submodule.span ℝ
          (Set.range fun i : Fin (j.val - 1) ↦
            q ⟨i.val + 1, by omega⟩ - q ⟨0, Nat.lt_trans hj j.isLt⟩),
          γ * s ≤ ‖(q j - q ⟨0, Nat.lt_trans hj j.isLt⟩) - v‖) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
    | succ m ih =>
      obtain ⟨q, hqG, hqsep⟩ := ih (Nat.le_of_succ_le hm)
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · obtain ⟨u₀, hu₀⟩ :=
          exists_orthonormal_frame (d := d) (m := d - (k - 1)) (Nat.sub_le _ _)
        obtain ⟨i₀, hi₀G, _⟩ := hstep z u₀ hu₀
        refine ⟨fun _ ↦ x i₀, fun _ ↦ ⟨i₀, hi₀G, rfl⟩, fun j hj ↦ by omega⟩
      · let vecs : Fin (m - 1) → EuclideanSpace ℝ (Fin d) :=
          fun i ↦ q ⟨i.val + 1, by omega⟩ - q ⟨0, hm_pos⟩
        obtain ⟨u, hu_orth, hu_ker⟩ :=
          exists_orthonormal_orthogonal_to_span hk1 hkd (by omega : m - 1 ≤ k - 1) vecs
        obtain ⟨i_new, hi_newG, hfar⟩ := hstep (q ⟨0, hm_pos⟩) u hu_orth
        let q' : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc q (x i_new)
        have hsnoc_lt : ∀ (idx : ℕ) (h1 : idx < m) (h2 : idx < m + 1),
            q' ⟨idx, h2⟩ = q ⟨idx, h1⟩ := fun idx h1 h2 ↦ by
          have heq : (⟨idx, h2⟩ : Fin (m + 1)) = Fin.castSucc ⟨idx, h1⟩ := rfl
          dsimp only [q']
          rw [heq, Fin.snoc_castSucc]
        refine ⟨q', fun j ↦ ?_, fun j hj v hv ↦ ?_⟩
        · refine Fin.lastCases ?_ ?_ j
          · simp only [q', Fin.snoc_last]; exact ⟨i_new, hi_newG, rfl⟩
          · intro j₀; simp only [q', Fin.snoc_castSucc]; exact hqG j₀
        · refine Fin.lastCases ?_ ?_ j hj v hv
          · intro _ v hv
            have hv_vecs : v ∈ Submodule.span ℝ (Set.range vecs) := by
              have hsub_eq :
                  (Set.range fun i : Fin ((Fin.last m).val - 1) ↦
                    q' ⟨i.val + 1, by omega⟩ - q' ⟨0, Nat.zero_lt_succ m⟩) =
                  Set.range vecs := by
                ext w
                simp only [Set.mem_range, Fin.val_last]
                constructor
                · rintro ⟨i, rfl⟩
                  refine ⟨i, ?_⟩
                  dsimp only [vecs]
                  rw [hsnoc_lt (i.val + 1) (by omega) (by omega),
                    hsnoc_lt 0 hm_pos (Nat.zero_lt_succ m)]
                · rintro ⟨i, rfl⟩
                  refine ⟨i, ?_⟩
                  dsimp only [vecs]
                  rw [hsnoc_lt (i.val + 1) (by omega) (by omega),
                    hsnoc_lt 0 hm_pos (Nat.zero_lt_succ m)]
              rwa [hsub_eq] at hv
            have h0_eq : q' ⟨0, Nat.zero_lt_succ m⟩ = q ⟨0, hm_pos⟩ :=
              hsnoc_lt 0 hm_pos (Nat.zero_lt_succ m)
            have hlast_eq : q' (Fin.last m) = x i_new := by simp [q']
            rw [hlast_eq, h0_eq]
            have hproj : normalProjCLM u ((x i_new - q ⟨0, hm_pos⟩) - v) =
                normalProjCLM u (x i_new - q ⟨0, hm_pos⟩) := by
              rw [map_sub, hu_ker v hv_vecs, sub_zero]
            calc γ * s ≤ ‖normalProjCLM u (x i_new - q ⟨0, hm_pos⟩)‖ := hfar.le
              _ = ‖normalProjCLM u ((x i_new - q ⟨0, hm_pos⟩) - v)‖ := by rw [hproj]
              _ ≤ ‖(x i_new - q ⟨0, hm_pos⟩) - v‖ := norm_normalProjCLM_le hu_orth _
          · intro j₀ hj₀ v hv
            have hv_old : v ∈ Submodule.span ℝ (Set.range fun i : Fin (j₀.val - 1) ↦
                q ⟨i.val + 1, by omega⟩ - q ⟨0, Nat.lt_trans hj₀ j₀.isLt⟩) := by
              have hset : (Set.range fun i : Fin (j₀.castSucc.val - 1) ↦
                    q' ⟨i.val + 1, by omega⟩ - q' ⟨0, Nat.lt_trans hj₀ j₀.castSucc.isLt⟩) =
                  Set.range (fun i : Fin (j₀.val - 1) ↦
                    q ⟨i.val + 1, by omega⟩ - q ⟨0, Nat.lt_trans hj₀ j₀.isLt⟩) := by
                ext w
                simp only [Set.mem_range, Fin.val_castSucc]
                constructor
                · rintro ⟨i, rfl⟩
                  refine ⟨i, ?_⟩
                  rw [hsnoc_lt (i.val + 1) (by omega) (by omega),
                    hsnoc_lt 0 (Nat.lt_trans hj₀ j₀.isLt) (Nat.lt_trans hj₀ j₀.castSucc.isLt)]
                · rintro ⟨i, rfl⟩
                  refine ⟨i, ?_⟩
                  rw [hsnoc_lt (i.val + 1) (by omega) (by omega),
                    hsnoc_lt 0 (Nat.lt_trans hj₀ j₀.isLt) (Nat.lt_trans hj₀ j₀.castSucc.isLt)]
              rwa [hset] at hv
            have h0_eq : q' ⟨0, Nat.lt_trans hj₀ j₀.castSucc.isLt⟩ =
                q ⟨0, Nat.lt_trans hj₀ j₀.isLt⟩ :=
              hsnoc_lt 0 (Nat.lt_trans hj₀ j₀.isLt) (Nat.lt_trans hj₀ j₀.castSucc.isLt)
            have hj₀_eq : q' j₀.castSucc = q j₀ := by simp [q']
            rw [hj₀_eq, h0_eq]
            exact hqsep j₀ hj₀ v hv_old
  obtain ⟨q, hqG, hqsep⟩ := hbuild (k + 1) le_rfl
  refine ⟨q, hqG, fun j v hv ↦ ?_⟩
  have hj_pos : 0 < j.succ.val := Nat.succ_pos j.val
  have hsub : (Set.range fun i : Fin j.val ↦ q ⟨i.val + 1, by omega⟩ - q 0) =
      Set.range (fun i : Fin (j.succ.val - 1) ↦
        q ⟨i.val + 1, by omega⟩ - q ⟨0, Nat.lt_trans hj_pos j.succ.isLt⟩) := rfl
  rw [hsub] at hv
  exact hqsep j.succ hj_pos v hv

/-- **Non-degenerate `k`-plane tilt from `planeEnergy`**: if `ball z s` is not
`(γ, θ)`-degenerate, then any two affine `k`-planes `(p₁, w₁)` and `(p₂, w₂)` with total
energy `E` on `ball z s` are within `tiltConst k γ * √(2 E / θ)` in angle and offset. -/
theorem plane_tilt_of_not_degenerate {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} {z : EuclideanSpace ℝ (Fin d)} {s γ θ E : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hθ : 0 < θ) (hE : 0 ≤ E) (hr : ∀ i ∈ J, 0 ≤ r i)
    (hnondeg : ¬ IsPlaneDegenerate k x r J z s γ θ)
    {p₁ p₂ : EuclideanSpace ℝ (Fin d)}
    {w₁ w₂ : Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hw₁ : Orthonormal ℝ w₁) (hw₂ : Orthonormal ℝ w₂)
    (hE_ge : planeEnergy k x r J z s p₁ w₁ + planeEnergy k x r J z s p₂ w₂ ≤ E) :
    ‖tangentProjCLM w₁ - tangentProjCLM w₂‖ ≤ tiltConst k γ * Real.sqrt (2 * E / θ) ∧
    ∀ y : EuclideanSpace ℝ (Fin d),
      ‖affinePlaneProj p₁ w₁ y - affinePlaneProj p₂ w₂ y‖ ≤
        tiltConst k γ * Real.sqrt (2 * E / θ) * (‖y - z‖ + 2 * s) := by
  classical
  have hE_case : ∀ E' : ℝ, 0 < E' →
      planeEnergy k x r J z s p₁ w₁ + planeEnergy k x r J z s p₂ w₂ ≤ E' →
      ‖tangentProjCLM w₁ - tangentProjCLM w₂‖ ≤
        tiltConst k γ * Real.sqrt (2 * E' / θ) ∧
      ∀ y : EuclideanSpace ℝ (Fin d),
        ‖affinePlaneProj p₁ w₁ y - affinePlaneProj p₂ w₂ y‖ ≤
          tiltConst k γ * Real.sqrt (2 * E' / θ) * (‖y - z‖ + 2 * s) := by
    intro E' hE' hE'_ge
    set η := Real.sqrt (2 * E' / θ)
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
    let G := J.filter (fun i ↦ x i ∈ ball z s ∧
      ‖normalProjCLM w₁ (x i - p₁)‖ ≤ η * s ∧
      ‖normalProjCLM w₂ (x i - p₂)‖ ≤ η * s)
    have hcomp : discreteMass k x r (J \ G) (ball z s) < θ * s ^ k := by
      let S₁ := {y | y ∈ ball z s ∧ η * s < ‖normalProjCLM w₁ (y - p₁)‖}
      let S₂ := {y | y ∈ ball z s ∧ η * s < ‖normalProjCLM w₂ (y - p₂)‖}
      have hle_union : discreteMass k x r (J \ G) (ball z s) ≤
          discreteMass k x r J (S₁ ∪ S₂) := by
        unfold discreteMass
        have hsub : J \ G ⊆ J := Finset.sdiff_subset
        refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦
            Set.indicator_nonneg (fun _ _ ↦ pow_nonneg (hr i hi) k) (x i))
        by_cases hball : x i ∈ ball z s
        · have hnotG : i ∉ G := (Finset.mem_sdiff.mp hi).2
          have hiJ : i ∈ J := (Finset.mem_sdiff.mp hi).1
          have hor : η * s < ‖normalProjCLM w₁ (x i - p₁)‖ ∨
              η * s < ‖normalProjCLM w₂ (x i - p₂)‖ := by
            by_contra hboth
            push Not at hboth
            exact hnotG (Finset.mem_filter.mpr ⟨hiJ, hball, hboth.1, hboth.2⟩)
          have hmem : x i ∈ S₁ ∪ S₂ := by
            rcases hor with h1 | h2
            · exact Or.inl ⟨hball, h1⟩
            · exact Or.inr ⟨hball, h2⟩
          rw [Set.indicator_of_mem hball, Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hball]
          exact Set.indicator_nonneg
            (fun _ _ ↦ pow_nonneg (hr i (Finset.sdiff_subset hi)) k) (x i)
      have h1 := discreteMass_offPlane_le (x := x) (z := z) (w := w₁) (p := p₁) hs hη_pos hr
      have h2 := discreteMass_offPlane_le (x := x) (z := z) (w := w₂) (p := p₂) hs hη_pos hr
      have hη_sq : η ^ 2 = 2 * E' / θ := Real.sq_sqrt (by positivity)
      have hsum_le : discreteMass k x r J (S₁ ∪ S₂) ≤
          η⁻¹ ^ 2 * s ^ k * E' := by
        calc discreteMass k x r J (S₁ ∪ S₂)
            ≤ discreteMass k x r J S₁ + discreteMass k x r J S₂ := discreteMass_union_le hr
          _ ≤ η⁻¹ ^ 2 * s ^ k * planeEnergy k x r J z s p₁ w₁ +
                η⁻¹ ^ 2 * s ^ k * planeEnergy k x r J z s p₂ w₂ := add_le_add h1 h2
          _ = η⁻¹ ^ 2 * s ^ k *
                (planeEnergy k x r J z s p₁ w₁ + planeEnergy k x r J z s p₂ w₂) := by ring
          _ ≤ η⁻¹ ^ 2 * s ^ k * E' :=
              mul_le_mul_of_nonneg_left hE'_ge (by positivity)
      have heval : η⁻¹ ^ 2 * s ^ k * E' = (θ / 2) * s ^ k := by
        rw [inv_pow, hη_sq]
        field_simp [hE'.ne', hθ.ne']
      have hhalf_lt : (θ / 2) * s ^ k < θ * s ^ k := by
        have hsk : 0 < s ^ k := pow_pos hs k
        nlinarith
      exact hle_union.trans_lt (hsum_le.trans_lt (heval.symm ▸ hhalf_lt))
    obtain ⟨q, hqG, hqsep⟩ := exists_affine_indep_in_subset hk1 hkd hs hr
      (Finset.filter_subset _ J) (fun i hi ↦ (Finset.mem_filter.mp hi).2.1) hnondeg hcomp
    have hq_ball : ∀ j : Fin (k + 1), q j ∈ ball z s := fun j ↦ by
      obtain ⟨i, hi, hxi⟩ := hqG j
      rw [← hxi]
      exact (Finset.mem_filter.mp hi).2.1
    have hq_rad : ∀ j : Fin k, ‖q j.succ - q 0‖ ≤ 2 * s := fun j ↦ by
      have h1 : ‖q j.succ - z‖ < s := by
        simpa only [mem_ball, dist_eq_norm] using hq_ball j.succ
      have h0 : ‖q 0 - z‖ < s := by simpa only [mem_ball, dist_eq_norm] using hq_ball 0
      calc ‖q j.succ - q 0‖ = ‖(q j.succ - z) - (q 0 - z)‖ := by congr 1; abel
        _ ≤ ‖q j.succ - z‖ + ‖q 0 - z‖ := norm_sub_le _ _
        _ ≤ 2 * s := by linarith
    have hq_d1 : ∀ j : Fin (k + 1),
        ‖normalProjCLM w₁ (q j - p₁)‖ ≤ η * s := fun j ↦ by
      obtain ⟨i, hi, hxi⟩ := hqG j
      rw [← hxi]
      exact (Finset.mem_filter.mp hi).2.2.1
    have hq_d2 : ∀ j : Fin (k + 1),
        ‖normalProjCLM w₂ (q j - p₂)‖ ≤ η * s := fun j ↦ by
      obtain ⟨i, hi, hxi⟩ := hqG j
      rw [← hxi]
      exact (Finset.mem_filter.mp hi).2.2.2
    obtain ⟨hang, haff⟩ := plane_tilt_of_separated_points hkd hγ hs hη_pos.le
      hq_rad hqsep hw₁ hw₂ hq_d1 hq_d2
    refine ⟨hang, fun y ↦ (haff y).trans ?_⟩
    have hq0 : ‖z - q 0‖ < s := by
      rw [norm_sub_rev]
      simpa only [mem_ball, dist_eq_norm] using hq_ball 0
    have hyq0 : ‖y - q 0‖ + s ≤ ‖y - z‖ + 2 * s := by
      calc ‖y - q 0‖ + s = ‖(y - z) + (z - q 0)‖ + s := by congr 2; abel
        _ ≤ (‖y - z‖ + ‖z - q 0‖) + s := by gcongr; exact norm_add_le _ _
        _ ≤ ‖y - z‖ + 2 * s := by linarith
    have hc_nn : 0 ≤ tiltConst k γ * η :=
      mul_nonneg (tiltConst_pos k hγ).le hη_pos.le
    exact mul_le_mul_of_nonneg_left hyq0 hc_nn
  rcases hE.eq_or_lt with rfl | hE_pos
  · have hsqrt0 : Real.sqrt (2 * (0 : ℝ) / θ) = 0 := by simp
    rw [hsqrt0, mul_zero]
    have hforall : ∀ ε : ℝ, 0 < ε →
        ‖tangentProjCLM w₁ - tangentProjCLM w₂‖ ≤
          tiltConst k γ * Real.sqrt (2 * ε / θ) ∧
        ∀ y : EuclideanSpace ℝ (Fin d),
          ‖affinePlaneProj p₁ w₁ y - affinePlaneProj p₂ w₂ y‖ ≤
            tiltConst k γ * Real.sqrt (2 * ε / θ) * (‖y - z‖ + 2 * s) := fun ε hε ↦
      hE_case ε hε (hE_ge.trans hε.le)
    have hc_pos : 0 < tiltConst k γ := tiltConst_pos k hγ
    constructor
    · by_contra hpos
      push Not at hpos
      let ε := θ * (‖tangentProjCLM w₁ - tangentProjCLM w₂‖ /
        (2 * tiltConst k γ)) ^ 2 / 2
      have hε_pos : 0 < ε := by positivity
      have hb := (hforall ε hε_pos).1
      have hval : Real.sqrt (2 * ε / θ) =
          ‖tangentProjCLM w₁ - tangentProjCLM w₂‖ / (2 * tiltConst k γ) := by
        have heq : 2 * ε / θ =
            (‖tangentProjCLM w₁ - tangentProjCLM w₂‖ / (2 * tiltConst k γ)) ^ 2 := by
          dsimp only [ε]; field_simp [hθ.ne']
        rw [heq, Real.sqrt_sq (by positivity)]
      rw [hval] at hb
      have hsimp : tiltConst k γ *
          (‖tangentProjCLM w₁ - tangentProjCLM w₂‖ / (2 * tiltConst k γ)) =
          ‖tangentProjCLM w₁ - tangentProjCLM w₂‖ / 2 := by
        field_simp [hc_pos.ne']
      linarith
    · intro y
      rw [zero_mul]
      by_contra hpos
      push Not at hpos
      have hrad_pos : 0 < ‖y - z‖ + 2 * s := by positivity
      let ε := θ * (‖affinePlaneProj p₁ w₁ y - affinePlaneProj p₂ w₂ y‖ /
        (2 * tiltConst k γ * (‖y - z‖ + 2 * s))) ^ 2 / 2
      have hε_pos : 0 < ε := by positivity
      have hb := (hforall ε hε_pos).2 y
      have hval : Real.sqrt (2 * ε / θ) =
          ‖affinePlaneProj p₁ w₁ y - affinePlaneProj p₂ w₂ y‖ /
            (2 * tiltConst k γ * (‖y - z‖ + 2 * s)) := by
        have heq : 2 * ε / θ = (‖affinePlaneProj p₁ w₁ y - affinePlaneProj p₂ w₂ y‖ /
            (2 * tiltConst k γ * (‖y - z‖ + 2 * s))) ^ 2 := by
          dsimp only [ε]; field_simp [hθ.ne']
        rw [heq, Real.sqrt_sq (by positivity)]
      rw [hval] at hb
      have hsimp : tiltConst k γ *
          (‖affinePlaneProj p₁ w₁ y - affinePlaneProj p₂ w₂ y‖ /
            (2 * tiltConst k γ * (‖y - z‖ + 2 * s))) * (‖y - z‖ + 2 * s) =
          ‖affinePlaneProj p₁ w₁ y - affinePlaneProj p₂ w₂ y‖ / 2 := by
        field_simp [hc_pos.ne', hrad_pos.ne']
      linarith
  · exact hE_case E hE_pos hE_ge

/-- Existence of a maximal `r`-separated subset of any finite set `S` in `ℝ^d`. -/
theorem exists_maximal_separated_subset {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 0 < r) :
    ∃ Z : Finset (EuclideanSpace ℝ (Fin d)),
      Z ⊆ S ∧
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → r ≤ ‖z₁ - z₂‖) ∧
      (∀ y ∈ S, ∃ z ∈ Z, ‖y - z‖ < r) := by
  classical
  have haux : ∀ m : ℕ, ∀ A : Finset (EuclideanSpace ℝ (Fin d)), A.card ≤ m →
      ∃ Z : Finset (EuclideanSpace ℝ (Fin d)),
        Z ⊆ A ∧
        (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → r ≤ ‖z₁ - z₂‖) ∧
        (∀ y ∈ A, ∃ z ∈ Z, ‖y - z‖ < r) := by
    intro m
    induction m with
    | zero =>
      intro A hA
      have hAe : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA)
      subst hAe
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    | succ m ih =>
      intro A hA
      by_cases hAe : A = ∅
      · subst hAe
        exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
      · obtain ⟨x₀, hx₀⟩ := Finset.ne_empty_iff_nonempty.mp hAe
        let A' := A.filter (fun y ↦ r ≤ ‖y - x₀‖)
        have hlt : A'.card < A.card := by
          refine Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ A, ?_⟩)
          intro heq
          have hx₀' : x₀ ∈ A' := heq ▸ hx₀
          have h0 : r ≤ ‖x₀ - x₀‖ := (Finset.mem_filter.mp hx₀').2
          rw [sub_self, norm_zero] at h0
          linarith
        obtain ⟨Z', hZ'sub, hZ'sep, hZ'cov⟩ := ih A' (by omega)
        refine ⟨insert x₀ Z',
          Finset.insert_subset hx₀ (hZ'sub.trans (Finset.filter_subset _ A)), ?_, ?_⟩
        · intro z₁ hz₁ z₂ hz₂ hne
          rcases Finset.mem_insert.mp hz₁ with rfl | hz₁'
          · rcases Finset.mem_insert.mp hz₂ with rfl | hz₂'
            · exact absurd rfl hne
            · rw [norm_sub_rev]
              exact (Finset.mem_filter.mp (hZ'sub hz₂')).2
          · rcases Finset.mem_insert.mp hz₂ with rfl | hz₂'
            · exact (Finset.mem_filter.mp (hZ'sub hz₁')).2
            · exact hZ'sep z₁ hz₁' z₂ hz₂' hne
        · intro y hy
          by_cases hnear : ‖y - x₀‖ < r
          · exact ⟨x₀, Finset.mem_insert_self _ _, hnear⟩
          · push Not at hnear
            obtain ⟨z, hz, hlt'⟩ := hZ'cov y (Finset.mem_filter.mpr ⟨hy, hnear⟩)
            exact ⟨z, Finset.mem_insert_of_mem hz, hlt'⟩
  exact haux S.card S le_rfl

/-- Volume packing bound for pairwise disjoint open balls of varying radii in `ℝ^m`. -/
theorem sum_pow_le_of_disjoint_balls {m : ℕ} {ι : Type*} (I : Finset ι)
    (q : ι → EuclideanSpace ℝ (Fin m)) (s : ι → ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (R : ℝ)
    (hR : 0 ≤ R) (hs : ∀ i ∈ I, 0 < s i)
    (hin : ∀ i ∈ I, ball (q i) (s i) ⊆ ball c R)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ball (q i) (s i)) (ball (q j) (s j))) :
    ∑ i ∈ I, s i ^ m ≤ R ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero]
    have hcard : I.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
      by_contra hne
      have hd := hdisj i hi j hj hne
      have h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ ball (q i) (s i) := by
        rw [mem_ball, Subsingleton.elim (0 : EuclideanSpace ℝ (Fin 0)) (q i), dist_self]
        exact hs i hi
      have h0' : (0 : EuclideanSpace ℝ (Fin 0)) ∈ ball (q j) (s j) := by
        rw [mem_ball, Subsingleton.elim (0 : EuclideanSpace ℝ (Fin 0)) (q j), dist_self]
        exact hs j hj
      exact Set.disjoint_left.mp hd h0 h0'
    simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let E := EuclideanSpace ℝ (Fin m)
    have hpw : Set.PairwiseDisjoint (I : Set ι) (fun i ↦ ball (q i) (s i)) :=
      fun i hi j hj hne ↦ hdisj i hi j hj hne
    have hsub : (⋃ i ∈ (I : Set ι), ball (q i) (s i)) ⊆ ball c R :=
      Set.iUnion₂_subset fun i hi ↦ hin i hi
    have hmeas : ∑ i ∈ I, volume (ball (q i) (s i)) ≤ volume (ball c R) := by
      rw [← MeasureTheory.measure_biUnion_finset hpw (fun _ _ ↦ measurableSet_ball)]
      exact measure_mono hsub
    have hvol_i : ∀ i ∈ I, volume (ball (q i) (s i)) =
        ENNReal.ofReal (s i ^ m) * volume (ball (0 : E) 1) := fun i hi ↦ by
      rw [Measure.addHaar_ball _ _ (hs i hi).le, finrank_euclideanSpace_fin]
    have hvol_R : volume (ball c R) = ENNReal.ofReal (R ^ m) * volume (ball (0 : E) 1) := by
      rcases hR.eq_or_lt with rfl | hRpos
      · rw [Metric.ball_zero, measure_empty, zero_pow hm.ne', ENNReal.ofReal_zero, zero_mul]
      · rw [Measure.addHaar_ball _ _ hRpos.le, finrank_euclideanSpace_fin]
    have hsum_eq : ∑ i ∈ I, volume (ball (q i) (s i)) =
        ENNReal.ofReal (∑ i ∈ I, s i ^ m) * volume (ball (0 : E) 1) := by
      rw [Finset.sum_congr rfl hvol_i, ← Finset.sum_mul,
        ENNReal.ofReal_sum_of_nonneg (fun i hi ↦ pow_nonneg (hs i hi).le m)]
    rw [hsum_eq, hvol_R] at hmeas
    have hunit_pos : 0 < (volume (ball (0 : E) 1)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
    have hR_fin : ENNReal.ofReal (R ^ m) * volume (ball (0 : E) 1) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
    have htoReal := ENNReal.toReal_mono hR_fin hmeas
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun i hi ↦ pow_nonneg (hs i hi).le m),
      ENNReal.toReal_ofReal (pow_nonneg hR m)] at htoReal
    exact (mul_le_mul_iff_left₀ hunit_pos).mp htoReal

/-- Covering of a finite point set inside the `(γ s)`-neighborhood of a `(k - 1)`-plane inside
`ball z s` by at most `(2 / γ)^(k - 1)` balls of radius `4 γ s` centered at points of the set. -/
theorem exists_tube_net_cover {d k : ℕ} (_hk1 : 1 ≤ k) (hkd : k ≤ d)
    {z p₀ : EuclideanSpace ℝ (Fin d)} {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {u : Fin (d - (k - 1)) → EuclideanSpace ℝ (Fin d)} (hu : Orthonormal ℝ u)
    (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hS : ∀ y ∈ S, y ∈ ball z s ∧ ‖normalProjCLM u (y - p₀)‖ ≤ γ * s) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)),
      C ⊆ S ∧
      (C.card : ℝ) ≤ (2 / γ) ^ (k - 1) ∧
      ∀ y ∈ S, ∃ c ∈ C, y ∈ ball c (4 * γ * s) := by
  classical
  have hr_pos : 0 < 4 * γ * s := by positivity
  obtain ⟨C, hCS, hCsep, hCcov⟩ := exists_maximal_separated_subset S hr_pos
  obtain ⟨ι, hι_ker, hι_surj⟩ :=
    exists_orthonormal_tangent_isometry (Nat.sub_le_of_le_add (by omega)) hu
  have hproj : ∀ y : EuclideanSpace ℝ (Fin d),
      ∃ q : EuclideanSpace ℝ (Fin (k - 1)), ι q = tangentProjCLM u (y - p₀) := fun y ↦
    hι_surj _ (normalProjCLM_tangentProjCLM hu _)
  choose φ hφ using hproj
  have hφ_dist : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin d),
      ‖φ y₁ - φ y₂‖ = ‖tangentProjCLM u (y₁ - y₂)‖ := fun y₁ y₂ ↦ by
    rw [← ι.norm_map, map_sub, hφ y₁, hφ y₂, ← map_sub]
    congr 2; abel
  have hφ_inj : Set.InjOn φ (C : Set (EuclideanSpace ℝ (Fin d))) := by
    intro c₁ hc₁ c₂ hc₂ heq
    by_contra hne
    have hsep := hCsep c₁ hc₁ c₂ hc₂ hne
    have hnorm_diff : ‖normalProjCLM u (c₁ - c₂)‖ ≤ 2 * γ * s := by
      have hrew : normalProjCLM u (c₁ - c₂) =
          normalProjCLM u (c₁ - p₀) - normalProjCLM u (c₂ - p₀) := by
        rw [← map_sub]; congr 1; abel
      rw [hrew]
      calc ‖normalProjCLM u (c₁ - p₀) - normalProjCLM u (c₂ - p₀)‖
          ≤ ‖normalProjCLM u (c₁ - p₀)‖ +
            ‖normalProjCLM u (c₂ - p₀)‖ := norm_sub_le _ _
        _ ≤ γ * s + γ * s := add_le_add (hS c₁ (hCS hc₁)).2 (hS c₂ (hCS hc₂)).2
        _ = 2 * γ * s := by ring
    have htan_ge : 2 * γ * s ≤ ‖tangentProjCLM u (c₁ - c₂)‖ := by
      have htri : ‖c₁ - c₂‖ ≤
          ‖tangentProjCLM u (c₁ - c₂)‖ + ‖normalProjCLM u (c₁ - c₂)‖ := by
        have hsum :
            c₁ - c₂ = tangentProjCLM u (c₁ - c₂) + normalProjCLM u (c₁ - c₂) := by
          rw [tangentProjCLM_apply]; abel
        conv_lhs => rw [hsum]
        exact norm_add_le _ _
      linarith
    have h0 : ‖φ c₁ - φ c₂‖ = 0 := by rw [heq, sub_self, norm_zero]
    rw [hφ_dist] at h0
    linarith
  let Q : Finset (EuclideanSpace ℝ (Fin (k - 1))) := C.image φ
  have hQ_card : Q.card = C.card := Finset.card_image_of_injOn hφ_inj
  have hQ_sep :
      ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → 2 * γ * s ≤ ‖q₁ - q₂‖ := by
    intro q₁ hq₁ q₂ hq₂ hne
    rcases Finset.mem_image.mp hq₁ with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨c₂, hc₂, rfl⟩
    have hcne : c₁ ≠ c₂ := fun h ↦ hne (congrArg φ h)
    rw [hφ_dist]
    have hsep := hCsep c₁ hc₁ c₂ hc₂ hcne
    have hnorm_diff : ‖normalProjCLM u (c₁ - c₂)‖ ≤ 2 * γ * s := by
      have hrew : normalProjCLM u (c₁ - c₂) =
          normalProjCLM u (c₁ - p₀) - normalProjCLM u (c₂ - p₀) := by
        rw [← map_sub]; congr 1; abel
      rw [hrew]
      calc ‖normalProjCLM u (c₁ - p₀) - normalProjCLM u (c₂ - p₀)‖
          ≤ ‖normalProjCLM u (c₁ - p₀)‖ +
            ‖normalProjCLM u (c₂ - p₀)‖ := norm_sub_le _ _
        _ ≤ γ * s + γ * s := add_le_add (hS c₁ (hCS hc₁)).2 (hS c₂ (hCS hc₂)).2
        _ = 2 * γ * s := by ring
    have htri : ‖c₁ - c₂‖ ≤
        ‖tangentProjCLM u (c₁ - c₂)‖ + ‖normalProjCLM u (c₁ - c₂)‖ := by
      have hsum :
          c₁ - c₂ = tangentProjCLM u (c₁ - c₂) + normalProjCLM u (c₁ - c₂) := by
        rw [tangentProjCLM_apply]; abel
      conv_lhs => rw [hsum]
      exact norm_add_le _ _
    linarith
  have hQ_in : ∀ q ∈ Q, ‖φ z - q‖ < s := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨c, hc, rfl⟩
    rw [hφ_dist]
    have hcball : ‖c - z‖ < s := by
      simpa only [mem_ball, dist_eq_norm] using (hS c (hCS hc)).1
    calc ‖tangentProjCLM u (z - c)‖ ≤ ‖z - c‖ := norm_tangentProjCLM_le hu _
      _ = ‖c - z‖ := norm_sub_rev _ _
      _ < s := hcball
  have hpack := card_separated_in_ball_le (y := φ z) (r := 2 * γ * s) (R := s)
    (by positivity) hs.le hQ_sep hQ_in
  have hbase : 2 * s / (2 * γ * s) + 1 ≤ 2 / γ := by
    have h1 : 2 * s / (2 * γ * s) = 1 / γ := by field_simp [hs.ne', hγ.ne']
    have h2 : (1 : ℝ) ≤ 1 / γ := (one_le_div hγ).mpr hγ1
    have h3 : 2 / γ = 1 / γ + 1 / γ := by ring
    linarith
  refine ⟨C, hCS, ?_, fun y hy ↦ ?_⟩
  · rw [← hQ_card]
    calc (Q.card : ℝ) ≤ (2 * s / (2 * γ * s) + 1) ^ (k - 1) := hpack
      _ ≤ (2 / γ) ^ (k - 1) := pow_le_pow_left₀ (by positivity) hbase _
  · obtain ⟨c, hc, hlt⟩ := hCcov y hy
    exact ⟨c, hc, by simpa only [mem_ball, dist_eq_norm] using hlt⟩

/-- Large-ball packing inside a `(γ s)`-tube around a `(k - 1)`-plane: separated balls inside
`ball z s` within `γ s` of a `(k - 1)`-plane with radii `10 γ s < r i ≤ s` have total `k`-mass
at most `20^(k - 1) s^k`. -/
theorem sum_pow_le_in_tube_large {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {I : Finset (Fin n)} {z p₀ : EuclideanSpace ℝ (Fin d)} {s γ : ℝ}
    (hs : 0 < s) (hγ : 0 < γ)
    {u : Fin (d - (k - 1)) → EuclideanSpace ℝ (Fin d)} (hu : Orthonormal ℝ u)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → r i / 5 + r j / 5 ≤ ‖x i - x j‖)
    (hin : ∀ i ∈ I, x i ∈ ball z s ∧ ‖normalProjCLM u (x i - p₀)‖ ≤ γ * s)
    (hr_lo : ∀ i ∈ I, 10 * γ * s < r i)
    (hr_hi : ∀ i ∈ I, r i ≤ s) :
    ∑ i ∈ I, r i ^ k ≤ (20 : ℝ) ^ (k - 1) * s ^ k := by
  obtain ⟨ι, _, hι_surj⟩ :=
    exists_orthonormal_tangent_isometry (Nat.sub_le_of_le_add (by omega)) hu
  have hproj : ∀ y : EuclideanSpace ℝ (Fin d),
      ∃ q : EuclideanSpace ℝ (Fin (k - 1)), ι q = tangentProjCLM u (y - p₀) := fun y ↦
    hι_surj _ (normalProjCLM_tangentProjCLM hu _)
  choose φ hφ using hproj
  have hφ_dist : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin d),
      ‖φ y₁ - φ y₂‖ = ‖tangentProjCLM u (y₁ - y₂)‖ := fun y₁ y₂ ↦ by
    rw [← ι.norm_map, map_sub, hφ y₁, hφ y₂, ← map_sub]
    congr 2; abel
  have hr_pos : ∀ i ∈ I, 0 < r i := fun i hi ↦ lt_trans (by positivity) (hr_lo i hi)
  have hball_in : ∀ i ∈ I, ball (φ (x i)) (r i / 10) ⊆ ball (φ z) (2 * s) := by
    intro i hi q hq
    rw [mem_ball, dist_eq_norm] at hq ⊢
    have hxi : ‖x i - z‖ < s := by
      simpa only [mem_ball, dist_eq_norm] using (hin i hi).1
    have hmid : ‖φ (x i) - φ z‖ < s := by
      rw [hφ_dist]
      exact (norm_tangentProjCLM_le hu _).trans_lt hxi
    have hri : r i ≤ s := hr_hi i hi
    calc ‖q - φ z‖ = ‖(q - φ (x i)) + (φ (x i) - φ z)‖ := by congr 1; abel
      _ ≤ ‖q - φ (x i)‖ + ‖φ (x i) - φ z‖ := norm_add_le _ _
      _ < r i / 10 + s := add_lt_add hq hmid
      _ ≤ 2 * s := by linarith
  have hball_disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (ball (φ (x i)) (r i / 10)) (ball (φ (x j)) (r j / 10)) := by
    intro i hi j hj hne
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm, hφ_dist]
    have hdist := hsep i hi j hj hne
    have hnorm_diff : ‖normalProjCLM u (x i - x j)‖ ≤ 2 * γ * s := by
      have hrew : normalProjCLM u (x i - x j) =
          normalProjCLM u (x i - p₀) - normalProjCLM u (x j - p₀) := by
        rw [← map_sub]; congr 1; abel
      rw [hrew]
      calc ‖normalProjCLM u (x i - p₀) - normalProjCLM u (x j - p₀)‖
          ≤ ‖normalProjCLM u (x i - p₀)‖ +
            ‖normalProjCLM u (x j - p₀)‖ := norm_sub_le _ _
        _ ≤ γ * s + γ * s := add_le_add (hin i hi).2 (hin j hj).2
        _ = 2 * γ * s := by ring
    have htri : ‖x i - x j‖ ≤
        ‖tangentProjCLM u (x i - x j)‖ + ‖normalProjCLM u (x i - x j)‖ := by
      have hsum : x i - x j =
          tangentProjCLM u (x i - x j) + normalProjCLM u (x i - x j) := by
        rw [tangentProjCLM_apply]; abel
      conv_lhs => rw [hsum]
      exact norm_add_le _ _
    have hlo1 := hr_lo i hi
    have hlo2 := hr_lo j hj
    linarith
  have hpack := sum_pow_le_of_disjoint_balls I (fun i ↦ φ (x i)) (fun i ↦ r i / 10)
    (φ z) (2 * s) (by positivity) (fun i hi ↦ by linarith [hr_pos i hi]) hball_in hball_disj
  have hkm1 : ∑ i ∈ I, r i ^ (k - 1) ≤ (20 : ℝ) ^ (k - 1) * s ^ (k - 1) := by
    have h1 : ∑ i ∈ I, r i ^ (k - 1) =
        (10 : ℝ) ^ (k - 1) * ∑ i ∈ I, (r i / 10) ^ (k - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_pow, mul_div_cancel₀ _ (by positivity)]
    rw [h1]
    calc (10 : ℝ) ^ (k - 1) * ∑ i ∈ I, (r i / 10) ^ (k - 1)
        ≤ (10 : ℝ) ^ (k - 1) * (2 * s) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left hpack (by positivity)
      _ = (20 : ℝ) ^ (k - 1) * s ^ (k - 1) := by
          rw [mul_pow, ← mul_assoc, ← mul_pow]; norm_num
  have hpow : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
  calc ∑ i ∈ I, r i ^ k
      = ∑ i ∈ I, r i ^ (k - 1) * r i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => rw [hpow, pow_succ]
    _ ≤ ∑ i ∈ I, r i ^ (k - 1) * s :=
        Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (hr_hi i hi) (pow_nonneg (hr_pos i hi).le _)
    _ = (∑ i ∈ I, r i ^ (k - 1)) * s := (Finset.sum_mul _ _ _).symm
    _ ≤ ((20 : ℝ) ^ (k - 1) * s ^ (k - 1)) * s := mul_le_mul_of_nonneg_right hkm1 hs.le
    _ = (20 : ℝ) ^ (k - 1) * s ^ k := by
        rw [mul_assoc]
        congr 1
        conv_rhs => rw [hpow, pow_succ]

@[simp]
theorem discreteMass_empty {d k n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    discreteMass k x r ∅ S = 0 := by
  simp [discreteMass]

@[simp]
theorem planeEnergy_empty {d k n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (w : Fin (d - k) → EuclideanSpace ℝ (Fin d)) :
    planeEnergy k x r ∅ z s p w = 0 := by
  simp [planeEnergy]

/-- Exact affine rescaling identity for `planeEnergy`. -/
theorem planeEnergy_rescale {d k n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
    (J : Finset (Fin n)) (y₀ z p : EuclideanSpace ℝ (Fin d)) {a s : ℝ}
    (ha : 0 < a) (w : Fin (d - k) → EuclideanSpace ℝ (Fin d)) :
    planeEnergy k (fun i ↦ a⁻¹ • (x i - y₀)) (fun i ↦ a⁻¹ * r i) J
        (a⁻¹ • (z - y₀)) s (a⁻¹ • (p - y₀)) w =
      planeEnergy k x r J z (a * s) p w := by
  unfold planeEnergy
  have hmem : ∀ i : Fin n,
      (a⁻¹ • (x i - y₀) ∈ ball (a⁻¹ • (z - y₀)) s) ↔
        (x i ∈ ball z (a * s)) := fun i ↦ by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm]
    have hsub : a⁻¹ • (x i - y₀) - a⁻¹ • (z - y₀) = a⁻¹ • (x i - z) := by
      rw [← smul_sub]; congr 1; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    constructor
    · intro h
      have := mul_lt_mul_of_pos_left h ha
      rwa [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at this
    · intro h
      have := mul_lt_mul_of_pos_left h (inv_pos.mpr ha)
      rwa [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at this
  have hsum : ∑ i ∈ J, (ball (a⁻¹ • (z - y₀)) s).indicator
        (fun _ ↦ (a⁻¹ * r i) ^ k *
          ‖normalProjCLM w (a⁻¹ • (x i - y₀) - a⁻¹ • (p - y₀))‖ ^ 2)
        (a⁻¹ • (x i - y₀)) =
      a⁻¹ ^ (k + 2) * ∑ i ∈ J, (ball z (a * s)).indicator
        (fun _ ↦ r i ^ k * ‖normalProjCLM w (x i - p)‖ ^ 2) (x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i ∈ ball z (a * s)
    · have hi' : a⁻¹ • (x i - y₀) ∈ ball (a⁻¹ • (z - y₀)) s := (hmem i).mpr hi
      rw [Set.indicator_of_mem hi', Set.indicator_of_mem hi]
      have hsub : a⁻¹ • (x i - y₀) - a⁻¹ • (p - y₀) = a⁻¹ • (x i - p) := by
        rw [← smul_sub]; congr 1; abel
      rw [hsub, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
        mul_pow, mul_pow, pow_add]
      ring
    · have hi' : a⁻¹ • (x i - y₀) ∉ ball (a⁻¹ • (z - y₀)) s :=
        fun h ↦ hi ((hmem i).mp h)
      rw [Set.indicator_of_notMem hi', Set.indicator_of_notMem hi, mul_zero]
  rw [hsum, ← mul_assoc, ← mul_pow, ← mul_inv, mul_comm s a]

/-- Exact affine rescaling identity for `jonesBetaSq`. -/
theorem jonesBetaSq_rescale {d k n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
    (J : Finset (Fin n)) (y₀ z : EuclideanSpace ℝ (Fin d)) {a s : ℝ} (ha : 0 < a) :
    jonesBetaSq k (fun i ↦ a⁻¹ • (x i - y₀)) (fun i ↦ a⁻¹ * r i) J
        (a⁻¹ • (z - y₀)) s =
      jonesBetaSq k x r J z (a * s) := by
  unfold jonesBetaSq
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p', w, hw, rfl⟩
    refine ⟨y₀ + a • p', w, hw, ?_⟩
    have hp : a⁻¹ • ((y₀ + a • p') - y₀) = p' := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    rw [← planeEnergy_rescale x r J y₀ z (y₀ + a • p') ha w, hp]
  · rintro ⟨p, w, hw, rfl⟩
    refine ⟨a⁻¹ • (p - y₀), w, hw, ?_⟩
    exact (planeEnergy_rescale x r J y₀ z p ha w).symm

end
