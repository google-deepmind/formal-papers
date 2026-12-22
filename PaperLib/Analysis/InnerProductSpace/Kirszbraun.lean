module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Kirszbraun's Lipschitz Extension Theorem

Kirszbraun's ball-intersection property and Lipschitz extension theorem for real inner product
spaces and real Hilbert spaces, proved without weak compactness or finite-dimensionality
assumptions.

For any finite family of pairs `(x i, y i)` in real inner product spaces `E, F` satisfying
`‖y i - y j‖ ≤ K * ‖x i - x j‖` (`K ≥ 0`), every point `x₀ : E` admits a point
`y₀ ∈ convexHull ℝ (y '' s)` satisfying `‖y₀ - y i‖ ≤ K * ‖x₀ - x i‖` for all `i ∈ s`,
proved by minimizing `z ↦ sup' i ∈ s, (‖z - y i‖ ^ 2 - K ^ 2 * ‖x₀ - x i‖ ^ 2)` on the compact
convex hull of `y '' s` and applying the Hilbert projection characterization to the active
face.

To pass from finite intersections to arbitrary families in a complete real Hilbert space `F`,
we establish an elementary finite-intersection theorem for families of closed convex subsets
containing a bounded member: minimizing the norm over each finite subintersection and applying
the parallelogram law yields a monotone Cauchy sequence converging to a common point. Combining
this with Zorn's lemma on partial `K`-Lipschitz graphs yields Kirszbraun's extension theorem
preserving both the Lipschitz constant `K` and containment in `closure (convexHull ℝ (f '' s))`.

## Main declarations

* `InnerProductSpace.exists_mem_convexHull_norm_sub_le`,
  `InnerProductSpace.nonempty_biInter_closedBall_of_norm_sub_le`: finite Kirszbraun one-point
  extension into the convex hull and finite closed-ball intersection property in arbitrary real
  inner product spaces.
* `InnerProductSpace.nonempty_iInter_of_finite_inter_isClosed_convex`,
  `InnerProductSpace.nonempty_iInter_closedBall_of_norm_sub_le`,
  `LipschitzOnWith.exists_mem_closed_convex_norm_sub_le`: elementary Hilbert-space finite
  intersection property for closed convex sets with a bounded member, infinite Kirszbraun
  ball-intersection theorem, and one-point Lipschitz extension into any closed convex target.
* `LipschitzOnWith.exists_kirszbraun_extension_range_subset`,
  `LipschitzOnWith.exists_kirszbraun_extension`,
  `InnerProductSpace.exists_dist_le_mul_extension`,
  `InnerProductSpace.exists_lipschitzWith_extension_subtype`: Kirszbraun's global Lipschitz
  extension theorem for maps from a real inner product space to a real Hilbert space, with
  closed-convex-hull range control, real-constant form, and subtype-domain form.
* `InnerProductSpace.exists_kirszbraun_extension_euclidean_fin_two`,
  `InnerProductSpace.not_exists_lipschitzWith_lt_extension`,
  `InnerProductSpace.exists_lipschitzOnWith_supNorm_fin_two_no_extension`: nontrivial positive
  Euclidean witness, sharpness of the Lipschitz constant, and a two-dimensional `ℓ^∞` to
  Euclidean counterexample showing the inner-product hypothesis cannot be dropped.

## References

* Konstantin Makarychev, Yury Makarychev, *A Union of Euclidean Metric Spaces is Euclidean*,
  arXiv:1602.08426 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

section FiniteKirszbraun

namespace InnerProductSpace

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Continuity of a finite nonempty pointwise supremum of continuous real-valued functions. -/
private lemma continuous_finset_sup'_real {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : α → ι → ℝ} (hf : ∀ i ∈ s, Continuous (fun a ↦ f a i)) :
    Continuous (fun a ↦ s.sup' hs (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert i t hi ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf i (Finset.mem_singleton_self i)
    · have h1 : Continuous (fun a ↦ f a i) := hf i (Finset.mem_insert_self i t)
      have h2 : Continuous (fun a ↦ t.sup' ht (f a)) :=
        ih ht fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simpa only [Finset.sup'_insert ht] using h1.sup h2

/-- Step 1 of finite Kirszbraun: a minimizer `z₀ ∈ convexHull ℝ (y '' s)` of
`z ↦ s.sup' hs (fun i ↦ ‖z - y i‖ ^ 2 - ‖x₀ - x i‖ ^ 2)` belongs to the convex hull of the
active points `y '' A`. -/
private lemma mem_convexHull_active_of_isMinOn {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {x : ι → E} {y : ι → F} {x₀ : E} {z₀ : F}
    (hz₀C : z₀ ∈ convexHull ℝ (y '' (s : Set ι)))
    (hz₀_min : IsMinOn (fun z ↦ s.sup' hs (fun i ↦ ‖z - y i‖ ^ 2 - ‖x₀ - x i‖ ^ 2))
      (convexHull ℝ (y '' (s : Set ι))) z₀) :
    let φ : F → ι → ℝ := fun z i ↦ ‖z - y i‖ ^ 2 - ‖x₀ - x i‖ ^ 2
    let M : ℝ := s.sup' hs (φ z₀)
    z₀ ∈ convexHull ℝ (y '' ((s.filter (fun i ↦ φ z₀ i = M) : Finset ι) : Set ι)) := by
  classical
  intro φ M
  let C : Set F := convexHull ℝ (y '' (s : Set ι))
  let A : Finset ι := s.filter (fun i ↦ φ z₀ i = M)
  have hAs : A ⊆ s := Finset.filter_subset _ s
  have hA_ne : A.Nonempty := by
    obtain ⟨i, hi, him⟩ := Finset.exists_mem_eq_sup' hs (φ z₀)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, him.symm⟩⟩
  let KA : Set F := convexHull ℝ (y '' (A : Set ι))
  have hKA_ne : KA.Nonempty := convexHull_nonempty_iff.mpr (hA_ne.to_set.image y)
  have hKA_comp : IsCompact KA := (A.finite_toSet.image y).isCompact_convexHull ℝ
  have hKA_conv : Convex ℝ KA := convex_convexHull ℝ _
  have hKA_sub : KA ⊆ C := convexHull_mono (image_mono (Finset.coe_subset.mpr hAs))
  obtain ⟨p, hpKA, hp_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hKA_ne hKA_comp.isComplete hKA_conv z₀
  have hp_proj : ∀ w ∈ KA, ⟪z₀ - p, w - p⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hKA_conv hpKA).mp hp_min
  by_contra hz₀_not
  have hne : z₀ ≠ p := fun h ↦ hz₀_not (show z₀ ∈ KA from h.symm ▸ hpKA)
  have hδ : 0 < ‖z₀ - p‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  have hex_t : ∀ i ∈ s \ A, ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ∀ u ∈ Ioo (0 : ℝ) t, φ (z₀ + u • (p - z₀)) i < M := by
    intro i hi
    have his : i ∈ s := (Finset.mem_sdiff.mp hi).1
    have hiA : i ∉ A := (Finset.mem_sdiff.mp hi).2
    have hlt : φ z₀ i < M := by
      have hle : φ z₀ i ≤ M := Finset.le_sup' (φ z₀) his
      exact lt_of_le_of_ne hle fun heq ↦ hiA (Finset.mem_filter.mpr ⟨his, heq⟩)
    have hcont_i : Continuous (fun u : ℝ ↦ φ (z₀ + u • (p - z₀)) i) := by
      dsimp only [φ]; fun_prop
    have hopen : IsOpen {u : ℝ | φ (z₀ + u • (p - z₀)) i < M} :=
      isOpen_lt hcont_i continuous_const
    have h0 : (0 : ℝ) ∈ {u : ℝ | φ (z₀ + u • (p - z₀)) i < M} := by simpa using hlt
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
    refine ⟨min (1 / 2) ε, lt_min (by norm_num) hε, lt_of_le_of_lt (min_le_left _ _) (by norm_num),
      fun u hu ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]
    exact lt_of_lt_of_le hu.2 (min_le_right _ _)
  choose τ hτ_pos hτ_lt hτ_bound using fun i : {i // i ∈ s \ A} ↦ hex_t i.val i.property
  let t : ℝ := if h : (s \ A).Nonempty then
    (Finset.univ.image (fun i : {i // i ∈ s \ A} ↦ τ i)).min'
      (by
        obtain ⟨i, hi⟩ := h
        exact ⟨τ ⟨i, hi⟩, Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩⟩) / 2
    else 1 / 2
  have ht_pos : 0 < t := by
    dsimp only [t]
    split_ifs with h
    · apply half_pos
      rw [Finset.lt_min'_iff]
      rintro _ hmem
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hmem
      exact hτ_pos j
    · norm_num
  have ht_lt_one : t < 1 := by
    dsimp only [t]
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      have hmin_le : (Finset.univ.image (fun j : {j // j ∈ s \ A} ↦ τ j)).min' _ ≤ τ ⟨i, hi⟩ :=
        Finset.min'_le _ _
          (Finset.mem_image.mpr ⟨(⟨i, hi⟩ : {j // j ∈ s \ A}), Finset.mem_univ _, rfl⟩)
      linarith [hτ_lt ⟨i, hi⟩]
    · norm_num
  let zt : F := z₀ + t • (p - z₀)
  have hztC : zt ∈ C := by
    have heq : zt = (1 - t) • z₀ + t • p := by
      dsimp only [zt]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq]
    exact (convex_convexHull ℝ _) hz₀C (hKA_sub hpKA) (by linarith) ht_pos.le (by ring)
  have hΦ_lt : s.sup' hs (φ zt) < M := by
    rw [Finset.sup'_lt_iff]
    intro i hi
    by_cases hiA : i ∈ A
    · have hφ_eq : φ z₀ i = M := (Finset.mem_filter.mp hiA).2
      have hyi_KA : y i ∈ KA := subset_convexHull ℝ _ ⟨i, hiA, rfl⟩
      have hinner : ⟪z₀ - y i, p - z₀⟫_ℝ ≤ -‖z₀ - p‖ ^ 2 := by
        have h1 : z₀ - y i = (z₀ - p) - (y i - p) := by abel
        have h2 : p - z₀ = -(z₀ - p) := by abel
        rw [h1, h2, inner_sub_left, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq,
          real_inner_comm (z₀ - p) (y i - p)]
        linarith [hp_proj (y i) hyi_KA]
      have hzt_sub : zt - y i = (z₀ - y i) + t • (p - z₀) := by dsimp only [zt]; abel
      have hnorm_sq : ‖zt - y i‖ ^ 2 =
          ‖z₀ - y i‖ ^ 2 + 2 * t * ⟪z₀ - y i, p - z₀⟫_ℝ + t ^ 2 * ‖z₀ - p‖ ^ 2 := by
        rw [hzt_sub, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
          norm_sub_rev p z₀]
        ring
      have hstep : φ zt i ≤ M - t * (2 - t) * ‖z₀ - p‖ ^ 2 := by
        dsimp only [φ] at hφ_eq ⊢
        nlinarith
      have h2t : 0 < 2 - t := by linarith
      have hpos : 0 < t * (2 - t) * ‖z₀ - p‖ ^ 2 := by positivity
      linarith
    · have hisA : i ∈ s \ A := Finset.mem_sdiff.mpr ⟨hi, hiA⟩
      have ht_lt_τ : t < τ ⟨i, hisA⟩ := by
        have hne_sA : (s \ A).Nonempty := ⟨i, hisA⟩
        simp only [t, hne_sA, ↓reduceDIte]
        have hmin_le :
            (Finset.univ.image (fun j : {j // j ∈ s \ A} ↦ τ j)).min' _ ≤ τ ⟨i, hisA⟩ :=
          Finset.min'_le _ _
            (Finset.mem_image.mpr ⟨(⟨i, hisA⟩ : {j // j ∈ s \ A}), Finset.mem_univ _, rfl⟩)
        linarith [hτ_pos ⟨i, hisA⟩]
      exact hτ_bound ⟨i, hisA⟩ t ⟨ht_pos, ht_lt_τ⟩
  exact not_lt_of_ge (hz₀_min hztC) hΦ_lt

end

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Step 2 of finite Kirszbraun: double-sum polarization over an active convex combination forces
the minimax value `M` to be nonpositive. -/
private lemma active_value_nonpos_of_mem_convexHull {ι : Type*} {A : Finset ι} (hA_ne : A.Nonempty)
    {x : ι → E} {y : ι → F} {x₀ : E} {z₀ : F} {M : ℝ}
    (hxy : ∀ i ∈ A, ∀ j ∈ A, ‖y i - y j‖ ≤ ‖x i - x j‖)
    (hact : ∀ i ∈ A, ‖z₀ - y i‖ ^ 2 - ‖x₀ - x i‖ ^ 2 = M)
    (hz₀A : z₀ ∈ convexHull ℝ (y '' (A : Set ι))) : M ≤ 0 := by
  classical
  let B : Finset F := A.image y
  have hz₀B : z₀ ∈ convexHull ℝ (B : Set F) := by
    simpa only [B, Finset.coe_image] using hz₀A
  obtain ⟨v, hv_nonneg, hv_sum, hv_comb⟩ := Finset.mem_convexHull'.mp hz₀B
  have hidx : ∀ q ∈ B, ∃ i ∈ A, y i = q := fun q hq ↦ Finset.mem_image.mp hq
  choose idx hidxA hidx_eq using fun q : {q // q ∈ B} ↦ hidx q.val q.property
  let f_idx : F → ι := fun q ↦ if hq : q ∈ B then idx ⟨q, hq⟩ else hA_ne.choose
  have hf_mem : ∀ q ∈ B, f_idx q ∈ A := fun q hq ↦ by simp [f_idx, hq, hidxA]
  have hf_eq : ∀ q ∈ B, y (f_idx q) = q := fun q hq ↦ by simp [f_idx, hq, hidx_eq]
  have hpair : ∀ p ∈ B, ∀ q ∈ B,
      M + ⟪x (f_idx p) - x₀, x (f_idx q) - x₀⟫_ℝ ≤ ⟪p - z₀, q - z₀⟫_ℝ := by
    intro p hp q hq
    have hpA := hf_mem p hp
    have hqA := hf_mem q hq
    have hpM : ‖p - z₀‖ ^ 2 - ‖x (f_idx p) - x₀‖ ^ 2 = M := by
      have h := hact (f_idx p) hpA
      rwa [hf_eq p hp, norm_sub_rev z₀ p, norm_sub_rev x₀ (x (f_idx p))] at h
    have hqM : ‖q - z₀‖ ^ 2 - ‖x (f_idx q) - x₀‖ ^ 2 = M := by
      have h := hact (f_idx q) hqA
      rwa [hf_eq q hq, norm_sub_rev z₀ q, norm_sub_rev x₀ (x (f_idx q))] at h
    have hnorm_le : ‖p - q‖ ^ 2 ≤ ‖x (f_idx p) - x (f_idx q)‖ ^ 2 := by
      have hle := hxy (f_idx p) hpA (f_idx q) hqA
      rw [hf_eq p hp, hf_eq q hq] at hle
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hpq_y : ‖p - q‖ ^ 2 =
        ‖p - z₀‖ ^ 2 - 2 * ⟪p - z₀, q - z₀⟫_ℝ + ‖q - z₀‖ ^ 2 := by
      have : p - q = (p - z₀) - (q - z₀) := by abel
      rw [this, norm_sub_sq_real]
    have hpq_x : ‖x (f_idx p) - x (f_idx q)‖ ^ 2 =
        ‖x (f_idx p) - x₀‖ ^ 2 - 2 * ⟪x (f_idx p) - x₀, x (f_idx q) - x₀⟫_ℝ +
          ‖x (f_idx q) - x₀‖ ^ 2 := by
      have : x (f_idx p) - x (f_idx q) = (x (f_idx p) - x₀) - (x (f_idx q) - x₀) := by abel
      rw [this, norm_sub_sq_real]
    linarith
  have hsum_ineq :
      ∑ p ∈ B, ∑ q ∈ B, (v p * v q) * (M + ⟪x (f_idx p) - x₀, x (f_idx q) - x₀⟫_ℝ) ≤
        ∑ p ∈ B, ∑ q ∈ B, (v p * v q) * ⟪p - z₀, q - z₀⟫_ℝ :=
    Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦
      mul_le_mul_of_nonneg_left (hpair p hp q hq) (mul_nonneg (hv_nonneg p hp) (hv_nonneg q hq))
  have hlhs :
      ∑ p ∈ B, ∑ q ∈ B, (v p * v q) * (M + ⟪x (f_idx p) - x₀, x (f_idx q) - x₀⟫_ℝ) =
        M + ‖∑ p ∈ B, v p • (x (f_idx p) - x₀)‖ ^ 2 := by
    have h1 : ∀ p ∈ B, ∑ q ∈ B, (v p * v q) * (M + ⟪x (f_idx p) - x₀, x (f_idx q) - x₀⟫_ℝ) =
        v p * M + ⟪v p • (x (f_idx p) - x₀), ∑ q ∈ B, v q • (x (f_idx q) - x₀)⟫_ℝ := by
      intro p _
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · calc ∑ q ∈ B, v p * v q * M
            = (v p * M) * ∑ q ∈ B, v q := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
          _ = v p * M := by rw [hv_sum, mul_one]
      · rw [inner_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, hv_sum, one_mul,
      ← sum_inner, real_inner_self_eq_norm_sq]
  have hrhs : ∑ p ∈ B, ∑ q ∈ B, (v p * v q) * ⟪p - z₀, q - z₀⟫_ℝ = 0 := by
    have hzero : ∑ p ∈ B, v p • (p - z₀) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hv_comb, hv_sum, one_smul,
        sub_self]
    have h2 : ∑ p ∈ B, ∑ q ∈ B, (v p * v q) * ⟪p - z₀, q - z₀⟫_ℝ =
        ⟪∑ p ∈ B, v p • (p - z₀), ∑ q ∈ B, v q • (q - z₀)⟫_ℝ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    rw [h2, hzero, inner_zero_left]
  rw [hlhs, hrhs] at hsum_ineq
  nlinarith [sq_nonneg ‖∑ p ∈ B, v p • (x (f_idx p) - x₀)‖]

/-- Core `K = 1` case of the finite Kirszbraun intersection lemma. -/
private lemma exists_mem_convexHull_norm_sub_le_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {x : ι → E} {y : ι → F} (hxy : ∀ i ∈ s, ∀ j ∈ s, ‖y i - y j‖ ≤ ‖x i - x j‖) (x₀ : E) :
    ∃ y₀ ∈ convexHull ℝ (y '' (s : Set ι)), ∀ i ∈ s, ‖y₀ - y i‖ ≤ ‖x₀ - x i‖ := by
  classical
  let C : Set F := convexHull ℝ (y '' (s : Set ι))
  have hC_ne : C.Nonempty := convexHull_nonempty_iff.mpr (hs.to_set.image y)
  have hC_comp : IsCompact C := (s.finite_toSet.image y).isCompact_convexHull ℝ
  let φ : F → ι → ℝ := fun z i ↦ ‖z - y i‖ ^ 2 - ‖x₀ - x i‖ ^ 2
  have hΦ_cont : Continuous (fun z ↦ s.sup' hs (φ z)) :=
    continuous_finset_sup'_real hs fun i _ ↦ by dsimp only [φ]; fun_prop
  obtain ⟨z₀, hz₀C, hz₀_min⟩ := hC_comp.exists_isMinOn hC_ne hΦ_cont.continuousOn
  let M : ℝ := s.sup' hs (φ z₀)
  let A : Finset ι := s.filter (fun i ↦ φ z₀ i = M)
  have hAs : A ⊆ s := Finset.filter_subset _ s
  have hA_ne : A.Nonempty := by
    obtain ⟨i, hi, him⟩ := Finset.exists_mem_eq_sup' hs (φ z₀)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, him.symm⟩⟩
  have hz₀A : z₀ ∈ convexHull ℝ (y '' (A : Set ι)) :=
    mem_convexHull_active_of_isMinOn hs hz₀C hz₀_min
  have hM_le : M ≤ 0 := active_value_nonpos_of_mem_convexHull hA_ne
    (fun i hi j hj ↦ hxy i (hAs hi) j (hAs hj)) (fun i hi ↦ (Finset.mem_filter.mp hi).2) hz₀A
  refine ⟨z₀, hz₀C, fun i hi ↦ ?_⟩
  have hle : φ z₀ i ≤ 0 := (Finset.le_sup' (φ z₀) hi).trans hM_le
  have hsq : ‖z₀ - y i‖ ^ 2 ≤ ‖x₀ - x i‖ ^ 2 := sub_nonpos.mp hle
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- **Kirszbraun finite one-point extension lemma**: given a nonempty finite family
`(x i, y i)` in real inner product spaces `E, F` satisfying `‖y i - y j‖ ≤ K * ‖x i - x j‖`
with `0 ≤ K`, every point `x₀ : E` admits a point `y₀ ∈ convexHull ℝ (y '' s)` satisfying
`‖y₀ - y i‖ ≤ K * ‖x₀ - x i‖` for all `i ∈ s`. -/
theorem exists_mem_convexHull_norm_sub_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {x : ι → E} {y : ι → F} {K : ℝ} (hK : 0 ≤ K)
    (hxy : ∀ i ∈ s, ∀ j ∈ s, ‖y i - y j‖ ≤ K * ‖x i - x j‖) (x₀ : E) :
    ∃ y₀ ∈ convexHull ℝ (y '' (s : Set ι)), ∀ i ∈ s, ‖y₀ - y i‖ ≤ K * ‖x₀ - x i‖ := by
  have hxy' : ∀ i ∈ s, ∀ j ∈ s, ‖y i - y j‖ ≤ ‖K • x i - K • x j‖ := by
    intro i hi j hj
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hK]
    exact hxy i hi j hj
  obtain ⟨y₀, hy₀C, hy₀⟩ := exists_mem_convexHull_norm_sub_le_one hs hxy' (K • x₀)
  refine ⟨y₀, hy₀C, fun i hi ↦ ?_⟩
  have h := hy₀ i hi
  rwa [← smul_sub, norm_smul, Real.norm_of_nonneg hK] at h

/-- **Finite Kirszbraun ball-intersection property**: for any finite family of pairs
`(x i, y i)` in real inner product spaces `E, F` with `‖y i - y j‖ ≤ ‖x i - x j‖`, if the
closed balls `Metric.closedBall (x i) (r i)` have a common point, then the closed balls
`Metric.closedBall (y i) (r i)` also have a common point. -/
theorem nonempty_biInter_closedBall_of_norm_sub_le {ι : Type*} {s : Finset ι}
    {x : ι → E} {y : ι → F} {r : ι → ℝ}
    (hxy : ∀ i ∈ s, ∀ j ∈ s, ‖y i - y j‖ ≤ ‖x i - x j‖)
    (hx : (⋂ i ∈ s, Metric.closedBall (x i) (r i)).Nonempty) :
    (⋂ i ∈ s, Metric.closedBall (y i) (r i)).Nonempty := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by simp⟩
  obtain ⟨x₀, hx₀⟩ := hx
  obtain ⟨y₀, -, hy₀⟩ := exists_mem_convexHull_norm_sub_le hs zero_le_one
    (fun i hi j hj ↦ by simpa using hxy i hi j hj) x₀
  refine ⟨y₀, mem_iInter₂.mpr fun i hi ↦ ?_⟩
  have hx₀i : ‖x₀ - x i‖ ≤ r i := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using mem_iInter₂.mp hx₀ i hi
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (by simpa using hy₀ i hi : ‖y₀ - y i‖ ≤ ‖x₀ - x i‖).trans hx₀i

end InnerProductSpace

end FiniteKirszbraun

section HilbertIntersection

namespace InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Hilbert-space finite intersection property for closed convex sets**: if `A : ι → Set F`
is a family of closed convex subsets of a real Hilbert space such that at least one member is
bounded and every finite subintersection is nonempty, then `⋂ i, A i` is nonempty. -/
theorem nonempty_iInter_of_finite_inter_isClosed_convex {ι : Type*} {A : ι → Set F}
    (hclosed : ∀ i, IsClosed (A i)) (hconv : ∀ i, Convex ℝ (A i))
    (hbdd : ∃ i₀, Bornology.IsBounded (A i₀))
    (hfip : ∀ t : Finset ι, (⋂ i ∈ t, A i).Nonempty) :
    (⋂ i, A i).Nonempty := by
  classical
  let B : Finset ι → Set F := fun t ↦ ⋂ i ∈ t, A i
  have hB_closed : ∀ t, IsClosed (B t) := fun t ↦ isClosed_biInter fun i _ ↦ hclosed i
  have hB_conv : ∀ t, Convex ℝ (B t) := fun t ↦
    convex_iInter fun i ↦ convex_iInter fun _ ↦ hconv i
  have hmin : ∀ t : Finset ι, ∃ u ∈ B t, ∀ w ∈ B t, ‖u‖ ≤ ‖w‖ := by
    intro t
    obtain ⟨u, huB, hu_eq⟩ :=
      exists_norm_eq_iInf_of_complete_convex (hfip t) (hB_closed t).isComplete (hB_conv t) 0
    refine ⟨u, huB, fun w hw ↦ ?_⟩
    have hle : (⨅ z : B t, ‖(0 : F) - z‖) ≤ ‖(0 : F) - w‖ :=
      ciInf_le (⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ :
        BddBelow (range fun z : B t ↦ ‖(0 : F) - z‖)) ⟨w, hw⟩
    rw [← hu_eq, zero_sub, zero_sub, norm_neg, norm_neg] at hle
    exact hle
  choose u huB hu_min using hmin
  have hu_mono : ∀ {s t : Finset ι}, s ⊆ t → ‖u s‖ ≤ ‖u t‖ := by
    intro s t hst
    refine hu_min s (u t) (mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mp (huB t) i (hst hi))
  have hu_para : ∀ {s t : Finset ι}, s ⊆ t → ‖u s - u t‖ ^ 2 ≤ 2 * (‖u t‖ ^ 2 - ‖u s‖ ^ 2) := by
    intro s t hst
    have hut_mem : u t ∈ B s := mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mp (huB t) i (hst hi)
    have hmid_mem : (1 / 2 : ℝ) • u s + (1 / 2 : ℝ) • u t ∈ B s :=
      hB_conv s (huB s) hut_mem (by norm_num) (by norm_num) (by norm_num)
    have hmid_norm : ‖u s‖ ≤ ‖(1 / 2 : ℝ) • (u s + u t)‖ := by
      rw [smul_add]; exact hu_min s _ hmid_mem
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmid_norm
    have h4 : 4 * ‖u s‖ ^ 2 ≤ ‖u s + u t‖ ^ 2 := by nlinarith [norm_nonneg (u s)]
    have hpar : ‖u s + u t‖ ^ 2 + ‖u s - u t‖ ^ 2 = 2 * (‖u s‖ ^ 2 + ‖u t‖ ^ 2) := by
      have hadd := norm_add_sq_real (u s) (u t)
      have hsub := norm_sub_sq_real (u s) (u t)
      linarith
    linarith
  obtain ⟨i₀, hi₀_bdd⟩ := hbdd
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hi₀_bdd
  have hbdd_above : BddAbove (range fun t : Finset ι ↦ ‖u t‖) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hmem : u (insert i₀ t) ∈ A i₀ :=
      mem_iInter₂.mp (huB (insert i₀ t)) i₀ (Finset.mem_insert_self i₀ t)
    exact (hu_mono (Finset.subset_insert i₀ t)).trans (hR _ hmem)
  let L : ℝ := ⨆ t : Finset ι, ‖u t‖
  have hu_le_L : ∀ t : Finset ι, ‖u t‖ ≤ L := fun t ↦ le_ciSup hbdd_above t
  have hex_seq : ∀ n : ℕ, ∃ t : Finset ι, L - 1 / ((n : ℝ) + 1) < ‖u t‖ := by
    intro n
    have hlt : L - 1 / ((n : ℝ) + 1) < L := by
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]
    exact exists_lt_of_lt_ciSup hlt
  choose τ hτ using hex_seq
  let s : ℕ → Finset ι := Nat.rec (τ 0) (fun n acc ↦ acc ∪ τ (n + 1))
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun _ ↦ Finset.subset_union_left
  have hτ_sub_s : ∀ n, τ n ⊆ s n := by
    intro n
    cases n with
    | zero => exact Subset.rfl
    | succ n => exact Finset.subset_union_right
  have hnorm_tendsto : Tendsto (fun n ↦ ‖u (s n)‖) atTop (𝓝 L) := by
    have hlow : Tendsto (fun n : ℕ ↦ L - 1 / ((n : ℝ) + 1)) atTop (𝓝 L) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := L)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n ↦ (hτ n).le.trans (hu_mono (hτ_sub_s n))) (fun n ↦ hu_le_L (s n))
  have hdiff_le : ∀ {a b : Finset ι}, a ⊆ b →
      ‖u a - u b‖ ≤ √(2 * (L ^ 2 - ‖u a‖ ^ 2)) := by
    intro a b hab
    have hsq : ‖u a - u b‖ ^ 2 ≤ 2 * (L ^ 2 - ‖u a‖ ^ 2) := by
      have h1 := hu_para hab
      have h2 : ‖u b‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hu_le_L b) 2
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  have hrad_tendsto : Tendsto (fun n ↦ √(2 * (L ^ 2 - ‖u (s n)‖ ^ 2))) atTop (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ ↦ √(2 * (L ^ 2 - r ^ 2))) := by fun_prop
    have hcomp : Tendsto (fun n ↦ √(2 * (L ^ 2 - ‖u (s n)‖ ^ 2))) atTop
        (𝓝 √(2 * (L ^ 2 - L ^ 2))) := (hcont.tendsto L).comp hnorm_tendsto
    simpa only [sub_self, mul_zero, Real.sqrt_zero] using hcomp
  have hseq_cauchy : CauchySeq (fun n ↦ u (s n)) := by
    rw [cauchySeq_iff_le_tendsto_0]
    refine ⟨fun N ↦ 2 * √(2 * (L ^ 2 - ‖u (s N)‖ ^ 2)), fun N ↦ by positivity, ?_, ?_⟩
    · intro m n N hm hn
      have h1 : dist (u (s N)) (u (s m)) ≤ √(2 * (L ^ 2 - ‖u (s N)‖ ^ 2)) := by
        rw [dist_eq_norm]; exact hdiff_le (hs_mono hm)
      have h2 : dist (u (s N)) (u (s n)) ≤ √(2 * (L ^ 2 - ‖u (s N)‖ ^ 2)) := by
        rw [dist_eq_norm]; exact hdiff_le (hs_mono hn)
      calc dist (u (s m)) (u (s n))
          ≤ dist (u (s m)) (u (s N)) + dist (u (s N)) (u (s n)) := dist_triangle _ _ _
        _ = dist (u (s N)) (u (s m)) + dist (u (s N)) (u (s n)) := by rw [dist_comm]
        _ ≤ 2 * √(2 * (L ^ 2 - ‖u (s N)‖ ^ 2)) := by linarith
    · simpa only [mul_zero] using hrad_tendsto.const_mul 2
  obtain ⟨y₀, hy₀_tendsto⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
  refine ⟨y₀, mem_iInter.mpr fun i ↦ ?_⟩
  let s' : ℕ → Finset ι := fun n ↦ insert i (s n)
  have hs'_tendsto : Tendsto (fun n ↦ u (s' n)) atTop (𝓝 y₀) := by
    rw [Metric.tendsto_atTop] at hy₀_tendsto ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hy₀_tendsto (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hrad_tendsto) (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 : dist (u (s n)) y₀ < ε / 2 := hN₁ n (le_of_max_le_left hn)
    have h2 : dist (u (s' n)) (u (s n)) ≤ √(2 * (L ^ 2 - ‖u (s n)‖ ^ 2)) := by
      rw [dist_comm, dist_eq_norm]
      exact hdiff_le (Finset.subset_insert i (s n))
    have h3 : √(2 * (L ^ 2 - ‖u (s n)‖ ^ 2)) < ε / 2 := by
      have := hN₂ n (le_of_max_le_right hn)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at this
    calc dist (u (s' n)) y₀
        ≤ dist (u (s' n)) (u (s n)) + dist (u (s n)) y₀ := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h2 h3) h1
      _ = ε := add_halves ε
  exact (hclosed i).mem_of_tendsto hs'_tendsto
    (Eventually.of_forall fun n ↦ mem_iInter₂.mp (huB (s' n)) i (Finset.mem_insert_self i (s n)))

/-- **Kirszbraun's ball-intersection theorem**: for any family of pairs `(x i, y i)` from a
real inner product space `E` to a real Hilbert space `F` satisfying
`‖y i - y j‖ ≤ ‖x i - x j‖`, if the closed balls `Metric.closedBall (x i) (r i)` have a
common point, then the closed balls `Metric.closedBall (y i) (r i)` have a common point. -/
theorem nonempty_iInter_closedBall_of_norm_sub_le {ι : Type*}
    {x : ι → E} {y : ι → F} {r : ι → ℝ}
    (hxy : ∀ i j, ‖y i - y j‖ ≤ ‖x i - x j‖)
    (hx : (⋂ i, Metric.closedBall (x i) (r i)).Nonempty) :
    (⋂ i, Metric.closedBall (y i) (r i)).Nonempty := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    obtain ⟨x₀, hx₀⟩ := hx
    refine nonempty_iInter_of_finite_inter_isClosed_convex
      (fun i ↦ Metric.isClosed_closedBall)
      (fun i ↦ convex_closedBall (y i) (r i))
      ⟨i₀, Metric.isBounded_closedBall⟩
      fun t ↦ nonempty_biInter_closedBall_of_norm_sub_le
        (fun i _ j _ ↦ hxy i j)
        ⟨x₀, mem_iInter₂.mpr fun i _ ↦ mem_iInter.mp hx₀ i⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    exact ⟨0, by simp⟩

end InnerProductSpace

namespace LipschitzOnWith

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **One-point Kirszbraun extension into a closed convex target**: if `f : E → F` is
`K`-Lipschitz on a nonempty subset `s ⊆ E` with `f '' s ⊆ C` for a closed convex subset
`C ⊆ F`, then every `x₀ : E` admits `y₀ ∈ C` satisfying `‖y₀ - f x‖ ≤ K * ‖x₀ - x‖` for all
`x ∈ s`. -/
theorem exists_mem_closed_convex_norm_sub_le {s : Set E} (hs : s.Nonempty) {K : ℝ≥0} {f : E → F}
    (hf : LipschitzOnWith K f s) {C : Set F} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hfs : f '' s ⊆ C) (x₀ : E) :
    ∃ y₀ ∈ C, ∀ x ∈ s, ‖y₀ - f x‖ ≤ K * ‖x₀ - x‖ := by
  classical
  let A : s → Set F := fun x ↦ C ∩ Metric.closedBall (f x.val) (K * ‖x₀ - x.val‖)
  obtain ⟨a, ha⟩ := hs
  have hne : (⋂ x : s, A x).Nonempty := by
    refine InnerProductSpace.nonempty_iInter_of_finite_inter_isClosed_convex
      (fun x ↦ hC_closed.inter Metric.isClosed_closedBall)
      (fun x ↦ hC_conv.inter (convex_closedBall _ _))
      ⟨⟨a, ha⟩, Metric.isBounded_closedBall.subset inter_subset_right⟩
      fun t ↦ ?_
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨f a, by simp⟩
    obtain ⟨y₀, hy₀_hull, hy₀_dist⟩ :=
      InnerProductSpace.exists_mem_convexHull_norm_sub_le ht K.coe_nonneg
        (x := fun x : s ↦ x.val) (y := fun x : s ↦ f x.val)
        (fun i _ j _ ↦ by
          simpa [dist_eq_norm] using hf.dist_le_mul i.val i.property j.val j.property) x₀
    have hy₀C : y₀ ∈ C := by
      have hsub : (fun x : s ↦ f x.val) '' (t : Set s) ⊆ C := by
        rintro _ ⟨x, -, rfl⟩
        exact hfs ⟨x.val, x.property, rfl⟩
      exact convexHull_min hsub hC_conv hy₀_hull
    refine ⟨y₀, mem_iInter₂.mpr fun x hx ↦ ⟨hy₀C, ?_⟩⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hy₀_dist x hx
  obtain ⟨y₀, hy₀⟩ := hne
  refine ⟨y₀, (mem_iInter.mp hy₀ ⟨a, ha⟩).1, fun x hx ↦ ?_⟩
  have hmem := (mem_iInter.mp hy₀ ⟨x, hx⟩).2
  rwa [Metric.mem_closedBall, dist_eq_norm] at hmem

end LipschitzOnWith

end HilbertIntersection

section KirszbraunExtension

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Kirszbraun's extension theorem with closed-convex-hull range control**: every `K`-Lipschitz
map `f : E → F` on a nonempty subset `s` of a real inner product space `E` into a real Hilbert
space `F` extends to a globally `K`-Lipschitz map `g : E → F` agreeing with `f` on `s` whose
range lies in `closure (convexHull ℝ (f '' s))`. -/
theorem LipschitzOnWith.exists_kirszbraun_extension_range_subset {s : Set E} (hs : s.Nonempty)
    {K : ℝ≥0} {f : E → F} (hf : LipschitzOnWith K f s) :
    ∃ g : E → F, LipschitzWith K g ∧ EqOn g f s ∧
      range g ⊆ closure (convexHull ℝ (f '' s)) := by
  classical
  let C : Set F := closure (convexHull ℝ (f '' s))
  have hC_closed : IsClosed C := isClosed_closure
  have hC_conv : Convex ℝ C := (convex_convexHull ℝ (f '' s)).closure
  let P : Set (Set (E × F)) :=
    {G | (∀ p ∈ G, ∀ q ∈ G, ‖p.2 - q.2‖ ≤ K * ‖p.1 - q.1‖) ∧ ∀ p ∈ G, p.2 ∈ C}
  let G₀ : Set (E × F) := (fun x ↦ (x, f x)) '' s
  have hG₀ : G₀ ∈ P := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simpa [dist_eq_norm] using hf.dist_le_mul x hx y hy
    · rintro _ ⟨x, hx, rfl⟩
      exact subset_closure (subset_convexHull ℝ _ ⟨x, hx, rfl⟩)
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ G ∈ c, G ⊆ ub := by
    intro c hcP hch _
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun G hGc ↦ subset_sUnion_of_mem hGc⟩
    · rintro p ⟨G₁, hG₁c, hp⟩ q ⟨G₂, hG₂c, hq⟩
      rcases hch.total hG₁c hG₂c with h12 | h21
      · exact (hcP hG₂c).1 p (h12 hp) q hq
      · exact (hcP hG₁c).1 p hp q (h21 hq)
    · rintro p ⟨G, hGc, hp⟩
      exact (hcP hGc).2 p hp
  obtain ⟨M, hG₀M, hM_max⟩ := zorn_subset_nonempty P hchain G₀ hG₀
  have hMP : M ∈ P := hM_max.prop
  have hM_fun : ∀ {x y₁ y₂}, (x, y₁) ∈ M → (x, y₂) ∈ M → y₁ = y₂ := by
    intro x y₁ y₂ h1 h2
    have hle := hMP.1 (x, y₁) h1 (x, y₂) h2
    simp only [sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  let T : Set E := Prod.fst '' M
  have hsT : s ⊆ T := fun x hx ↦ ⟨(x, f x), hG₀M ⟨x, hx, rfl⟩, rfl⟩
  let g : E → F := fun x ↦ if hx : x ∈ T then (Classical.choose hx).2 else 0
  have hg_mem : ∀ {x}, x ∈ T → (x, g x) ∈ M := by
    intro x hx
    have hspec := Classical.choose_spec hx
    have hpair : (x, (Classical.choose hx).2) = Classical.choose hx := Prod.ext hspec.2.symm rfl
    simpa only [g, hx, ↓reduceDIte, hpair] using hspec.1
  have hT_univ : ∀ x₀ : E, x₀ ∈ T := by
    intro x₀
    have hg_lip : LipschitzOnWith K g T := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      simpa [dist_eq_norm] using hMP.1 (x, g x) (hg_mem hx) (y, g y) (hg_mem hy)
    have hg_sub : g '' T ⊆ C := by
      rintro _ ⟨x, hx, rfl⟩
      exact hMP.2 (x, g x) (hg_mem hx)
    obtain ⟨y₀, hy₀C, hy₀_lip⟩ :=
      hg_lip.exists_mem_closed_convex_norm_sub_le (hs.mono hsT) hC_closed hC_conv hg_sub x₀
    let M' : Set (E × F) := insert (x₀, y₀) M
    have hM'P : M' ∈ P := by
      refine ⟨?_, ?_⟩
      · rintro p (rfl | hpM) q (rfl | hqM)
        · simp
        · have hqT : q.1 ∈ T := ⟨q, hqM, rfl⟩
          have hq_eq : q.2 = g q.1 := hM_fun hqM (hg_mem hqT)
          simpa [hq_eq] using hy₀_lip q.1 hqT
        · have hpT : p.1 ∈ T := ⟨p, hpM, rfl⟩
          have hp_eq : p.2 = g p.1 := hM_fun hpM (hg_mem hpT)
          rw [norm_sub_rev, norm_sub_rev p.1 x₀, hp_eq]
          exact hy₀_lip p.1 hpT
        · exact hMP.1 p hpM q hqM
      · rintro p (rfl | hpM)
        · exact hy₀C
        · exact hMP.2 p hpM
    have hM'sub : M' ⊆ M := hM_max.le_of_ge hM'P (subset_insert _ _)
    exact ⟨(x₀, y₀), hM'sub (mem_insert _ _), rfl⟩
  refine ⟨g, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · simpa [dist_eq_norm] using hMP.1 (x, g x) (hg_mem (hT_univ x)) (y, g y) (hg_mem (hT_univ y))
  · exact hM_fun (hg_mem (hT_univ x)) (hG₀M ⟨x, hx, rfl⟩)
  · rintro _ ⟨x, rfl⟩
    exact hMP.2 (x, g x) (hg_mem (hT_univ x))

/-- **Kirszbraun's Lipschitz extension theorem**: every `K`-Lipschitz map `f : E → F` on a subset
`s` of a real inner product space `E` into a real Hilbert space `F` extends to a globally
`K`-Lipschitz map `g : E → F` agreeing with `f` on `s`. -/
theorem LipschitzOnWith.exists_kirszbraun_extension {s : Set E} {K : ℝ≥0} {f : E → F}
    (hf : LipschitzOnWith K f s) :
    ∃ g : E → F, LipschitzWith K g ∧ EqOn g f s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le, eqOn_empty _ _⟩
  · obtain ⟨g, hg_lip, hg_eq, -⟩ := hf.exists_kirszbraun_extension_range_subset hs
    exact ⟨g, hg_lip, hg_eq⟩

namespace InnerProductSpace

/-- Real-constant formulation of Kirszbraun's theorem: for `L ≥ 0`, every map `f : E → F`
satisfying `dist (f x) (f y) ≤ L * dist x y` on a subset `s` of a real inner product space `E`
into a real Hilbert space `F` extends to a globally `L`-Lipschitz map `g : E → F` agreeing with
`f` on `s`. -/
theorem exists_dist_le_mul_extension {s : Set E} {L : ℝ} (hL : 0 ≤ L) {f : E → F}
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ L * dist x y) :
    ∃ g : E → F, (∀ x y : E, dist (g x) (g y) ≤ L * dist x y) ∧ EqOn g f s := by
  have hlip : LipschitzOnWith (Real.toNNReal L) f s :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simpa [Real.coe_toNNReal L hL] using hf x hx y hy
  obtain ⟨g, hg_lip, hg_eq⟩ := hlip.exists_kirszbraun_extension
  refine ⟨g, fun x y ↦ ?_, hg_eq⟩
  simpa [Real.coe_toNNReal L hL] using hg_lip.dist_le_mul x y

/-- Subtype-domain formulation of Kirszbraun's theorem: every `K`-Lipschitz map `f : s → F`
from a subset `s` of a real inner product space `E` to a real Hilbert space `F` extends to a
globally `K`-Lipschitz map `g : E → F` satisfying `g x = f x` for all `x : s`. -/
theorem exists_lipschitzWith_extension_subtype {s : Set E} {K : ℝ≥0} {f : s → F}
    (hf : LipschitzWith K f) :
    ∃ g : E → F, LipschitzWith K g ∧ ∀ x : s, g x = f x := by
  classical
  let f' : E → F := fun x ↦ if hx : x ∈ s then f ⟨x, hx⟩ else 0
  have hf' : LipschitzOnWith K f' s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    simpa [f', Subtype.dist_eq, hx, hy] using hf.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨g, hg_lip, hg_eq⟩ := hf'.exists_kirszbraun_extension
  refine ⟨g, hg_lip, fun x ↦ ?_⟩
  simpa [f', x.property] using hg_eq x.property

end InnerProductSpace

end KirszbraunExtension

section WitnessesAndSharpness

namespace InnerProductSpace

/-- Positive Euclidean witness for Kirszbraun's theorem: the non-linear `1`-Lipschitz map on
`{0, e₀, e₁} ⊆ ℝ²` sending `0 ↦ 0`, `e₀ ↦ e₀`, `e₁ ↦ 0` admits a global `1`-Lipschitz extension
on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_kirszbraun_extension_euclidean_fin_two :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ∃ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      LipschitzWith 1 g ∧ g 0 = 0 ∧ g e₀ = e₀ ∧ g e₁ = 0 := by
  intro e₀ e₁
  classical
  let s : Set (EuclideanSpace ℝ (Fin 2)) := {0, e₀, e₁}
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ if x = e₀ then e₀ else 0
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne_zero : e₀ ≠ 0 := by
    intro h; have := congr_arg norm h; simp [he₀_norm] at this
  have he₁_ne_e₀ : e₁ ≠ e₀ := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [e₀, e₁] at h0
  have hdist_e₀_e₁ : 1 ≤ dist e₀ e₁ := by
    rw [dist_eq_norm]
    have hsq : ‖e₀ - e₁‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e₀, e₁, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg (e₀ - e₁)]
  have hf : LipschitzOnWith 1 f s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    simp only [NNReal.coe_one, one_mul]
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals simp only [f, ↓reduceIte, he₀_ne_zero.symm, he₁_ne_e₀, dist_self, dist_zero_left,
      dist_zero_right, he₀_norm, le_refl, norm_nonneg]
    · exact hdist_e₀_e₁
    · rwa [dist_comm]
  obtain ⟨g, hg_lip, hg_eq⟩ := hf.exists_kirszbraun_extension
  refine ⟨g, hg_lip, ?_, ?_, ?_⟩
  · simpa [f, he₀_ne_zero.symm] using hg_eq (by simp [s] : (0 : EuclideanSpace ℝ (Fin 2)) ∈ s)
  · simpa [f] using hg_eq (by simp [s] : e₀ ∈ s)
  · simpa [f, he₁_ne_e₀] using hg_eq (by simp [s] : e₁ ∈ s)

/-- Sharpness of the Lipschitz constant: if `f : E → F` achieves
`dist (f x₁) (f x₂) = K * dist x₁ x₂` at two distinct points `x₁, x₂ ∈ s`, then no
`K'`-Lipschitz extension exists for any `K' < K`. -/
theorem not_exists_lipschitzWith_lt_extension {E F : Type*} [MetricSpace E] [PseudoMetricSpace F]
    {s : Set E} {f : E → F} {K K' : ℝ≥0} (hK' : K' < K)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s) (hne : x₁ ≠ x₂)
    (htight : dist (f x₁) (f x₂) = K * dist x₁ x₂) :
    ¬ ∃ g : E → F, LipschitzWith K' g ∧ EqOn g f s := by
  rintro ⟨g, hg_lip, hg_eq⟩
  have hle : dist (f x₁) (f x₂) ≤ K' * dist x₁ x₂ := by
    rw [← hg_eq hx₁, ← hg_eq hx₂]
    exact hg_lip.dist_le_mul x₁ x₂
  have hpos : 0 < dist x₁ x₂ := dist_pos.mpr hne
  have hlt : (K' : ℝ) < (K : ℝ) := hK'
  nlinarith

/-- Sharpness of the inner-product hypothesis: Kirszbraun's extension theorem fails when the
domain is the two-dimensional `ℓ^∞` space `Fin 2 → ℝ` and the codomain is the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`. Specifically, an isometry from three points of `(Fin 2 → ℝ)` onto an
equilateral triangle in `EuclideanSpace ℝ (Fin 2)` admits no `1`-Lipschitz extension to `0`. -/
theorem exists_lipschitzOnWith_supNorm_fin_two_no_extension :
    ∃ (s : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)),
      LipschitzOnWith 1 f s ∧
      ¬ ∃ g : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2), LipschitzWith 1 g ∧ EqOn g f s := by
  classical
  let r : ℝ := √3
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let x₀ : Fin 2 → ℝ := ![-r, -r]
  let x₁ : Fin 2 → ℝ := ![r, -r]
  let x₂ : Fin 2 → ℝ := ![0, r]
  let y₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0]
  let y₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, r]
  let y₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, -r]
  have hx₀₁ : x₀ ≠ x₁ := by
    intro h; have h0 := congr_fun h 0; simp [x₀, x₁] at h0; linarith
  have hx₀₂ : x₀ ≠ x₂ := by
    intro h; have h0 := congr_fun h 0; simp [x₀, x₂] at h0; linarith
  have hx₁₂ : x₁ ≠ x₂ := by
    intro h; have h0 := congr_fun h 0; simp [x₁, x₂] at h0; linarith
  have hnorm_fin2 : ∀ a b : ℝ, ‖(![a, b] : Fin 2 → ℝ)‖ = max |a| |b| := by
    intro a b
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg a))]
      intro i; fin_cases i <;> simp
    · refine max_le ?_ ?_
      · simpa using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 0
      · simpa using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 1
  have hdist_x : dist x₀ x₁ = 2 * r ∧ dist x₀ x₂ = 2 * r ∧ dist x₁ x₂ = 2 * r := by
    have h01 : dist x₀ x₁ = 2 * r := by
      rw [dist_eq_norm]
      have : x₀ - x₁ = ![-(2 * r), 0] := by ext i; fin_cases i <;> simp [x₀, x₁]; ring
      rw [this, hnorm_fin2, abs_zero, abs_neg, abs_of_pos (by linarith : 0 < 2 * r),
        max_eq_left (by linarith)]
    have h02 : dist x₀ x₂ = 2 * r := by
      rw [dist_eq_norm]
      have : x₀ - x₂ = ![-r, -(2 * r)] := by ext i; fin_cases i <;> simp [x₀, x₂]; ring
      rw [this, hnorm_fin2, abs_neg, abs_neg, abs_of_pos hr_pos,
        abs_of_pos (by linarith : 0 < 2 * r), max_eq_right (by linarith)]
    have h12 : dist x₁ x₂ = 2 * r := by
      rw [dist_eq_norm]
      have : x₁ - x₂ = ![r, -(2 * r)] := by ext i; fin_cases i <;> simp [x₁, x₂]; ring
      rw [this, hnorm_fin2, abs_neg, abs_of_pos hr_pos,
        abs_of_pos (by linarith : 0 < 2 * r), max_eq_right (by linarith)]
    exact ⟨h01, h02, h12⟩
  have hsq : ∀ a b : EuclideanSpace ℝ (Fin 2),
      dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
    intro a b
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have hdist_y : dist y₀ y₁ = 2 * r ∧ dist y₀ y₂ = 2 * r ∧ dist y₁ y₂ = 2 * r := by
    have h01 : dist y₀ y₁ = 2 * r := by
      have h : dist y₀ y₁ ^ 2 = (2 * r) ^ 2 := by rw [hsq]; simp [y₀, y₁]; nlinarith [hr_sq]
      nlinarith [dist_nonneg (x := y₀) (y := y₁), hr_pos]
    have h02 : dist y₀ y₂ = 2 * r := by
      have h : dist y₀ y₂ ^ 2 = (2 * r) ^ 2 := by rw [hsq]; simp [y₀, y₂]; nlinarith [hr_sq]
      nlinarith [dist_nonneg (x := y₀) (y := y₂), hr_pos]
    have h12 : dist y₁ y₂ = 2 * r := by
      have h : dist y₁ y₂ ^ 2 = (2 * r) ^ 2 := by rw [hsq]; simp [y₁, y₂]; nlinarith [hr_sq]
      nlinarith [dist_nonneg (x := y₁) (y := y₂), hr_pos]
    exact ⟨h01, h02, h12⟩
  let s : Set (Fin 2 → ℝ) := {x₀, x₁, x₂}
  let f : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ if x = x₀ then y₀ else if x = x₁ then y₁ else y₂
  have hf_lip : LipschitzOnWith 1 f s := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    simp only [NNReal.coe_one, one_mul]
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals simp only [f, ↓reduceIte, hx₀₁.symm, hx₀₂.symm, hx₁₂.symm, dist_self, le_refl]
    · rw [hdist_y.1, hdist_x.1]
    · rw [hdist_y.2.1, hdist_x.2.1]
    · rw [dist_comm, hdist_y.1, dist_comm, hdist_x.1]
    · rw [hdist_y.2.2, hdist_x.2.2]
    · rw [dist_comm, hdist_y.2.1, dist_comm, hdist_x.2.1]
    · rw [dist_comm, hdist_y.2.2, dist_comm, hdist_x.2.2]
  refine ⟨s, f, hf_lip, ?_⟩
  rintro ⟨g, hg_lip, hg_eq⟩
  have hdx₀ : dist (0 : Fin 2 → ℝ) x₀ = r := by
    rw [dist_zero_left, hnorm_fin2, abs_neg, abs_of_pos hr_pos, max_self]
  have hdx₁ : dist (0 : Fin 2 → ℝ) x₁ = r := by
    rw [dist_zero_left, hnorm_fin2, abs_neg, abs_of_pos hr_pos, max_self]
  have hdx₂ : dist (0 : Fin 2 → ℝ) x₂ = r := by
    rw [dist_zero_left, hnorm_fin2, abs_zero, abs_of_pos hr_pos, max_eq_right hr_pos.le]
  have hg₀ : g x₀ = y₀ := by simpa [f] using hg_eq (by simp [s] : x₀ ∈ s)
  have hg₁ : g x₁ = y₁ := by simpa [f, hx₀₁.symm] using hg_eq (by simp [s] : x₁ ∈ s)
  have hg₂ : g x₂ = y₂ := by simpa [f, hx₀₂.symm, hx₁₂.symm] using hg_eq (by simp [s] : x₂ ∈ s)
  let z : EuclideanSpace ℝ (Fin 2) := g 0
  have hz₀ : dist z y₀ ≤ r := by simpa [z, hg₀, hdx₀] using hg_lip.dist_le_mul 0 x₀
  have hz₁ : dist z y₁ ≤ r := by simpa [z, hg₁, hdx₁] using hg_lip.dist_le_mul 0 x₁
  have hz₂ : dist z y₂ ≤ r := by simpa [z, hg₂, hdx₂] using hg_lip.dist_le_mul 0 x₂
  have hsum_sq : dist z y₀ ^ 2 + dist z y₁ ^ 2 + dist z y₂ ^ 2 =
      3 * (z 0 ^ 2 + z 1 ^ 2) + 12 := by
    rw [hsq z y₀, hsq z y₁, hsq z y₂]
    simp only [y₀, y₁, y₂, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hr_sq]
  have hbound : dist z y₀ ^ 2 + dist z y₁ ^ 2 + dist z y₂ ^ 2 ≤ 9 := by
    have h0 : dist z y₀ ^ 2 ≤ 3 := by nlinarith [dist_nonneg (x := z) (y := y₀), hr_sq]
    have h1 : dist z y₁ ^ 2 ≤ 3 := by nlinarith [dist_nonneg (x := z) (y := y₁), hr_sq]
    have h2 : dist z y₂ ^ 2 ≤ 3 := by nlinarith [dist_nonneg (x := z) (y := y₂), hr_sq]
    linarith
  nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]

end InnerProductSpace

end WitnessesAndSharpness
