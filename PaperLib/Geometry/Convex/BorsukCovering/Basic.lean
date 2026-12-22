module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Borsuk Coverings and Partitions in Euclidean Space

This file develops the basic theory of Borsuk coverings and partitions of bounded sets in
finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin n)`. It defines `IsBorsukCover`,
`IsBorsukPartition`, the `borsukNumber`, `IsStrictUnitBallCover`, and `strictBallCoverNumber`,
establishes their invariance under closures, translations, nonzero scalings, and linear
isometries, proves the existence of finite Borsuk partitions and strict unit-ball covers, and
constructs a regular `n`-simplex establishing the lower bound `n + 1` on the covering number.

## References
* K. Borsuk, *Drei Sätze über die $n$-dimensionale euklidische Sphäre*,
  Fundamenta Mathematicae **20** (1933), 177–190.
* B. Grünbaum, *Borsuk's problem and related questions*,
  Proceedings of Symposia in Pure Mathematics **7** (1963), 271–284.
-/

@[expose] public section

open Set Metric

open scoped Function Pointwise RealInnerProductSpace InnerProductSpace

namespace PaperLib.EuclideanSpace

section BorsukCoverings

/-- A set `A` in `EuclideanSpace ℝ (Fin n)` admits a Borsuk cover of size `k` if it is covered by
`k` bounded sets each of strictly smaller diameter than `A`. -/
def IsBorsukCover {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : Prop :=
  ∃ C : Fin k → Set (EuclideanSpace ℝ (Fin n)),
    A ⊆ ⋃ i, C i ∧ ∀ i, Bornology.IsBounded (C i) ∧ Metric.diam (C i) < Metric.diam A

@[grind =]
theorem isBorsukCover_iff {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    IsBorsukCover A k ↔
      ∃ C : Fin k → Set (EuclideanSpace ℝ (Fin n)),
        A ⊆ ⋃ i, C i ∧ ∀ i, Bornology.IsBounded (C i) ∧ Metric.diam (C i) < Metric.diam A :=
  Iff.rfl

/-- A set `A` in `EuclideanSpace ℝ (Fin n)` admits a Borsuk partition of size `k` if it can be
partitioned into `k` pairwise disjoint subsets each of strictly smaller diameter than `A`. -/
def IsBorsukPartition {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : Prop :=
  ∃ C : Fin k → Set (EuclideanSpace ℝ (Fin n)),
    Pairwise (Disjoint on C) ∧ (⋃ i, C i) = A ∧ ∀ i, Metric.diam (C i) < Metric.diam A

@[grind =]
theorem isBorsukPartition_iff {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    IsBorsukPartition A k ↔
      ∃ C : Fin k → Set (EuclideanSpace ℝ (Fin n)),
        Pairwise (Disjoint on C) ∧ (⋃ i, C i) = A ∧ ∀ i, Metric.diam (C i) < Metric.diam A :=
  Iff.rfl

theorem IsBorsukPartition.isBorsukCover {n k : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) (hpart : IsBorsukPartition A k) : IsBorsukCover A k := by
  rcases hpart with ⟨C, _, hunion, hdiam⟩
  refine ⟨C, hunion.symm.subset, fun i => ?_⟩
  exact ⟨hA.subset (hunion ▸ Set.subset_iUnion C i), hdiam i⟩

theorem isBorsukPartition_iff_isBorsukCover {n k : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) :
    IsBorsukPartition A k ↔ IsBorsukCover A k := by
  refine ⟨IsBorsukPartition.isBorsukCover hA, ?_⟩
  rintro ⟨C, hsub, hbdd⟩
  let D : Fin k → Set (EuclideanSpace ℝ (Fin n)) := fun i =>
    (C i ∩ A) \ ⋃ (j : Fin k) (_ : j < i), C j
  refine ⟨D, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1.1⟩)
    · exact hxi.2 (Set.mem_iUnion₂.mpr ⟨j, hlt, hxj.1.1⟩)
  · refine Set.Subset.antisymm (Set.iUnion_subset fun _ _ hx => hx.1.2) ?_
    intro x hxA
    have hex : ∃ i, x ∈ C i := Set.mem_iUnion.mp (hsub hxA)
    classical
    let S : Finset (Fin k) := Finset.univ.filter fun i => x ∈ C i
    have hS : S.Nonempty := by
      rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := S.min' hS
    have hi₀_mem : x ∈ C i₀ := (Finset.mem_filter.mp (S.min'_mem hS)).2
    refine Set.mem_iUnion.mpr ⟨i₀, ⟨⟨hi₀_mem, hxA⟩, ?_⟩⟩
    intro hx_prev
    rcases Set.mem_iUnion₂.mp hx_prev with ⟨j, hji₀, hxj⟩
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
    exact absurd (S.min'_le j hjS) (not_le_of_gt hji₀)
  · intro i
    exact lt_of_le_of_lt (Metric.diam_mono (fun _ hx => hx.1.1) (hbdd i).1) (hbdd i).2

theorem IsBorsukCover.mono {n k m : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hkm : k ≤ m) (hdiam_pos : 0 < Metric.diam A) (hcov : IsBorsukCover A k) :
    IsBorsukCover A m := by
  rcases hcov with ⟨C, hsub, hbdd⟩
  let C' : Fin m → Set (EuclideanSpace ℝ (Fin n)) := fun i =>
    if h : i.val < k then C ⟨i.val, h⟩ else ∅
  refine ⟨C', ?_, ?_⟩
  · intro x hx
    rcases Set.mem_iUnion.mp (hsub hx) with ⟨j, hxj⟩
    refine Set.mem_iUnion.mpr ⟨⟨j.val, lt_of_lt_of_le j.isLt hkm⟩, ?_⟩
    simpa only [C', dite_eq_left j.isLt] using hxj
  · intro i
    by_cases h : i.val < k
    · simpa only [C', dite_eq_left h] using hbdd ⟨i.val, h⟩
    · simp only [C', dite_eq_right h, Bornology.isBounded_empty, Metric.diam_empty, true_and]
      exact hdiam_pos

theorem IsBorsukCover.mono_of_pos {n k m : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hcov : IsBorsukCover A k) :
    IsBorsukCover A m := by
  rcases hcov with ⟨C, hsub, hbdd⟩
  have hdiam_pos : 0 < Metric.diam A :=
    lt_of_le_of_lt Metric.diam_nonneg (hbdd ⟨0, hk⟩).2
  exact IsBorsukCover.mono hkm hdiam_pos ⟨C, hsub, hbdd⟩

private lemma isClosed_iUnion_fin {α : Type*} [TopologicalSpace α] :
    ∀ {k : ℕ} (s : Fin k → Set α), (∀ i, IsClosed (s i)) → IsClosed (⋃ i, s i)
  | 0, s, _ => by
    have h : (⋃ i : Fin 0, s i) = ∅ := Set.eq_empty_of_forall_notMem fun _ hx => by
      rcases Set.mem_iUnion.mp hx with ⟨i, _⟩
      exact Fin.elim0 i
    rw [h]
    exact isClosed_empty
  | k + 1, s, hs => by
    have h : (⋃ i : Fin (k + 1), s i) = s 0 ∪ ⋃ i : Fin k, s i.succ := by
      ext x
      constructor
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
        cases i using Fin.cases with
        | zero => exact Or.inl hxi
        | succ j => exact Or.inr (Set.mem_iUnion.mpr ⟨j, hxi⟩)
      · rintro (hx | hx)
        · exact Set.mem_iUnion.mpr ⟨0, hx⟩
        · rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
          exact Set.mem_iUnion.mpr ⟨j.succ, hxj⟩
    rw [h]
    exact (hs 0).union (isClosed_iUnion_fin (fun i => s i.succ) fun i => hs i.succ)

theorem isBorsukCover_closure_iff {n k : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} :
    IsBorsukCover (closure A) k ↔ IsBorsukCover A k := by
  constructor
  · rintro ⟨C, hsub, hbdd⟩
    refine ⟨C, subset_closure.trans hsub, fun i => ⟨(hbdd i).1, ?_⟩⟩
    simpa only [Metric.diam_closure] using (hbdd i).2
  · rintro ⟨C, hsub, hbdd⟩
    refine ⟨fun i => closure (C i), ?_, fun i => ?_⟩
    · refine closure_minimal (hsub.trans (Set.iUnion_mono fun _ => subset_closure)) ?_
      exact isClosed_iUnion_fin (fun i => closure (C i)) fun _ => isClosed_closure
    · refine ⟨(hbdd i).1.closure, ?_⟩
      simpa only [Metric.diam_closure] using (hbdd i).2

private lemma isBounded_iUnion_fin {α : Type*} [PseudoMetricSpace α] :
    ∀ {k : ℕ} (C : Fin k → Set α), (∀ i, Bornology.IsBounded (C i)) →
      Bornology.IsBounded (⋃ i, C i)
  | 0, C, _ => by
    have h : (⋃ i : Fin 0, C i) = ∅ := Set.eq_empty_of_forall_notMem fun _ hx => by
      rcases Set.mem_iUnion.mp hx with ⟨i, _⟩
      exact Fin.elim0 i
    rw [h]
    exact Bornology.isBounded_empty
  | k + 1, C, hC => by
    have h : (⋃ i : Fin (k + 1), C i) = C 0 ∪ ⋃ i : Fin k, C i.succ := by
      ext x
      constructor
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
        cases i using Fin.cases with
        | zero => exact Or.inl hxi
        | succ j => exact Or.inr (Set.mem_iUnion.mpr ⟨j, hxi⟩)
      · rintro (hx | hx)
        · exact Set.mem_iUnion.mpr ⟨0, hx⟩
        · rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
          exact Set.mem_iUnion.mpr ⟨j.succ, hxj⟩
    rw [h]
    exact (hC 0).union (isBounded_iUnion_fin (fun i => C i.succ) fun i => hC i.succ)

private lemma isBounded_image_of_dist_mul {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {c : ℝ} (hc : 0 ≤ c) (hdist : ∀ x y, dist (f x) (f y) = c * dist x y)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (f '' S) := by
  rcases (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp hS with ⟨r, hr⟩
  have hball : Bornology.IsBounded (Metric.closedBall (f 0) (c * r)) :=
    Metric.isBounded_closedBall
  refine hball.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, hdist x 0]
  exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp (hr hx)) hc

private lemma diam_image_of_dist_mul {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {c : ℝ} (hc : 0 < c) (hdist : ∀ x y, dist (f x) (f y) = c * dist x y)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Bornology.IsBounded S) :
    Metric.diam (f '' S) = c * Metric.diam S := by
  have hfS : Bornology.IsBounded (f '' S) := isBounded_image_of_dist_mul hc.le hdist hS
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (mul_nonneg hc.le Metric.diam_nonneg) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hdist x y]
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hS hx hy) hc.le
  · have hle : Metric.diam S ≤ c⁻¹ * Metric.diam (f '' S) := by
      refine Metric.diam_le_of_forall_dist_le
        (mul_nonneg (inv_nonneg.mpr hc.le) Metric.diam_nonneg) ?_
      intro x hx y hy
      have h_eq : dist x y = c⁻¹ * dist (f x) (f y) := by
        rw [hdist x y, inv_mul_cancel_left₀ hc.ne']
      rw [h_eq]
      exact mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem hfS (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hy))
        (inv_nonneg.mpr hc.le)
    calc c * Metric.diam S
        ≤ c * (c⁻¹ * Metric.diam (f '' S)) := mul_le_mul_of_nonneg_left hle hc.le
      _ = Metric.diam (f '' S) := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

private lemma isBorsukCover_of_dist_mul {n m k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {c : ℝ} (hc : 0 < c) (hdist : ∀ x y, dist (f x) (f y) = c * dist x y)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcov : IsBorsukCover A k) :
    IsBorsukCover (f '' A) k := by
  rcases hcov with ⟨C, hsub, hbdd⟩
  have hA : Bornology.IsBounded A :=
    (isBounded_iUnion_fin C fun i => (hbdd i).1).subset hsub
  refine ⟨fun i => f '' C i, ?_, fun i => ?_⟩
  · rw [← Set.image_iUnion]
    exact Set.image_mono hsub
  · refine ⟨isBounded_image_of_dist_mul hc.le hdist (hbdd i).1, ?_⟩
    rw [diam_image_of_dist_mul hc hdist (hbdd i).1, diam_image_of_dist_mul hc hdist hA]
    exact mul_lt_mul_of_pos_left (hbdd i).2 hc

theorem isBorsukCover_vadd_iff {n k : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsBorsukCover (v +ᵥ A) k ↔ IsBorsukCover A k := by
  have hvA : v +ᵥ A = (fun x => v + x) '' A := by
    ext y
    simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image]
  rw [hvA]
  have hdist₁ : ∀ x y : EuclideanSpace ℝ (Fin n), dist (v + x) (v + y) = 1 * dist x y :=
    fun x y => by rw [one_mul, dist_add_left]
  have hdist₂ : ∀ x y : EuclideanSpace ℝ (Fin n), dist (-v + x) (-v + y) = 1 * dist x y :=
    fun x y => by rw [one_mul, dist_add_left]
  refine ⟨fun h => ?_, isBorsukCover_of_dist_mul zero_lt_one hdist₁⟩
  have h' := isBorsukCover_of_dist_mul zero_lt_one hdist₂ h
  rwa [Set.image_image, show (fun x => -v + (v + x)) = id from funext (neg_add_cancel_left v),
    Set.image_id] at h'

theorem isBorsukCover_smul_iff {n k : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsBorsukCover (c • A) k ↔ IsBorsukCover A k := by
  have hcA : c • A = (fun x => c • x) '' A := by
    ext y
    simp only [Set.mem_smul_set, Set.mem_image]
  rw [hcA]
  have hdist₁ : ∀ x y : EuclideanSpace ℝ (Fin n), dist (c • x) (c • y) = |c| * dist x y := by
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  have hdist₂ : ∀ x y : EuclideanSpace ℝ (Fin n), dist (c⁻¹ • x) (c⁻¹ • y) = |c⁻¹| * dist x y := by
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  refine ⟨fun h => ?_, isBorsukCover_of_dist_mul (abs_pos.mpr hc) hdist₁⟩
  have h' := isBorsukCover_of_dist_mul (abs_pos.mpr (inv_ne_zero hc)) hdist₂ h
  rwa [Set.image_image, show (fun x => c⁻¹ • c • x) = id from funext (inv_smul_smul₀ hc),
    Set.image_id] at h'

theorem isBorsukCover_image_linearIsometryEquiv {n m k : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsBorsukCover (e '' A) k ↔ IsBorsukCover A k := by
  have hdist₁ : ∀ x y, dist (e x) (e y) = 1 * dist x y := fun x y => by
    rw [one_mul, dist_eq_norm, dist_eq_norm, ← map_sub e x y, e.norm_map]
  have hdist₂ : ∀ x y, dist (e.symm x) (e.symm y) = 1 * dist x y := fun x y => by
    rw [one_mul, dist_eq_norm, dist_eq_norm, ← map_sub e.symm x y, e.symm.norm_map]
  refine ⟨fun h => ?_, isBorsukCover_of_dist_mul zero_lt_one hdist₁⟩
  have h' := isBorsukCover_of_dist_mul zero_lt_one hdist₂ h
  rwa [Set.image_image, show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply,
    Set.image_id] at h'

/-- The set of cardinalities `k` such that every bounded subset of `EuclideanSpace ℝ (Fin n)` of
positive diameter admits a Borsuk partition of size `k`. -/
def borsukAdmissibleSet (n : ℕ) : Set ℕ :=
  {k : ℕ | ∀ A : Set (EuclideanSpace ℝ (Fin n)),
    Bornology.IsBounded A → 0 < Metric.diam A → IsBorsukPartition A k}

@[grind =]
theorem mem_borsukAdmissibleSet_iff (n k : ℕ) :
    k ∈ borsukAdmissibleSet n ↔
      ∀ A : Set (EuclideanSpace ℝ (Fin n)),
        Bornology.IsBounded A → 0 < Metric.diam A → IsBorsukPartition A k :=
  Iff.rfl

/-- The Borsuk number of dimension `n`, defined as the least `k` such that every bounded subset
of `EuclideanSpace ℝ (Fin n)` of positive diameter admits a Borsuk partition of size `k`. -/
noncomputable def borsukNumber (n : ℕ) : ℕ :=
  sInf (borsukAdmissibleSet n)

private lemma abs_apply_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ := by
  have hsq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle : ‖x i‖ ^ 2 ≤ ∑ j : Fin n, ‖x j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)
    simpa only [Real.norm_eq_abs, sq_abs] using hle
  simpa only [abs_of_nonneg (norm_nonneg x)] using sq_le_sq.mp hsq

private lemma exists_subinterval_mem {u L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M)
    {x : ℝ} (hx : |x - u| ≤ L) :
    ∃ k : Fin M,
      u - L + (k : ℝ) * (2 * L / M) ≤ x ∧ x ≤ u - L + ((k : ℝ) + 1) * (2 * L / M) := by
  let δ : ℝ := 2 * L / M
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hδ : 0 < δ := by positivity
  have hx_bounds : u - L ≤ x ∧ x ≤ u + L := by
    have := abs_le.mp hx
    exact ⟨by linarith, by linarith⟩
  let t : ℝ := (x - (u - L)) / δ
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx_bounds.1) hδ.le
  have htM : t ≤ M := by
    rw [div_le_iff₀ hδ]
    have hMδ : (M : ℝ) * δ = 2 * L := by
      dsimp [δ]
      field_simp
    linarith
  let m : ℕ := min (Nat.floor t) (M - 1)
  have hm_lt : m < M := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM zero_lt_one)
  have hm_bounds : (m : ℝ) ≤ t ∧ t ≤ (m : ℝ) + 1 := by
    by_cases hfl : Nat.floor t ≤ M - 1
    · have hm_eq : m = Nat.floor t := min_eq_left hfl
      rw [hm_eq]
      exact ⟨Nat.floor_le ht0, (Nat.lt_floor_add_one t).le⟩
    · have hm_eq : m = M - 1 := min_eq_right (le_of_not_ge hfl)
      have hM_le_fl : M ≤ Nat.floor t := by omega
      have hM_le_t : (M : ℝ) ≤ t := le_trans (Nat.cast_le.mpr hM_le_fl) (Nat.floor_le ht0)
      have ht_eq : t = M := le_antisymm htM hM_le_t
      rw [hm_eq, Nat.cast_sub hM, Nat.cast_one, ht_eq]
      exact ⟨by linarith, by linarith⟩
  refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
  · have h1 : (m : ℝ) * δ ≤ x - (u - L) := (le_div_iff₀ hδ).mp hm_bounds.1
    change u - L + (m : ℝ) * δ ≤ x
    linarith
  · have h2 : x - (u - L) ≤ ((m : ℝ) + 1) * δ := (div_le_iff₀ hδ).mp hm_bounds.2
    change x ≤ u - L + ((m : ℝ) + 1) * δ
    linarith

theorem borsukNumber_mem_borsukAdmissibleSet (n : ℕ) :
    borsukNumber n ∈ borsukAdmissibleSet n := by
  refine Nat.sInf_mem ?_
  refine ⟨(2 * n + 1) ^ n, fun A hA hd => ?_⟩
  rw [isBorsukPartition_iff_isBorsukCover hA]
  have hAne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Metric.diam_empty] at hd
    exact lt_irrefl 0 hd
  rcases hAne with ⟨a₀, ha₀⟩
  let d : ℝ := Metric.diam A
  let M : ℕ := 2 * n + 1
  have hM : 0 < M := Nat.succ_pos (2 * n)
  let box : (Fin n → Fin M) → Set (EuclideanSpace ℝ (Fin n)) := fun f =>
    {x | ∀ i : Fin n,
      a₀ i - d + (f i : ℝ) * (2 * d / M) ≤ x i ∧
      x i ≤ a₀ i - d + ((f i : ℝ) + 1) * (2 * d / M)}
  have hcover : A ⊆ ⋃ f, box f := by
    intro x hx
    have hcoord : ∀ i : Fin n, ∃ k : Fin M,
        a₀ i - d + (k : ℝ) * (2 * d / M) ≤ x i ∧
        x i ≤ a₀ i - d + ((k : ℝ) + 1) * (2 * d / M) := by
      intro i
      refine exists_subinterval_mem hd hM ?_
      have hdist : dist x a₀ ≤ d := Metric.dist_le_diam_of_mem hA hx ha₀
      rw [dist_eq_norm] at hdist
      calc |x i - a₀ i| = |(x - a₀) i| := by rw [PiLp.sub_apply]
        _ ≤ ‖x - a₀‖ := abs_apply_le_norm (x - a₀) i
        _ ≤ d := hdist
    choose f hf using hcoord
    exact Set.mem_iUnion.mpr ⟨f, hf⟩
  have hbox_diam_le : ∀ f, ∀ x ∈ box f, ∀ y ∈ box f,
      dist x y ≤ Real.sqrt ((n : ℝ) * (2 * d / M) ^ 2) := by
    intro f x hx y hy
    rw [← Real.sqrt_sq dist_nonneg]
    refine Real.sqrt_le_sqrt ?_
    rw [EuclideanSpace.dist_sq_eq]
    calc ∑ i : Fin n, dist (x i) (y i) ^ 2
        ≤ ∑ _ : Fin n, (2 * d / M) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.dist_eq, sq_abs]
          have hxi := hx i
          have hyi := hy i
          have habs : |x i - y i| ≤ 2 * d / M := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [← sq_abs (x i - y i), sq, sq]
          exact mul_self_le_mul_self (abs_nonneg _) habs
      _ = (n : ℝ) * (2 * d / M) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hbox_bdd : ∀ f, Bornology.IsBounded (box f) := by
    intro f
    rcases Set.eq_empty_or_nonempty (box f) with h_empty | ⟨x₀, hx₀⟩
    · rw [h_empty]
      exact Bornology.isBounded_empty
    · have hball : Bornology.IsBounded
          (Metric.closedBall x₀ (Real.sqrt ((n : ℝ) * (2 * d / M) ^ 2))) :=
        Metric.isBounded_closedBall
      refine hball.subset fun x hx => ?_
      exact Metric.mem_closedBall.mpr (hbox_diam_le f x hx x₀ hx₀)
  have hr_lt : Real.sqrt ((n : ℝ) * (2 * d / M) ^ 2) < d := by
    rw [Real.sqrt_lt' hd]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have h4n : 4 * (n : ℝ) < (M : ℝ) ^ 2 := by
      have : (M : ℝ) = 2 * (n : ℝ) + 1 := by
        simp only [M, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [this]
      nlinarith
    have hfrac : (n : ℝ) * (2 / (M : ℝ)) ^ 2 < 1 := by
      rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hM_pos 2)]
      linarith
    calc (n : ℝ) * (2 * d / M) ^ 2
        = ((n : ℝ) * (2 / (M : ℝ)) ^ 2) * d ^ 2 := by ring
      _ < 1 * d ^ 2 := mul_lt_mul_of_pos_right hfrac (sq_pos_of_pos hd)
      _ = d ^ 2 := one_mul _
  have hbox_diam : ∀ f, Metric.diam (box f) < d := fun f =>
    lt_of_le_of_lt
      (Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) (hbox_diam_le f))
      hr_lt
  let e : Fin ((2 * n + 1) ^ n) ≃ (Fin n → Fin M) :=
    (Fintype.equivFinOfCardEq (by simp only [Fintype.card_fun, Fintype.card_fin, M])).symm
  refine ⟨fun i => box (e i), ?_, fun i => ⟨hbox_bdd (e i), hbox_diam (e i)⟩⟩
  intro x hx
  rcases Set.mem_iUnion.mp (hcover hx) with ⟨f, hf⟩
  exact Set.mem_iUnion.mpr ⟨e.symm f, by simpa only [Equiv.apply_symm_apply] using hf⟩

end BorsukCoverings

section GrunbaumNumber

/-- A set `A` in `EuclideanSpace ℝ (Fin n)` admits a strict unit-ball cover of size `k` if it is
covered by `k` closed balls of diameter strictly less than `1`. -/
def IsStrictUnitBallCover {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : Prop :=
  ∃ (c : Fin k → EuclideanSpace ℝ (Fin n)) (r : Fin k → ℝ),
    (∀ i, 0 ≤ r i ∧ 2 * r i < 1) ∧ A ⊆ ⋃ i, Metric.closedBall (c i) (r i)

theorem IsStrictUnitBallCover.isBorsukCover {n k : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hdiam : 1 ≤ Metric.diam A) (hcov : IsStrictUnitBallCover A k) :
    IsBorsukCover A k := by
  rcases hcov with ⟨c, r, hr, hsub⟩
  refine ⟨fun i => Metric.closedBall (c i) (r i), hsub, fun i => ⟨Metric.isBounded_closedBall, ?_⟩⟩
  exact lt_of_le_of_lt (Metric.diam_closedBall (hr i).1) (lt_of_lt_of_le (hr i).2 hdiam)

theorem IsStrictUnitBallCover.mono {n k m : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hkm : k ≤ m) (hcov : IsStrictUnitBallCover A k) :
    IsStrictUnitBallCover A m := by
  rcases hcov with ⟨c, r, hr, hsub⟩
  let c' : Fin m → EuclideanSpace ℝ (Fin n) := fun i =>
    if h : i.val < k then c ⟨i.val, h⟩ else 0
  let r' : Fin m → ℝ := fun i =>
    if h : i.val < k then r ⟨i.val, h⟩ else 0
  refine ⟨c', r', ?_, ?_⟩
  · intro i
    by_cases h : i.val < k
    · simpa only [c', r', dite_eq_left h] using hr ⟨i.val, h⟩
    · simp only [r', dite_eq_right h]
      norm_num
  · intro x hx
    rcases Set.mem_iUnion.mp (hsub hx) with ⟨j, hxj⟩
    refine Set.mem_iUnion.mpr ⟨⟨j.val, lt_of_lt_of_le j.isLt hkm⟩, ?_⟩
    simpa only [c', r', dite_eq_left j.isLt] using hxj

/-- The strict ball-cover number of a set `A` in `EuclideanSpace ℝ (Fin n)`, defined as the
minimum number of closed balls of diameter strictly less than `1` needed to cover `A`. -/
noncomputable def strictBallCoverNumber {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : ℕ :=
  sInf {k : ℕ | IsStrictUnitBallCover A k}

private lemma euclideanSpace_single_apply {n : ℕ} (i j : Fin n) (a : ℝ) :
    (EuclideanSpace.single i a) j = if j = i then a else 0 := by
  rw [PiLp.single_apply]

private lemma inner_single_one_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪x, EuclideanSpace.single i 1⟫ = x i := by
  rw [PiLp.inner_apply]
  refine (Finset.sum_eq_single i ?_ ?_).trans ?_
  · intro j _ hji
    rw [euclideanSpace_single_apply, ite_eq_right hji]
    exact inner_zero_right _
  · intro hi
    exact absurd (Finset.mem_univ i) hi
  · rw [euclideanSpace_single_apply, ite_eq_left rfl]
    simp

private lemma dist_sub_sum_single_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ) :
    dist x (∑ i : Fin n, a i • EuclideanSpace.single i 1) ^ 2 = ∑ i : Fin n, (x i - a i) ^ 2 := by
  let y : EuclideanSpace ℝ (Fin n) := ∑ i : Fin n, a i • EuclideanSpace.single i (1 : ℝ)
  have hxy : ⟪x, y⟫ = ∑ i : Fin n, a i * x i := by
    simp only [y, inner_sum, real_inner_smul_right, inner_single_one_right]
  have hyy : ‖y‖ ^ 2 = ∑ i : Fin n, (a i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪∑ i : Fin n, a i • EuclideanSpace.single i (1 : ℝ), y⟫_ℝ = ∑ i : Fin n, (a i) ^ 2
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [y, inner_sum, real_inner_smul_left, real_inner_smul_right, inner_single_one_right,
      euclideanSpace_single_apply]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl, mul_one, sq]
    · intro j _ hji
      split_ifs with heq
      · subst heq; exact absurd rfl hji
      · simp only [mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hxx : ‖x‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Real.norm_eq_abs, sq_abs]
  have hsum : ∑ i : Fin n, (x i - a i) ^ 2 =
      (∑ i : Fin n, x i ^ 2) - 2 * (∑ i : Fin n, a i * x i) + ∑ i : Fin n, a i ^ 2 := by
    have h2 : ∑ i : Fin n, 2 * x i * a i = 2 * ∑ i : Fin n, a i * x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2]
  rw [dist_eq_norm, norm_sub_sq_real, hxx, hxy, hyy, hsum]

theorem isStrictUnitBallCover_strictBallCoverNumber {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) (hdiam : Metric.diam A ≤ 1) :
    IsStrictUnitBallCover A (strictBallCoverNumber A) := by
  refine Nat.sInf_mem (s := {k : ℕ | IsStrictUnitBallCover A k}) ?_
  rcases Set.eq_empty_or_nonempty A with rfl | ⟨a₀, ha₀⟩
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    simp only [Set.empty_subset]
  · let M : ℕ := 2 * n + 1
    have hM : 0 < M := Nat.succ_pos (2 * n)
    let mid : (Fin n → Fin M) → Fin n → ℝ := fun f i =>
      a₀ i - 1 + ((f i : ℝ) + 1 / 2) * (2 / (M : ℝ))
    let center : (Fin n → Fin M) → EuclideanSpace ℝ (Fin n) := fun f =>
      ∑ i : Fin n, mid f i • EuclideanSpace.single i 1
    let r₀ : ℝ := Real.sqrt ((n : ℝ) / (M : ℝ) ^ 2)
    have hr₀ : 0 ≤ r₀ ∧ 2 * r₀ < 1 := by
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      have h_lt : r₀ < 1 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        have h4n : 4 * (n : ℝ) < (M : ℝ) ^ 2 := by
          have : (M : ℝ) = 2 * (n : ℝ) + 1 := by
            simp only [M, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          rw [this]
          nlinarith
        rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, div_lt_iff₀ (pow_pos hM_pos 2)]
        linarith
      linarith
    have hcover : A ⊆ ⋃ f, Metric.closedBall (center f) r₀ := by
      intro x hx
      have hcoord : ∀ i : Fin n, ∃ k : Fin M,
          a₀ i - 1 + (k : ℝ) * (2 * 1 / M) ≤ x i ∧
          x i ≤ a₀ i - 1 + ((k : ℝ) + 1) * (2 * 1 / M) := by
        intro i
        refine exists_subinterval_mem zero_lt_one hM ?_
        have hdist : dist x a₀ ≤ 1 := le_trans (Metric.dist_le_diam_of_mem hA hx ha₀) hdiam
        rw [dist_eq_norm] at hdist
        calc |x i - a₀ i| = |(x - a₀) i| := by rw [PiLp.sub_apply]
          _ ≤ ‖x - a₀‖ := abs_apply_le_norm (x - a₀) i
          _ ≤ 1 := hdist
      choose f hf using hcoord
      refine Set.mem_iUnion.mpr ⟨f, Metric.mem_closedBall.mpr ?_⟩
      rw [← Real.sqrt_sq dist_nonneg]
      refine Real.sqrt_le_sqrt ?_
      rw [dist_sub_sum_single_sq]
      calc ∑ i : Fin n, (x i - mid f i) ^ 2
          ≤ ∑ _ : Fin n, (1 / (M : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hfi := hf i
            have h1 : 2 * (1 : ℝ) / M = 2 / M := by ring
            rw [h1] at hfi
            have habs : |x i - mid f i| ≤ 1 / (M : ℝ) := by
              ring_nf at hfi
              refine abs_le.mpr ⟨?_, ?_⟩
              · dsimp [mid]; ring_nf; linarith
              · dsimp [mid]; ring_nf; linarith
            rw [← sq_abs (x i - mid f i), sq, sq]
            exact mul_self_le_mul_self (abs_nonneg _) habs
        _ = (n : ℝ) / (M : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div, inv_pow]
            ring
    let e : Fin ((2 * n + 1) ^ n) ≃ (Fin n → Fin M) :=
      (Fintype.equivFinOfCardEq (by simp only [Fintype.card_fun, Fintype.card_fin, M])).symm
    refine ⟨(2 * n + 1) ^ n, fun i => center (e i), fun _ => r₀, fun _ => hr₀, ?_⟩
    intro x hx
    rcases Set.mem_iUnion.mp (hcover hx) with ⟨f, hf⟩
    exact Set.mem_iUnion.mpr ⟨e.symm f, by simpa only [Equiv.apply_symm_apply] using hf⟩

end GrunbaumNumber

section LowerBoundAndExactDimensions

/-- The `i`-th vertex of a canonical regular `n`-simplex in `EuclideanSpace ℝ (Fin n)` with
edge length `√2`. -/
noncomputable def regularSimplexVertex (n : ℕ) (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  if h : i.val < n then
    EuclideanSpace.single ⟨i.val, h⟩ 1
  else
    ((1 + Real.sqrt (n + 1)) / n) • ∑ k : Fin n, EuclideanSpace.single k 1

@[simp, grind =]
theorem regularSimplexVertex_castSucc {n : ℕ} (i : Fin n) :
    regularSimplexVertex n i.castSucc = EuclideanSpace.single i 1 := by
  exact dite_eq_left i.isLt

@[simp, grind =]
theorem regularSimplexVertex_last (n : ℕ) :
    regularSimplexVertex n (Fin.last n) =
      ((1 + Real.sqrt (n + 1)) / n) • ∑ k : Fin n, EuclideanSpace.single k 1 := by
  exact dite_eq_right (Nat.lt_irrefl n)

theorem dist_regularSimplexVertex_eq_sqrt_two {n : ℕ} (hn : 1 ≤ n)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    dist (regularSimplexVertex n i) (regularSimplexVertex n j) = Real.sqrt 2 := by
  let s : EuclideanSpace ℝ (Fin n) := ∑ k : Fin n, EuclideanSpace.single k 1
  have hs_inner : ∀ k : Fin n, ⟪EuclideanSpace.single k (1 : ℝ), s⟫ = 1 := by
    intro k
    simp only [s, inner_sum]
    rw [Finset.sum_eq_single k]
    · rw [inner_single_one_right, euclideanSpace_single_apply, ite_eq_left rfl]
    · intro l _ hlk
      rw [inner_single_one_right, euclideanSpace_single_apply, ite_eq_right hlk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hs_norm : ‖s‖ ^ 2 = n := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪∑ k : Fin n, EuclideanSpace.single k (1 : ℝ), s⟫_ℝ = n
    rw [sum_inner]
    calc ∑ k : Fin n, ⟪EuclideanSpace.single k (1 : ℝ), s⟫
        = ∑ _ : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun k _ => hs_inner k
      _ = n := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have h_single_last : ∀ k : Fin n,
      dist (EuclideanSpace.single k (1 : ℝ)) (((1 + Real.sqrt (n + 1)) / n) • s) ^ 2 = 2 := by
    intro k
    let c : ℝ := (1 + Real.sqrt (n + 1)) / n
    have h1 : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_single_one_right,
        euclideanSpace_single_apply, ite_eq_left rfl]
    have h2 : ⟪EuclideanSpace.single k (1 : ℝ), c • s⟫_ℝ = c := by
      rw [real_inner_smul_right, hs_inner k, mul_one]
    have h3 : ‖c • s‖ ^ 2 = c ^ 2 * n := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hs_norm]
    rw [dist_eq_norm, norm_sub_sq_real, h1, h2, h3]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr2 : Real.sqrt (n + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    dsimp [c]
    field_simp
    nlinarith [hr2]
  have h_single_single : ∀ {k₁ k₂ : Fin n}, k₁ ≠ k₂ →
      dist (EuclideanSpace.single k₁ (1 : ℝ)) (EuclideanSpace.single k₂ (1 : ℝ)) ^ 2 = 2 := by
    intro k₁ k₂ hk
    have h1 : ‖EuclideanSpace.single k₁ (1 : ℝ)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_single_one_right,
        euclideanSpace_single_apply, ite_eq_left rfl]
    have h2 : ‖EuclideanSpace.single k₂ (1 : ℝ)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_single_one_right,
        euclideanSpace_single_apply, ite_eq_left rfl]
    have h12 : ⟪EuclideanSpace.single k₁ (1 : ℝ), EuclideanSpace.single k₂ (1 : ℝ)⟫_ℝ = 0 := by
      rw [inner_single_one_right, euclideanSpace_single_apply, ite_eq_right hk.symm]
    rw [dist_eq_norm, norm_sub_sq_real, h1, h2, h12]
    norm_num
  have hsq : dist (regularSimplexVertex n i) (regularSimplexVertex n j) ^ 2 = 2 := by
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast k =>
        rw [regularSimplexVertex_last, regularSimplexVertex_castSucc, dist_comm]
        exact h_single_last k
    | cast k₁ =>
      induction j using Fin.lastCases with
      | last =>
        rw [regularSimplexVertex_castSucc, regularSimplexVertex_last]
        exact h_single_last k₁
      | cast k₂ =>
        rw [regularSimplexVertex_castSucc, regularSimplexVertex_castSucc]
        exact h_single_single (fun h => hij (congrArg Fin.castSucc h))
  rw [← Real.sqrt_sq dist_nonneg, hsq]

theorem diam_range_regularSimplexVertex {n : ℕ} (hn : 1 ≤ n) :
    Metric.diam (Set.range (regularSimplexVertex n)) = Real.sqrt 2 := by
  have h_le : ∀ x ∈ Set.range (regularSimplexVertex n),
      ∀ y ∈ Set.range (regularSimplexVertex n), dist x y ≤ Real.sqrt 2 := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    by_cases hij : i = j
    · subst hij
      rw [dist_self]
      exact Real.sqrt_nonneg 2
    · rw [dist_regularSimplexVertex_eq_sqrt_two hn hij]
  have h_ub : Metric.diam (Set.range (regularSimplexVertex n)) ≤ Real.sqrt 2 :=
    Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) h_le
  have h_bdd : Bornology.IsBounded (Set.range (regularSimplexVertex n)) := by
    have hc : Bornology.IsBounded
        (Metric.closedBall (regularSimplexVertex n ⟨0, by omega⟩) (Real.sqrt 2)) :=
      Metric.isBounded_closedBall
    refine hc.subset fun x hx => ?_
    exact Metric.mem_closedBall.mpr
      (h_le x hx (regularSimplexVertex n ⟨0, by omega⟩) (Set.mem_range_self _))
  have h_lb : Real.sqrt 2 ≤ Metric.diam (Set.range (regularSimplexVertex n)) := by
    have h01 : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by
      intro h
      have hval : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    calc Real.sqrt 2
        = dist (regularSimplexVertex n ⟨0, by omega⟩) (regularSimplexVertex n ⟨1, by omega⟩) :=
          (dist_regularSimplexVertex_eq_sqrt_two hn h01).symm
      _ ≤ Metric.diam (Set.range (regularSimplexVertex n)) :=
          Metric.dist_le_diam_of_mem h_bdd (Set.mem_range_self _) (Set.mem_range_self _)
  exact le_antisymm h_ub h_lb

theorem not_isBorsukCover_range_regularSimplexVertex {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ¬ IsBorsukCover (Set.range (regularSimplexVertex n)) k := by
  rintro ⟨C, hsub, hbdd⟩
  have hcov_pt : ∀ i : Fin (n + 1), ∃ m : Fin k, regularSimplexVertex n i ∈ C m := fun i =>
    Set.mem_iUnion.mp (hsub (Set.mem_range_self i))
  choose f hf using hcov_pt
  have hnotinj : ¬ Function.Injective f := fun hinj => by
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hle
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hfij, hij⟩ := hnotinj
  have hle : dist (regularSimplexVertex n i) (regularSimplexVertex n j) ≤ Metric.diam (C (f i)) :=
    Metric.dist_le_diam_of_mem (hbdd (f i)).1 (hf i) (hfij ▸ hf j)
  have hlt : Metric.diam (C (f i)) < Real.sqrt 2 := by
    simpa only [diam_range_regularSimplexVertex hn] using (hbdd (f i)).2
  rw [dist_regularSimplexVertex_eq_sqrt_two hn hij] at hle
  exact not_lt_of_ge hle hlt

end LowerBoundAndExactDimensions

end PaperLib.EuclideanSpace

end
