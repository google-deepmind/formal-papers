module

public import PaperLib.Topology.MetricSpace.LowerBoxDimension

/-!
# Closed Mesh Cubes, Mesh Covering Numbers, and Dyadic Box Dimension

This module formalizes closed $\delta$-mesh cubes (`Metric.meshCube`), finite mesh coverings
(`Metric.HasMeshCover`), and extended-natural-valued mesh covering numbers
(`Metric.meshCoveringNumber`) in Euclidean space `EuclideanSpace ℝ (Fin d)`, together with
the two-sided comparison against internal metric covering numbers (`Metric.coveringNumber`), the
dyadic mesh-cube characterization of both lower and upper box-counting dimensions
(`Metric.lowerBoxDim` and `Metric.upperBoxDim`) for `1 ≤ d`, dyadic existence and non-existence
criteria, and exact evaluations on the planar horizontal unit segment and the unbounded plane.

Using closed coordinate cubes $[m_i \delta, (m_i + 1)\delta]$ makes every mesh cube compact for
every $\delta \in \mathbb{R}$ and avoids boundary-cube artifacts on compact intervals and boxes,
while agreeing asymptotically with internal ball coverings on every scale grid $2^{-k}$.

## Main declarations

- `Metric.meshCube`, `Metric.meshCube_def`, `Metric.mem_meshCube_iff`,
  `Metric.isCompact_meshCube`, `Metric.isBounded_meshCube`, `Metric.diam_meshCube_le`,
  `Metric.iUnion_meshCube_eq_univ`: closed $\delta$-mesh cubes in `EuclideanSpace ℝ (Fin d)`,
  compactness, boundedness, diameter bound $\sqrt{d}\,\delta$, and whole-space covering.
- `Metric.HasMeshCover`, `Metric.hasMeshCover_def`, `Metric.hasMeshCover_iff`,
  `Metric.HasMeshCover.mono_set`, `Metric.HasMeshCover.mono_count`,
  `Metric.hasMeshCover_empty`, `Metric.not_hasMeshCover_zero_of_nonempty`,
  `Metric.HasMeshCover.isBounded`, `Metric.not_hasMeshCover_univ`: finite $\delta$-mesh covering
  predicate and basic properties.
- `Metric.meshCoveringNumber`, `Metric.meshCoveringNumber_def`,
  `Metric.meshCoveringNumber_le_of_subset`, `Metric.hasMeshCover_iff_meshCoveringNumber_le`,
  `Metric.meshCoveringNumber_mono_set`, `Metric.meshCoveringNumber_empty`,
  `Metric.meshCoveringNumber_ne_top_of_isBounded`: extended-natural-valued mesh covering number
  and finiteness on bounded subsets for $\delta > 0$.
- `Metric.coveringNumber_le_meshCoveringNumber`,
  `Metric.meshCoveringNumber_le_two_pow_mul_coveringNumber`: two-sided comparison
  $N_{\sqrt{d}\,\delta}(A) \le N^{\mathrm{mesh}}_\delta(A) \le 2^d N_{\delta/2}(A)$.
- `Metric.lowerBoxDim_eq_liminf_meshCoveringNumber_dyadic`,
  `Metric.upperBoxDim_eq_limsup_meshCoveringNumber_dyadic`,
  `Metric.upperBoxDim_le_ofReal_of_hasMeshCover_dyadic`,
  `Metric.upperBoxDim_le_ofReal_of_hasMeshCover_dyadic_tendsto`,
  `Metric.ofReal_le_lowerBoxDim_of_not_hasMeshCover_dyadic`,
  `Metric.ofReal_le_lowerBoxDim_of_not_hasMeshCover_dyadic_tendsto`: dyadic mesh-cube
  characterization of lower and upper box-counting dimensions for `1 ≤ d` and practical criteria.
- `Metric.horizontalUnitSegment`, `Metric.horizontalUnitSegment_def`,
  `Metric.mem_horizontalUnitSegment_iff`, `Metric.hasMeshCover_horizontalUnitSegment`,
  `Metric.not_hasMeshCover_horizontalUnitSegment`, `Metric.lowerBoxDim_horizontalUnitSegment`,
  `Metric.upperBoxDim_horizontalUnitSegment`, `Metric.not_hasMeshCover_univ_fin_two`: exact
  evaluations on the horizontal unit segment and the unbounded plane in
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Danilo Antonio Caprio, *The coordinate functions of the Heighway dragon curve*,
  arXiv:2506.05541 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Closed Mesh Cubes -/

section MeshCubes

/-- The closed $\delta$-mesh cube indexed by $m : \mathrm{Fin}\,d \to \mathbb{Z}$ in
`EuclideanSpace ℝ (Fin d)`, consisting of all points $x$ satisfying
$m_i \delta \le x_i \le (m_i + 1)\delta$ in every coordinate $i$. -/
@[expose]
def meshCube {d : ℕ} (δ : ℝ) (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, (m i : ℝ) * δ ≤ x i ∧ x i ≤ ((m i : ℝ) + 1) * δ}

/-- Definitional unfolding of `Metric.meshCube`. -/
theorem meshCube_def {d : ℕ} (δ : ℝ) (m : Fin d → ℤ) :
    meshCube δ m =
      {x : EuclideanSpace ℝ (Fin d) |
        ∀ i : Fin d, (m i : ℝ) * δ ≤ x i ∧ x i ≤ ((m i : ℝ) + 1) * δ} :=
  rfl

/-- Membership characterization for `Metric.meshCube`. -/
theorem mem_meshCube_iff {d : ℕ} {δ : ℝ} {m : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ meshCube δ m ↔ ∀ i : Fin d, (m i : ℝ) * δ ≤ x i ∧ x i ≤ ((m i : ℝ) + 1) * δ :=
  Iff.rfl

/-- Every closed $\delta$-mesh cube in `EuclideanSpace ℝ (Fin d)` is compact. -/
theorem isCompact_meshCube {d : ℕ} (δ : ℝ) (m : Fin d → ℤ) :
    IsCompact (meshCube δ m) := by
  let S : Set (Fin d → ℝ) :=
    Set.pi Set.univ fun i : Fin d ↦ Icc ((m i : ℝ) * δ) (((m i : ℝ) + 1) * δ)
  have hS : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have himg : (WithLp.toLp 2 '' S : Set (EuclideanSpace ℝ (Fin d))) = meshCube δ m := by
    ext x
    simp only [mem_image, S, Set.mem_pi, mem_univ, mem_Icc, forall_true_left, mem_meshCube_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i
    · intro hx
      exact ⟨WithLp.ofLp x, hx, WithLp.toLp_ofLp 2 x⟩
  rw [← himg]
  exact hS.image (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))

/-- Every closed $\delta$-mesh cube in `EuclideanSpace ℝ (Fin d)` is metrically bounded. -/
theorem isBounded_meshCube {d : ℕ} (δ : ℝ) (m : Fin d → ℤ) :
    Bornology.IsBounded (meshCube δ m) :=
  (isCompact_meshCube δ m).isBounded

/-- For $\delta \ge 0$, every closed $\delta$-mesh cube in `EuclideanSpace ℝ (Fin d)` has
Euclidean diameter at most $\sqrt{d}\,\delta$. -/
theorem diam_meshCube_le {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (m : Fin d → ℤ) :
    diam (meshCube δ m) ≤ Real.sqrt d * δ := by
  refine diam_le_of_forall_dist_le (mul_nonneg (Real.sqrt_nonneg d) hδ) fun x hx y hy ↦ ?_
  rw [mem_meshCube_iff] at hx hy
  have hcoord : ∀ i : Fin d, dist (x i) (y i) ^ 2 ≤ δ ^ 2 := fun i ↦ by
    have hxi := hx i
    have hyi := hy i
    have habs : |x i - y i| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsum : ∑ i : Fin d, dist (x i) (y i) ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
    calc
      ∑ i : Fin d, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin d, δ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (d : ℝ) * δ ^ 2 := by simp
  rw [EuclideanSpace.dist_eq]
  calc
    √(∑ i : Fin d, dist (x i) (y i) ^ 2) ≤ √((d : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(d : ℝ) * √(δ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt d * δ := by rw [Real.sqrt_sq hδ]

/-- For $\delta > 0$, the closed $\delta$-mesh cubes cover all of `EuclideanSpace ℝ (Fin d)`. -/
theorem iUnion_meshCube_eq_univ {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (⋃ m : Fin d → ℤ, meshCube δ m) = univ := by
  ext x
  simp only [mem_iUnion, mem_meshCube_iff, mem_univ, iff_true]
  refine ⟨fun i ↦ ⌊x i / δ⌋, fun i ↦ ?_⟩
  have hlo : (⌊x i / δ⌋ : ℝ) ≤ x i / δ := Int.floor_le _
  have hhi : x i / δ < (⌊x i / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  exact ⟨(le_div_iff₀ hδ).mp hlo, ((div_lt_iff₀ hδ).mp hhi).le⟩

end MeshCubes

/-! ### Finite Mesh Coverings -/

section HasMeshCover

/-- A subset $A \subseteq \mathbb{R}^d$ admits a finite $\delta$-mesh cover of size at most $n$
if there exists a finite set $M \subseteq \mathbb{Z}^d$ of cardinality at most $n$ such that
$A \subseteq \bigcup_{m \in M} Q_\delta(m)$. -/
@[expose]
def HasMeshCover {d : ℕ} (δ : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) : Prop :=
  ∃ M : Finset (Fin d → ℤ), M.card ≤ n ∧ A ⊆ ⋃ m ∈ M, meshCube δ m

/-- Definitional unfolding of `Metric.HasMeshCover`. -/
theorem hasMeshCover_def {d : ℕ} (δ : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    HasMeshCover δ A n =
      (∃ M : Finset (Fin d → ℤ), M.card ≤ n ∧ A ⊆ ⋃ m ∈ M, meshCube δ m) :=
  rfl

/-- Logical characterization of `Metric.HasMeshCover`. -/
theorem hasMeshCover_iff {d : ℕ} {δ : ℝ} {A : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ} :
    HasMeshCover δ A n ↔
      ∃ M : Finset (Fin d → ℤ), M.card ≤ n ∧ A ⊆ ⋃ m ∈ M, meshCube δ m :=
  Iff.rfl

/-- Subset monotonicity for `Metric.HasMeshCover`. -/
theorem HasMeshCover.mono_set {d : ℕ} {δ : ℝ} {A B : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    (h : HasMeshCover δ B n) (hAB : A ⊆ B) : HasMeshCover δ A n :=
  let ⟨M, hMn, hMB⟩ := h; ⟨M, hMn, hAB.trans hMB⟩

/-- Increasing the cover-size bound preserves `Metric.HasMeshCover`. -/
theorem HasMeshCover.mono_count {d : ℕ} {δ : ℝ} {A : Set (EuclideanSpace ℝ (Fin d))} {m n : ℕ}
    (h : HasMeshCover δ A m) (hmn : m ≤ n) : HasMeshCover δ A n :=
  let ⟨M, hMm, hMA⟩ := h; ⟨M, hMm.trans hmn, hMA⟩

/-- The empty set admits a $\delta$-mesh cover of size at most $n$ for every $\delta \in \mathbb{R}$
and $n \in \mathbb{N}$. -/
@[grind .]
theorem hasMeshCover_empty {d : ℕ} (δ : ℝ) (n : ℕ) :
    HasMeshCover δ (∅ : Set (EuclideanSpace ℝ (Fin d))) n :=
  ⟨∅, by simp, empty_subset _⟩

/-- No nonempty subset admits a $\delta$-mesh cover of size $0$. -/
theorem not_hasMeshCover_zero_of_nonempty {d : ℕ} (δ : ℝ)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : A.Nonempty) : ¬ HasMeshCover δ A 0 := by
  rintro ⟨M, hM0, hMA⟩
  have hMe : M = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hM0)
  obtain ⟨x, hx⟩ := hA
  have hx' := hMA hx
  simp [hMe] at hx'

/-- Any subset admitting a finite $\delta$-mesh cover is metrically bounded. -/
theorem HasMeshCover.isBounded {d : ℕ} {δ : ℝ} {A : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    (h : HasMeshCover δ A n) : Bornology.IsBounded A := by
  rcases h with ⟨M, _, hMA⟩
  exact ((isBounded_biUnion_finset M).mpr fun m _ ↦ isBounded_meshCube δ m).subset hMA

/-- For `1 ≤ d`, the whole space `EuclideanSpace ℝ (Fin d)` admits no finite $\delta$-mesh
cover. -/
theorem not_hasMeshCover_univ {d : ℕ} (hd : 1 ≤ d) (δ : ℝ) (n : ℕ) :
    ¬ HasMeshCover δ (univ : Set (EuclideanSpace ℝ (Fin d))) n := by
  intro h
  obtain ⟨R, hR⟩ := h.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ : Fin d ↦ max R 0 + 1
  have hnorm : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hR (mem_univ x))
  have hcoord : |x ⟨0, hd⟩| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x ⟨0, hd⟩
  have hge : max R 0 + 1 ≤ |x ⟨0, hd⟩| := le_abs_self (max R 0 + 1)
  linarith [le_max_left R 0]

end HasMeshCover

/-! ### Mesh Covering Number and Comparison with Internal Covering Numbers -/

section MeshCoveringNumber

/-- The $\delta$-mesh covering number $N^{\mathrm{mesh}}_\delta(A) \in \mathbb{N}_\infty$ of a
subset $A \subseteq \mathbb{R}^d$ is the infimal cardinality of a finite family of closed
$\delta$-mesh cubes covering $A$. -/
@[expose]
noncomputable def meshCoveringNumber {d : ℕ} (δ : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) : ℕ∞ :=
  ⨅ (M : Finset (Fin d → ℤ)) (_ : A ⊆ ⋃ m ∈ M, meshCube δ m), (M.card : ℕ∞)

/-- Definitional unfolding of `Metric.meshCoveringNumber`. -/
theorem meshCoveringNumber_def {d : ℕ} (δ : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    meshCoveringNumber δ A =
      ⨅ (M : Finset (Fin d → ℤ)) (_ : A ⊆ ⋃ m ∈ M, meshCube δ m), (M.card : ℕ∞) :=
  rfl

/-- Any finite $\delta$-mesh cover $M$ of $A$ bounds `Metric.meshCoveringNumber δ A` by
`M.card`. -/
theorem meshCoveringNumber_le_of_subset {d : ℕ} {δ : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {M : Finset (Fin d → ℤ)}
    (hM : A ⊆ ⋃ m ∈ M, meshCube δ m) :
    meshCoveringNumber δ A ≤ M.card :=
  iInf₂_le M hM

/-- Whenever `Metric.meshCoveringNumber δ A ≠ ⊤`, there exists a finite $\delta$-mesh cover of
$A$ attaining `Metric.meshCoveringNumber δ A`. -/
private lemma exists_finset_card_eq_meshCoveringNumber {d : ℕ} {δ : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (h : meshCoveringNumber δ A ≠ ⊤) :
    ∃ M : Finset (Fin d → ℤ),
      A ⊆ ⋃ m ∈ M, meshCube δ m ∧ (M.card : ℕ∞) = meshCoveringNumber δ A := by
  have hex : ∃ M : Finset (Fin d → ℤ), A ⊆ ⋃ m ∈ M, meshCube δ m := by
    by_contra! hall
    have htop : meshCoveringNumber δ A = ⊤ := by
      rw [meshCoveringNumber_def]
      simp [hall]
    exact h htop
  let _ : Nonempty {M : Finset (Fin d → ℤ) // A ⊆ ⋃ m ∈ M, meshCube δ m} :=
    ⟨⟨hex.choose, hex.choose_spec⟩⟩
  obtain ⟨M, hM⟩ :=
    ENat.exists_eq_iInf (fun M : {M : Finset (Fin d → ℤ) // A ⊆ ⋃ m ∈ M, meshCube δ m} ↦
      (M.val.card : ℕ∞))
  refine ⟨M.val, M.property, ?_⟩
  rw [hM, meshCoveringNumber_def, iInf_subtype]

/-- `Metric.HasMeshCover δ A n` holds if and only if `Metric.meshCoveringNumber δ A ≤ n`. -/
theorem hasMeshCover_iff_meshCoveringNumber_le {d : ℕ} {δ : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ} :
    HasMeshCover δ A n ↔ meshCoveringNumber δ A ≤ n := by
  constructor
  · rintro ⟨M, hMn, hMA⟩
    exact (meshCoveringNumber_le_of_subset hMA).trans (Nat.cast_le.mpr hMn)
  · intro hle
    have hne : meshCoveringNumber δ A ≠ ⊤ := (hle.trans_lt (ENat.natCast_lt_top n)).ne
    obtain ⟨M, hMA, hMcard⟩ := exists_finset_card_eq_meshCoveringNumber hne
    exact ⟨M, Nat.cast_le.mp (hMcard.trans_le hle), hMA⟩

/-- Subset monotonicity for `Metric.meshCoveringNumber`. -/
@[gcongr]
theorem meshCoveringNumber_mono_set {d : ℕ} (δ : ℝ)
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hAB : A ⊆ B) :
    meshCoveringNumber δ A ≤ meshCoveringNumber δ B :=
  le_iInf₂ fun _ hMB ↦ meshCoveringNumber_le_of_subset (hAB.trans hMB)

/-- The $\delta$-mesh covering number of the empty set is $0$. -/
@[simp]
theorem meshCoveringNumber_empty {d : ℕ} (δ : ℝ) :
    meshCoveringNumber δ (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
  le_antisymm (by simpa using meshCoveringNumber_le_of_subset (M := ∅) (empty_subset _)) zero_le

/-- For every $\delta > 0$ and every bounded subset $A \subseteq \mathbb{R}^d$,
`Metric.meshCoveringNumber δ A` is finite (`≠ ⊤`). -/
theorem meshCoveringNumber_ne_top_of_isBounded {d : ℕ} {δ : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) (hδ : 0 < δ) :
    meshCoveringNumber δ A ≠ ⊤ := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R' : ℝ := max R 0
  let K : ℤ := ⌊R' / δ⌋ + 1
  let M : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-K) K
  have hMA : A ⊆ ⋃ m ∈ M, meshCube δ m := by
    intro x hx
    have hnorm : ‖x‖ ≤ R' := (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)
    let m : Fin d → ℤ := fun i ↦ ⌊x i / δ⌋
    have hmM : m ∈ M := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hnorm_i : |x i| ≤ ‖x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      have hcoord : |x i| ≤ R' := hnorm_i.trans hnorm
      have hdiv_le : x i / δ ≤ R' / δ :=
        div_le_div_of_nonneg_right (abs_le.mp hcoord).2 hδ.le
      have hneg_div : -(R' / δ) ≤ x i / δ := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (abs_le.mp hcoord).1 hδ.le
      refine ⟨Int.le_floor.mpr ?_, ?_⟩
      · have hnegK : ((-K : ℤ) : ℝ) < -(R' / δ) := by
          dsimp [K]
          push_cast
          linarith [Int.lt_floor_add_one (R' / δ)]
        exact hnegK.le.trans hneg_div
      · have hfl : ⌊x i / δ⌋ ≤ ⌊R' / δ⌋ := Int.floor_mono hdiv_le
        dsimp [m, K]
        omega
    refine mem_iUnion₂.mpr ⟨m, hmM, mem_meshCube_iff.mpr fun i ↦ ?_⟩
    exact ⟨(le_div_iff₀ hδ).mp (Int.floor_le _), ((div_lt_iff₀ hδ).mp (Int.lt_floor_add_one _)).le⟩
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top M.card) (meshCoveringNumber_le_of_subset hMA)

/-- Lower comparison between internal metric covering numbers and mesh covering numbers:
for $\delta \ge 0$, $N_{\sqrt{d}\,\delta}(A) \le N^{\mathrm{mesh}}_\delta(A)$. -/
theorem coveringNumber_le_meshCoveringNumber {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    coveringNumber (Real.toNNReal (Real.sqrt d * δ)) A ≤ meshCoveringNumber δ A := by
  rw [meshCoveringNumber_def]
  refine le_iInf₂ fun M hMA ↦ ?_
  classical
  let M' : Finset (Fin d → ℤ) := M.filter fun m ↦ (A ∩ meshCube δ m).Nonempty
  let g : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) :=
    fun m ↦ if hm : (A ∩ meshCube δ m).Nonempty then hm.some else 0
  let F : Finset (EuclideanSpace ℝ (Fin d)) := M'.image g
  have hFA : (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ A := by
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨m, hmM', rfl⟩
    have hm : (A ∩ meshCube δ m).Nonempty := (Finset.mem_filter.mp hmM').2
    simpa only [g, hm, ↓reduceDIte] using hm.some_mem.1
  have hF_cov :
      IsCover (Real.toNNReal (Real.sqrt d * δ)) A (F : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [isCover_iff_subset_iUnion_closedBall]
    intro x hx
    rcases mem_iUnion₂.mp (hMA hx) with ⟨m, hmM, hxm⟩
    have hm : (A ∩ meshCube δ m).Nonempty := ⟨x, hx, hxm⟩
    have hmM' : m ∈ M' := Finset.mem_filter.mpr ⟨hmM, hm⟩
    refine mem_iUnion₂.mpr ⟨g m, Finset.mem_coe.mpr (Finset.mem_image_of_mem g hmM'),
      mem_closedBall.mpr ?_⟩
    have hgm : g m ∈ meshCube δ m := by simpa only [g, hm, ↓reduceDIte] using hm.some_mem.2
    have hdist_diam : dist x (g m) ≤ diam (meshCube δ m) :=
      dist_le_diam_of_mem (isBounded_meshCube δ m) hxm hgm
    rw [Real.coe_toNNReal _ (mul_nonneg (Real.sqrt_nonneg d) hδ)]
    exact hdist_diam.trans (diam_meshCube_le hδ m)
  have hF_encard : (F : Set (EuclideanSpace ℝ (Fin d))).encard ≤ (M.card : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    exact Finset.card_image_le.trans (Finset.card_filter_le M _)
  exact (hF_cov.coveringNumber_le_encard hFA).trans hF_encard

/-- Upper comparison between mesh covering numbers and internal metric covering numbers:
for $\delta > 0$, $N^{\mathrm{mesh}}_\delta(A) \le 2^d N_{\delta / 2}(A)$. -/
theorem meshCoveringNumber_le_two_pow_mul_coveringNumber {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    meshCoveringNumber δ A ≤ ((2 ^ d : ℕ) : ℕ∞) * coveringNumber (Real.toNNReal (δ / 2)) A := by
  by_cases htop : coveringNumber (Real.toNNReal (δ / 2)) A = ⊤
  · simp [htop]
  · obtain ⟨C, _, hC_fin, hC_cov, hC_card⟩ := exists_set_encard_eq_coveringNumber htop
    let F : Finset (EuclideanSpace ℝ (Fin d)) := hC_fin.toFinset
    have hF_card : (F.card : ℕ∞) = coveringNumber (Real.toNNReal (δ / 2)) A := by
      rw [← hC_card, ← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    let cubeOf (c : EuclideanSpace ℝ (Fin d)) (b : Fin d → Fin 2) : Fin d → ℤ :=
      fun i ↦ ⌊(c i - δ / 2) / δ⌋ + (b i : ℤ)
    let M : Finset (Fin d → ℤ) :=
      F.biUnion fun c ↦ (Finset.univ : Finset (Fin d → Fin 2)).image (cubeOf c)
    have hMA : A ⊆ ⋃ m ∈ M, meshCube δ m := by
      intro y hy
      rcases mem_iUnion₂.mp (hC_cov.subset_iUnion_closedBall hy) with ⟨c, hcC, hyc⟩
      have hcF : c ∈ F := hC_fin.mem_toFinset.mpr hcC
      rw [mem_closedBall, Real.coe_toNNReal _ (half_pos hδ).le] at hyc
      classical
      let b : Fin d → Fin 2 :=
        fun i ↦ if y i ≤ ((⌊(c i - δ / 2) / δ⌋ : ℝ) + 1) * δ then 0 else 1
      refine mem_iUnion₂.mpr ⟨cubeOf c b,
        Finset.mem_biUnion.mpr ⟨c, hcF, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩,
        mem_meshCube_iff.mpr fun i ↦ ?_⟩
      have hnorm_yc : |y i - c i| ≤ ‖y - c‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - c) i
      have hcoord : |y i - c i| ≤ δ / 2 := (dist_eq_norm y c ▸ hnorm_yc).trans hyc
      have hy_lo : c i - δ / 2 ≤ y i := by linarith [(abs_le.mp hcoord).1]
      have hy_hi : y i ≤ c i + δ / 2 := by linarith [(abs_le.mp hcoord).2]
      have hk_lo : (⌊(c i - δ / 2) / δ⌋ : ℝ) * δ ≤ c i - δ / 2 :=
        (le_div_iff₀ hδ).mp (Int.floor_le _)
      have hk_hi : c i - δ / 2 < ((⌊(c i - δ / 2) / δ⌋ : ℝ) + 1) * δ :=
        (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one _)
      by_cases hsplit : y i ≤ ((⌊(c i - δ / 2) / δ⌋ : ℝ) + 1) * δ
      · have hb : b i = 0 := by simp [b, hsplit]
        simp only [cubeOf, hb, Fin.val_zero, Int.ofNat_zero, add_zero]
        exact ⟨hk_lo.trans hy_lo, hsplit⟩
      · have hb : b i = 1 := by simp [b, hsplit]
        simp only [cubeOf, hb, Fin.val_one, Int.ofNat_one, Int.cast_add, Int.cast_one]
        exact ⟨le_of_not_ge hsplit, by linarith⟩
    have hM_card : M.card ≤ 2 ^ d * F.card := by
      calc
        M.card ≤ ∑ c ∈ F, ((Finset.univ : Finset (Fin d → Fin 2)).image (cubeOf c)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ F, (Finset.univ : Finset (Fin d → Fin 2)).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ = ∑ _c ∈ F, 2 ^ d := by simp [Finset.card_univ]
        _ = F.card * 2 ^ d := by simp
        _ = 2 ^ d * F.card := Nat.mul_comm _ _
    calc
      meshCoveringNumber δ A ≤ (M.card : ℕ∞) := meshCoveringNumber_le_of_subset hMA
      _ ≤ ((2 ^ d * F.card : ℕ) : ℕ∞) := Nat.cast_le.mpr hM_card
      _ = ((2 ^ d : ℕ) : ℕ∞) * (F.card : ℕ∞) := by push_cast; rfl
      _ = ((2 ^ d : ℕ) : ℕ∞) * coveringNumber (Real.toNNReal (δ / 2)) A := by rw [hF_card]

end MeshCoveringNumber

/-! ### Dyadic Mesh-Cube Characterization of Box Dimensions -/

section DyadicBoxDimension

/-- Monotonicity of `Real.log` on natural numbers (including `0`, since `Real.log 0 = 0`). -/
private lemma log_natCast_mono {m n : ℕ} (h : m ≤ n) : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.log_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hn)
  · exact Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr h)

/-- Upper logarithmic inequality `log m ≤ log c + log n` for natural numbers satisfying `m ≤ c * n`
and `1 ≤ c`, valid unconditionally including when `m = 0` or `n = 0`. -/
private lemma log_natCast_le_add_of_le_mul {m c n : ℕ} (hc : 1 ≤ c) (h : m ≤ c * n) :
    Real.log (m : ℝ) ≤ Real.log (c : ℝ) + Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hm : m = 0 := Nat.eq_zero_of_le_zero (by simpa using h)
    rw [hm, Nat.cast_zero, Real.log_zero, add_zero]
    exact Real.log_nonneg (by exact_mod_cast hc)
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.cast_zero, Real.log_zero]
      exact add_nonneg (Real.log_nonneg (by exact_mod_cast hc))
        (Real.log_nonneg (by exact_mod_cast hn))
    · have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hreal : (m : ℝ) ≤ (c : ℝ) * (n : ℝ) := by exact_mod_cast h
      exact (Real.log_le_log (Nat.cast_pos.mpr hm) hreal).trans_eq
        (Real.log_mul hc_pos.ne' hn_pos.ne')

/-- Dyadic scale ratio `ENNReal.ofReal (log (w k) / (k * log 2))`. -/
private noncomputable def dyadicRatio (w : ℕ → ℕ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log (w k : ℝ) / ((k : ℝ) * Real.log 2))

private lemma dyadicRatio_def (w : ℕ → ℕ) (k : ℕ) :
    dyadicRatio w k = ENNReal.ofReal (Real.log (w k : ℝ) / ((k : ℝ) * Real.log 2)) :=
  rfl

private lemma dyadicRatio_mono_of_le {u v : ℕ → ℕ} {k : ℕ} (h : u k ≤ v k) :
    dyadicRatio u k ≤ dyadicRatio v k := by
  refine ENNReal.ofReal_le_ofReal ?_
  exact div_le_div_of_nonneg_right (log_natCast_mono h)
    (mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg one_le_two))

private lemma dyadicRatio_le_add_mul_shift {u v : ℕ → ℕ} {c j k : ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (h : u k ≤ c * v (k + j)) :
    dyadicRatio u k ≤
      ENNReal.ofReal (Real.log (c : ℝ) / ((k : ℝ) * Real.log 2)) +
        ENNReal.ofReal (((k + j : ℕ) : ℝ) / (k : ℝ)) * dyadicRatio v (k + j) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden_pos : 0 < (k : ℝ) * Real.log 2 := mul_pos hk_pos hlog2_pos
  have hkj_pos : 0 < ((k + j : ℕ) : ℝ) * Real.log 2 := by positivity
  have hlog_le : Real.log (u k : ℝ) ≤ Real.log (c : ℝ) + Real.log (v (k + j) : ℝ) :=
    log_natCast_le_add_of_le_mul hc h
  have hreal_le :
      Real.log (u k : ℝ) / ((k : ℝ) * Real.log 2) ≤
        Real.log (c : ℝ) / ((k : ℝ) * Real.log 2) +
          (((k + j : ℕ) : ℝ) / (k : ℝ)) *
            (Real.log (v (k + j) : ℝ) / (((k + j : ℕ) : ℝ) * Real.log 2)) := by
    calc
      Real.log (u k : ℝ) / ((k : ℝ) * Real.log 2)
        ≤ (Real.log (c : ℝ) + Real.log (v (k + j) : ℝ)) / ((k : ℝ) * Real.log 2) :=
          div_le_div_of_nonneg_right hlog_le hden_pos.le
      _ = Real.log (c : ℝ) / ((k : ℝ) * Real.log 2) +
            Real.log (v (k + j) : ℝ) / ((k : ℝ) * Real.log 2) := add_div _ _ _
      _ = Real.log (c : ℝ) / ((k : ℝ) * Real.log 2) +
            (((k + j : ℕ) : ℝ) / (k : ℝ)) *
              (Real.log (v (k + j) : ℝ) / (((k + j : ℕ) : ℝ) * Real.log 2)) := by
          congr 1
          field_simp [hk_pos.ne', hlog2_pos.ne', hkj_pos.ne']
  have h1 : 0 ≤ Real.log (c : ℝ) / ((k : ℝ) * Real.log 2) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hc)) hden_pos.le
  have h2 : 0 ≤ (((k + j : ℕ) : ℝ) / (k : ℝ)) *
      (Real.log (v (k + j) : ℝ) / (((k + j : ℕ) : ℝ) * Real.log 2)) := by
    refine mul_nonneg (by positivity) (div_nonneg ?_ hkj_pos.le)
    simpa using log_natCast_mono (Nat.zero_le (v (k + j)))
  calc
    dyadicRatio u k
      ≤ ENNReal.ofReal (Real.log (c : ℝ) / ((k : ℝ) * Real.log 2) +
          (((k + j : ℕ) : ℝ) / (k : ℝ)) *
            (Real.log (v (k + j) : ℝ) / (((k + j : ℕ) : ℝ) * Real.log 2))) :=
        ENNReal.ofReal_le_ofReal hreal_le
    _ = ENNReal.ofReal (Real.log (c : ℝ) / ((k : ℝ) * Real.log 2)) +
          ENNReal.ofReal ((((k + j : ℕ) : ℝ) / (k : ℝ)) *
            (Real.log (v (k + j) : ℝ) / (((k + j : ℕ) : ℝ) * Real.log 2))) :=
        ENNReal.ofReal_add h1 h2
    _ = ENNReal.ofReal (Real.log (c : ℝ) / ((k : ℝ) * Real.log 2)) +
          ENNReal.ofReal (((k + j : ℕ) : ℝ) / (k : ℝ)) * dyadicRatio v (k + j) := by
        rw [ENNReal.ofReal_mul (by positivity), dyadicRatio_def]

private lemma tendsto_const_div_nat_mul_log2 (a : ℝ) :
    Tendsto (fun k : ℕ ↦ a / ((k : ℝ) * Real.log 2)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two)
  exact tendsto_const_nhds.div_atTop hmul

private lemma tendsto_nat_add_div_self (j : ℕ) :
    Tendsto (fun k : ℕ ↦ ((k + j : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun k : ℕ ↦ 1 + (j : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  push_cast
  field_simp [hk0]

private lemma tendsto_ennreal_error_envelope (L : ℝ≥0∞) :
    Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (((n : ℝ) + 1)⁻¹) +
        ENNReal.ofReal (1 + ((n : ℝ) + 1)⁻¹) * (L + ENNReal.ofReal (((n : ℝ) + 1)⁻¹)))
      atTop (𝓝 L) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have he1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hinv
  have he2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp h1
  have he3 : Tendsto (fun n : ℕ ↦ L + ENNReal.ofReal (((n : ℝ) + 1)⁻¹)) atTop (𝓝 L) := by
    simpa only [add_zero] using tendsto_const_nhds.add he1
  have hmul := ENNReal.Tendsto.mul he2 (Or.inl one_ne_zero) he3 (Or.inr ENNReal.one_ne_top)
  simpa only [zero_add, one_mul] using he1.add hmul

private lemma liminf_le_of_eventually_le_add_mul {u y : ℕ → ℝ≥0∞} {α β : ℕ → ℝ}
    (hα : Tendsto α atTop (𝓝 0)) (hβ : Tendsto β atTop (𝓝 1))
    (h : ∀ᶠ k in atTop, u k ≤ ENNReal.ofReal (α k) + ENNReal.ofReal (β k) * y k) :
    liminf u atTop ≤ liminf y atTop := by
  rcases eq_or_lt_of_le (le_top : liminf y atTop ≤ ⊤) with htop | hlt
  · rw [htop]
    exact le_top
  · refine ge_of_tendsto (tendsto_ennreal_error_envelope (liminf y atTop))
      (Eventually.of_forall fun n ↦ ?_)
    let δn : ℝ := ((n : ℝ) + 1)⁻¹
    have hδn_pos : 0 < δn := by positivity
    have hα_ev : ∀ᶠ k in atTop, α k < δn := hα.eventually (Iio_mem_nhds hδn_pos)
    have hβ_ev : ∀ᶠ k in atTop, β k < 1 + δn := hβ.eventually (Iio_mem_nhds (by linarith))
    have hy_lt : liminf y atTop < liminf y atTop + ENNReal.ofReal δn :=
      ENNReal.lt_add_right hlt.ne (ENNReal.ofReal_pos.mpr hδn_pos).ne'
    have hy_freq : ∃ᶠ k in atTop, y k < liminf y atTop + ENNReal.ofReal δn :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hy_lt
    refine liminf_le_of_frequently_le' ?_
    refine (hy_freq.and_eventually (h.and (hα_ev.and hβ_ev))).mono fun k ⟨hyk, huk, hαk, hβk⟩ ↦ ?_
    refine huk.trans (add_le_add (ENNReal.ofReal_le_ofReal hαk.le) ?_)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hβk.le) hyk.le

private lemma limsup_le_of_eventually_le_add_mul {u y : ℕ → ℝ≥0∞} {α β : ℕ → ℝ}
    (hα : Tendsto α atTop (𝓝 0)) (hβ : Tendsto β atTop (𝓝 1))
    (h : ∀ᶠ k in atTop, u k ≤ ENNReal.ofReal (α k) + ENNReal.ofReal (β k) * y k) :
    limsup u atTop ≤ limsup y atTop := by
  rcases eq_or_lt_of_le (le_top : limsup y atTop ≤ ⊤) with htop | hlt
  · rw [htop]
    exact le_top
  · refine ge_of_tendsto (tendsto_ennreal_error_envelope (limsup y atTop))
      (Eventually.of_forall fun n ↦ ?_)
    let δn : ℝ := ((n : ℝ) + 1)⁻¹
    have hδn_pos : 0 < δn := by positivity
    have hα_ev : ∀ᶠ k in atTop, α k < δn := hα.eventually (Iio_mem_nhds hδn_pos)
    have hβ_ev : ∀ᶠ k in atTop, β k < 1 + δn := hβ.eventually (Iio_mem_nhds (by linarith))
    have hy_lt : limsup y atTop < limsup y atTop + ENNReal.ofReal δn :=
      ENNReal.lt_add_right hlt.ne (ENNReal.ofReal_pos.mpr hδn_pos).ne'
    have hy_ev : ∀ᶠ k in atTop, y k < limsup y atTop + ENNReal.ofReal δn :=
      eventually_lt_of_limsup_lt hy_lt (by isBoundedDefault)
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [h, hα_ev, hβ_ev, hy_ev] with k huk hαk hβk hyk
    refine huk.trans (add_le_add (ENNReal.ofReal_le_ofReal hαk.le) ?_)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hβk.le) hyk.le

private lemma coveringNumber_ne_top_of_isBounded_euclideanSpace {d : ℕ} (hd : 1 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) {r : ℝ} (hr : 0 < r) :
    coveringNumber (Real.toNNReal r) A ≠ ⊤ := by
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hδ_pos : 0 < r / Real.sqrt d := div_pos hr hsqrt_pos
  have hle : coveringNumber (Real.toNNReal r) A ≤ meshCoveringNumber (r / Real.sqrt d) A := by
    simpa only [mul_div_cancel₀ r hsqrt_pos.ne'] using
      coveringNumber_le_meshCoveringNumber hδ_pos.le A
  exact ne_top_of_le_ne_top (meshCoveringNumber_ne_top_of_isBounded hA hδ_pos) hle

private lemma coveringNumber_dyadic_anti_on_Ioo {d : ℕ} (hd : 1 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) :
    ∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 →
      (coveringNumber (Real.toNNReal ρ₂) A).toNat ≤
        (coveringNumber (Real.toNNReal ρ₁) A).toNat := fun _ _ hρ₁ hρ₁₂ _ ↦
  ENat.toNat_le_toNat (coveringNumber_anti (Real.toNNReal_le_toNNReal hρ₁₂))
    (coveringNumber_ne_top_of_isBounded_euclideanSpace hd hA hρ₁)

private lemma exists_nat_two_pow_ge_sqrt (d : ℕ) : ∃ k₀ : ℕ, Real.sqrt d ≤ (2 : ℝ) ^ k₀ := by
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (Real.sqrt d) one_lt_two
  exact ⟨k₀, hk₀.le⟩

private lemma mesh_covering_dyadic_sandwich {d : ℕ} (hd : 1 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) :
    ∃ k₀ : ℕ,
      (∀ k : ℕ,
        (coveringNumber (Real.toNNReal ((2 : ℝ)⁻¹ ^ k)) A).toNat ≤
          (meshCoveringNumber ((2 : ℝ)⁻¹ ^ (k + k₀)) A).toNat) ∧
      (∀ k : ℕ,
        (meshCoveringNumber ((2 : ℝ)⁻¹ ^ k) A).toNat ≤
          2 ^ d * (coveringNumber (Real.toNNReal ((2 : ℝ)⁻¹ ^ (k + 1))) A).toNat) := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_two_pow_ge_sqrt d
  refine ⟨k₀, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hδ_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + k₀) := by positivity
    have hrad : Real.sqrt d * (2 : ℝ)⁻¹ ^ (k + k₀) ≤ (2 : ℝ)⁻¹ ^ k := by
      calc
        Real.sqrt d * (2 : ℝ)⁻¹ ^ (k + k₀)
          = (Real.sqrt d * (2 : ℝ)⁻¹ ^ k₀) * (2 : ℝ)⁻¹ ^ k := by rw [pow_add]; ring
        _ ≤ ((2 : ℝ) ^ k₀ * (2 : ℝ)⁻¹ ^ k₀) * (2 : ℝ)⁻¹ ^ k := by gcongr
        _ = (2 : ℝ)⁻¹ ^ k := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
    have hcov_le : coveringNumber (Real.toNNReal ((2 : ℝ)⁻¹ ^ k)) A ≤
        meshCoveringNumber ((2 : ℝ)⁻¹ ^ (k + k₀)) A :=
      (coveringNumber_anti (Real.toNNReal_le_toNNReal hrad)).trans
        (coveringNumber_le_meshCoveringNumber hδ_pos.le A)
    exact ENat.toNat_le_toNat hcov_le (meshCoveringNumber_ne_top_of_isBounded hA hδ_pos)
  · have hδ_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    have hhalf_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
    have hdiv : (2 : ℝ)⁻¹ ^ k / 2 = (2 : ℝ)⁻¹ ^ (k + 1) := by rw [pow_succ, div_eq_mul_inv]
    have hmesh_le := meshCoveringNumber_le_two_pow_mul_coveringNumber hδ_pos A
    rw [hdiv] at hmesh_le
    have hne : coveringNumber (Real.toNNReal ((2 : ℝ)⁻¹ ^ (k + 1))) A ≠ ⊤ :=
      coveringNumber_ne_top_of_isBounded_euclideanSpace hd hA hhalf_pos
    have hmul_ne : ((2 ^ d : ℕ) : ℕ∞) * coveringNumber (Real.toNNReal ((2 : ℝ)⁻¹ ^ (k + 1))) A ≠
        ⊤ :=
      WithTop.mul_ne_top (ENat.natCast_ne_top _) hne
    have htoNat := ENat.toNat_le_toNat hmesh_le hmul_ne
    simpa only [ENat.toNat_mul, ENat.toNat_natCast] using htoNat

/-- Dyadic mesh-cube characterization of lower box-counting dimension in `EuclideanSpace ℝ (Fin d)`
for `1 ≤ d`: for every bounded subset $A \subseteq \mathbb{R}^d$,
$$\underline{\dim}_{\mathrm{B}}(A) =
\liminf_{k \to \infty} \frac{\log N^{\mathrm{mesh}}_{2^{-k}}(A)}{k \log 2}$$
in $[0, \infty]$. -/
theorem lowerBoxDim_eq_liminf_meshCoveringNumber_dyadic {d : ℕ} (hd : 1 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) :
    lowerBoxDim A =
      liminf (fun k : ℕ ↦
        ENNReal.ofReal
          (Real.log ((meshCoveringNumber ((2 : ℝ)⁻¹ ^ k) A).toNat : ℝ) /
            ((k : ℝ) * Real.log 2))) atTop := by
  let Ncov : ℕ → ℕ := fun k ↦ (coveringNumber (Real.toNNReal ((2 : ℝ)⁻¹ ^ k)) A).toNat
  let Mmesh : ℕ → ℕ := fun k ↦ (meshCoveringNumber ((2 : ℝ)⁻¹ ^ k) A).toNat
  have hcov_eq : lowerBoxDim A = liminf (fun k ↦ dyadicRatio Ncov k) atTop := by
    have hlog := lowerBoxDim_eq_liminf_log_div_neg_log hA one_pos one_pos one_pos
      (N := fun ρ ↦ (coveringNumber (Real.toNNReal ρ) A).toNat)
      (fun ρ hρ ↦ by
        have hne := coveringNumber_ne_top_of_isBounded_euclideanSpace hd hA hρ.1
        rw [one_mul, ENat.natCast_toNat hne])
      (fun ρ hρ ↦ by
        have hne := coveringNumber_ne_top_of_isBounded_euclideanSpace hd hA hρ.1
        rw [one_mul, ENat.natCast_toNat hne]
        exact coveringNumber_le_packingNumber _ A)
    have hpow := liminf_log_div_neg_log_eq_liminf_pow (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
      (coveringNumber_dyadic_anti_on_Ioo hd hA)
    rw [hlog, hpow]
    simp only [dyadicRatio_def, Ncov, Real.log_inv, neg_neg]
  obtain ⟨k₀, hlo, hhi⟩ := mesh_covering_dyadic_sandwich hd hA
  have hle1 :
      liminf (fun k ↦ dyadicRatio Ncov k) atTop ≤ liminf (fun k ↦ dyadicRatio Mmesh k) atTop := by
    rw [← liminf_nat_add (fun k ↦ dyadicRatio Mmesh k) k₀]
    refine liminf_le_of_eventually_le_add_mul tendsto_const_nhds (tendsto_nat_add_div_self k₀) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simpa [Real.log_one, zero_div] using
      dyadicRatio_le_add_mul_shift le_rfl hk ((Nat.one_mul _).symm ▸ hlo k)
  have hle2 :
      liminf (fun k ↦ dyadicRatio Mmesh k) atTop ≤ liminf (fun k ↦ dyadicRatio Ncov k) atTop := by
    rw [← liminf_nat_add (fun k ↦ dyadicRatio Ncov k) 1]
    refine liminf_le_of_eventually_le_add_mul
      (tendsto_const_div_nat_mul_log2 (Real.log ((2 ^ d : ℕ) : ℝ)))
      (tendsto_nat_add_div_self 1) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact dyadicRatio_le_add_mul_shift (Nat.one_le_pow d 2 zero_lt_two) hk (hhi k)
  rw [hcov_eq]
  exact le_antisymm hle1 hle2

/-- Dyadic mesh-cube characterization of upper box-counting dimension in `EuclideanSpace ℝ (Fin d)`
for `1 ≤ d`: for every bounded subset $A \subseteq \mathbb{R}^d$,
$$\overline{\dim}_{\mathrm{B}}(A) =
\limsup_{k \to \infty} \frac{\log N^{\mathrm{mesh}}_{2^{-k}}(A)}{k \log 2}$$
in $[0, \infty]$. -/
theorem upperBoxDim_eq_limsup_meshCoveringNumber_dyadic {d : ℕ} (hd : 1 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) :
    upperBoxDim A =
      limsup (fun k : ℕ ↦
        ENNReal.ofReal
          (Real.log ((meshCoveringNumber ((2 : ℝ)⁻¹ ^ k) A).toNat : ℝ) /
            ((k : ℝ) * Real.log 2))) atTop := by
  let Ncov : ℕ → ℕ := fun k ↦ (coveringNumber (Real.toNNReal ((2 : ℝ)⁻¹ ^ k)) A).toNat
  let Mmesh : ℕ → ℕ := fun k ↦ (meshCoveringNumber ((2 : ℝ)⁻¹ ^ k) A).toNat
  have hcov_eq : upperBoxDim A = limsup (fun k ↦ dyadicRatio Ncov k) atTop := by
    have hlog := upperBoxDim_eq_limsup_log_div_neg_log hA one_pos one_pos one_pos
      (N := fun ρ ↦ (coveringNumber (Real.toNNReal ρ) A).toNat)
      (fun ρ hρ ↦ by
        have hne := coveringNumber_ne_top_of_isBounded_euclideanSpace hd hA hρ.1
        rw [one_mul, ENat.natCast_toNat hne])
      (fun ρ hρ ↦ by
        have hne := coveringNumber_ne_top_of_isBounded_euclideanSpace hd hA hρ.1
        rw [one_mul, ENat.natCast_toNat hne]
        exact coveringNumber_le_packingNumber _ A)
    have hpow := limsup_log_div_neg_log_eq_limsup_pow (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
      (coveringNumber_dyadic_anti_on_Ioo hd hA)
    rw [hlog, hpow]
    simp only [dyadicRatio_def, Ncov, Real.log_inv, neg_neg]
  obtain ⟨k₀, hlo, hhi⟩ := mesh_covering_dyadic_sandwich hd hA
  have hle1 :
      limsup (fun k ↦ dyadicRatio Ncov k) atTop ≤ limsup (fun k ↦ dyadicRatio Mmesh k) atTop := by
    rw [← limsup_nat_add (fun k ↦ dyadicRatio Mmesh k) k₀]
    refine limsup_le_of_eventually_le_add_mul tendsto_const_nhds (tendsto_nat_add_div_self k₀) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simpa [Real.log_one, zero_div] using
      dyadicRatio_le_add_mul_shift le_rfl hk ((Nat.one_mul _).symm ▸ hlo k)
  have hle2 :
      limsup (fun k ↦ dyadicRatio Mmesh k) atTop ≤ limsup (fun k ↦ dyadicRatio Ncov k) atTop := by
    rw [← limsup_nat_add (fun k ↦ dyadicRatio Ncov k) 1]
    refine limsup_le_of_eventually_le_add_mul
      (tendsto_const_div_nat_mul_log2 (Real.log ((2 ^ d : ℕ) : ℝ)))
      (tendsto_nat_add_div_self 1) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact dyadicRatio_le_add_mul_shift (Nat.one_le_pow d 2 zero_lt_two) hk (hhi k)
  rw [hcov_eq]
  exact le_antisymm hle1 hle2

/-- Dyadic mesh-cover upper bound criterion for `Metric.upperBoxDim`: if `1 ≤ d`, $A$ is bounded,
$A$ eventually admits $2^{-k}$-mesh covers of size at most $L(k)$, and
$\limsup_{k \to \infty} \log L(k) / (k \log 2) \le s$ in $[0, \infty]$ ($s \in \mathbb{R}$),
then $\overline{\dim}_{\mathrm{B}}(A) \le \mathrm{ofReal}(s)$. -/
theorem upperBoxDim_le_ofReal_of_hasMeshCover_dyadic {d : ℕ} (hd : 1 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) {L : ℕ → ℕ}
    (hL : ∀ᶠ k in atTop, HasMeshCover ((2 : ℝ)⁻¹ ^ k) A (L k)) {s : ℝ}
    (hlim :
      limsup (fun k : ℕ ↦ ENNReal.ofReal (Real.log (L k : ℝ) / ((k : ℝ) * Real.log 2))) atTop ≤
        ENNReal.ofReal s) :
    upperBoxDim A ≤ ENNReal.ofReal s := by
  rw [upperBoxDim_eq_limsup_meshCoveringNumber_dyadic hd hA]
  have hle_ev :
      ∀ᶠ k : ℕ in atTop,
        dyadicRatio (fun j ↦ (meshCoveringNumber ((2 : ℝ)⁻¹ ^ j) A).toNat) k ≤
          dyadicRatio L k := by
    filter_upwards [hL] with k hk
    have hle : (meshCoveringNumber ((2 : ℝ)⁻¹ ^ k) A).toNat ≤ L k :=
      (ENat.toNat_le_toNat (hasMeshCover_iff_meshCoveringNumber_le.mp hk)
        (ENat.natCast_ne_top (L k))).trans_eq (ENat.toNat_natCast (L k))
    exact dyadicRatio_mono_of_le hle
  exact (limsup_le_limsup hle_ev (by isBoundedDefault) (by isBoundedDefault)).trans hlim

/-- Convergence convenience form of `Metric.upperBoxDim_le_ofReal_of_hasMeshCover_dyadic`. -/
theorem upperBoxDim_le_ofReal_of_hasMeshCover_dyadic_tendsto {d : ℕ} (hd : 1 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) {L : ℕ → ℕ}
    (hL : ∀ᶠ k in atTop, HasMeshCover ((2 : ℝ)⁻¹ ^ k) A (L k)) {s : ℝ}
    (htend : Tendsto (fun k : ℕ ↦ Real.log (L k : ℝ) / ((k : ℝ) * Real.log 2)) atTop (𝓝 s)) :
    upperBoxDim A ≤ ENNReal.ofReal s :=
  upperBoxDim_le_ofReal_of_hasMeshCover_dyadic hd hA hL
    ((ENNReal.continuous_ofReal.tendsto s).comp htend).limsup_eq.le

/-- Dyadic mesh-cover lower bound criterion for `Metric.lowerBoxDim`: if `1 ≤ d`, $A$ eventually
admits no $2^{-k}$-mesh cover of size at most $L(k)$, and
$\mathrm{ofReal}(s) \le \liminf_{k \to \infty} \log L(k) / (k \log 2)$ ($s \in \mathbb{R}$),
then $\mathrm{ofReal}(s) \le \underline{\dim}_{\mathrm{B}}(A)$. -/
theorem ofReal_le_lowerBoxDim_of_not_hasMeshCover_dyadic {d : ℕ} (hd : 1 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} {L : ℕ → ℕ}
    (hL : ∀ᶠ k in atTop, ¬ HasMeshCover ((2 : ℝ)⁻¹ ^ k) A (L k)) {s : ℝ}
    (hlim :
      ENNReal.ofReal s ≤
        liminf (fun k : ℕ ↦ ENNReal.ofReal (Real.log (L k : ℝ) / ((k : ℝ) * Real.log 2))) atTop) :
    ENNReal.ofReal s ≤ lowerBoxDim A := by
  by_cases hA : Bornology.IsBounded A
  · rw [lowerBoxDim_eq_liminf_meshCoveringNumber_dyadic hd hA]
    have hle_ev :
        ∀ᶠ k : ℕ in atTop,
          dyadicRatio L k ≤
            dyadicRatio (fun j ↦ (meshCoveringNumber ((2 : ℝ)⁻¹ ^ j) A).toNat) k := by
      filter_upwards [hL] with k hk
      have hlt : (L k : ℕ∞) < meshCoveringNumber ((2 : ℝ)⁻¹ ^ k) A :=
        lt_of_not_ge (mt hasMeshCover_iff_meshCoveringNumber_le.mpr hk)
      have hne : meshCoveringNumber ((2 : ℝ)⁻¹ ^ k) A ≠ ⊤ :=
        meshCoveringNumber_ne_top_of_isBounded hA (by positivity)
      rw [← ENat.natCast_toNat hne, Nat.cast_lt] at hlt
      exact dyadicRatio_mono_of_le hlt.le
    exact hlim.trans (liminf_le_liminf hle_ev (by isBoundedDefault) (by isBoundedDefault))
  · rw [lowerBoxDim_eq_top_of_not_isBounded hA]
    exact le_top

/-- Convergence convenience form of `Metric.ofReal_le_lowerBoxDim_of_not_hasMeshCover_dyadic`. -/
theorem ofReal_le_lowerBoxDim_of_not_hasMeshCover_dyadic_tendsto {d : ℕ} (hd : 1 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} {L : ℕ → ℕ}
    (hL : ∀ᶠ k in atTop, ¬ HasMeshCover ((2 : ℝ)⁻¹ ^ k) A (L k)) {s : ℝ}
    (htend : Tendsto (fun k : ℕ ↦ Real.log (L k : ℝ) / ((k : ℝ) * Real.log 2)) atTop (𝓝 s)) :
    ENNReal.ofReal s ≤ lowerBoxDim A :=
  ofReal_le_lowerBoxDim_of_not_hasMeshCover_dyadic hd hL
    ((ENNReal.continuous_ofReal.tendsto s).comp htend).liminf_eq.ge

end DyadicBoxDimension

/-! ### Planar Examples -/

section PlanarExamples

/-- The horizontal unit segment $[0, 1] \times \{0\}$ in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def horizontalUnitSegment : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0}

/-- Definitional unfolding of `Metric.horizontalUnitSegment`. -/
theorem horizontalUnitSegment_def :
    horizontalUnitSegment = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0} :=
  rfl

/-- Membership characterization for `Metric.horizontalUnitSegment`. -/
@[simp, grind =]
theorem mem_horizontalUnitSegment_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ horizontalUnitSegment ↔ x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0 :=
  Iff.rfl

/-- For every $k \in \mathbb{N}$, `Metric.horizontalUnitSegment` admits a $2^{-k}$-mesh cover
of size at most $2^k$. -/
theorem hasMeshCover_horizontalUnitSegment (k : ℕ) :
    HasMeshCover ((2 : ℝ)⁻¹ ^ k) horizontalUnitSegment (2 ^ k) := by
  let δ : ℝ := (2 : ℝ)⁻¹ ^ k
  have hδ : 0 < δ := by positivity
  have hpowδ : (2 : ℝ) ^ k * δ = 1 := by
    dsimp [δ]
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  let cube : ℕ → Fin 2 → ℤ := fun j i ↦ if i = 0 then (j : ℤ) else 0
  let M : Finset (Fin 2 → ℤ) := (Finset.range (2 ^ k)).image cube
  refine ⟨M, Finset.card_image_le.trans_eq (Finset.card_range (2 ^ k)), fun x hx ↦ ?_⟩
  rw [mem_horizontalUnitSegment_iff] at hx
  rcases hx with ⟨⟨hx0_lo, hx0_hi⟩, hx1⟩
  have hj_ex : ∃ j ∈ Finset.range (2 ^ k),
      (j : ℝ) * δ ≤ x 0 ∧ x 0 ≤ ((j : ℝ) + 1) * δ := by
    rcases eq_or_lt_of_le hx0_hi with hx0_eq | hx0_lt
    · refine ⟨2 ^ k - 1, Finset.mem_range.mpr (Nat.sub_lt (pow_pos two_pos k) one_pos), ?_, ?_⟩
      · have hle : ((2 ^ k - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sub_le (2 ^ k) 1
        nlinarith [hpowδ, hx0_eq, hδ]
      · have hcast : ((2 ^ k - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ k := by
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 two_pos
          exact_mod_cast Nat.sub_add_cancel h1
        rw [hcast, hpowδ, hx0_eq]
    · let j : ℕ := ⌊x 0 / δ⌋₊
      have hdiv_lt : x 0 / δ < ((2 ^ k : ℕ) : ℝ) := by
        push_cast
        rw [div_lt_iff₀ hδ, hpowδ]
        exact hx0_lt
      have hj_lt : j < 2 ^ k := (Nat.floor_lt (div_nonneg hx0_lo hδ.le)).mpr hdiv_lt
      refine ⟨j, Finset.mem_range.mpr hj_lt, ?_, ?_⟩
      · exact (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hx0_lo hδ.le))
      · exact ((div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)).le
  rcases hj_ex with ⟨j, hjM, hj_lo, hj_hi⟩
  refine mem_iUnion₂.mpr ⟨cube j, Finset.mem_image_of_mem cube hjM, mem_meshCube_iff.mpr fun i ↦ ?_⟩
  fin_cases i
  · simp only [cube]
    exact ⟨hj_lo, hj_hi⟩
  · simp [cube, hx1]

/-- For every $k \in \mathbb{N}$ and every $n < 2^k$, `Metric.horizontalUnitSegment` admits no
$2^{-k}$-mesh cover of size at most $n$. -/
theorem not_hasMeshCover_horizontalUnitSegment {k n : ℕ} (hn : n < 2 ^ k) :
    ¬ HasMeshCover ((2 : ℝ)⁻¹ ^ k) horizontalUnitSegment n := by
  rintro ⟨M, hMn, hMA⟩
  let δ : ℝ := (2 : ℝ)⁻¹ ^ k
  have hδ : 0 < δ := by positivity
  have hpowδ : (2 : ℝ) ^ k * δ = 1 := by
    dsimp [δ]
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  let pt : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦ WithLp.toLp 2 ![((j : ℝ) + 1 / 2) * δ, 0]
  have hpt_mem : ∀ j < 2 ^ k, pt j ∈ horizontalUnitSegment := fun j hj ↦ by
    rw [mem_horizontalUnitSegment_iff]
    have hj_le : (j : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.succ_le_of_lt hj
    have hhi : ((j : ℝ) + 1 / 2) * δ ≤ 1 := by
      calc
        ((j : ℝ) + 1 / 2) * δ ≤ ((j : ℝ) + 1) * δ := by nlinarith
        _ ≤ (2 : ℝ) ^ k * δ := by nlinarith
        _ = 1 := hpowδ
    exact ⟨⟨mul_nonneg (by positivity) hδ.le, hhi⟩, by simp [pt]⟩
  have hex_m : ∀ j : Fin (2 ^ k), ∃ m, m ∈ M ∧ pt j.val ∈ meshCube δ m := fun j ↦ by
    rcases mem_iUnion₂.mp (hMA (hpt_mem j.val j.isLt)) with ⟨m, hmM, hm⟩
    exact ⟨m, hmM, hm⟩
  choose m hmM hm_pt using hex_m
  have hm_inj : Function.Injective m := fun j₁ j₂ hEq ↦ by
    have hcoord : ∀ j : Fin (2 ^ k), m j 0 = (j.val : ℤ) := fun j ↦ by
      have hc := (mem_meshCube_iff.mp (hm_pt j)) 0
      have hval : pt j.val 0 = ((j.val : ℝ) + 1 / 2) * δ := by simp [pt]
      rw [hval] at hc
      have hlo : (m j 0 : ℝ) ≤ (j.val : ℝ) + 1 / 2 := (mul_le_mul_iff_left₀ hδ).mp hc.1
      have hhi : (j.val : ℝ) + 1 / 2 ≤ (m j 0 : ℝ) + 1 := (mul_le_mul_iff_left₀ hδ).mp hc.2
      have hle1 : (j.val : ℤ) ≤ m j 0 := by
        by_contra! hlt
        have h1 : (m j 0 : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
        linarith
      have hle2 : m j 0 ≤ (j.val : ℤ) := by
        by_contra! hlt
        have h1 : (j.val : ℝ) + 1 ≤ (m j 0 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
        linarith
      exact le_antisymm hle2 hle1
    have hval : (j₁.val : ℤ) = (j₂.val : ℤ) := by rw [← hcoord j₁, ← hcoord j₂, hEq]
    exact Fin.ext (Int.ofNat.inj hval)
  have hcard : 2 ^ k ≤ M.card := by
    calc
      2 ^ k = (Finset.univ : Finset (Fin (2 ^ k))).card := by simp
      _ ≤ M.card := Finset.card_le_card_of_injOn m (fun j _ ↦ hmM j) (fun a _ b _ h ↦ hm_inj h)
  omega

private lemma isBounded_horizontalUnitSegment : Bornology.IsBounded horizontalUnitSegment := by
  refine (isBounded_meshCube ((2 : ℝ)⁻¹ ^ 0) 0).subset ?_
  intro x hx
  rw [mem_horizontalUnitSegment_iff] at hx
  rw [mem_meshCube_iff]
  intro i
  fin_cases i
  · simpa using hx.1
  · simp [hx.2]

private lemma tendsto_log_two_pow_sub_one_div :
    Tendsto (fun k : ℕ ↦ Real.log ((2 ^ k - 1 : ℕ) : ℝ) / ((k : ℝ) * Real.log 2))
      atTop (𝓝 1) := by
  have hlo : ∀ᶠ k : ℕ in atTop, (((k : ℝ) - 1) / (k : ℝ)) ≤
      Real.log ((2 ^ k - 1 : ℕ) : ℝ) / ((k : ℝ) * Real.log 2) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpow_le : 2 ^ (k - 1) ≤ 2 ^ k - 1 := by
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
      have hge : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 two_pos
      omega
    have hlog_ge : ((k : ℝ) - 1) * Real.log 2 ≤ Real.log ((2 ^ k - 1 : ℕ) : ℝ) := by
      have h1 : (2 : ℝ) ^ (k - 1) ≤ ((2 ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast hpow_le
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk, Nat.cast_one]
      rwa [hcast] at h2
    calc
      ((k : ℝ) - 1) / (k : ℝ)
        = (((k : ℝ) - 1) * Real.log 2) / ((k : ℝ) * Real.log 2) := by
          field_simp [hk_pos.ne', hlog2_pos.ne']
      _ ≤ Real.log ((2 ^ k - 1 : ℕ) : ℝ) / ((k : ℝ) * Real.log 2) :=
          div_le_div_of_nonneg_right hlog_ge (mul_nonneg hk_pos.le hlog2_pos.le)
  have hhi : ∀ᶠ k : ℕ in atTop,
      Real.log ((2 ^ k - 1 : ℕ) : ℝ) / ((k : ℝ) * Real.log 2) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_le : Real.log ((2 ^ k - 1 : ℕ) : ℝ) ≤ (k : ℝ) * Real.log 2 :=
      (log_natCast_mono (Nat.sub_le (2 ^ k) 1)).trans_eq (by
        push_cast; exact Real.log_pow 2 k)
    exact (div_le_one (mul_pos hk_pos hlog2_pos)).mpr hlog_le
  have htend_lo : Tendsto (fun k : ℕ ↦ ((k : ℝ) - 1) / (k : ℝ)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / (k : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    field_simp [hk0]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo tendsto_const_nhds hlo hhi

private lemma upperBoxDim_horizontalUnitSegment_le_one :
    upperBoxDim horizontalUnitSegment ≤ 1 := by
  have htend :
      Tendsto (fun k : ℕ ↦ Real.log ((2 ^ k : ℕ) : ℝ) / ((k : ℝ) * Real.log 2))
        atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    push_cast
    rw [Real.log_pow]
    field_simp [hk0, hlog2]
  simpa only [ENNReal.ofReal_one] using
    upperBoxDim_le_ofReal_of_hasMeshCover_dyadic_tendsto (by norm_num : 1 ≤ 2)
      isBounded_horizontalUnitSegment (Eventually.of_forall hasMeshCover_horizontalUnitSegment)
      htend

/-- Exact lower box-counting dimension of `Metric.horizontalUnitSegment` in
`EuclideanSpace ℝ (Fin 2)`: $\underline{\dim}_{\mathrm{B}}(S_1) = 1$. -/
theorem lowerBoxDim_horizontalUnitSegment : lowerBoxDim horizontalUnitSegment = 1 := by
  have hlo : 1 ≤ lowerBoxDim horizontalUnitSegment := by
    have hnot : ∀ᶠ k in atTop,
        ¬ HasMeshCover ((2 : ℝ)⁻¹ ^ k) horizontalUnitSegment (2 ^ k - 1) :=
      Eventually.of_forall fun k ↦
        not_hasMeshCover_horizontalUnitSegment (Nat.sub_lt (pow_pos two_pos k) one_pos)
    simpa only [ENNReal.ofReal_one] using
      ofReal_le_lowerBoxDim_of_not_hasMeshCover_dyadic_tendsto (by norm_num : 1 ≤ 2) hnot
        tendsto_log_two_pow_sub_one_div
  exact le_antisymm
    ((lowerBoxDim_le_upperBoxDim _).trans upperBoxDim_horizontalUnitSegment_le_one) hlo

/-- Exact upper box-counting dimension of `Metric.horizontalUnitSegment` in
`EuclideanSpace ℝ (Fin 2)`: $\overline{\dim}_{\mathrm{B}}(S_1) = 1$. -/
theorem upperBoxDim_horizontalUnitSegment : upperBoxDim horizontalUnitSegment = 1 :=
  le_antisymm upperBoxDim_horizontalUnitSegment_le_one
    (lowerBoxDim_horizontalUnitSegment.symm.trans_le (lowerBoxDim_le_upperBoxDim _))

/-- For every $\delta > 0$ and every $n \in \mathbb{N}$, the whole plane `Set.univ` in
`EuclideanSpace ℝ (Fin 2)` admits no finite $\delta$-mesh cover of size at most $n$. -/
theorem not_hasMeshCover_univ_fin_two (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ¬ HasMeshCover δ (univ : Set (EuclideanSpace ℝ (Fin 2))) n := by
  have _ := hδ
  exact not_hasMeshCover_univ (by norm_num) δ n

end PlanarExamples

end Metric
