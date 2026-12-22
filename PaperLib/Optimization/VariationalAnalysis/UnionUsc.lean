/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Union Upper Semicontinuous Set-Valued Operators and Calmness

This module develops set-valued upper semicontinuity, calmness and pointwise Lipschitz continuity
within subsets, finite union upper semicontinuous decompositions, invariant-ball active-index
identification, closedness of fixed-point sets, and concrete sharpness witnesses on normed spaces:

1. **Set-valued upper semicontinuity**: `SetValuedMap.IsUscWithin`, `SetValuedMap.IsUscAt`,
   `SetValuedMap.IsUscOn`, metric characterization `SetValuedMap.isUscWithin_iff_metric`, and
   compact-fiber sequential selection `SetValuedMap.IsUscWithin.bounded_and_tendsto_mem`.
2. **Calmness and pointwise Lipschitz regularity**: `SetValuedMap.IsCalmAtWithin`, Lipschitz
   singleton bridges `SetValuedMap.isCalmAtWithin_singleton_of_lipschitzOnWith`, and
   `SetValuedMap.IsPointwiseLipschitzAtWithin`.
3. **Union upper semicontinuous decompositions**: `SetValuedMap.activeIndices`,
   `SetValuedMap.IsUnionUscDecomp`, `SetValuedMap.IsUnionUsc`, `SetValuedMap.fixedPoints`,
   invariant-ball component identification `SetValuedMap.exists_ball_activeIndices_subset`, and
   closedness of fixed-point sets `SetValuedMap.isClosed_fixedPoints_of_isUnionUsc`.
4. **Non-vacuity and sharpness witnesses**: contraction and piecewise interval correspondences on
   `ℝ` (`SetValuedMap.isUnionUsc_half_singleton`, `SetValuedMap.notFixedWitnessMap`,
   `SetValuedMap.isUnionUsc_notFixedWitnessMap`).

## Main declarations

- `SetValuedMap.IsUscWithin`, `SetValuedMap.IsUscAt`, `SetValuedMap.IsUscOn`,
  `SetValuedMap.isUscWithin_iff_metric`, `SetValuedMap.IsUscWithin.exists_mapClusterPt_mem`,
  `SetValuedMap.IsUscWithin.exists_subseq_tendsto_mem`,
  `SetValuedMap.IsUscWithin.bounded_and_tendsto_mem`.
- `SetValuedMap.IsCalmAtWithin`, `SetValuedMap.isCalmAtWithin_singleton_of_lipschitzOnWith`,
  `SetValuedMap.isCalmAtWithin_singleton_of_lipschitzWith`,
  `SetValuedMap.IsPointwiseLipschitzAtWithin`.
- `SetValuedMap.activeIndices`, `SetValuedMap.IsUnionUscDecomp`, `SetValuedMap.IsUnionUsc`,
  `SetValuedMap.fixedPoints`, `SetValuedMap.exists_nhds_activeIndices_subset`,
  `SetValuedMap.exists_ball_activeIndices_subset`,
  `SetValuedMap.isClosed_fixedPoints_of_isUnionUsc`.
- `SetValuedMap.isUnionUsc_half_singleton`, `SetValuedMap.notFixedWitnessMap`,
  `SetValuedMap.isUnionUsc_notFixedWitnessMap`,
  `SetValuedMap.neg_one_notMem_fixedPoints_notFixedWitnessMap`.

## Source notes

None.

## References

* Jan Harold Alcantara, Ching-pei Lee, *Global convergence and acceleration of projection
  methods for feasibility problems involving union convex sets*, arXiv:2202.10052 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace SetValuedMap

open Filter Set Topology

section UpperSemicontinuity

section Topo
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {T : X → Set Y} {s t : Set X}
  {x w : X}

/-- Upper semicontinuity of $T : X \to \mathcal{P}(Y)$ at $x$ within $s$: $x \in s$, $T(x)$
is nonempty, and every open $U \supseteq T(x)$ satisfies $T(z) \subseteq U$ eventually in
$\mathcal{N}_s(x)$. -/
def IsUscWithin (T : X → Set Y) (s : Set X) (x : X) : Prop :=
  x ∈ s ∧ (T x).Nonempty ∧ ∀ U : Set Y, IsOpen U → T x ⊆ U → ∀ᶠ z in 𝓝[s] x, T z ⊆ U

lemma isUscWithin_def (T : X → Set Y) (s : Set X) (x : X) :
    IsUscWithin T s x ↔
      x ∈ s ∧ (T x).Nonempty ∧ ∀ U : Set Y, IsOpen U → T x ⊆ U → ∀ᶠ z in 𝓝[s] x, T z ⊆ U :=
  Iff.rfl

@[simp, grind =] lemma isUscWithin_iff :
    IsUscWithin T s x ↔
      x ∈ s ∧ (T x).Nonempty ∧ ∀ U : Set Y, IsOpen U → T x ⊆ U → ∀ᶠ z in 𝓝[s] x, T z ⊆ U :=
  Iff.rfl

/-- Membership of the base point for `SetValuedMap.IsUscWithin`. -/
lemma IsUscWithin.mem (h : IsUscWithin T s x) : x ∈ s := h.1

/-- Nonemptiness of the fiber $T(x)$ for `SetValuedMap.IsUscWithin`. -/
lemma IsUscWithin.nonempty (h : IsUscWithin T s x) : (T x).Nonempty := h.2.1

/-- Open-neighborhood condition for `SetValuedMap.IsUscWithin`. -/
lemma IsUscWithin.forall_isOpen (h : IsUscWithin T s x) {U : Set Y} (hU : IsOpen U)
    (hTU : T x ⊆ U) : ∀ᶠ z in 𝓝[s] x, T z ⊆ U := h.2.2 U hU hTU

/-- Equivalence between `SetValuedMap.IsUscWithin` and `UpperHemicontinuousWithinAt` with
base-point membership and nonempty fiber. -/
lemma isUscWithin_iff_upperHemicontinuousWithinAt :
    IsUscWithin T s x ↔ x ∈ s ∧ (T x).Nonempty ∧ UpperHemicontinuousWithinAt T s x := by
  simp only [isUscWithin_iff, upperHemicontinuousWithinAt_iff_forall_isOpen]

/-- Projection from `SetValuedMap.IsUscWithin` to `UpperHemicontinuousWithinAt`. -/
lemma IsUscWithin.upperHemicontinuousWithinAt (h : IsUscWithin T s x) :
    UpperHemicontinuousWithinAt T s x := (isUscWithin_iff_upperHemicontinuousWithinAt.mp h).2.2

/-- Subset monotonicity of `SetValuedMap.IsUscWithin`. -/
lemma IsUscWithin.mono (h : IsUscWithin T s x) (hxt : x ∈ t) (hts : t ⊆ s) : IsUscWithin T t x :=
  ⟨hxt, h.nonempty, fun _ hU hTU ↦ (h.forall_isOpen hU hTU).filter_mono (nhdsWithin_mono x hts)⟩

/-- Upper semicontinuity of $T : X \to \mathcal{P}(Y)$ at $x \in X$. -/
def IsUscAt (T : X → Set Y) (x : X) : Prop :=
  (T x).Nonempty ∧ ∀ U : Set Y, IsOpen U → T x ⊆ U → ∀ᶠ z in 𝓝 x, T z ⊆ U

lemma isUscAt_def (T : X → Set Y) (x : X) :
    IsUscAt T x ↔ (T x).Nonempty ∧ ∀ U : Set Y, IsOpen U → T x ⊆ U → ∀ᶠ z in 𝓝 x, T z ⊆ U :=
  Iff.rfl

@[simp, grind =] lemma isUscAt_iff :
    IsUscAt T x ↔ (T x).Nonempty ∧ ∀ U : Set Y, IsOpen U → T x ⊆ U → ∀ᶠ z in 𝓝 x, T z ⊆ U :=
  Iff.rfl

/-- `IsUscWithin T Set.univ x` is equivalent to `IsUscAt T x`. -/
lemma isUscWithin_univ_iff : IsUscWithin T Set.univ x ↔ IsUscAt T x := by simp [nhdsWithin_univ]

/-- Restriction of `SetValuedMap.IsUscAt` to a subset containing `x`. -/
lemma IsUscAt.isUscWithin (h : IsUscAt T x) (hx : x ∈ s) : IsUscWithin T s x :=
  (isUscWithin_univ_iff.mpr h).mono hx (Set.subset_univ s)

/-- Upper semicontinuity of $T : X \to \mathcal{P}(Y)$ on $s \subseteq X$. -/
def IsUscOn (T : X → Set Y) (s : Set X) : Prop := ∀ x ∈ s, IsUscWithin T s x

lemma isUscOn_def (T : X → Set Y) (s : Set X) : IsUscOn T s ↔ ∀ x ∈ s, IsUscWithin T s x :=
  Iff.rfl

@[simp, grind =] lemma isUscOn_iff :
    IsUscOn T s ↔
      ∀ x ∈ s, (T x).Nonempty ∧ ∀ U : Set Y, IsOpen U → T x ⊆ U → ∀ᶠ z in 𝓝[s] x, T z ⊆ U := by
  simp only [IsUscOn, isUscWithin_iff]
  exact ⟨fun h x hx ↦ (h x hx).2, fun h x hx ↦ ⟨hx, h x hx⟩⟩

/-- Singleton correspondence `z ↦ {f z}` is usc within `s` at `x` iff `x ∈ s` and `f` is
continuous within `s` at `x`. -/
lemma isUscWithin_singleton_iff {f : X → Y} :
    IsUscWithin (fun z ↦ {f z}) s x ↔ x ∈ s ∧ ContinuousWithinAt f s x := by
  rw [isUscWithin_iff_upperHemicontinuousWithinAt, upperHemicontinuousWithinAt_singleton_iff]; simp

/-- Singleton correspondence `z ↦ {f z}` is usc at `x` iff `f` is continuous at `x`. -/
lemma isUscAt_singleton_iff {f : X → Y} :
    IsUscAt (fun z ↦ {f z}) x ↔ ContinuousAt f x := by
  rw [← isUscWithin_univ_iff, isUscWithin_singleton_iff, continuousWithinAt_univ]; simp

/-- Singleton correspondence `z ↦ {f z}` is usc on `s` iff `f` is continuous on `s`. -/
lemma isUscOn_singleton_iff {f : X → Y} :
    IsUscOn (fun z ↦ {f z}) s ↔ ContinuousOn f s := by
  simp only [isUscOn_def, isUscWithin_singleton_iff, ContinuousOn]
  exact ⟨fun h x hx ↦ (h x hx).2, fun h x hx ↦ ⟨hx, h x hx⟩⟩

/-- If $T$ is upper semicontinuous at $w$ within $s$ with compact $T(w)$, and $u_n \to w$ in
$s$ with $z_n \in T(u_n)$, then $(z_n)$ has a cluster point in $T(w)$. -/
theorem IsUscWithin.exists_mapClusterPt_mem (hT : IsUscWithin T s w) (hcomp : IsCompact (T w))
    {u : ℕ → X} (hu_mem : ∀ n, u n ∈ s) (hu_lim : Tendsto u atTop (𝓝 w))
    {z : ℕ → Y} (hz_mem : ∀ n, z n ∈ T (u n)) : ∃ l ∈ T w, MapClusterPt l atTop z := by
  by_contra hno; push Not at hno
  have hloc : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧
      (y ∈ T w → y ∈ U ∧ ∀ᶠ n in atTop, z n ∉ U) := fun y ↦ by
    by_cases hy : y ∈ T w
    · have hnot : ¬ ClusterPt y (map z atTop) := hno y hy
      rw [clusterPt_iff_not_disjoint, not_not, Filter.disjoint_iff] at hnot
      obtain ⟨V, hV, S, hS, hVS⟩ := hnot
      obtain ⟨U, hUV, hU_open, hyU⟩ := mem_nhds_iff.mp hV
      exact ⟨U, hU_open, fun _ ↦ ⟨hyU, Eventually.mono (mem_map.mp hS) fun n hn hnU ↦
        hVS.notMem_of_mem_left (hUV hnU) hn⟩⟩
    · exact ⟨Set.univ, isOpen_univ, fun hy' ↦ (hy hy').elim⟩
  choose U hU_open hU_spec using hloc
  obtain ⟨b, hb_sub, hb_fin, hb_cov⟩ := hcomp.elim_finite_subcover_image
    (fun y _ ↦ hU_open y) (fun y hy ↦ mem_biUnion hy (hU_spec y hy).1)
  have hu_nhds := tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall hu_mem⟩
  have hev_in : ∀ᶠ n in atTop, z n ∈ ⋃ y ∈ b, U y :=
    (hu_nhds.eventually (hT.forall_isOpen (isOpen_biUnion fun y _ ↦ hU_open y) hb_cov)).mono
      fun n hsub ↦ hsub (hz_mem n)
  have hev_out : ∀ᶠ n in atTop, ∀ y ∈ b, z n ∉ U y := by
    have hmem : (⋂ y ∈ b, {n : ℕ | z n ∉ U y}) ∈ atTop :=
      (biInter_mem hb_fin).mpr fun y hy ↦ (hU_spec y (hb_sub hy)).2
    filter_upwards [hmem] with n hn y hyb; exact mem_iInter₂.mp hn y hyb
  obtain ⟨n, hn_in, hn_out⟩ := (hev_in.and hev_out).exists
  obtain ⟨y, hyb, hyU⟩ := mem_iUnion₂.mp hn_in; exact hn_out y hyb hyU

/-- Subsequence extraction from `SetValuedMap.IsUscWithin` into a first-countable space $Y$. -/
theorem IsUscWithin.exists_subseq_tendsto_mem [FirstCountableTopology Y]
    (hT : IsUscWithin T s w) (hcomp : IsCompact (T w)) {u : ℕ → X} (hu_mem : ∀ n, u n ∈ s)
    (hu_lim : Tendsto u atTop (𝓝 w)) {z : ℕ → Y} (hz_mem : ∀ n, z n ∈ T (u n)) :
    ∃ zPlus ∈ T w, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 zPlus) :=
  let ⟨zPlus, hzPlus, hcl⟩ := hT.exists_mapClusterPt_mem hcomp hu_mem hu_lim hz_mem
  ⟨zPlus, hzPlus, hcl.tendsto_subseq⟩

end Topo

/-- Metric $\varepsilon$-$\delta$ characterization of `SetValuedMap.IsUscWithin`. -/
theorem isUscWithin_iff_metric {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    {T : X → Set Y} {s : Set X} {x : X} :
    IsUscWithin T s x ↔ x ∈ s ∧ (T x).Nonempty ∧
      ∀ U : Set Y, IsOpen U → T x ⊆ U → ∃ δ > 0, ∀ z ∈ s, dist z x < δ → T z ⊆ U := by
  simp only [isUscWithin_iff, Filter.Eventually, Metric.mem_nhdsWithin_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun U _ ↦
    imp_congr_right fun _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
      ⟨fun h z hzs hzx ↦ h ⟨hzx, hzs⟩, fun h z ⟨hzx, hzs⟩ ↦ h z hzs hzx⟩

/-- If $T$ is upper semicontinuous at $w$ within $s$ into a metric space $Y$ with compact $T(w)$,
and $u_n \to w$ in $s$ with $z_n \in T(u_n)$, then $(z_n)$ is bounded and every cluster point
of $(z_n)$ belongs to $T(w)$. -/
theorem IsUscWithin.bounded_and_tendsto_mem {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    {T : X → Set Y} {s : Set X} {w : X} (hT : IsUscWithin T s w) (hcomp : IsCompact (T w))
    {u : ℕ → X} (hu_mem : ∀ n, u n ∈ s) (hu_lim : Tendsto u atTop (𝓝 w))
    {z : ℕ → Y} (hz_mem : ∀ n, z n ∈ T (u n)) :
    Bornology.IsBounded (Set.range z) ∧ ∀ l : Y, MapClusterPt l atTop z → l ∈ T w := by
  have hu_nhds := tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall hu_mem⟩
  constructor
  · let U : Set Y := ⋃ y ∈ T w, Metric.ball y 1
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_nhds.eventually (hT.forall_isOpen
      (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
      (fun y hy ↦ mem_biUnion hy (Metric.mem_ball_self zero_lt_one))))
    obtain ⟨y₀, _⟩ := hT.nonempty; obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall y₀
    have hU_bdd : Bornology.IsBounded U :=
      (Metric.isBounded_closedBall (x := y₀) (r := 1 + R)).subset fun y hy ↦ by
        obtain ⟨a, haT, hya⟩ := mem_iUnion₂.mp hy
        exact Metric.mem_closedBall.mpr
          ((dist_triangle y a y₀).trans (add_le_add (Metric.mem_ball.mp hya).le (hR haT)))
    have hrange_eq : Set.range z = (z '' {n : ℕ | n < N}) ∪ (z '' {n : ℕ | N ≤ n}) := by
      ext y; simp only [Set.mem_range, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ (lt_or_ge n N).elim (fun h ↦ Or.inl ⟨n, h, rfl⟩)
        (fun h ↦ Or.inr ⟨n, h, rfl⟩),
        fun h ↦ h.elim (fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩) (fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩)⟩
    rw [hrange_eq]; exact ((Set.finite_lt_nat N).image z).isBounded.union
      (hU_bdd.subset fun _ ⟨n, hn, hn_eq⟩ ↦ hn_eq ▸ hN n hn (hz_mem n))
  · intro l hl; by_contra hl_not
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hcomp.isClosed.isOpen_compl l hl_not
    let U : Set Y := ⋃ y ∈ T w, Metric.ball y (r / 2)
    have hev_in : ∀ᶠ n in atTop, z n ∈ U := (hu_nhds.eventually (hT.forall_isOpen
      (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
      (fun y hy ↦ mem_biUnion hy (Metric.mem_ball_self (half_pos hr_pos))))).mono
      fun n hsub ↦ hsub (hz_mem n)
    obtain ⟨n, hnV, hnU⟩ :=
      ((hl.frequently (Metric.ball_mem_nhds l (half_pos hr_pos))).and_eventually hev_in).exists
    obtain ⟨y, hyT, hny⟩ := mem_iUnion₂.mp hnU
    exact hr_sub (by calc dist y l ≤ dist y (z n) + dist (z n) l := dist_triangle _ _ _
      _ = dist (z n) y + dist (z n) l := by rw [dist_comm y]
      _ < r / 2 + r / 2 := add_lt_add (Metric.mem_ball.mp hny) (Metric.mem_ball.mp hnV)
      _ = r := add_halves r) hyT

end UpperSemicontinuity

section Calmness

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
  {T : X → Set Y} {s t : Set X} {κ κ₁ κ₂ : ℝ} {w : X}

/-- Calmness of $T : X \to \mathcal{P}(Y)$ at $w$ within $s$ with constant $\kappa \ge 0$. -/
def IsCalmAtWithin (T : X → Set Y) (s : Set X) (κ : ℝ) (w : X) : Prop :=
  0 ≤ κ ∧ w ∈ s ∧ (T w).Nonempty ∧
    ∃ U ∈ 𝓝 w, ∀ z ∈ s ∩ U, ∀ y ∈ T z, ∃ y₀ ∈ T w, ‖y - y₀‖ ≤ κ * ‖z - w‖

lemma isCalmAtWithin_def (T : X → Set Y) (s : Set X) (κ : ℝ) (w : X) :
    IsCalmAtWithin T s κ w ↔ 0 ≤ κ ∧ w ∈ s ∧ (T w).Nonempty ∧
      ∃ U ∈ 𝓝 w, ∀ z ∈ s ∩ U, ∀ y ∈ T z, ∃ y₀ ∈ T w, ‖y - y₀‖ ≤ κ * ‖z - w‖ := Iff.rfl

@[simp, grind =] lemma isCalmAtWithin_iff :
    IsCalmAtWithin T s κ w ↔ 0 ≤ κ ∧ w ∈ s ∧ (T w).Nonempty ∧
      ∃ U ∈ 𝓝 w, ∀ z ∈ s ∩ U, ∀ y ∈ T z, ∃ y₀ ∈ T w, ‖y - y₀‖ ≤ κ * ‖z - w‖ := Iff.rfl

/-- Nonnegativity of the calmness modulus $\kappa$. -/
lemma IsCalmAtWithin.nonneg (h : IsCalmAtWithin T s κ w) : 0 ≤ κ := h.1

/-- Base-point membership $w \in s$ for `SetValuedMap.IsCalmAtWithin`. -/
lemma IsCalmAtWithin.mem (h : IsCalmAtWithin T s κ w) : w ∈ s := h.2.1

/-- Nonemptiness of $T(w)$ for `SetValuedMap.IsCalmAtWithin`. -/
lemma IsCalmAtWithin.nonempty (h : IsCalmAtWithin T s κ w) : (T w).Nonempty := h.2.2.1

/-- Ball-radius extraction for `SetValuedMap.IsCalmAtWithin`. -/
lemma IsCalmAtWithin.exists_ball (h : IsCalmAtWithin T s κ w) :
    ∃ δ > 0, ∀ z ∈ s, ‖z - w‖ < δ → ∀ y ∈ T z, ∃ y₀ ∈ T w, ‖y - y₀‖ ≤ κ * ‖z - w‖ := by
  obtain ⟨U, hU, hbound⟩ := h.2.2.2; obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨δ, hδ_pos, fun z hzs hzw y hy ↦
    hbound z ⟨hzs, hδ_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hzw)⟩ y hy⟩

/-- Constant monotonicity of `SetValuedMap.IsCalmAtWithin`. -/
lemma IsCalmAtWithin.mono_const (h : IsCalmAtWithin T s κ₁ w) (hκ : κ₁ ≤ κ₂) :
    IsCalmAtWithin T s κ₂ w := by
  obtain ⟨U, hU, hbound⟩ := h.2.2.2
  refine ⟨h.nonneg.trans hκ, h.mem, h.nonempty, U, hU, fun z hz y hy ↦ ?_⟩
  obtain ⟨y₀, hy₀, hle⟩ := hbound z hz y hy
  exact ⟨y₀, hy₀, hle.trans (mul_le_mul_of_nonneg_right hκ (norm_nonneg _))⟩

/-- Domain monotonicity of `SetValuedMap.IsCalmAtWithin`. -/
lemma IsCalmAtWithin.mono_set (h : IsCalmAtWithin T s κ w) (hwt : w ∈ t) (hts : t ⊆ s) :
    IsCalmAtWithin T t κ w :=
  ⟨h.nonneg, hwt, h.nonempty, let ⟨U, hU, hb⟩ := h.2.2.2
    ⟨U, hU, fun z hz y hy ↦ hb z ⟨hts hz.1, hz.2⟩ y hy⟩⟩

/-- Every `LipschitzOnWith κ f s` map induces a calm singleton correspondence at `w ∈ s`. -/
lemma isCalmAtWithin_singleton_of_lipschitzOnWith {f : X → Y} {κ : NNReal}
    (hw : w ∈ s) (hf : LipschitzOnWith κ f s) : IsCalmAtWithin (fun x ↦ {f x}) s (κ : ℝ) w := by
  refine ⟨κ.coe_nonneg, hw, Set.singleton_nonempty _, Set.univ, Filter.univ_mem, fun z hz y hy ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hy]
  exact ⟨f w, rfl, by simpa only [dist_eq_norm] using hf.dist_le_mul z hz.1 w hw⟩

/-- Every `LipschitzWith κ f` map induces a calm singleton correspondence within `s`. -/
lemma isCalmAtWithin_singleton_of_lipschitzWith {f : X → Y} {κ : NNReal}
    (hw : w ∈ s) (hf : LipschitzWith κ f) : IsCalmAtWithin (fun x ↦ {f x}) s (κ : ℝ) w :=
  isCalmAtWithin_singleton_of_lipschitzOnWith hw (hf.lipschitzOnWith (s := s))

/-- Pointwise Lipschitz continuity of $T : X \to \mathcal{P}(Y)$ at $w$ within $s$. -/
def IsPointwiseLipschitzAtWithin (T : X → Set Y) (s : Set X) (κ : ℝ) (w : X) : Prop :=
  0 ≤ κ ∧ w ∈ s ∧ (T w).Nonempty ∧
    ∃ U ∈ 𝓝 w, ∀ z ∈ s ∩ U, ∀ y ∈ T z, ∀ y₀ ∈ T w, ‖y - y₀‖ ≤ κ * ‖z - w‖

lemma isPointwiseLipschitzAtWithin_def (T : X → Set Y) (s : Set X) (κ : ℝ) (w : X) :
    IsPointwiseLipschitzAtWithin T s κ w ↔ 0 ≤ κ ∧ w ∈ s ∧ (T w).Nonempty ∧
      ∃ U ∈ 𝓝 w, ∀ z ∈ s ∩ U, ∀ y ∈ T z, ∀ y₀ ∈ T w, ‖y - y₀‖ ≤ κ * ‖z - w‖ := Iff.rfl

@[simp, grind =] lemma isPointwiseLipschitzAtWithin_iff :
    IsPointwiseLipschitzAtWithin T s κ w ↔ 0 ≤ κ ∧ w ∈ s ∧ (T w).Nonempty ∧
      ∃ U ∈ 𝓝 w, ∀ z ∈ s ∩ U, ∀ y ∈ T z, ∀ y₀ ∈ T w, ‖y - y₀‖ ≤ κ * ‖z - w‖ := Iff.rfl

/-- Pointwise Lipschitz continuity at $w$ within $s$ implies calmness at $w$ within $s$. -/
lemma IsPointwiseLipschitzAtWithin.isCalmAtWithin (h : IsPointwiseLipschitzAtWithin T s κ w) :
    IsCalmAtWithin T s κ w :=
  let ⟨hκ, hws, ⟨y₀, hy₀⟩, U, hU, hb⟩ := h
  ⟨hκ, hws, ⟨y₀, hy₀⟩, U, hU, fun z hz y hy ↦ ⟨y₀, hy₀, hb z hz y hy y₀ hy₀⟩⟩

/-- Pointwise Lipschitz continuity at $w$ forces $T(w)$ to be a singleton in a normed group. -/
lemma IsPointwiseLipschitzAtWithin.subsingleton {Y' : Type*} [NormedAddCommGroup Y']
    {T : X → Set Y'} (h : IsPointwiseLipschitzAtWithin T s κ w) : (T w).Subsingleton := by
  obtain ⟨_, hws, _, U, hU, hbound⟩ := h; intro y₁ hy₁ y₂ hy₂
  have hle := hbound w ⟨hws, mem_of_mem_nhds hU⟩ y₁ hy₁ y₂ hy₂
  rw [sub_self, norm_zero, mul_zero] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end Calmness

section UnionUsc

/-- The active index set $\phi_{\mathcal{D}}(w) = \{i \in \iota \mid w \in D_i\}$. -/
def activeIndices {X ι : Type*} (D : ι → Set X) (w : X) : Set ι := {i : ι | w ∈ D i}

lemma activeIndices_def {X ι : Type*} (D : ι → Set X) (w : X) :
    activeIndices D w = {i : ι | w ∈ D i} := by rfl

@[simp, grind =] lemma mem_activeIndices_iff {X ι : Type*} {D : ι → Set X} {w : X} {i : ι} :
    i ∈ activeIndices D w ↔ w ∈ D i := by rfl

/-- Union upper semicontinuous decomposition of $T : X \to \mathcal{P}(X)$ over a finite index
type $\iota$ with closed nonempty domains $D_i$ covering $X$ and components $T_i$. -/
def IsUnionUscDecomp {X ι : Type*} [TopologicalSpace X]
    (T : X → Set X) (D : ι → Set X) (Tᵢ : ι → X → Set X) : Prop :=
  Finite ι ∧ (∀ i, IsClosed (D i) ∧ (D i).Nonempty) ∧ (⋃ i, D i) = Set.univ ∧
    (∀ i, ∀ w ∈ D i, IsUscWithin (Tᵢ i) (D i) w ∧ IsCompact (Tᵢ i w)) ∧
    (∀ w, T w = ⋃ i ∈ activeIndices D w, Tᵢ i w)

lemma isUnionUscDecomp_def {X ι : Type*} [TopologicalSpace X]
    (T : X → Set X) (D : ι → Set X) (Tᵢ : ι → X → Set X) :
    IsUnionUscDecomp T D Tᵢ ↔
      Finite ι ∧ (∀ i, IsClosed (D i) ∧ (D i).Nonempty) ∧ (⋃ i, D i) = Set.univ ∧
        (∀ i, ∀ w ∈ D i, IsUscWithin (Tᵢ i) (D i) w ∧ IsCompact (Tᵢ i w)) ∧
        (∀ w, T w = ⋃ i ∈ activeIndices D w, Tᵢ i w) := by rfl

@[simp, grind =] lemma isUnionUscDecomp_iff {X ι : Type*} [TopologicalSpace X]
    {T : X → Set X} {D : ι → Set X} {Tᵢ : ι → X → Set X} :
    IsUnionUscDecomp T D Tᵢ ↔
      Finite ι ∧ (∀ i, IsClosed (D i) ∧ (D i).Nonempty) ∧ (⋃ i, D i) = Set.univ ∧
        (∀ i, ∀ w ∈ D i, IsUscWithin (Tᵢ i) (D i) w ∧ IsCompact (Tᵢ i w)) ∧
        (∀ w, T w = ⋃ i ∈ activeIndices D w, Tᵢ i w) := by rfl

section DecompProps
variable {X ι : Type*} [TopologicalSpace X]
  {T : X → Set X} {D : ι → Set X} {Tᵢ : ι → X → Set X}

/-- Finiteness of the piece index type in `SetValuedMap.IsUnionUscDecomp`. -/
lemma IsUnionUscDecomp.finite (h : IsUnionUscDecomp T D Tᵢ) : Finite ι := h.1

/-- Closedness of each piece domain $D_i$. -/
lemma IsUnionUscDecomp.isClosed (h : IsUnionUscDecomp T D Tᵢ) (i : ι) : IsClosed (D i) :=
  (h.2.1 i).1

/-- Nonemptiness of each piece domain $D_i$. -/
lemma IsUnionUscDecomp.nonempty_domain (h : IsUnionUscDecomp T D Tᵢ) (i : ι) : (D i).Nonempty :=
  (h.2.1 i).2

/-- Full-space cover property $\bigcup_i D_i = X$. -/
lemma IsUnionUscDecomp.iUnion_eq_univ (h : IsUnionUscDecomp T D Tᵢ) : (⋃ i, D i) = Set.univ :=
  h.2.2.1

/-- Nonemptiness of `activeIndices D w` at every point $w \in X$. -/
lemma IsUnionUscDecomp.activeIndices_nonempty (h : IsUnionUscDecomp T D Tᵢ) (w : X) :
    (activeIndices D w).Nonempty :=
  Set.mem_iUnion.mp (by rw [h.iUnion_eq_univ]; exact Set.mem_univ w)

/-- Component upper semicontinuity within $D_i$ at $w \in D_i$. -/
lemma IsUnionUscDecomp.isUscWithin (h : IsUnionUscDecomp T D Tᵢ) {i : ι} {w : X} (hw : w ∈ D i) :
    IsUscWithin (Tᵢ i) (D i) w := (h.2.2.2.1 i w hw).1

/-- Compactness of each component fiber $T_i(w)$ for $w \in D_i$. -/
lemma IsUnionUscDecomp.isCompact_component (h : IsUnionUscDecomp T D Tᵢ) {i : ι} {w : X}
    (hw : w ∈ D i) : IsCompact (Tᵢ i w) := (h.2.2.2.1 i w hw).2

/-- Active-piece union representation of $T(w)$. -/
lemma IsUnionUscDecomp.apply_eq (h : IsUnionUscDecomp T D Tᵢ) (w : X) :
    T w = ⋃ i ∈ activeIndices D w, Tᵢ i w := h.2.2.2.2 w

/-- Nonemptiness of $T(w)$ for a union usc decomposition. -/
lemma IsUnionUscDecomp.nonempty_apply (h : IsUnionUscDecomp T D Tᵢ) (w : X) : (T w).Nonempty :=
  let ⟨i, hi⟩ := h.activeIndices_nonempty w
  let ⟨y, hy⟩ := (h.isUscWithin (mem_activeIndices_iff.mp hi)).nonempty
  ⟨y, by rw [h.apply_eq w]; exact Set.mem_biUnion hi hy⟩

/-- Compactness of $T(w)$ for a union usc decomposition. -/
lemma IsUnionUscDecomp.isCompact_apply (h : IsUnionUscDecomp T D Tᵢ) (w : X) : IsCompact (T w) :=
  have := h.finite
  h.apply_eq w ▸ (Set.toFinite (activeIndices D w)).isCompact_biUnion
    fun _ hi ↦ h.isCompact_component (mem_activeIndices_iff.mp hi)

/-- Every operator admitting a union upper semicontinuous decomposition is upper semicontinuous at
every point of $X$. -/
theorem IsUnionUscDecomp.isUscAt (h : IsUnionUscDecomp T D Tᵢ) (w : X) : IsUscAt T w := by
  classical
  have := h.finite
  refine ⟨h.nonempty_apply w, fun U hU hTU ↦ ?_⟩
  have hV_nhds : (⋂ i ∈ (activeIndices D w)ᶜ, (D i)ᶜ) ∈ 𝓝 w :=
    (Filter.biInter_mem (Set.toFinite _)).mpr fun i hi ↦
      (h.isClosed i).isOpen_compl.mem_nhds (by simpa [mem_activeIndices_iff] using hi)
  have hW_nhds : ∀ i ∈ activeIndices D w, ∃ W ∈ 𝓝 w, ∀ z ∈ D i ∩ W, Tᵢ i z ⊆ U := fun i hi ↦ by
    have hev := (h.isUscWithin (mem_activeIndices_iff.mp hi)).forall_isOpen hU
      ((Set.subset_biUnion_of_mem (u := fun j ↦ Tᵢ j w) hi).trans
        (by simpa only [← h.apply_eq w] using hTU))
    rw [eventually_nhdsWithin_iff] at hev; exact ⟨_, hev, fun z hz ↦ hz.2 hz.1⟩
  choose W hW_nhds hW_sub using hW_nhds
  have hW_inter : (⋂ i ∈ activeIndices D w, {z : X | z ∈ D i → Tᵢ i z ⊆ U}) ∈ 𝓝 w :=
    (Filter.biInter_mem (Set.toFinite _)).mpr fun i hi ↦
      Filter.mem_of_superset (hW_nhds i hi) fun z hz hzi ↦ hW_sub i hi z ⟨hzi, hz⟩
  filter_upwards [hV_nhds, hW_inter] with z hzV hzW
  rw [h.apply_eq z]
  refine Set.iUnion₂_subset fun i hiz ↦ Set.mem_iInter₂.mp hzW i ?_ (mem_activeIndices_iff.mp hiz)
  by_contra hi_not
  exact Set.mem_iInter₂.mp hzV i hi_not (mem_activeIndices_iff.mp hiz)

end DecompProps

variable {X : Type*}

/-- A set-valued operator $T : X \to \mathcal{P}(X)$ is union upper semicontinuous if there exist
$n \in \mathbb{N}$, $D : \mathrm{Fin}\, n \to \mathcal{P}(X)$, and $T_i$ witnessing
`SetValuedMap.IsUnionUscDecomp T D Tᵢ`. -/
def IsUnionUsc [TopologicalSpace X] (T : X → Set X) : Prop :=
  ∃ (n : ℕ) (D : Fin n → Set X) (Tᵢ : Fin n → X → Set X), IsUnionUscDecomp T D Tᵢ

lemma isUnionUsc_def [TopologicalSpace X] (T : X → Set X) :
    IsUnionUsc T ↔
      ∃ (n : ℕ) (D : Fin n → Set X) (Tᵢ : Fin n → X → Set X), IsUnionUscDecomp T D Tᵢ := by rfl

@[simp, grind =] lemma isUnionUsc_iff [TopologicalSpace X] {T : X → Set X} :
    IsUnionUsc T ↔
      ∃ (n : ℕ) (D : Fin n → Set X) (Tᵢ : Fin n → X → Set X), IsUnionUscDecomp T D Tᵢ := by rfl

/-- Any `SetValuedMap.IsUnionUscDecomp` over a finite index type induces `SetValuedMap.IsUnionUsc`.
-/
lemma IsUnionUscDecomp.isUnionUsc {ι : Type*} [TopologicalSpace X]
    {T : X → Set X} {D : ι → Set X} {Tᵢ : ι → X → Set X} (h : IsUnionUscDecomp T D Tᵢ) :
    IsUnionUsc T := by
  have := h.finite
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨n, fun k ↦ D (e.symm k), fun k ↦ Tᵢ (e.symm k), inferInstance,
    fun k ↦ h.2.1 (e.symm k), ?_, fun k w hw ↦ h.2.2.2.1 (e.symm k) w hw, fun w ↦ ?_⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := h.activeIndices_nonempty x
    exact ⟨e i, by simpa using mem_activeIndices_iff.mp hi⟩
  · rw [h.apply_eq w]; ext y; simp only [Set.mem_iUnion, mem_activeIndices_iff, exists_prop]
    exact ⟨fun ⟨i, hi, hy⟩ ↦ ⟨e i, by simpa using hi, by simpa using hy⟩,
      fun ⟨k, hk, hy⟩ ↦ ⟨e.symm k, hk, hy⟩⟩

/-- Nonemptiness of $T(w)$ for a union usc operator. -/
lemma IsUnionUsc.nonempty_apply [TopologicalSpace X] {T : X → Set X} (h : IsUnionUsc T) (w : X) :
    (T w).Nonempty := let ⟨_, _, _, hd⟩ := h; hd.nonempty_apply w

/-- Compactness of $T(w)$ for a union usc operator. -/
lemma IsUnionUsc.isCompact_apply [TopologicalSpace X] {T : X → Set X} (h : IsUnionUsc T) (w : X) :
    IsCompact (T w) := let ⟨_, _, _, hd⟩ := h; hd.isCompact_apply w

/-- Upper semicontinuity of a union usc operator at every point. -/
lemma IsUnionUsc.isUscAt [TopologicalSpace X] {T : X → Set X} (h : IsUnionUsc T) (w : X) :
    IsUscAt T w := let ⟨_, _, _, hd⟩ := h; hd.isUscAt w

/-- The fixed-point set $\mathrm{Fix}(T) = \{w \in X \mid w \in T(w)\}$ of $T$. -/
def fixedPoints (T : X → Set X) : Set X := {w : X | w ∈ T w}

lemma fixedPoints_def (T : X → Set X) : fixedPoints T = {w : X | w ∈ T w} := by rfl

@[simp, grind =] lemma mem_fixedPoints_iff {T : X → Set X} {w : X} :
    w ∈ fixedPoints T ↔ w ∈ T w := by rfl

/-- Topological component identification for a finite family of closed sets $D_i$. -/
theorem exists_nhds_activeIndices_subset {ι : Type*} [TopologicalSpace X] [Finite ι]
    {D : ι → Set X} (hclosed : ∀ i, IsClosed (D i)) (wStar : X) :
    ∃ U ∈ 𝓝 wStar, ∀ w ∈ U, activeIndices D w ⊆ activeIndices D wStar := by
  classical
  refine ⟨⋂ i ∈ (activeIndices D wStar)ᶜ, (D i)ᶜ, (Filter.biInter_mem (Set.toFinite _)).mpr
    fun i hi ↦ (hclosed i).isOpen_compl.mem_nhds (by simpa [mem_activeIndices_iff] using hi),
    fun w hw i hi ↦ ?_⟩
  by_contra hi_not
  exact Set.mem_iInter₂.mp hw i hi_not (mem_activeIndices_iff.mp hi)

/-- Invariant-ball component identification: for a finite family of closed sets $D_i$ in a
pseudometric space and any $w^*$, there exists $\delta > 0$ such that
$\phi_{\mathcal{D}}(w) \subseteq \phi_{\mathcal{D}}(w^*)$ for all $w \in B(w^*, \delta)$. -/
theorem exists_ball_activeIndices_subset {ι : Type*} [PseudoMetricSpace X] [Finite ι]
    {D : ι → Set X} (hclosed : ∀ i, IsClosed (D i)) (wStar : X) :
    ∃ δ > 0, ∀ w ∈ Metric.ball wStar δ, activeIndices D w ⊆ activeIndices D wStar := by
  obtain ⟨U, hU, hsub⟩ := exists_nhds_activeIndices_subset hclosed wStar
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨δ, hδ_pos, fun w hw ↦ hsub w (hδ_sub hw)⟩

/-- On any Hausdorff space $X$, the fixed-point set of a union upper semicontinuous operator
$T : X \to \mathcal{P}(X)$ is closed. -/
theorem isClosed_fixedPoints_of_isUnionUsc [TopologicalSpace X] [T2Space X]
    {T : X → Set X} (hT : IsUnionUsc T) : IsClosed (fixedPoints T) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro w hw
  have hw' : w ∉ T w := by simpa [mem_fixedPoints_iff] using hw
  have hdisj : Disjoint (𝓝 w) (𝓝ˢ (T w)) :=
    (hT.isCompact_apply w).disjoint_nhdsSet_right.mpr fun y hy ↦
      disjoint_nhds_nhds.mpr (ne_of_mem_of_not_mem hy hw').symm
  obtain ⟨V, hV, U, hU, hdisj'⟩ := Filter.disjoint_iff.mp hdisj
  obtain ⟨V', hV'sub, hV'_open, hwV'⟩ := mem_nhds_iff.mp hV
  obtain ⟨U', hU'_open, hTU', hU'sub⟩ := mem_nhdsSet_iff_exists.mp hU
  obtain ⟨W, hW_sub, hW_open, hwW⟩ := mem_nhds_iff.mp ((hT.isUscAt w).2 U' hU'_open hTU')
  refine ⟨V' ∩ W, fun z hz hfix ↦ ?_, hV'_open.inter hW_open, hwV', hwW⟩
  exact (hdisj'.mono hV'sub hU'sub).notMem_of_mem_left hz.1
    (hW_sub hz.2 (mem_fixedPoints_iff.mp hfix))

end UnionUsc

section Witnesses

/-- The contraction map $x \mapsto \{x / 2\}$ on $\mathbb{R}$ is union upper semicontinuous. -/
theorem isUnionUsc_half_singleton : IsUnionUsc (fun x : ℝ ↦ ({x / 2} : Set ℝ)) := by
  refine ⟨1, fun _ ↦ Set.univ, fun _ x ↦ {x / 2}, inferInstance, ?_⟩
  refine ⟨fun _ ↦ ⟨isClosed_univ, Set.univ_nonempty⟩, by ext x; simp, fun _ w _ ↦ ?_,
    fun w ↦ by ext y; simp⟩
  exact ⟨isUscWithin_singleton_iff.mpr ⟨Set.mem_univ w,
    (continuous_id.div_const 2).continuousWithinAt⟩, isCompact_singleton⟩

/-- Piecewise interval correspondence on $\mathbb{R}$ mapping $w > 0$ to $[-2w, 2w]$ and $w \le 0$
to $[w/2, -2w]$. -/
noncomputable def notFixedWitnessMap (w : ℝ) : Set ℝ :=
  if 0 < w then Set.Icc (-2 * w) (2 * w) else Set.Icc (w / 2) (-2 * w)

/-- Definitional unfolding of `SetValuedMap.notFixedWitnessMap`. -/
lemma notFixedWitnessMap_def (w : ℝ) :
    notFixedWitnessMap w =
      if 0 < w then Set.Icc (-2 * w) (2 * w) else Set.Icc (w / 2) (-2 * w) := by rfl

/-- Closed-interval formula for `SetValuedMap.notFixedWitnessMap`. -/
lemma notFixedWitnessMap_eq_Icc (w : ℝ) :
    notFixedWitnessMap w = Set.Icc (min (-2 * w) (w / 2)) |2 * w| := by
  rw [notFixedWitnessMap_def]
  split_ifs with hw
  · rw [min_eq_left (by linarith), abs_of_pos (by linarith)]
  · rw [min_eq_right (by linarith), abs_of_nonpos (by linarith), neg_mul]

private lemma isUscAt_Icc_of_continuous {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hle : ∀ w, a w ≤ b w) (w : ℝ) : IsUscAt (fun z ↦ Set.Icc (a z) (b z)) w := by
  refine ⟨Set.nonempty_Icc.mpr (hle w), fun U hU hsub ↦ ?_⟩
  obtain ⟨ε, hε, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hU hsub
  filter_upwards [Metric.tendsto_nhds.mp ha.continuousAt ε hε,
    Metric.tendsto_nhds.mp hb.continuousAt ε hε] with z haz hbz y hy
  refine hthick (Metric.mem_thickening_iff.mpr ?_)
  rcases lt_or_ge y (a w) with hya | hya
  · refine ⟨a w, Set.left_mem_Icc.mpr (hle w), ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hya)]
    linarith [(abs_lt.mp (Real.dist_eq (a z) (a w) ▸ haz)).1, hy.1]
  · rcases le_or_gt y (b w) with hyb | hyb
    · exact ⟨y, ⟨hya, hyb⟩, by simpa using hε⟩
    · refine ⟨b w, Set.right_mem_Icc.mpr (hle w), ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hyb)]
      linarith [(abs_lt.mp (Real.dist_eq (b z) (b w) ▸ hbz)).2, hy.2]

/-- The operator `notFixedWitnessMap` is union upper semicontinuous on $\mathbb{R}$. -/
theorem isUnionUsc_notFixedWitnessMap : IsUnionUsc notFixedWitnessMap := by
  refine ⟨1, fun _ ↦ Set.univ, fun _ ↦ notFixedWitnessMap, inferInstance, ?_⟩
  refine ⟨fun _ ↦ ⟨isClosed_univ, Set.univ_nonempty⟩, by ext x; simp, fun _ w _ ↦ ?_,
    fun w ↦ by ext y; simp⟩
  have husc := isUscAt_Icc_of_continuous (by fun_prop : Continuous fun z : ℝ ↦ min (-2 * z) (z / 2))
    (by fun_prop : Continuous fun z : ℝ ↦ |2 * z|)
    (fun z ↦ by
      rcases le_or_gt z 0 with hz | hz
      · rw [min_eq_right (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_left (by linarith), abs_of_pos (by linarith)]; linarith) w
  have hEq : notFixedWitnessMap = fun z ↦ Set.Icc (min (-2 * z) (z / 2)) |2 * z| :=
    funext notFixedWitnessMap_eq_Icc
  rw [hEq]; exact ⟨husc.isUscWithin (Set.mem_univ w), isCompact_Icc⟩

/-- $-1$ is not a fixed point of `notFixedWitnessMap`. -/
theorem neg_one_notMem_fixedPoints_notFixedWitnessMap :
    (-1 : ℝ) ∉ fixedPoints notFixedWitnessMap := by
  rw [mem_fixedPoints_iff, notFixedWitnessMap_def]
  split_ifs <;> norm_num at *

end Witnesses

end SetValuedMap
