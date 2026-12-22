module

public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import Mathlib.Topology.Instances.CantorSet

import PaperLib.Topology.Instances.BrouwerCantor
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Zero-Dimensional Compact Retractions and the Knaster–Reichbach Theorem

This module develops clopen complement decompositions, continuous retractions onto closed subsets
of compact zero-dimensional spaces, back-and-forth matching of dense sequences, and the
Knaster–Reichbach homeomorphism extension theorem (1953):

1. **Zero-dimensional compact retractions**: countable pairwise disjoint clopen covers of
   $Y \setminus P$ inside balls of radius $\frac{1}{3}\,\mathrm{infDist}(y_n, P)$ and continuous
   retractions $r : C(Y, P)$ onto nonempty closed subsets $P \subseteq Y$.
2. **Nowhere-dense clopen decompositions and back-and-forth matching**: shrinking clopen
   partitions $(U_n)_{n \in \mathbb{N}}$ of $X \setminus P$ for closed nonempty nowhere dense $P$,
   and greedy back-and-forth bijections $\sigma : \mathbb{N} \simeq \mathbb{N}$ satisfying
   $\mathrm{dist}(f(p_n), q_{\sigma(n)}) \to 0$.
3. **The Knaster–Reichbach homeomorphism extension theorem**: extension of any homeomorphism
   $f : P \simeq_t K$ between closed nowhere dense subsets of nonempty compact Hausdorff
   second-countable (or metrizable) totally disconnected spaces without isolated points to a
   homeomorphism $F : X \simeq_t Y$, with Cantor-space and clopen-subset specializations.
4. **Non-degenerate examples and sharpness**: nontrivial retraction, back-and-forth, and extension
   witnesses on $\mathbb{N} \to \mathrm{Bool}$ and the ternary Cantor set, plus sharpness of
   nowhere density.

All declarations are proved under standard Lean axioms.

## Main declarations

- `TopologicalSpace.exists_disjoint_clopen_cover_compl`,
  `TopologicalSpace.exists_retraction_of_isClosed_totallyDisconnected`,
  `TopologicalSpace.isSubsetRetract_of_isClosed_totallyDisconnected`,
  `TopologicalSpace.exists_retraction_of_isClosed_metrizable_totallyDisconnected`,
  `TopologicalSpace.isSubsetRetract_of_isClosed_metrizable_totallyDisconnected`,
  `TopologicalSpace.exists_retraction_cantor_of_isClosed`,
  `TopologicalSpace.exists_retraction_cantorSet_of_isClosed`
- `TopologicalSpace.exists_clopen_compl_decomposition_of_isNowhereDense`,
  `TopologicalSpace.exists_back_and_forth_equiv`
- `TopologicalSpace.exists_homeomorph_extend_of_isNowhereDense`,
  `TopologicalSpace.exists_homeomorph_extend_of_metrizable_isNowhereDense`,
  `TopologicalSpace.exists_homeomorph_cantor_extend_of_isNowhereDense`,
  `TopologicalSpace.exists_homeomorph_cantorSet_extend_of_isNowhereDense`,
  `TopologicalSpace.exists_homeomorph_clopen_extend`,
  `TopologicalSpace.exists_homeomorph_clopen_cantor_extend_of_subtype`,
  `TopologicalSpace.exists_homeomorph_clopen_cantor_extend`
- `TopologicalSpace.exists_retraction_cantor_witness`,
  `TopologicalSpace.exists_back_and_forth_cantorSet_witness`,
  `TopologicalSpace.exists_homeomorph_cantor_extend_witness`,
  `TopologicalSpace.not_exists_homeomorph_cantor_extend_of_isClopen`

## References

- B. Knaster and M. Reichbach, *Notion d'homogénéité et prolongements des homéomorphies*,
  Fundamenta Mathematicae 40 (1953), 180–193.
- K. Kuratowski, *Topology*, Vol. I, Academic Press / PWN, 1966, §26.II.
* E. Shchepin, V. Valov, *On homogeneity of Cantor cubes*, arXiv:2109.07214 (2021) (source
  licensed under CC0 1.0).
-/

public section

open Filter Function Metric Set Topology

namespace TopologicalSpace

/-! ### 1. Disjoint Clopen Complement Covers and Zero-Dimensional Compact Retractions -/

/-- Countable pairwise disjoint clopen cover of the complement $P^{\mathrm{c}}$ of a nonempty
closed subset $P$ in a compact metric totally disconnected space $Y$ by pieces contained in balls
of radius $\frac{1}{3}\,\mathrm{infDist}(y_n, P)$. -/
theorem exists_disjoint_clopen_cover_compl {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [TotallyDisconnectedSpace Y] {P : Set Y} (hPc : IsClosed P) (hPne : P.Nonempty)
    (hPc_ne : Pᶜ.Nonempty) :
    ∃ (y : ℕ → ↥Pᶜ) (W : ℕ → Set Y),
      (∀ n, IsClopen (W n)) ∧ Pairwise (Disjoint on W) ∧ (⋃ n, W n) = Pᶜ ∧
        ∀ n, W n ⊆ Metric.ball (y n).val (Metric.infDist (y n).val P / 3) := by
  classical
  have hpos (z : ↥Pᶜ) : 0 < Metric.infDist z.val P :=
      (hPc.notMem_iff_infDist_pos hPne).mp z.property
  choose V hVc hzV hVball using fun z : ↥Pᶜ ↦ exists_isClopen_mem_of_isOpen
    Metric.isOpen_ball (Metric.mem_ball_self (by positivity [hpos z]) :
      z.val ∈ Metric.ball z.val (Metric.infDist z.val P / 3))
  have hV_cov : (⋃ z : ↥Pᶜ, V z) = Pᶜ := Subset.antisymm
    (iUnion_subset fun z _ hx ↦ Metric.notMem_of_dist_lt_infDist
      (by linarith [Metric.mem_ball'.mp (hVball z hx), hpos z]))
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hzV ⟨x, hx⟩⟩)
  have : Nonempty ↥Pᶜ := hPc_ne.to_subtype
  obtain ⟨y, hy⟩ := eq_open_union_nat V fun z ↦ (hVc z).isOpen
  rw [hV_cov] at hy
  let W : ℕ → Set Y := fun n ↦ V (y n) \ ⋃ j < n, V (y j)
  refine ⟨y, W, fun n ↦ (hVc (y n)).diff ((finite_lt_nat n).isClopen_biUnion fun j _ ↦ hVc (y j)),
    fun m n hmn ↦ (lt_or_gt_of_ne hmn).elim
      (fun h ↦ disjoint_left.mpr fun _ hm hn ↦ hn.2 (mem_iUnion₂.mpr ⟨m, h, hm.1⟩))
      (fun h ↦ disjoint_left.mpr fun _ hm hn ↦ hm.2 (mem_iUnion₂.mpr ⟨n, h, hn.1⟩)),
    Subset.antisymm
      (iUnion_subset fun n ↦ sdiff_subset.trans (hy ▸ subset_iUnion (fun k ↦ V (y k)) n))
      fun x hx ↦ let hex_n : ∃ n, x ∈ V (y n) := mem_iUnion.mp (hy.symm ▸ hx)
        mem_iUnion.mpr ⟨Nat.find hex_n, Nat.find_spec hex_n, fun hlt ↦
          let ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hlt; Nat.find_min hex_n hj hxj⟩,
    fun n ↦ sdiff_subset.trans (hVball (y n))⟩

private theorem exists_retraction_metric {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [TotallyDisconnectedSpace Y] {P : Set Y} (hPc : IsClosed P) (hPne : P.Nonempty) :
    ∃ r : C(Y, P), ∀ x : P, r x = x := by
  classical
  rcases (Pᶜ).eq_empty_or_nonempty with hPc_empty | hPc_ne
  · have hmem (y : Y) : y ∈ P := by
      by_contra hy; have h' : y ∈ (Pᶜ : Set Y) := hy; rw [hPc_empty] at h'; exact h'
    exact ⟨⟨fun y ↦ ⟨y, hmem y⟩, continuous_id.subtype_mk hmem⟩, fun _ ↦ rfl⟩
  · obtain ⟨y, W, hW_clopen, hW_disj, hW_union, hW_ball⟩ :=
      exists_disjoint_clopen_cover_compl hPc hPne hPc_ne
    choose p hp_mem hp_dist using fun n : ℕ ↦
      hPc.isCompact.exists_infDist_eq_dist hPne (y n).val
    have hex_W {z : Y} (hz : z ∉ P) : ∃ n, z ∈ W n :=
      mem_iUnion.mp (hW_union.symm ▸ (hz : z ∈ Pᶜ))
    let rFun : Y → P := fun z ↦
      if hz : z ∈ P then ⟨z, hz⟩ else ⟨p (Nat.find (hex_W hz)), hp_mem _⟩
    have hr_fix (x : P) : rFun x.val = x := by dsimp only [rFun]; rw [dite_eq_left x.property]
    have hr_on_W {n : ℕ} {z : Y} (hz : z ∈ W n) : rFun z = ⟨p n, hp_mem n⟩ := by
      have hzP : z ∉ P := (hW_union ▸ subset_iUnion W n) hz
      dsimp only [rFun]; rw [dite_eq_right hzP]
      have hfind : Nat.find (hex_W hzP) = n := by
        by_contra hne; exact disjoint_left.mp (hW_disj hne) (Nat.find_spec (hex_W hzP)) hz
      simp [hfind]
    refine ⟨⟨rFun, continuous_iff_continuousAt.mpr fun z ↦ ?_⟩, hr_fix⟩
    by_cases hz : z ∈ P
    · refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / 3, by positivity, fun w hw ↦ ?_⟩
      rw [Subtype.dist_eq, hr_fix ⟨z, hz⟩]
      by_cases hwP : w ∈ P
      · have hrw : (rFun w : Y) = w := by dsimp only [rFun]; rw [dite_eq_left hwP]
        rw [hrw]; exact hw.trans (by linarith)
      · obtain ⟨n, hwn⟩ := hex_W hwP
        rw [hr_on_W hwn]
        have hyw : dist (y n).val w < Metric.infDist (y n).val P / 3 := by
          rw [dist_comm]; exact Metric.mem_ball.mp (hW_ball n hwn)
        have hpy_eq : dist (p n) (y n).val = Metric.infDist (y n).val P := by
          rw [dist_comm, hp_dist n]
        linarith [Metric.infDist_le_dist_of_mem hz (x := (y n).val),
          dist_triangle (y n).val w z, dist_triangle (p n) (y n).val z]
    · obtain ⟨n, hzn⟩ := hex_W hz
      have hconst : ∀ᶠ w in 𝓝 z, rFun w = rFun z := by
        filter_upwards [(hW_clopen n).isOpen.mem_nhds hzn] with w hw
        rw [hr_on_W hw, hr_on_W hzn]
      exact continuousAt_const.congr (hconst.mono fun _ h ↦ h.symm)

/-- **Zero-dimensional compact retraction theorem**: every nonempty closed subset $P$ of a
compact, Hausdorff, second-countable, totally disconnected space $Y$ is a retract of $Y$. -/
theorem exists_retraction_of_isClosed_totallyDisconnected {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [TotallyDisconnectedSpace Y]
    {P : Set Y} (hPc : IsClosed P) (hPne : P.Nonempty) : ∃ r : C(Y, P), ∀ x : P, r x = x := by
  have : MetrizableSpace Y := metrizableSpace_of_t3_secondCountable Y
  let mY : MetricSpace Y := metrizableSpaceMetric Y
  exact @exists_retraction_metric Y mY ‹_› ‹_› P hPc hPne

/-- Subset-retract form of the zero-dimensional compact retraction theorem for compact, Hausdorff,
second-countable, totally disconnected spaces. -/
theorem isSubsetRetract_of_isClosed_totallyDisconnected {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [TotallyDisconnectedSpace Y]
    {P : Set Y} (hPc : IsClosed P) (hPne : P.Nonempty) : IsSubsetRetract P :=
  isSubsetRetract_iff.mpr (exists_retraction_of_isClosed_totallyDisconnected hPc hPne)

/-- Metrizable form of the **zero-dimensional compact retraction theorem**: every nonempty closed
subset $P$ of a compact, metrizable, totally disconnected space $Y$ is a retract of $Y$. -/
theorem exists_retraction_of_isClosed_metrizable_totallyDisconnected {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [TotallyDisconnectedSpace Y]
    {P : Set Y} (hPc : IsClosed P) (hPne : P.Nonempty) : ∃ r : C(Y, P), ∀ x : P, r x = x :=
  exists_retraction_of_isClosed_totallyDisconnected hPc hPne

/-- Metrizable subset-retract form of the zero-dimensional compact retraction theorem. -/
theorem isSubsetRetract_of_isClosed_metrizable_totallyDisconnected {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [TotallyDisconnectedSpace Y]
    {P : Set Y} (hPc : IsClosed P) (hPne : P.Nonempty) : IsSubsetRetract P :=
  isSubsetRetract_iff.mpr (exists_retraction_of_isClosed_metrizable_totallyDisconnected hPc hPne)

/-- Cantor-space specialization of the zero-dimensional compact retraction theorem: every nonempty
closed subset $P$ of $\mathbb{N} \to \mathrm{Bool}$ is a retract of the ambient space. -/
theorem exists_retraction_cantor_of_isClosed {P : Set (ℕ → Bool)} (hPc : IsClosed P)
    (hPne : P.Nonempty) : ∃ r : C(ℕ → Bool, P), ∀ x : P, r x = x :=
  exists_retraction_of_isClosed_totallyDisconnected hPc hPne

private lemma compactSpace_and_totallyDisconnectedSpace_cantorSet :
    CompactSpace cantorSet ∧ TotallyDisconnectedSpace cantorSet :=
  ⟨isCompact_iff_compactSpace.mp isCompact_cantorSet,
    { isTotallyDisconnected_univ := fun _ _ hs _ hx _ hy ↦
        cantorSetHomeomorphNatToBool.injective
          (TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _)
            (hs.image _ cantorSetHomeomorphNatToBool.continuous.continuousOn)
            (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)) }⟩

/-- Ternary Cantor-set specialization of the zero-dimensional compact retraction theorem: every
nonempty closed subset $P$ of the ternary Cantor set is a retract of the ternary Cantor set. -/
theorem exists_retraction_cantorSet_of_isClosed {P : Set cantorSet} (hPc : IsClosed P)
    (hPne : P.Nonempty) : ∃ r : C(cantorSet, P), ∀ x : P, r x = x := by
  obtain ⟨_, _⟩ := compactSpace_and_totallyDisconnectedSpace_cantorSet
  exact exists_retraction_of_isClosed_totallyDisconnected hPc hPne

/-! ### 2. Nowhere-Dense Clopen Decompositions and Back-and-Forth Matching -/

private lemma compl_nonempty_of_isNowhereDense {X : Type*} [TopologicalSpace X] [Nonempty X]
    {P : Set X} (hPc : IsClosed P) (hPnd : IsNowhereDense P) : Pᶜ.Nonempty := by
  by_contra h; rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
  have h1 : interior P = univ := by rw [h, interior_univ]
  rw [hPc.isNowhereDense_iff.mp hPnd] at h1
  exact notMem_empty (Classical.arbitrary X) (h1 ▸ mem_univ _)

private lemma clopen_cover_eventually_small {X : Type*} [MetricSpace X] [CompactSpace X]
    {P : Set X} {y : ℕ → ↥Pᶜ} {W : ℕ → Set X}
    (hW_clopen : ∀ n, IsClopen (W n)) (hW_disj : Pairwise (Disjoint on W))
    (hW_union : (⋃ n, W n) = Pᶜ)
    (hW_ball : ∀ n, W n ⊆ Metric.ball (y n).val (Metric.infDist (y n).val P / 3))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (∀ z ∈ W n, Metric.infDist z P < ε / 2) ∧ Metric.diam (W n) < ε := by
  let Kε : Set X := {x | ε / 2 ≤ Metric.infDist x P}
  have hKε_closed : IsClosed Kε := isClosed_Ici.preimage (Metric.continuous_infDist_pt P)
  have hKε_sub : Kε ⊆ ⋃ n, W n := hW_union ▸ fun x hx hmem ↦ by
    linarith [Metric.infDist_zero_of_mem hmem, mem_ofPred_eq.mp hx]
  obtain ⟨t, ht⟩ := hKε_closed.isCompact.elim_finite_subcover W
    (fun n ↦ (hW_clopen n).isOpen) hKε_sub
  refine ⟨t.sup id + 1, fun n hn ↦ ?_⟩
  have hdisj_K (z : X) (hz : z ∈ W n) : z ∉ Kε := fun hzK ↦ by
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp (ht hzK)
    exact disjoint_left.mp
      (hW_disj (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hj) hn).ne) hzj hz
  refine ⟨fun z hz ↦ not_le.mp (hdisj_K z hz), ?_⟩
  rcases (W n).eq_empty_or_nonempty with hWe | ⟨z, hz⟩
  · simpa [hWe]
  · have hinf_z : Metric.infDist z P < ε / 2 := not_le.mp (hdisj_K z hz)
    have hdz : dist (y n).val z < Metric.infDist (y n).val P / 3 := by
      simpa [dist_comm] using Metric.mem_ball.mp (hW_ball n hz)
    have hdiam_W : Metric.diam (W n) ≤ 2 * (Metric.infDist (y n).val P / 3) :=
      (Metric.diam_mono (hW_ball n) Metric.isBounded_ball).trans
        (Metric.diam_ball (by positivity [Metric.infDist_nonneg (x := (y n).val) (s := P)]))
    linarith [Metric.infDist_le_infDist_add_dist (x := (y n).val) (y := z) (s := P)]

/-- **Knaster–Reichbach clopen decomposition lemma**: for any nonempty closed nowhere dense subset
$P$ of a compact metric totally disconnected space $X$, the complement $P^{\mathrm{c}}$ decomposes
into pairwise disjoint nonempty clopen subsets $(U_n)_{n \in \mathbb{N}}$ with
$\mathrm{diam}(U_n) \to 0$, points $u_n \in U_n$, and points $p_n \in P$ such that
$\mathrm{dist}(u_n, p_n) \to 0$ and $(p_n)$ visits every open ball centered in $P$ infinitely
often. -/
theorem exists_clopen_compl_decomposition_of_isNowhereDense {X : Type*} [MetricSpace X]
    [CompactSpace X] [TotallyDisconnectedSpace X] {P : Set X}
    (hPc : IsClosed P) (hPnd : IsNowhereDense P) (hPne : P.Nonempty) :
    ∃ (U : ℕ → Set X) (u : ℕ → X) (p : ℕ → P),
      (∀ n, IsClopen (U n)) ∧ (∀ n, (U n).Nonempty) ∧ Pairwise (Disjoint on U) ∧
        (⋃ n, U n) = Pᶜ ∧ (∀ n, u n ∈ U n) ∧
        Tendsto (fun n ↦ Metric.diam (U n)) atTop (nhds 0) ∧
        Tendsto (fun n ↦ dist (u n) (p n : X)) atTop (nhds 0) ∧
        (∀ x : P, ∀ ε > 0, {n : ℕ | dist (x : X) (p n : X) < ε}.Infinite) := by
  classical
  have : Nonempty X := hPne.nonempty
  obtain ⟨y, W, hW_clopen, hW_disj, hW_union, hW_ball⟩ :=
    exists_disjoint_clopen_cover_compl hPc hPne (compl_nonempty_of_isNowhereDense hPc hPnd)
  let S : Set ℕ := {n | (W n).Nonempty}
  have hS_inf : S.Infinite := by
    by_contra hfin
    obtain ⟨N, hN⟩ := (Set.not_infinite.mp hfin).bddAbove
    have hPcompl_eq : Pᶜ = ⋃ n ∈ Finset.range (N + 1), W n := hW_union ▸ Subset.antisymm
      (iUnion_subset fun n x hx ↦
        mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le (hN ⟨x, hx⟩)), hx⟩)
      (iUnion₂_subset fun n _ ↦ subset_iUnion W n)
    have hPc_closed : IsClosed Pᶜ :=
      hPcompl_eq ▸ isClosed_biUnion_finset fun n _ ↦ (hW_clopen n).isClosed
    have hP_open : IsOpen P := by simpa using hPc_closed.isOpen_compl
    exact hPne.ne_empty (hP_open.interior_eq ▸ hPc.isNowhereDense_iff.mp hPnd)
  let idx : ℕ → ℕ := Nat.nth (· ∈ S)
  have hidx_inj : Injective idx := (Nat.nth_strictMono hS_inf).injective
  have hidx_ge (k : ℕ) : k ≤ idx k := (Nat.nth_strictMono hS_inf).id_le k
  let U : ℕ → Set X := fun k ↦ W (idx k)
  have hU_clopen (k : ℕ) : IsClopen (U k) := hW_clopen (idx k)
  have hU_ne (k : ℕ) : (U k).Nonempty := Nat.nth_mem_of_infinite hS_inf k
  have hU_disj : Pairwise (Disjoint on U) := fun _ _ hij ↦ hW_disj (hidx_inj.ne hij)
  have hU_union : (⋃ k, U k) = Pᶜ := Subset.antisymm
    (iUnion_subset fun k ↦ hW_union ▸ subset_iUnion W (idx k)) fun x hx ↦ by
      obtain ⟨n, hxn⟩ := mem_iUnion.mp (hW_union.symm ▸ hx)
      have hk : idx (Nat.count (· ∈ S) n) = n := Nat.nth_count ⟨x, hxn⟩
      exact mem_iUnion.mpr ⟨Nat.count (· ∈ S) n, by simpa [U, hk] using hxn⟩
  have hsmall {ε : ℝ} := clopen_cover_eventually_small hW_clopen hW_disj hW_union hW_ball (ε := ε)
  have hdiam_tendsto : Tendsto (fun k ↦ Metric.diam (U k)) atTop (nhds 0) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ let ⟨N, hN⟩ := hsmall hε; ⟨N, fun k hk ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
      exact (hN (idx k) (hk.trans (hidx_ge k))).2⟩
  let u (k : ℕ) : X := (hU_ne k).some
  have hu (k : ℕ) : u k ∈ U k := (hU_ne k).some_mem
  choose p hp using fun k ↦
    let ⟨p, hp, hdp⟩ := hPc.isCompact.exists_infDist_eq_dist hPne (u k)
    (⟨⟨p, hp⟩, hdp⟩ : ∃ p : P, Metric.infDist (u k) P = dist (u k) p.val)
  have hdist_tendsto : Tendsto (fun k ↦ dist (u k) (p k : X)) atTop (nhds 0) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ let ⟨N, hN⟩ := hsmall hε; ⟨N, fun k hk ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, ← hp k]
      exact ((hN (idx k) (hk.trans (hidx_ge k))).1 (u k) (hu k)).trans (half_lt_self hε)⟩
  refine ⟨U, u, p, hU_clopen, hU_ne, hU_disj, hU_union, hu, hdiam_tendsto, hdist_tendsto,
    fun x ε hε ↦ Set.infinite_iff_exists_gt.mpr fun N ↦ ?_⟩
  have hε3 : Iio (ε / 3) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by positivity)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((hdiam_tendsto.eventually hε3).and
    (hdist_tendsto.eventually hε3))
  let M := max (N + 1) M₀
  let O : Set X := Metric.ball (x : X) (ε / 3) \ ⋃ j < M, U j
  have hO_open : IsOpen O :=
    Metric.isOpen_ball.sdiff ((finite_lt_nat M).isClosed_biUnion fun j _ ↦ (hU_clopen j).isClosed)
  have hxO : (x : X) ∈ O := ⟨Metric.mem_ball_self (by positivity), fun hmem ↦ by
    obtain ⟨j, _, hxj⟩ := mem_iUnion₂.mp hmem
    exact (hU_union ▸ mem_iUnion.mpr ⟨j, hxj⟩ : (x : X) ∈ Pᶜ) x.property⟩
  obtain ⟨z, hzO, hzc⟩ :=
    (isClosed_isNowhereDense_iff_compl.mp ⟨hPc, hPnd⟩).2.inter_open_nonempty O hO_open ⟨x.val, hxO⟩
  obtain ⟨k, hzk⟩ := mem_iUnion.mp (hU_union.symm ▸ hzc)
  have hk_ge_M : M ≤ k := le_of_not_gt fun hlt ↦ hzO.2 (mem_iUnion₂.mpr ⟨k, hlt, hzk⟩)
  obtain ⟨hdiam_k, hdist_k⟩ := hM₀ k (le_trans (le_max_right _ _) hk_ge_M)
  have hxz : dist (x : X) z < ε / 3 := by simpa [dist_comm] using Metric.mem_ball.mp hzO.1
  have hzu : dist z (u k) ≤ Metric.diam (U k) :=
    Metric.dist_le_diam_of_mem (hU_clopen k).isClosed.isCompact.isBounded hzk (hu k)
  exact ⟨k, by
    dsimp only [mem_ofPred_eq] at hdiam_k hdist_k ⊢
    linarith [dist_triangle (x : X) z (p k : X), dist_triangle z (u k) (p k : X)], by omega⟩

section BackAndForth

private lemma exists_notMem_fst (S : Finset (ℕ × ℕ)) : ∃ n, n ∉ S.image Prod.fst :=
  Infinite.exists_notMem_finset _

private lemma exists_notMem_snd (S : Finset (ℕ × ℕ)) : ∃ m, m ∉ S.image Prod.snd :=
  Infinite.exists_notMem_finset _

private lemma exists_notMem_dist_lt {Z : Type*} [MetricSpace Z] {seq : ℕ → Z}
    (hdense : ∀ z : Z, ∀ ε > 0, {k : ℕ | dist z (seq k) < ε}.Infinite)
    (F : Finset ℕ) (z : Z) {ε : ℝ} (hε : 0 < ε) : ∃ k, k ∉ F ∧ dist z (seq k) < ε :=
  let ⟨k, hkz, hkF⟩ := ((hdense z ε hε).sdiff F.finite_toSet).nonempty; ⟨k, hkF, hkz⟩

private lemma bijective_of_fresh_and_cov {g : ℕ → ℕ}
    (hfresh : ∀ t, g t ∉ (Finset.range t).image g)
    (hcov : ∀ k, ∀ j < k, j ∈ (Finset.range (2 * k)).image g) : Bijective g := by
  refine ⟨fun a b hab ↦ ?_, fun k ↦ ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hfresh b (hab ▸ Finset.mem_image_of_mem g (Finset.mem_range.mpr hlt))
    · exact hfresh a (hab.symm ▸ Finset.mem_image_of_mem g (Finset.mem_range.mpr hgt))
  · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (hcov (k + 1) k (Nat.lt_succ_self k))
    exact ⟨t, rfl⟩

private structure BackAndForthSetup (X Y : Type*) [MetricSpace X] [MetricSpace Y]
    (P : Set X) (K : Set Y) where
  f : P ≃ₜ K
  p : ℕ → P
  q : ℕ → K
  hp : ∀ x : P, ∀ ε > 0, {n : ℕ | dist x (p n) < ε}.Infinite
  hq : ∀ y : K, ∀ ε > 0, {m : ℕ | dist y (q m) < ε}.Infinite

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {P : Set X} {K : Set Y}

private noncomputable def BackAndForthSetup.choosePair (B : BackAndForthSetup X Y P K)
    (t : ℕ) (S : Finset (ℕ × ℕ)) : ℕ × ℕ := by
  classical
  exact if Even t then
    let n := Nat.find (exists_notMem_fst S)
    (n, Nat.find (exists_notMem_dist_lt B.hq (S.image Prod.snd) (B.f (B.p n))
      (by positivity : (0 : ℝ) < 1 / ((t / 2 : ℕ) + 1))))
  else
    let m := Nat.find (exists_notMem_snd S)
    (Nat.find (exists_notMem_dist_lt B.hp (S.image Prod.fst) (B.f.symm (B.q m))
      (by positivity : (0 : ℝ) < 1 / ((t / 2 : ℕ) + 1))), m)

private noncomputable def BackAndForthSetup.history (B : BackAndForthSetup X Y P K) :
    ℕ → Finset (ℕ × ℕ)
  | 0 => ∅
  | t + 1 => insert (B.choosePair t (B.history t)) (B.history t)

private noncomputable def BackAndForthSetup.pair (B : BackAndForthSetup X Y P K) (t : ℕ) :
    ℕ × ℕ := B.choosePair t (B.history t)

private lemma BackAndForthSetup.history_eq_image (B : BackAndForthSetup X Y P K) (t : ℕ) :
    B.history t = (Finset.range t).image B.pair := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    change insert (B.pair t) (B.history t) = _
    rw [ih, Finset.range_add_one, Finset.image_insert]

private lemma BackAndForthSetup.pair_bijective (B : BackAndForthSetup X Y P K) :
    Bijective (fun t ↦ (B.pair t).1) ∧ Bijective (fun t ↦ (B.pair t).2) := by
  classical
  have hS_succ (t : ℕ) : B.history (t + 1) = insert (B.pair t) (B.history t) := rfl
  have hS_mono : Monotone B.history := fun a b hab ↦ by
    rw [B.history_eq_image a, B.history_eq_image b]
    exact Finset.image_subset_image (Finset.range_mono hab)
  have hfst_img (t : ℕ) :
      (B.history t).image Prod.fst = (Finset.range t).image (fun s ↦ (B.pair s).1) := by
    rw [B.history_eq_image, Finset.image_image]; rfl
  have hsnd_img (t : ℕ) :
      (B.history t).image Prod.snd = (Finset.range t).image (fun s ↦ (B.pair s).2) := by
    rw [B.history_eq_image, Finset.image_image]; rfl
  have hcov1 (k : ℕ) : ∀ j < k, j ∈ (B.history (2 * k)).image Prod.fst := by
    induction k with
    | zero => intro _ hj; omega
    | succ k ih =>
      intro j hj
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact Finset.image_subset_image (hS_mono (by omega)) (ih j hlt)
      · by_cases hmem : j ∈ (B.history (2 * j)).image Prod.fst
        · exact Finset.image_subset_image (hS_mono (by omega)) hmem
        · have hmin : Nat.find (exists_notMem_fst (B.history (2 * j))) = j :=
            le_antisymm (Nat.find_le hmem) (le_of_not_gt fun hlt ↦
              (Nat.find_spec (exists_notMem_fst (B.history (2 * j)))) (ih _ hlt))
          have hpeq : (B.pair (2 * j)).1 = j := by
            dsimp only [BackAndForthSetup.pair, BackAndForthSetup.choosePair]
            rw [ite_eq_left (even_two_mul j)]; exact hmin
          exact Finset.image_subset_image (hS_mono (by omega)) (hS_succ (2 * j) ▸
            Finset.mem_image.mpr ⟨B.pair (2 * j), Finset.mem_insert_self _ _, hpeq⟩)
  have hcov2 (k : ℕ) : ∀ j < k, j ∈ (B.history (2 * k)).image Prod.snd := by
    induction k with
    | zero => intro _ hj; omega
    | succ k ih =>
      intro j hj
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact Finset.image_subset_image (hS_mono (by omega)) (ih j hlt)
      · by_cases hmem : j ∈ (B.history (2 * j + 1)).image Prod.snd
        · exact Finset.image_subset_image (hS_mono (by omega)) hmem
        · have hmin : Nat.find (exists_notMem_snd (B.history (2 * j + 1))) = j :=
            le_antisymm (Nat.find_le hmem) (le_of_not_gt fun hlt ↦
              (Nat.find_spec (exists_notMem_snd (B.history (2 * j + 1))))
                (Finset.image_subset_image (hS_mono (Nat.le_succ _)) (ih _ hlt)))
          have hpeq : (B.pair (2 * j + 1)).2 = j := by
            dsimp only [BackAndForthSetup.pair, BackAndForthSetup.choosePair]
            rw [ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one j))]; exact hmin
          have hmem2 : j ∈ (B.history (2 * j + 2)).image Prod.snd := hS_succ (2 * j + 1) ▸
            Finset.mem_image.mpr ⟨B.pair (2 * j + 1), Finset.mem_insert_self _ _, hpeq⟩
          simpa [Nat.mul_add] using hmem2
  refine ⟨bijective_of_fresh_and_cov (fun t ↦ ?_) (fun k j hj ↦ hfst_img (2 * k) ▸ hcov1 k j hj),
    bijective_of_fresh_and_cov (fun t ↦ ?_) (fun k j hj ↦ hsnd_img (2 * k) ▸ hcov2 k j hj)⟩
  · rw [← hfst_img]; dsimp only [BackAndForthSetup.pair, BackAndForthSetup.choosePair]
    split_ifs
    · exact Nat.find_spec (exists_notMem_fst (B.history t))
    · exact (Nat.find_spec (exists_notMem_dist_lt B.hp ((B.history t).image Prod.fst)
        (B.f.symm (B.q (Nat.find (exists_notMem_snd (B.history t)))))
        (by positivity : (0 : ℝ) < 1 / ((t / 2 : ℕ) + 1)))).1
  · rw [← hsnd_img]; dsimp only [BackAndForthSetup.pair, BackAndForthSetup.choosePair]
    split_ifs
    · exact (Nat.find_spec (exists_notMem_dist_lt B.hq ((B.history t).image Prod.snd)
        (B.f (B.p (Nat.find (exists_notMem_fst (B.history t)))))
        (by positivity : (0 : ℝ) < 1 / ((t / 2 : ℕ) + 1)))).1
    · exact Nat.find_spec (exists_notMem_snd (B.history t))

end BackAndForth

/-- **Back-and-forth matching proposition**: for any homeomorphism $f : P \simeq_t K$ with $P$
compact and sequences $(p_n)$ in $P$ and $(q_m)$ in $K$ visiting every open ball infinitely often,
there exists a bijection $\sigma : \mathbb{N} \simeq \mathbb{N}$ such that
$\mathrm{dist}(f(p_n), q_{\sigma(n)}) \to 0$ as $n \to \infty$. -/
theorem exists_back_and_forth_equiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {P : Set X} {K : Set Y} (hPcomp : CompactSpace P) (f : P ≃ₜ K) (p : ℕ → P) (q : ℕ → K)
    (hp_dense : ∀ x : P, ∀ ε > 0, {n : ℕ | dist (x : X) (p n : X) < ε}.Infinite)
    (hq_dense : ∀ y : K, ∀ ε > 0, {m : ℕ | dist (y : Y) (q m : Y) < ε}.Infinite) :
    ∃ σ : ℕ ≃ ℕ, Tendsto (fun n ↦ dist ((f (p n) : K) : Y) (q (σ n) : Y)) atTop (nhds 0) := by
  classical
  let B : BackAndForthSetup X Y P K := ⟨f, p, q, hp_dense, hq_dense⟩
  obtain ⟨hbij₁, hbij₂⟩ := B.pair_bijective
  let e₁ : ℕ ≃ ℕ := Equiv.ofBijective (fun t ↦ (B.pair t).1) hbij₁
  let e₂ : ℕ ≃ ℕ := Equiv.ofBijective (fun t ↦ (B.pair t).2) hbij₂
  let σ : ℕ ≃ ℕ := e₁.symm.trans e₂
  have hσ_spec (t : ℕ) : σ (B.pair t).1 = (B.pair t).2 := by
    change e₂ (e₁.symm (e₁ t)) = e₂ t; rw [e₁.symm_apply_apply]
  have hpair_even {t : ℕ} (ht : Even t) :
      dist ((f (p (B.pair t).1) : K) : Y) (q (B.pair t).2 : Y) < 1 / ((t / 2 : ℕ) + 1 : ℝ) := by
    change dist (B.f (B.p (B.pair t).1)) (B.q (B.pair t).2) < _
    dsimp only [BackAndForthSetup.pair, BackAndForthSetup.choosePair]; rw [ite_eq_left ht]
    exact (Nat.find_spec (exists_notMem_dist_lt B.hq ((B.history t).image Prod.snd)
      (B.f (B.p (Nat.find (exists_notMem_fst (B.history t)))))
      (by positivity : (0 : ℝ) < 1 / ((t / 2 : ℕ) + 1)))).2
  have hpair_odd {t : ℕ} (ht : ¬ Even t) :
      dist ((f.symm (q (B.pair t).2) : P) : X) (p (B.pair t).1 : X) <
        1 / ((t / 2 : ℕ) + 1 : ℝ) := by
    change dist (B.f.symm (B.q (B.pair t).2)) (B.p (B.pair t).1) < _
    dsimp only [BackAndForthSetup.pair, BackAndForthSetup.choosePair]; rw [ite_eq_right ht]
    exact (Nat.find_spec (exists_notMem_dist_lt B.hp ((B.history t).image Prod.fst)
      (B.f.symm (B.q (Nat.find (exists_notMem_snd (B.history t)))))
      (by positivity : (0 : ℝ) < 1 / ((t / 2 : ℕ) + 1)))).2
  have hf_uc : UniformContinuous (fun x : P ↦ (f x : Y)) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtypeVal.comp f.continuous)
  refine ⟨σ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hf_uc ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (lt_min hε hδ)
  let init := (Finset.range (2 * K₀)).image (fun t ↦ (B.pair t).1)
  refine ⟨init.sup id + 1, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  let t := e₁.symm n
  have ht_fst : (B.pair t).1 = n := e₁.apply_symm_apply n
  have ht_snd : (B.pair t).2 = σ n := by rw [← ht_fst, hσ_spec]
  have ht_ge : 2 * K₀ ≤ t := le_of_not_gt fun hlt ↦ Nat.not_lt.mpr
    (Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr hlt, ht_fst⟩)) hn
  have hk_le : K₀ ≤ t / 2 := by omega
  have hbound : (1 : ℝ) / ((t / 2 : ℕ) + 1 : ℝ) < min ε δ :=
    (by gcongr : (1 : ℝ) / ((t / 2 : ℕ) + 1 : ℝ) ≤ 1 / ((K₀ : ℝ) + 1)).trans_lt hK₀
  by_cases ht : Even t
  · have hlt := hpair_even ht; rw [ht_fst, ht_snd] at hlt
    exact hlt.trans (hbound.trans_le (min_le_left _ _))
  · have hlt := hpair_odd ht; rw [ht_fst, ht_snd] at hlt
    have hdist_sub : dist (p n) (f.symm (q (σ n))) < δ := by
      rw [Subtype.dist_eq, dist_comm]; exact hlt.trans (hbound.trans_le (min_le_right _ _))
    simpa [f.apply_symm_apply] using hδ_uc hdist_sub

/-! ### 3. The Knaster–Reichbach Homeomorphism Extension Theorem -/

private lemma not_isOpen_singleton_of_isOpen {X : Type*} [TopologicalSpace X]
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X)) {U : Set X} (hUo : IsOpen U) (x : U) :
    ¬ IsOpen ({x} : Set U) := fun hx ↦
  hX x.val (image_singleton (f := Subtype.val) (a := x) ▸
    hUo.isOpenEmbedding_subtypeVal.isOpenMap _ hx)

private lemma continuous_glued_extension {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] {P : Set X} {K : Set Y} {f : P ≃ₜ K}
    {U : ℕ → Set X} {V : ℕ → Set Y} {u : ℕ → X} {v : ℕ → Y} {p : ℕ → P} {q : ℕ → K}
    {σ : ℕ ≃ ℕ} {h : ∀ n, U n ≃ₜ V (σ n)} {F : X → Y}
    (hU_clopen : ∀ n, IsClopen (U n)) (hU_sub_compl : ∀ n, U n ⊆ Pᶜ)
    (hex_U : ∀ {x : X}, x ∉ P → ∃ n, x ∈ U n)
    (hu : ∀ n, u n ∈ U n) (hU_diam : Tendsto (fun n ↦ Metric.diam (U n)) atTop (nhds 0))
    (hup_dist : Tendsto (fun n ↦ dist (u n) (p n : X)) atTop (nhds 0))
    (hV_clopen : ∀ m, IsClopen (V m))
    (hv : ∀ m, v m ∈ V m) (hV_diam : Tendsto (fun m ↦ Metric.diam (V m)) atTop (nhds 0))
    (hvq_dist : Tendsto (fun m ↦ dist (v m) (q m : Y)) atTop (nhds 0))
    (hσ_tendsto : Tendsto (fun n ↦ dist ((f (p n) : K) : Y) (q (σ n) : Y)) atTop (nhds 0))
    (hF_P : ∀ {x : X} (hx : x ∈ P), F x = (f ⟨x, hx⟩ : Y))
    (hF_U : ∀ {n : ℕ} {x : X} (hx : x ∈ U n), F x = (h n ⟨x, hx⟩ : Y)) :
    Continuous F := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ P
  · refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp
      ((continuous_subtypeVal.comp f.continuous).continuousAt (x := ⟨x, hx⟩))
      (ε / 4) (by positivity)
    have hσ_top : Tendsto (σ : ℕ → ℕ) atTop atTop :=
      σ.injective.tendsto_cofinite.mono_left Nat.cofinite_eq_atTop.symm.le |>.mono_right
        Nat.cofinite_eq_atTop.le
    have hε4 : Iio (ε / 4) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by positivity)
    have hδ3 : Iio (δ / 3) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (((hV_diam.comp hσ_top).eventually hε4).and
      (((hvq_dist.comp hσ_top).eventually hε4).and ((hσ_tendsto.eventually hε4).and
        ((hup_dist.eventually hδ3).and (hU_diam.eventually hδ3)))))
    let O : Set X := Metric.ball x (δ / 3) \ ⋃ k < N, U k
    have hO_open : IsOpen O := Metric.isOpen_ball.sdiff
      ((finite_lt_nat N).isClosed_biUnion fun k _ ↦ (hU_clopen k).isClosed)
    have hxO : x ∈ O := ⟨Metric.mem_ball_self (by positivity), fun hmem ↦ by
      obtain ⟨k, _, hxk⟩ := mem_iUnion₂.mp hmem; exact hU_sub_compl k hxk hx⟩
    obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp hO_open x hxO
    refine ⟨η, hη, fun z hz ↦ ?_⟩
    have hzO : z ∈ O := hη_sub hz
    rw [hF_P hx]
    by_cases hzP : z ∈ P
    · rw [hF_P hzP]
      exact (hδ_lt ((Metric.mem_ball.mp hzO.1).trans (by linarith))).trans (by linarith)
    · obtain ⟨n, hzn⟩ := hex_U hzP
      have hn_ge : N ≤ n := le_of_not_gt fun hlt ↦ hzO.2 (mem_iUnion₂.mpr ⟨n, hlt, hzn⟩)
      obtain ⟨h1, h2, h3, h4, h5⟩ := hN n hn_ge
      dsimp only [mem_ofPred_eq, comp_apply] at h1 h2 h3 h4 h5
      have hzu : dist z (u n) ≤ Metric.diam (U n) :=
        Metric.dist_le_diam_of_mem (hU_clopen n).isClosed.isCompact.isBounded hzn (hu n)
      have hpx : dist (p n) ⟨x, hx⟩ < δ := by
        rw [Subtype.dist_eq]
        linarith [dist_triangle (p n : X) (u n) z, dist_triangle (p n : X) z x,
          dist_comm (p n : X) (u n), dist_comm (u n) z, Metric.mem_ball.mp hzO.1]
      have hfpx : dist ((f (p n) : K) : Y) (f ⟨x, hx⟩ : Y) < ε / 4 := hδ_lt hpx
      rw [hF_U hzn]
      have hFv : dist (h n ⟨z, hzn⟩ : Y) (v (σ n)) ≤ Metric.diam (V (σ n)) :=
        Metric.dist_le_diam_of_mem (hV_clopen (σ n)).isClosed.isCompact.isBounded
          (h n ⟨z, hzn⟩).property (hv (σ n))
      linarith [dist_triangle (h n ⟨z, hzn⟩ : Y) (v (σ n)) (f ⟨x, hx⟩ : Y),
        dist_triangle (v (σ n)) (q (σ n) : Y) (f ⟨x, hx⟩ : Y),
        dist_triangle (q (σ n) : Y) ((f (p n) : K) : Y) (f ⟨x, hx⟩ : Y),
        dist_comm (q (σ n) : Y) ((f (p n) : K) : Y)]
  · obtain ⟨n, hxn⟩ := hex_U hx
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp
      ((continuous_subtypeVal.comp (h n).continuous).continuousAt (x := ⟨x, hxn⟩)) ε hε
    obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp (hU_clopen n).isOpen x hxn
    refine ⟨min δ η, lt_min hδ hη, fun z hz ↦ ?_⟩
    have hzU : z ∈ U n := hη_sub (hz.trans_le (min_le_right _ _))
    rw [hF_U hzU, hF_U hxn]; exact hδ_lt (hz.trans_le (min_le_left _ _))

private theorem exists_homeomorph_extend_metric {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [TotallyDisconnectedSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y]
    [TotallyDisconnectedSpace Y] [Nonempty Y]
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X)) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    {P : Set X} {K : Set Y} (hPc : IsClosed P) (hPnd : IsNowhereDense P)
    (hKc : IsClosed K) (hKnd : IsNowhereDense K) (f : P ≃ₜ K) :
    ∃ F : X ≃ₜ Y, ∀ x : P, F x.val = (f x).val := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · obtain ⟨eX⟩ := nonempty_homeomorph_nat_bool_of_no_isolated X hX
    obtain ⟨eY⟩ := nonempty_homeomorph_nat_bool_of_no_isolated Y hY
    exact ⟨eX.trans eY.symm, fun x ↦ False.elim x.property⟩
  · have hKne : K.Nonempty := ⟨(f ⟨hPne.some, hPne.some_mem⟩).val, (f _).property⟩
    obtain ⟨U, u, p, hU_clopen, hU_ne, hU_disj, hU_union, hu, hU_diam, hup_dist, hp_dense⟩ :=
      exists_clopen_compl_decomposition_of_isNowhereDense hPc hPnd hPne
    obtain ⟨V, v, q, hV_clopen, hV_ne, hV_disj, hV_union, hv, hV_diam, hvq_dist, hq_dense⟩ :=
      exists_clopen_compl_decomposition_of_isNowhereDense hKc hKnd hKne
    obtain ⟨σ, hσ_tendsto⟩ := exists_back_and_forth_equiv
      (isCompact_iff_compactSpace.mp hPc.isCompact) f p q hp_dense hq_dense
    let h (n : ℕ) : U n ≃ₜ V (σ n) := by
      have : CompactSpace (U n) := isCompact_iff_compactSpace.mp (hU_clopen n).isClosed.isCompact
      have : Nonempty (U n) := (hU_ne n).to_subtype
      have : CompactSpace (V (σ n)) :=
        isCompact_iff_compactSpace.mp (hV_clopen (σ n)).isClosed.isCompact
      have : Nonempty (V (σ n)) := (hV_ne (σ n)).to_subtype
      exact (nonempty_homeomorph_nat_bool_of_no_isolated (U n)
        (not_isOpen_singleton_of_isOpen hX (hU_clopen n).isOpen)).some.trans
        (nonempty_homeomorph_nat_bool_of_no_isolated (V (σ n))
          (not_isOpen_singleton_of_isOpen hY (hV_clopen (σ n)).isOpen)).some.symm
    have hU_sub_compl (n : ℕ) : U n ⊆ Pᶜ := hU_union ▸ subset_iUnion U n
    have hV_sub_compl (m : ℕ) : V m ⊆ Kᶜ := hV_union ▸ subset_iUnion V m
    have hex_U {x : X} (hx : x ∉ P) : ∃ n, x ∈ U n :=
      mem_iUnion.mp (hU_union.symm ▸ (hx : x ∈ Pᶜ))
    let F : X → Y := fun x ↦
      if hx : x ∈ P then (f ⟨x, hx⟩ : Y)
      else (h (Nat.find (hex_U hx)) ⟨x, Nat.find_spec (hex_U hx)⟩ : Y)
    have hF_P {x : X} (hx : x ∈ P) : F x = (f ⟨x, hx⟩ : Y) := by
      dsimp only [F]; rw [dite_eq_left hx]
    have hF_U {n : ℕ} {x : X} (hx : x ∈ U n) : F x = (h n ⟨x, hx⟩ : Y) := by
      have hxP : x ∉ P := hU_sub_compl n hx
      dsimp only [F]; rw [dite_eq_right hxP]
      have hfind : Nat.find (hex_U hxP) = n := by
        by_contra hne; exact disjoint_left.mp (hU_disj hne) (Nat.find_spec (hex_U hxP)) hx
      have heq_apply {n₁ n₂ : ℕ} (hn : n₁ = n₂) (hx₁ : x ∈ U n₁) (hx₂ : x ∈ U n₂) :
          (h n₁ ⟨x, hx₁⟩ : Y) = (h n₂ ⟨x, hx₂⟩ : Y) := by subst hn; rfl
      exact heq_apply hfind _ hx
    have hF_inj : Injective F := fun x₁ x₂ hxeq ↦ by
      by_cases h₁ : x₁ ∈ P <;> by_cases h₂ : x₂ ∈ P
      · rw [hF_P h₁, hF_P h₂] at hxeq
        exact congrArg Subtype.val (f.injective (Subtype.ext hxeq))
      · obtain ⟨n₂, hx₂⟩ := hex_U h₂; rw [hF_P h₁, hF_U hx₂] at hxeq
        exact False.elim ((hV_sub_compl (σ n₂) (h n₂ ⟨x₂, hx₂⟩).property) (hxeq ▸
            (f ⟨x₁, h₁⟩).property))
      · obtain ⟨n₁, hx₁⟩ := hex_U h₁; rw [hF_U hx₁, hF_P h₂] at hxeq
        exact False.elim ((hV_sub_compl (σ n₁) (h n₁ ⟨x₁, hx₁⟩).property) (hxeq.symm ▸
            (f ⟨x₂, h₂⟩).property))
      · obtain ⟨n₁, hx₁⟩ := hex_U h₁; obtain ⟨n₂, hx₂⟩ := hex_U h₂
        rw [hF_U hx₁, hF_U hx₂] at hxeq
        have hn_eq : n₁ = n₂ := by
          by_contra hne
          exact disjoint_left.mp (hV_disj (σ.injective.ne hne))
            (h n₁ ⟨x₁, hx₁⟩).property (hxeq ▸ (h n₂ ⟨x₂, hx₂⟩).property)
        subst hn_eq; exact congrArg Subtype.val ((h n₁).injective (Subtype.ext hxeq))
    have hF_surj : Surjective F := fun y ↦ by
      by_cases hy : y ∈ K
      · let x := f.symm ⟨y, hy⟩; exact ⟨x.val, by rw [hF_P x.property]; simp [x]⟩
      · have hy' : y ∈ Kᶜ := hy
        obtain ⟨m, hym⟩ := mem_iUnion.mp (hV_union.symm ▸ hy')
        let x := (h (σ.symm m)).symm ⟨y, by simpa using hym⟩
        exact ⟨x.val, by rw [hF_U x.property]; simp [x]⟩
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hF_inj, hF_surj⟩)
      (continuous_glued_extension hU_clopen hU_sub_compl hex_U hu hU_diam hup_dist
        hV_clopen hv hV_diam hvq_dist hσ_tendsto hF_P hF_U), fun x ↦ hF_P x.property⟩

/-- **Knaster–Reichbach Homeomorphism Extension Theorem (1953)**: any homeomorphism
$f : P \simeq_t K$ between closed nowhere dense subsets of nonempty, compact, Hausdorff,
second-countable, totally disconnected spaces $X$ and $Y$ without isolated points extends to a
homeomorphism $F : X \simeq_t Y$. -/
theorem exists_homeomorph_extend_of_isNowhereDense {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [TotallyDisconnectedSpace X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [TotallyDisconnectedSpace Y] [Nonempty Y]
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X)) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    {P : Set X} {K : Set Y} (hPc : IsClosed P) (hPnd : IsNowhereDense P)
    (hKc : IsClosed K) (hKnd : IsNowhereDense K) (f : P ≃ₜ K) :
    ∃ F : X ≃ₜ Y, ∀ x : P, F x.val = (f x).val := by
  have : MetrizableSpace X := metrizableSpace_of_t3_secondCountable X
  have : MetrizableSpace Y := metrizableSpace_of_t3_secondCountable Y
  let mX : MetricSpace X := metrizableSpaceMetric X
  let mY : MetricSpace Y := metrizableSpaceMetric Y
  exact @exists_homeomorph_extend_metric X Y mX ‹_› ‹_› ‹_› mY ‹_› ‹_› ‹_› hX hY P K
    hPc hPnd hKc hKnd f

/-- Metrizable form of the **Knaster–Reichbach Homeomorphism Extension Theorem (1953)**: any
homeomorphism $f : P \simeq_t K$ between closed nowhere dense subsets of nonempty, compact,
metrizable, totally disconnected spaces $X$ and $Y$ without isolated points extends to a
homeomorphism $F : X \simeq_t Y$. -/
theorem exists_homeomorph_extend_of_metrizable_isNowhereDense {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [TotallyDisconnectedSpace X]
    [Nonempty X] [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
    [TotallyDisconnectedSpace Y] [Nonempty Y]
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X)) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    {P : Set X} {K : Set Y} (hPc : IsClosed P) (hPnd : IsNowhereDense P)
    (hKc : IsClosed K) (hKnd : IsNowhereDense K) (f : P ≃ₜ K) :
    ∃ F : X ≃ₜ Y, ∀ x : P, F x.val = (f x).val :=
  exists_homeomorph_extend_of_isNowhereDense hX hY hPc hPnd hKc hKnd f

/-- Cantor-space specialization of the **Knaster–Reichbach Homeomorphism Extension Theorem**: any
homeomorphism $f : P \simeq_t K$ between closed nowhere dense subsets of
$\mathbb{N} \to \mathrm{Bool}$ extends to a self-homeomorphism of the ambient space. -/
theorem exists_homeomorph_cantor_extend_of_isNowhereDense
    {P K : Set (ℕ → Bool)} (hPc : IsClosed P) (hPnd : IsNowhereDense P)
    (hKc : IsClosed K) (hKnd : IsNowhereDense K) (f : P ≃ₜ K) :
    ∃ F : (ℕ → Bool) ≃ₜ (ℕ → Bool), ∀ x : P, F x.val = (f x).val :=
  exists_homeomorph_extend_of_isNowhereDense
    not_isOpen_singleton_nat_bool not_isOpen_singleton_nat_bool hPc hPnd hKc hKnd f

/-- Ternary Cantor-set specialization of the **Knaster–Reichbach Homeomorphism Extension
Theorem**: any homeomorphism $f : P \simeq_t K$ between closed nowhere dense subsets of the
ternary Cantor set extends to a self-homeomorphism of the ternary Cantor set. -/
theorem exists_homeomorph_cantorSet_extend_of_isNowhereDense
    {P K : Set cantorSet} (hPc : IsClosed P) (hPnd : IsNowhereDense P)
    (hKc : IsClosed K) (hKnd : IsNowhereDense K) (f : P ≃ₜ K) :
    ∃ F : cantorSet ≃ₜ cantorSet, ∀ x : P, F x.val = (f x).val := by
  obtain ⟨_, _⟩ := compactSpace_and_totallyDisconnectedSpace_cantorSet
  have : Nonempty cantorSet := ⟨⟨0, zero_mem_cantorSet⟩⟩
  exact exists_homeomorph_extend_of_isNowhereDense
    not_isOpen_singleton_cantorSet not_isOpen_singleton_cantorSet hPc hPnd hKc hKnd f

private def preimageValHomeomorph {X : Type*} [TopologicalSpace X] {U P : Set X}
    (hPU : P ⊆ U) : ↥((Subtype.val : U → X) ⁻¹' P) ≃ₜ ↥P where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, hPU x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

private lemma isNowhereDense_preimage_val_of_isClopen {X : Type*} [TopologicalSpace X]
    {U P : Set X} (hU : IsClopen U) (hPc : IsClosed P) (hPnd : IsNowhereDense P) :
    IsNowhereDense ((Subtype.val : U → X) ⁻¹' P) := by
  rw [(hPc.preimage continuous_subtypeVal).isNowhereDense_iff]
  ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
  have hx_int : x.val ∈ interior P := interior_maximal
    (by rintro _ ⟨y, hy, rfl⟩; exact interior_subset (s := (Subtype.val : U → X) ⁻¹' P) hy)
    (hU.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩
  rw [hPc.isNowhereDense_iff.mp hPnd] at hx_int; exact hx_int

/-- Nonempty clopen-subset specialization of the Knaster–Reichbach theorem for ambient closed
nowhere dense subsets $P \subseteq U \subseteq X$ and $K \subseteq V \subseteq Y$. -/
theorem exists_homeomorph_clopen_extend {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [TotallyDisconnectedSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [TotallyDisconnectedSpace Y]
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X)) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    {U P : Set X} {V K : Set Y} (hU : IsClopen U) (hUne : U.Nonempty)
    (hV : IsClopen V) (hVne : V.Nonempty) (hPU : P ⊆ U) (hKV : K ⊆ V)
    (hPc : IsClosed P) (hPnd : IsNowhereDense P)
    (hKc : IsClosed K) (hKnd : IsNowhereDense K) (f : P ≃ₜ K) :
    ∃ F : U ≃ₜ V, ∀ x : P, (F ⟨x.val, hPU x.property⟩ : Y) = (f x).val := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU.isClosed.isCompact
  have : Nonempty U := hUne.to_subtype
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV.isClosed.isCompact
  have : Nonempty V := hVne.to_subtype
  let eP := preimageValHomeomorph hPU
  let eK := preimageValHomeomorph hKV
  obtain ⟨F, hF⟩ := exists_homeomorph_extend_of_isNowhereDense
    (not_isOpen_singleton_of_isOpen hX hU.isOpen) (not_isOpen_singleton_of_isOpen hY hV.isOpen)
    (hPc.preimage continuous_subtypeVal) (isNowhereDense_preimage_val_of_isClopen hU hPc hPnd)
    (hKc.preimage continuous_subtypeVal) (isNowhereDense_preimage_val_of_isClopen hV hKc hKnd)
    ((eP.trans f).trans eK.symm)
  exact ⟨F, fun x ↦ congrArg (fun z : V ↦ (z : Y)) (hF (eP.symm x))⟩

/-- Nonempty clopen-subset specialization of the Knaster–Reichbach theorem on
$\mathbb{N} \to \mathrm{Bool}$ for subsets $P \subseteq U$ and $K \subseteq V$ closed and nowhere
dense in the subspaces $U$ and $V$. -/
theorem exists_homeomorph_clopen_cantor_extend_of_subtype
    {U V : Set (ℕ → Bool)} (hU : IsClopen U) (hUne : U.Nonempty)
    (hV : IsClopen V) (hVne : V.Nonempty)
    {P : Set U} {K : Set V} (hPc : IsClosed P) (hPnd : IsNowhereDense P)
    (hKc : IsClosed K) (hKnd : IsNowhereDense K) (f : P ≃ₜ K) :
    ∃ F : U ≃ₜ V, ∀ x : P, F x.val = (f x).val := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU.isClosed.isCompact
  have : Nonempty U := hUne.to_subtype
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV.isClosed.isCompact
  have : Nonempty V := hVne.to_subtype
  exact exists_homeomorph_extend_of_isNowhereDense
    (not_isOpen_singleton_of_isOpen not_isOpen_singleton_nat_bool hU.isOpen)
    (not_isOpen_singleton_of_isOpen not_isOpen_singleton_nat_bool hV.isOpen)
    hPc hPnd hKc hKnd f

/-- Nonempty clopen-subset specialization of the Knaster–Reichbach theorem on
$\mathbb{N} \to \mathrm{Bool}$ for ambient closed nowhere dense subsets $P \subseteq U$ and
$K \subseteq V$. -/
theorem exists_homeomorph_clopen_cantor_extend
    {U V P K : Set (ℕ → Bool)} (hU : IsClopen U) (hUne : U.Nonempty)
    (hV : IsClopen V) (hVne : V.Nonempty) (hPU : P ⊆ U) (hKV : K ⊆ V)
    (hPc : IsClosed P) (hPnd : IsNowhereDense P)
    (hKc : IsClosed K) (hKnd : IsNowhereDense K) (f : P ≃ₜ K) :
    ∃ F : U ≃ₜ V, ∀ x : P, (F ⟨x.val, hPU x.property⟩ : ℕ → Bool) = (f x).val :=
  exists_homeomorph_clopen_extend
    not_isOpen_singleton_nat_bool not_isOpen_singleton_nat_bool
    hU hUne hV hVne hPU hKV hPc hPnd hKc hKnd f

/-! ### 4. Non-Degenerate Examples and Sharpness of Nowhere Density -/

private lemma isClosed_isNowhereDense_nontrivial_even_cylinder :
    let P : Set (ℕ → Bool) := {x | ∀ n, x (2 * n) = false}
    IsClosed P ∧ IsNowhereDense P ∧ Nontrivial P := by
  classical
  let P : Set (ℕ → Bool) := {x | ∀ n, x (2 * n) = false}
  have hPc : IsClosed P := by
    convert isClosed_iInter fun n ↦ (isClosed_singleton (x := false)).preimage
      (continuous_apply (2 * n) : Continuous fun p : ℕ → Bool ↦ p (2 * n))
    ext; simp [P]
  have hPnt : Nontrivial P :=
    ⟨⟨fun _ ↦ false, fun _ ↦ rfl⟩,
      ⟨Function.update (fun _ ↦ false) 1 true, fun _ ↦ Function.update_of_ne (by omega) _ _⟩,
      fun h ↦ by have := congrFun (congrArg Subtype.val h) 1; simp at this⟩
  refine ⟨hPc, hPc.isNowhereDense_iff.mpr ?_, hPnt⟩
  ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp isOpen_interior x hx
  let m := I.sup id + 1
  have hm_notMem : 2 * m ∉ I := fun hm ↦ by
    have hle : 2 * m ≤ I.sup id := Finset.le_sup (f := id) hm; omega
  have hy_int : Function.update x (2 * m) true ∈ interior P := hIu fun i hi ↦ by
    have hne : i ≠ 2 * m := fun h ↦ hm_notMem (h ▸ hi)
    simpa [Function.update_of_ne hne] using (hu i hi).2
  have hfalse : Function.update x (2 * m) true (2 * m) = false := interior_subset hy_int m
  simp at hfalse

/-- Non-degenerate retraction witness on $\mathbb{N} \to \mathrm{Bool}$: the cylinder $P$ fixing
all even coordinates to $\mathrm{false}$ is closed, nowhere dense, nontrivial (uncountable), and
has nonempty complement, yet admits a continuous retraction
$r : C(\mathbb{N} \to \mathrm{Bool}, P)$ fixing $P$. -/
theorem exists_retraction_cantor_witness :
    let P : Set (ℕ → Bool) := {x | ∀ n, x (2 * n) = false}
    IsClosed P ∧ IsNowhereDense P ∧ Nontrivial P ∧ Pᶜ.Nonempty ∧
      ∃ r : C(ℕ → Bool, P), ∀ x : P, r x = x := by
  obtain ⟨hPc, hPnd, hPnt⟩ := isClosed_isNowhereDense_nontrivial_even_cylinder
  obtain ⟨r, hr⟩ := exists_retraction_cantor_of_isClosed hPc ⟨fun _ ↦ false, fun _ ↦ rfl⟩
  exact ⟨hPc, hPnd, hPnt, ⟨fun _ ↦ true, fun h ↦ Bool.noConfusion (h 0)⟩, r, hr⟩

private lemma isClosed_and_isNowhereDense_pair {X : Type*} [TopologicalSpace X] [T2Space X]
    (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) (a b : X) :
    IsClosed ({a, b} : Set X) ∧ IsNowhereDense ({a, b} : Set X) := by
  have hsingle (z : X) : IsNowhereDense ({z} : Set X) := by
    rw [isClosed_singleton.isNowhereDense_iff]; by_contra hne
    obtain ⟨w, hw⟩ := ne_empty_iff_nonempty.mp hne
    have hwz : w = z := mem_singleton_iff.mp (interior_subset hw)
    exact hno z (Subset.antisymm interior_subset (singleton_subset_iff.mpr (hwz ▸ hw)) ▸
      isOpen_interior)
  have hunion : ({a} ∪ {b} : Set X) = {a, b} := by ext; simp [or_comm]
  exact ⟨hunion ▸ isClosed_singleton.union isClosed_singleton,
    hunion ▸ (hsingle a).union (hsingle b)⟩

private noncomputable def pairHomeomorph {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {a₀ a₁ : X} {b₀ b₁ : Y}
    (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) : ({a₀, a₁} : Set X) ≃ₜ ({b₀, b₁} : Set Y) := by
  classical
  have : Finite ↥({a₀, a₁} : Set X) := (Set.finite_singleton a₁ |>.insert a₀).to_subtype
  have : Finite ↥({b₀, b₁} : Set Y) := (Set.finite_singleton b₁ |>.insert b₀).to_subtype
  exact
    { toFun := fun x ↦ if (x : X) = a₀ then ⟨b₀, mem_insert _ _⟩
        else ⟨b₁, mem_insert_of_mem _ (mem_singleton _)⟩
      invFun := fun y ↦ if (y : Y) = b₀ then ⟨a₀, mem_insert _ _⟩
        else ⟨a₁, mem_insert_of_mem _ (mem_singleton _)⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases mem_insert_iff.mp hx with rfl | hx₁; · simp
        obtain rfl := mem_singleton_iff.mp hx₁; simp [ha.symm, hb.symm]
      right_inv := fun ⟨y, hy⟩ ↦ by
        rcases mem_insert_iff.mp hy with rfl | hy₁; · simp
        obtain rfl := mem_singleton_iff.mp hy₁; simp [ha.symm, hb.symm]
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- Non-degenerate back-and-forth and extension witness on the ternary Cantor set: for disjoint
two-point closed nowhere dense subsets $P = \{0, \frac{1}{4}\}$ and $K = \{\frac{3}{4}, 1\}$ and
parity-flipped alternating sequences, there exist both a non-identity bijection
$\sigma : \mathbb{N} \simeq \mathbb{N}$ matching $f(p_n)$ to $q_{\sigma(n)}$ and a homeomorphism
$F : \mathrm{cantorSet} \simeq_t \mathrm{cantorSet}$ sending $0 \mapsto \frac{3}{4}$ and
$\frac{1}{4} \mapsto 1$. -/
theorem exists_back_and_forth_cantorSet_witness :
    ∃ (P K : Set cantorSet) (f : P ≃ₜ K) (p : ℕ → P) (q : ℕ → K) (σ : ℕ ≃ ℕ)
        (F : cantorSet ≃ₜ cantorSet),
      Disjoint P K ∧ Nontrivial P ∧ Nontrivial K ∧ IsClosed P ∧ IsNowhereDense P ∧
        IsClosed K ∧ IsNowhereDense K ∧ σ ≠ Equiv.refl ℕ ∧
        (∀ x : P, ∀ ε > 0, {n : ℕ | dist (x : cantorSet) (p n : cantorSet) < ε}.Infinite) ∧
        (∀ y : K, ∀ ε > 0, {m : ℕ | dist (y : cantorSet) (q m : cantorSet) < ε}.Infinite) ∧
        Tendsto (fun n ↦ dist ((f (p n) : K) : cantorSet) (q (σ n) : cantorSet))
          atTop (nhds 0) ∧
        (F ⟨0, zero_mem_cantorSet⟩ : ℝ) = 3 / 4 ∧ (F ⟨1 / 4, quarter_mem_cantorSet⟩ : ℝ) = 1 ∧
        ∀ x : P, F x.val = (f x).val := by
  let c₀ : cantorSet := ⟨0, zero_mem_cantorSet⟩
  let c₁ : cantorSet := ⟨1 / 4, quarter_mem_cantorSet⟩
  let d₀ : cantorSet := ⟨3 / 4, mem_iInter.mpr fun n ↦ (quarters_mem_preCantorSet n).2⟩
  let d₁ : cantorSet := ⟨1, mem_iInter.mpr fun n ↦ by
    induction n with
    | zero => simp [preCantorSet]
    | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩⟩
  have hc : c₀ ≠ c₁ := fun h ↦ by have := congrArg Subtype.val h; norm_num [c₀, c₁] at this
  have hd : d₀ ≠ d₁ := fun h ↦ by have := congrArg Subtype.val h; norm_num [d₀, d₁] at this
  have hdisj : Disjoint ({c₀, c₁} : Set cantorSet) {d₀, d₁} := disjoint_left.mpr fun x h₁ h₂ ↦ by
    rcases h₁ with rfl | rfl <;> rcases h₂ with hx | hx <;>
      · have := congrArg Subtype.val hx; norm_num [c₀, c₁, d₀, d₁] at this
  obtain ⟨hPc, hPnd⟩ := isClosed_and_isNowhereDense_pair not_isOpen_singleton_cantorSet c₀ c₁
  obtain ⟨hKc, hKnd⟩ := isClosed_and_isNowhereDense_pair not_isOpen_singleton_cantorSet d₀ d₁
  let f := pairHomeomorph hc hd
  let p : ℕ → ({c₀, c₁} : Set cantorSet) := fun n ↦
    if Even n then ⟨c₀, mem_insert _ _⟩ else ⟨c₁, mem_insert_of_mem _ (mem_singleton _)⟩
  let q : ℕ → ({d₀, d₁} : Set cantorSet) := fun m ↦
    if Even m then ⟨d₁, mem_insert_of_mem _ (mem_singleton _)⟩ else ⟨d₀, mem_insert _ _⟩
  have hp_dense : ∀ x : ({c₀, c₁} : Set cantorSet), ∀ ε > 0,
      {n : ℕ | dist (x : cantorSet) (p n : cantorSet) < ε}.Infinite :=
    fun ⟨x, hx⟩ ε hε ↦ Set.infinite_iff_exists_gt.mpr fun N ↦ by
      rcases mem_insert_iff.mp hx with rfl | hx₁
      · exact ⟨2 * (N + 1), by simp [p, hε], by omega⟩
      · obtain rfl := mem_singleton_iff.mp hx₁
        exact ⟨2 * N + 1, by simp [p, Nat.not_even_iff_odd.mpr (odd_two_mul_add_one N), hε],
          by omega⟩
  have hq_dense : ∀ y : ({d₀, d₁} : Set cantorSet), ∀ ε > 0,
      {m : ℕ | dist (y : cantorSet) (q m : cantorSet) < ε}.Infinite :=
    fun ⟨y, hy⟩ ε hε ↦ Set.infinite_iff_exists_gt.mpr fun N ↦ by
      rcases mem_insert_iff.mp hy with rfl | hy₁
      · exact ⟨2 * N + 1, by simp [q, Nat.not_even_iff_odd.mpr (odd_two_mul_add_one N), hε],
          by omega⟩
      · obtain rfl := mem_singleton_iff.mp hy₁
        exact ⟨2 * (N + 1), by simp [q, hε], by omega⟩
  obtain ⟨σ, hσ⟩ := exists_back_and_forth_equiv
    (isCompact_iff_compactSpace.mp (isCompact_singleton.insert c₀)) f p q hp_dense hq_dense
  have hσ_ne : σ ≠ Equiv.refl ℕ := fun hrefl ↦ by
    rw [hrefl] at hσ
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hσ) (1 / 8) (by norm_num)
    have h2N := hN (2 * N) (by omega)
    have hfp : (f (p (2 * N)) : cantorSet) = d₀ := by simp [f, pairHomeomorph, p]
    have hqp : (q (2 * N) : cantorSet) = d₁ := by simp [q]
    rw [Equiv.refl_apply, hfp, hqp, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg,
      Subtype.dist_eq, Real.dist_eq] at h2N
    norm_num [d₀, d₁] at h2N
  obtain ⟨F, hF⟩ := exists_homeomorph_cantorSet_extend_of_isNowhereDense hPc hPnd hKc hKnd f
  refine ⟨_, _, f, p, q, σ, F, hdisj,
    ⟨⟨c₀, mem_insert _ _⟩, ⟨c₁, mem_insert_of_mem _ (mem_singleton _)⟩,
      fun h ↦ hc (congrArg Subtype.val h)⟩,
    ⟨⟨d₀, mem_insert _ _⟩, ⟨d₁, mem_insert_of_mem _ (mem_singleton _)⟩,
      fun h ↦ hd (congrArg Subtype.val h)⟩,
    hPc, hPnd, hKc, hKnd, hσ_ne, hp_dense, hq_dense, hσ, ?_, ?_, hF⟩
  · exact (congrArg Subtype.val (hF ⟨c₀, mem_insert _ _⟩)).trans (by simp [f, pairHomeomorph, d₀])
  · exact (congrArg Subtype.val (hF ⟨c₁, mem_insert_of_mem _ (mem_singleton _)⟩)).trans
      (by simp [f, pairHomeomorph, hc.symm, d₁])

/-- Non-degenerate homeomorphism extension witness on $\mathbb{N} \to \mathrm{Bool}$: for two
disjoint doubletons $P = \{x_0, x_1\}$ (differing at $1$ coordinate) and $K = \{y_0, y_1\}$
(differing at $2$ coordinates), there exists a global homeomorphism
$F : (\mathbb{N} \to \mathrm{Bool}) \simeq_t (\mathbb{N} \to \mathrm{Bool})$ carrying
$x_0 \mapsto y_0$ and $x_1 \mapsto y_1$. -/
theorem exists_homeomorph_cantor_extend_witness :
    let x₀ : ℕ → Bool := fun _ ↦ false
    let x₁ : ℕ → Bool := Function.update (fun _ ↦ false) 0 true
    let y₀ : ℕ → Bool := fun _ ↦ true
    let y₁ : ℕ → Bool := Function.update (Function.update (fun _ ↦ true) 0 false) 1 false
    let P : Set (ℕ → Bool) := {x₀, x₁}
    let K : Set (ℕ → Bool) := {y₀, y₁}
    Disjoint P K ∧ Nontrivial P ∧ Nontrivial K ∧
      IsClosed P ∧ IsNowhereDense P ∧ IsClosed K ∧ IsNowhereDense K ∧
      ∃ F : (ℕ → Bool) ≃ₜ (ℕ → Bool), F x₀ = y₀ ∧ F x₁ = y₁ := by
  let x₀ : ℕ → Bool := fun _ ↦ false
  let x₁ : ℕ → Bool := Function.update (fun _ ↦ false) 0 true
  let y₀ : ℕ → Bool := fun _ ↦ true
  let y₁ : ℕ → Bool := Function.update (Function.update (fun _ ↦ true) 0 false) 1 false
  have hx : x₀ ≠ x₁ := fun h ↦ by have := congrFun h 0; simp [x₀, x₁] at this
  have hy : y₀ ≠ y₁ := fun h ↦ by have := congrFun h 0; simp [y₀, y₁] at this
  have hdisj : Disjoint ({x₀, x₁} : Set (ℕ → Bool)) {y₀, y₁} :=
    disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      rcases hz₁ with rfl | rfl <;> rcases hz₂ with hz | hz <;>
        · have := congrFun hz 2; simp [x₀, x₁, y₀, y₁] at this
  obtain ⟨hPc, hPnd⟩ := isClosed_and_isNowhereDense_pair not_isOpen_singleton_nat_bool x₀ x₁
  obtain ⟨hKc, hKnd⟩ := isClosed_and_isNowhereDense_pair not_isOpen_singleton_nat_bool y₀ y₁
  let f := pairHomeomorph hx hy
  obtain ⟨F, hF⟩ := exists_homeomorph_cantor_extend_of_isNowhereDense hPc hPnd hKc hKnd f
  refine ⟨hdisj,
    ⟨⟨x₀, mem_insert _ _⟩, ⟨x₁, mem_insert_of_mem _ (mem_singleton _)⟩,
      fun h ↦ hx (congrArg Subtype.val h)⟩,
    ⟨⟨y₀, mem_insert _ _⟩, ⟨y₁, mem_insert_of_mem _ (mem_singleton _)⟩,
      fun h ↦ hy (congrArg Subtype.val h)⟩,
    hPc, hPnd, hKc, hKnd, F, ?_, ?_⟩
  · simpa [f, pairHomeomorph] using hF ⟨x₀, mem_insert _ _⟩
  · simpa [f, pairHomeomorph, hx.symm] using hF ⟨x₁, mem_insert_of_mem _ (mem_singleton _)⟩

/-- Sharpness of nowhere density in the Knaster–Reichbach theorem: the proper nonempty clopen
subset $P = \{x \mid x(0) = \mathrm{false}\}$ and the closed nowhere dense cylinder
$K = \{x \mid \forall n,\, x(2n) = \mathrm{false}\}$ in $\mathbb{N} \to \mathrm{Bool}$ are
homeomorphic ($P \simeq_t K$), yet no self-homeomorphism of $\mathbb{N} \to \mathrm{Bool}$ extends
any homeomorphism $f : P \simeq_t K$. -/
theorem not_exists_homeomorph_cantor_extend_of_isClopen :
    let P : Set (ℕ → Bool) := {x | x 0 = false}
    let K : Set (ℕ → Bool) := {x | ∀ n, x (2 * n) = false}
    IsClopen P ∧ Nontrivial P ∧ Pᶜ.Nonempty ∧
      IsClosed K ∧ IsNowhereDense K ∧ Nontrivial K ∧
      Nonempty (P ≃ₜ K) ∧
      ∀ f : P ≃ₜ K, ¬ ∃ F : (ℕ → Bool) ≃ₜ (ℕ → Bool), ∀ x : P, F x.val = (f x).val := by
  let P : Set (ℕ → Bool) := {x | x 0 = false}
  let K : Set (ℕ → Bool) := {x | ∀ n, x (2 * n) = false}
  have hP_clopen : IsClopen P :=
    ⟨(isClosed_singleton (x := false)).preimage
      (continuous_apply 0 : Continuous fun x : ℕ → Bool ↦ x 0),
     (isOpen_discrete ({false} : Set Bool)).preimage
      (continuous_apply 0 : Continuous fun x : ℕ → Bool ↦ x 0)⟩
  have hp₀ : (fun _ : ℕ ↦ false) ∈ P := rfl
  have hPnt : Nontrivial P :=
    ⟨⟨_, hp₀⟩, ⟨Function.update (fun _ : ℕ ↦ false) 1 true, rfl⟩,
      fun h ↦ by have := congrFun (congrArg Subtype.val h) 1; simp at this⟩
  obtain ⟨hKc, hKnd, hKnt⟩ := isClosed_isNowhereDense_nontrivial_even_cylinder
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP_clopen.isClosed.isCompact
  have : Nonempty P := ⟨⟨_, hp₀⟩⟩
  obtain ⟨eP⟩ := nonempty_homeomorph_nat_bool_of_no_isolated P
    (not_isOpen_singleton_of_isOpen not_isOpen_singleton_nat_bool hP_clopen.isOpen)
  let eK : (ℕ → Bool) ≃ₜ K :=
    { toFun := fun s ↦ ⟨fun i ↦ if Even i then false else s (i / 2), fun _ ↦ by simp⟩
      invFun := fun x n ↦ x.val (2 * n + 1)
      left_inv := fun s ↦ by
        ext n
        simp [Nat.not_even_iff_odd.mpr (odd_two_mul_add_one n), show (2 * n + 1) / 2 = n by omega]
      right_inv := fun ⟨x, hx⟩ ↦ by
        ext i; by_cases hi : Even i
        · obtain ⟨k, rfl⟩ := hi; simpa [two_mul] using (hx k).symm
        · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hi
          simp [hi, show (2 * k + 1) / 2 = k by omega]
      continuous_toFun := (continuous_pi fun i ↦ by
        by_cases hi : Even i <;> simp only [hi, ↓reduceIte]
        · exact continuous_const
        · exact continuous_apply (i / 2)).subtype_mk _
      continuous_invFun :=
        continuous_pi fun n ↦ (continuous_apply (2 * n + 1)).comp continuous_subtypeVal }
  refine ⟨hP_clopen, hPnt, ⟨fun _ ↦ true, fun h ↦ Bool.noConfusion h⟩,
    hKc, hKnd, hKnt, ⟨eP.trans eK⟩, fun f ⟨F, hF⟩ ↦ ?_⟩
  have himg : F '' P = K := by
    ext y
    refine ⟨?_, fun hyK ↦ ?_⟩
    · rintro ⟨x, hxP, rfl⟩
      rw [hF ⟨x, hxP⟩]
      exact (f ⟨x, hxP⟩).property
    · let x := f.symm ⟨y, hyK⟩
      exact ⟨x.val, x.property, by rw [hF x]; simp [x]⟩
  have hK_open : IsOpen K := himg ▸ F.isOpenMap P hP_clopen.isOpen
  have hKne : K.Nonempty := ⟨fun _ ↦ false, fun _ ↦ rfl⟩
  exact hKne.ne_empty (hK_open.interior_eq ▸ hKc.isNowhereDense_iff.mp hKnd)

end TopologicalSpace
