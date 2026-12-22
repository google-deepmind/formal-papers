module

public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Perfect

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.PiLex

/-!
# Sierpiński's Topological Characterization of the Rational Numbers

This module formalizes Sierpiński's 1920 topological characterization of $\mathbb{Q}$: up to
homeomorphism, $\mathbb{Q}$ is the unique nonempty countable metrizable topological space with no
isolated points (`PerfectSpace`).

## Main declarations

- `TopologicalSpace.perfectSpace_iff_forall_not_isOpen_singleton`,
  `PerfectSpace.not_isOpen_singleton`,
  `PerfectSpace.iff_forall_isOpen_nonempty_infinite`,
  `IsOpen.infinite_of_nonempty`,
  `TopologicalSpace.preperfect_iff_perfectSpace_subtype`,
  `Homeomorph.perfectSpace_iff`,
  `TopologicalSpace.perfectSpace_rat`: isolated-point characterizations of `PerfectSpace`,
  open-set infinitude in $T_1$ perfect spaces, subspace `Preperfect` equivalence, homeomorphism
  invariance, and `PerfectSpace ℚ`.
- `Metric.exists_isClopen_mem_ball_of_countable`,
  `Metric.exists_isClopen_mem_of_isOpen_of_countable`: in a countable metric space, every open
  ball (and hence every open neighborhood) of a point contains a clopen neighborhood of that point
  with arbitrarily small diameter.
- `TopologicalSpace.exists_linearOrder_orderTopology_of_countable_metrizable`: every nonempty
  countable metrizable space without isolated points admits a dense linear order without endpoints
  whose order topology coincides with the given topology.
- `TopologicalSpace.nonempty_homeomorph_rat_of_countable_metrizable`,
  `TopologicalSpace.nonempty_homeomorph_rat_iff`,
  `TopologicalSpace.nonempty_homeomorph_rat_iff_forall_not_isOpen_singleton`,
  `TopologicalSpace.nonempty_subtype_homeomorph_rat_iff`,
  `TopologicalSpace.nonempty_subtype_homeomorph_rat_iff_preperfect`: Sierpiński's topological
  characterization of $\mathbb{Q}$ and subspace characterizations in metrizable ambient spaces.
- `TopologicalSpace.nonempty_homeomorph_rat_self`,
  `TopologicalSpace.nonempty_ratInIooZeroOne_homeomorph_rat`,
  `TopologicalSpace.not_nonempty_nat_homeomorph_rat`,
  `TopologicalSpace.not_nonempty_real_homeomorph_rat`: concrete positive and negative witnesses.

## References

* Todd Eisworth, *Galvin's Conjecture and Weakly Precipitous Ideals*, arXiv:2307.07369 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Order Set Topology TopologicalSpace

/-! ### Perfect spaces, isolated points, and homeomorphism invariance -/

namespace TopologicalSpace

section PerfectSpaceAPI

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]

/-- A topological space $X$ is a `PerfectSpace` (its universe is dense-in-itself) if and only if
no singleton $\{x\} \subseteq X$ is open (that is, $X$ has no isolated points). -/
theorem perfectSpace_iff_forall_not_isOpen_singleton :
    PerfectSpace X ↔ ∀ x : X, ¬ IsOpen ({x} : Set X) := by
  rw [perfectSpace_iff_forall_not_isolated]
  refine forall_congr' fun x ↦ ?_
  rw [isOpen_singleton_iff_punctured_nhds, neBot_iff]

/-- In a `PerfectSpace`, no singleton $\{x\}$ is open. -/
theorem PerfectSpace.not_isOpen_singleton [PerfectSpace X] (x : X) :
    ¬ IsOpen ({x} : Set X) :=
  perfectSpace_iff_forall_not_isOpen_singleton.mp ‹_› x

/-- In a $T_1$ topological space $X$, `PerfectSpace X` holds if and only if every nonempty open
subset of $X$ is infinite. -/
theorem PerfectSpace.iff_forall_isOpen_nonempty_infinite [T1Space X] :
    PerfectSpace X ↔ ∀ U : Set X, IsOpen U → U.Nonempty → U.Infinite where
  mp _ U hUo hUne :=
    let ⟨x, hx⟩ := hUne
    Set.Infinite.of_accPt (hUo.preperfect x hx)
  mpr h := ⟨preperfect_iff_nhds.mpr fun x _ U hU ↦ by
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    obtain ⟨y, hyV, hyx⟩ := ((h V hVo ⟨x, hxV⟩).sdiff (Set.finite_singleton x)).nonempty
    exact ⟨y, ⟨hVU hyV, mem_univ y⟩, hyx⟩⟩

/-- In a $T_1$ perfect space, every nonempty open subset is infinite. -/
theorem IsOpen.infinite_of_nonempty [T1Space X] [PerfectSpace X] {U : Set X}
    (hUo : IsOpen U) (hUne : U.Nonempty) : U.Infinite :=
  PerfectSpace.iff_forall_isOpen_nonempty_infinite.mp ‹_› U hUo hUne

/-- A subset $s \subseteq X$ of a topological space is `Preperfect` if and only if the subspace
subtype `s` is a `PerfectSpace`. -/
theorem preperfect_iff_perfectSpace_subtype {s : Set X} :
    Preperfect s ↔ PerfectSpace s := by
  rw [preperfect_iff_nhds, perfectSpace_iff_forall_not_isOpen_singleton]
  refine ⟨fun hs ⟨x, hx⟩ hopen ↦ ?_, fun hs x hx U hU ↦ ?_⟩
  · obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.mp hopen
    have hxU : x ∈ U := by
      let x₀ : s := ⟨x, hx⟩
      have hmem : x₀ ∈ Subtype.val ⁻¹' U := hUeq.symm ▸ mem_singleton x₀
      exact hmem
    obtain ⟨y, ⟨hyU, hys⟩, hyx⟩ := hs x hx U (hUo.mem_nhds hxU)
    have hmem : (⟨y, hys⟩ : s) ∈ ({⟨x, hx⟩} : Set s) := hUeq ▸ hyU
    exact hyx (congrArg Subtype.val (mem_singleton_iff.mp hmem))
  · obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    have hne : (Subtype.val ⁻¹' V : Set s) ≠ {⟨x, hx⟩} :=
      fun heq ↦ hs ⟨x, hx⟩ (heq ▸ hVo.preimage continuous_subtypeVal)
    have hsub : ({⟨x, hx⟩} : Set s) ⊆ Subtype.val ⁻¹' V := singleton_subset_iff.mpr hxV
    obtain ⟨⟨y, hys⟩, hyV, hyne⟩ := exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)
    exact ⟨y, ⟨hVU hyV, hys⟩, fun h ↦ hyne (Subtype.ext h)⟩

/-- Homeomorphic topological spaces have equivalent `PerfectSpace` predicates. -/
theorem Homeomorph.perfectSpace_iff (e : X ≃ₜ Y) :
    PerfectSpace X ↔ PerfectSpace Y := by
  rw [perfectSpace_iff_forall_not_isOpen_singleton, perfectSpace_iff_forall_not_isOpen_singleton]
  refine ⟨fun hX y hy ↦ hX (e.symm y) ?_, fun hY x hx ↦ hY (e x) ?_⟩
  · have himg : e.symm '' ({y} : Set Y) = {e.symm y} := image_singleton
    exact himg ▸ e.symm.isOpenMap {y} hy
  · have himg : e '' ({x} : Set X) = {e x} := image_singleton
    exact himg ▸ e.isOpenMap {x} hx

/-- Explicit theorem witnessing that $\mathbb{Q}$ is a `PerfectSpace`. -/
theorem perfectSpace_rat : PerfectSpace ℚ :=
  perfectSpace_iff_forall_not_isolated.mpr inferInstance

end PerfectSpaceAPI

end TopologicalSpace

/-! ### Small clopen neighborhoods in countable metric spaces -/

namespace Metric

/-- In a countable metric space $M$, every point $x \in M$ and radius $\varepsilon > 0$ admit a
clopen neighborhood $W$ of $x$ contained in the open ball $B(x, \varepsilon)$ (realized as a metric
ball $B(x, r) = \overline{B}(x, r)$ whose radius $r \in (0, \varepsilon)$ avoids all distances from
$x$). -/
theorem exists_isClopen_mem_ball_of_countable {M : Type*} [MetricSpace M] [Countable M]
    (x : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set M, IsClopen W ∧ x ∈ W ∧ W ⊆ ball x ε := by
  have hnc : ¬ (Ioo (0 : ℝ) ε).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff, not_le]
    exact hε
  have hcnt : (range fun y : M ↦ dist y x).Countable := countable_range _
  have hne : (Ioo (0 : ℝ) ε \ range fun y : M ↦ dist y x).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact hnc (hcnt.mono hemp)
  obtain ⟨r, ⟨hr0, hrε⟩, hr_not⟩ := hne
  have heq : ball x r = closedBall x r := by
    ext y
    simp only [mem_ball, mem_closedBall]
    refine ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun heq' ↦ hr_not ⟨y, heq'⟩⟩
  refine ⟨ball x r, ⟨?_, isOpen_ball⟩, mem_ball_self hr0, ball_subset_ball hrε.le⟩
  rw [heq]
  exact isClosed_closedBall

/-- In a countable metric space $M$, given any open set $V \subseteq M$, a point $x \in V$, and a
scale $\delta > 0$, there exists a clopen subset $W \subseteq V$ containing $x$ with pairwise
distance strictly less than $\delta$. -/
theorem exists_isClopen_mem_of_isOpen_of_countable {M : Type*} [MetricSpace M] [Countable M]
    {V : Set M} (hVo : IsOpen V) {x : M} (hx : x ∈ V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : Set M, IsClopen W ∧ x ∈ W ∧ W ⊆ V ∧ ∀ a ∈ W, ∀ b ∈ W, dist a b < δ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo x hx
  have hρ : 0 < min ε (δ / 2) := lt_min hε (half_pos hδ)
  obtain ⟨W, hWc, hxW, hWsub⟩ := exists_isClopen_mem_ball_of_countable x hρ
  refine ⟨W, hWc, hxW, ?_, fun a ha b hb ↦ ?_⟩
  · exact hWsub.trans ((ball_subset_ball (min_le_left _ _)).trans hball)
  · have ha' : dist a x < δ / 2 :=
      mem_ball.mp ((ball_subset_ball (min_le_right _ _)) (hWsub ha))
    have hb' : dist b x < δ / 2 :=
      mem_ball.mp ((ball_subset_ball (min_le_right _ _)) (hWsub hb))
    calc
      dist a b ≤ dist a x + dist b x := dist_triangle_right a b x
      _ < δ / 2 + δ / 2 := add_lt_add ha' hb'
      _ = δ := add_halves δ

end Metric

/-! ### Recursive clopen tree construction and lexicographic order topology -/

namespace TopologicalSpace

section TreeConstruction

private abbrev SierpinskiStep : Type := Fin 3 ×ₗ ℕ

private abbrev SierpinskiPath : Type := Lex (ℕ → SierpinskiStep)

private def sierpinskiPiece {X : Type*} (L₀ : Set X) (D : ℕ → Set X) (R₀ : Set X)
    (s : SierpinskiStep) : Set X :=
  if (ofLex s).1 = 0 then
    if (ofLex s).2 = 0 then L₀ else ∅
  else if (ofLex s).1 = 1 then
    D (ofLex s).2
  else
    if (ofLex s).2 = 0 then R₀ else ∅

/-- Given a nonempty clopen set $U$ in a countable perfect metric space $X$, a surjective
enumeration $e : \mathbb{N} \to X$, a finite set $F \subseteq X$ protected from the outer pieces,
and $\delta > 0$, partition $U$ into pairwise disjoint clopen pieces indexed by
`SierpinskiStep = Fin 3 ×ₗ ℕ` so that `(0, 0)` and `(2, 0)` are nonempty and disjoint from $F$,
at least one middle piece `(1, k)` is nonempty, `(0, k + 1)` and `(2, k + 1)` are empty, and all
pieces have pairwise distances strictly less than $\delta$. -/
private lemma exists_sierpinskiSplit {X : Type*} [MetricSpace X] [Countable X] [PerfectSpace X]
    (e : ℕ → X) (he : Surjective e) {U : Set X} (hU : IsClopen U) (hUne : U.Nonempty)
    (F : Set X) (hF : F.Finite) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : SierpinskiStep → Set X,
      (∀ s, IsClopen (P s)) ∧
      (∀ s, P s ⊆ U) ∧
      Pairwise (Disjoint on P) ∧
      (⋃ s, P s) = U ∧
      (∀ s, ∀ a ∈ P s, ∀ b ∈ P s, dist a b < δ) ∧
      (P (toLex (0, 0))).Nonempty ∧
      (P (toLex (2, 0))).Nonempty ∧
      (∃ k : ℕ, (P (toLex (1, k))).Nonempty) ∧
      (∀ k : ℕ, P (toLex (0, k + 1)) = ∅) ∧
      (∀ k : ℕ, P (toLex (2, k + 1)) = ∅) ∧
      Disjoint (P (toLex (0, 0))) F ∧
      Disjoint (P (toLex (2, 0))) F := by
  classical
  obtain ⟨c₀, hc₀U⟩ := hUne
  let F' : Set X := insert c₀ F
  have hF' : F'.Finite := hF.insert c₀
  have hUinf : U.Infinite := hU.isOpen.infinite_of_nonempty ⟨c₀, hc₀U⟩
  have hUF'_inf : (U \ F').Infinite := hUinf.sdiff hF'
  obtain ⟨a, haUF'⟩ := hUF'_inf.nonempty
  obtain ⟨b, hbUF', hba⟩ := (hUF'_inf.sdiff (finite_singleton a)).nonempty
  have hab : a ≠ b := Ne.symm (mem_singleton_iff.not.mp hba)
  have hUF'_open : IsOpen (U \ F') := hU.isOpen.sdiff hF'.isClosed
  have hd_pos : 0 < dist a b := dist_pos.mpr hab
  have hη : 0 < min δ (dist a b / 3) := lt_min hδ (div_pos hd_pos three_pos)
  obtain ⟨L₀, hL₀c, haL₀, hL₀sub, hL₀diam⟩ :=
    Metric.exists_isClopen_mem_of_isOpen_of_countable hUF'_open haUF' hη
  obtain ⟨R₀, hR₀c, hbR₀, hR₀diam_sub⟩ :=
    Metric.exists_isClopen_mem_of_isOpen_of_countable hUF'_open hbUF' hη
  rcases hR₀diam_sub with ⟨hR₀sub, hR₀diam⟩
  have hLR_disj : Disjoint L₀ R₀ := by
    refine disjoint_left.mpr fun z hzL hzR ↦ ?_
    have hza : dist a z < dist a b / 3 :=
      (hL₀diam a haL₀ z hzL).trans_le (min_le_right _ _)
    have hzb : dist z b < dist a b / 3 :=
      (hR₀diam z hzR b hbR₀).trans_le (min_le_right _ _)
    have htri : dist a b ≤ dist a z + dist z b := dist_triangle a z b
    linarith [hd_pos, hza, hzb, htri]
  let M : Set X := U \ (L₀ ∪ R₀)
  have hMc : IsClopen M := hU.diff (hL₀c.union hR₀c)
  have hc₀M : c₀ ∈ M := by
    refine ⟨hc₀U, fun hc₀LR ↦ ?_⟩
    have hc₀F' : c₀ ∈ F' := mem_insert c₀ F
    rcases hc₀LR with hc₀L | hc₀R
    · exact (hL₀sub hc₀L).2 hc₀F'
    · exact (hR₀sub hc₀R).2 hc₀F'
  have hC_ex (k : ℕ) : ∃ W : Set X, IsClopen W ∧ W ⊆ M ∧ (e k ∈ M → e k ∈ W) ∧
      ∀ x ∈ W, ∀ y ∈ W, dist x y < δ := by
    by_cases hk : e k ∈ M
    · obtain ⟨W, hWc, hkx, hWsub, hWdiam⟩ :=
        Metric.exists_isClopen_mem_of_isOpen_of_countable hMc.isOpen hk hδ
      exact ⟨W, hWc, hWsub, fun _ ↦ hkx, hWdiam⟩
    · exact ⟨∅, isClopen_empty, empty_subset _, fun h ↦ (hk h).elim,
        fun _ hx ↦ (notMem_empty _ hx).elim⟩
  choose C hCc hCsub hCmem hCdiam using hC_ex
  let D : ℕ → Set X := fun k ↦ C k \ ⋃ j < k, C j
  have hDc (k : ℕ) : IsClopen (D k) :=
    (hCc k).diff ((finite_lt_nat k).isClopen_biUnion fun j _ ↦ hCc j)
  have hDsub (k : ℕ) : D k ⊆ M := sdiff_subset.trans (hCsub k)
  have hDdisj : Pairwise (Disjoint on D) := fun i j hij ↦
    (lt_or_gt_of_ne hij).elim
      (fun hlt ↦ disjoint_left.mpr fun _ hxi hxj ↦ hxj.2 (mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩))
      (fun hgt ↦ disjoint_left.mpr fun _ hxi hxj ↦ hxi.2 (mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩))
  have hDcov : (⋃ k : ℕ, D k) = M := by
    refine Subset.antisymm (iUnion_subset hDsub) fun x hxM ↦ ?_
    obtain ⟨m, rfl⟩ := he x
    have hex : ∃ n : ℕ, e m ∈ C n := ⟨m, hCmem m hxM⟩
    refine mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, fun hlt ↦ ?_⟩
    obtain ⟨j, hjm, hxj⟩ := mem_iUnion₂.mp hlt
    exact Nat.find_min hex hjm hxj
  let P : SierpinskiStep → Set X := sierpinskiPiece L₀ D R₀
  have hP00 : P (toLex (0, 0)) = L₀ := rfl
  have hP20 : P (toLex (2, 0)) = R₀ := rfl
  have hP1 (k : ℕ) : P (toLex (1, k)) = D k := rfl
  have hP0s (k : ℕ) : P (toLex (0, k + 1)) = ∅ := rfl
  have hP2s (k : ℕ) : P (toLex (2, k + 1)) = ∅ := rfl
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP0s, hP2s, ?_, ?_⟩
  · intro s
    dsimp only [P, sierpinskiPiece]
    split_ifs
    · exact hL₀c
    · exact isClopen_empty
    · exact hDc _
    · exact hR₀c
    · exact isClopen_empty
  · intro s
    dsimp only [P, sierpinskiPiece]
    split_ifs
    · exact hL₀sub.trans sdiff_subset
    · exact empty_subset _
    · exact (hDsub _).trans sdiff_subset
    · exact hR₀sub.trans sdiff_subset
    · exact empty_subset _
  · intro s₁ s₂ hne
    refine disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    have htri (p : SierpinskiStep) (hp0 : (ofLex p).1 ≠ 0) (hp1 : (ofLex p).1 ≠ 1) :
        (ofLex p).1 = 2 := by
      have hp := (ofLex p).1.isLt
      have h0 : (ofLex p).1.val ≠ 0 := fun h ↦ hp0 (Fin.ext h)
      have h1 : (ofLex p).1.val ≠ 1 := fun h ↦ hp1 (Fin.ext h)
      exact Fin.ext (by omega)
    dsimp only [P, sierpinskiPiece] at hx₁ hx₂
    by_cases h10 : (ofLex s₁).1 = 0
    · rw [ite_eq_left h10] at hx₁
      by_cases h1z : (ofLex s₁).2 = 0
      · rw [ite_eq_left h1z] at hx₁
        by_cases h20 : (ofLex s₂).1 = 0
        · rw [ite_eq_left h20] at hx₂
          by_cases h2z : (ofLex s₂).2 = 0
          · exact ofLex.injective (Prod.ext (h10.trans h20.symm) (h1z.trans h2z.symm))
          · rw [ite_eq_right h2z] at hx₂; exact (notMem_empty _ hx₂).elim
        · rw [ite_eq_right h20] at hx₂
          by_cases h21 : (ofLex s₂).1 = 1
          · rw [ite_eq_left h21] at hx₂; exact ((hDsub _ hx₂).2 (Or.inl hx₁)).elim
          · rw [ite_eq_right h21] at hx₂
            split_ifs at hx₂
            · exact (disjoint_left.mp hLR_disj hx₁ hx₂).elim
            · exact (notMem_empty _ hx₂).elim
      · rw [ite_eq_right h1z] at hx₁; exact (notMem_empty _ hx₁).elim
    · rw [ite_eq_right h10] at hx₁
      by_cases h11 : (ofLex s₁).1 = 1
      · rw [ite_eq_left h11] at hx₁
        by_cases h20 : (ofLex s₂).1 = 0
        · rw [ite_eq_left h20] at hx₂
          split_ifs at hx₂
          · exact ((hDsub _ hx₁).2 (Or.inl hx₂)).elim
          · exact (notMem_empty _ hx₂).elim
        · rw [ite_eq_right h20] at hx₂
          by_cases h21 : (ofLex s₂).1 = 1
          · rw [ite_eq_left h21] at hx₂
            have hk : (ofLex s₁).2 = (ofLex s₂).2 := by
              by_contra hkne
              exact disjoint_left.mp (hDdisj hkne) hx₁ hx₂
            exact ofLex.injective (Prod.ext (h11.trans h21.symm) hk)
          · rw [ite_eq_right h21] at hx₂
            split_ifs at hx₂
            · exact ((hDsub _ hx₁).2 (Or.inr hx₂)).elim
            · exact (notMem_empty _ hx₂).elim
      · rw [ite_eq_right h11] at hx₁
        by_cases h1z : (ofLex s₁).2 = 0
        · rw [ite_eq_left h1z] at hx₁
          by_cases h20 : (ofLex s₂).1 = 0
          · rw [ite_eq_left h20] at hx₂
            split_ifs at hx₂
            · exact (disjoint_left.mp hLR_disj hx₂ hx₁).elim
            · exact (notMem_empty _ hx₂).elim
          · rw [ite_eq_right h20] at hx₂
            by_cases h21 : (ofLex s₂).1 = 1
            · rw [ite_eq_left h21] at hx₂; exact ((hDsub _ hx₂).2 (Or.inr hx₁)).elim
            · rw [ite_eq_right h21] at hx₂
              by_cases h2z : (ofLex s₂).2 = 0
              · exact ofLex.injective (Prod.ext
                  ((htri s₁ h10 h11).trans (htri s₂ h20 h21).symm) (h1z.trans h2z.symm))
              · rw [ite_eq_right h2z] at hx₂; exact (notMem_empty _ hx₂).elim
        · rw [ite_eq_right h1z] at hx₁; exact (notMem_empty _ hx₁).elim
  · refine Subset.antisymm (iUnion_subset fun s ↦ ?_) fun x hxU ↦ ?_
    · dsimp only [P, sierpinskiPiece]
      split_ifs
      · exact hL₀sub.trans sdiff_subset
      · exact empty_subset _
      · exact (hDsub _).trans sdiff_subset
      · exact hR₀sub.trans sdiff_subset
      · exact empty_subset _
    · by_cases hxLR : x ∈ L₀ ∪ R₀
      · rcases hxLR with hxL | hxR
        · exact mem_iUnion.mpr ⟨toLex (0, 0), hP00.symm ▸ hxL⟩
        · exact mem_iUnion.mpr ⟨toLex (2, 0), hP20.symm ▸ hxR⟩
      · have hxM : x ∈ M := ⟨hxU, hxLR⟩
        rw [← hDcov] at hxM
        obtain ⟨k, hxk⟩ := mem_iUnion.mp hxM
        exact mem_iUnion.mpr ⟨toLex (1, k), (hP1 k).symm ▸ hxk⟩
  · intro s x hx y hy
    dsimp only [P, sierpinskiPiece] at hx hy
    split_ifs at hx hy
    · exact (hL₀diam x hx y hy).trans_le (min_le_left _ _)
    · exact (notMem_empty _ hx).elim
    · exact hCdiam _ x hx.1 y hy.1
    · exact (hR₀diam x hx y hy).trans_le (min_le_left _ _)
    · exact (notMem_empty _ hx).elim
  · rw [hP00]
    exact ⟨a, haL₀⟩
  · rw [hP20]
    exact ⟨b, hbR₀⟩
  · have hc₀D : c₀ ∈ ⋃ k : ℕ, D k := hDcov.symm ▸ hc₀M
    obtain ⟨k, hk⟩ := mem_iUnion.mp hc₀D
    exact ⟨k, c₀, (hP1 k).symm ▸ hk⟩
  · rw [hP00]
    exact disjoint_left.mpr fun x hxL hxF ↦ (hL₀sub hxL).2 (mem_insert_of_mem c₀ hxF)
  · rw [hP20]
    exact disjoint_left.mpr fun x hxR hxF ↦ (hR₀sub hxR).2 (mem_insert_of_mem c₀ hxF)

/-- Totalized wrapper around `exists_sierpinskiSplit` returning `∅` on non-clopen or empty sets. -/
private noncomputable def sierpinskiChildren {X : Type*} [MetricSpace X] [Countable X]
    [PerfectSpace X] (e : ℕ → X) (he : Surjective e) (U : Set X) (n : ℕ) :
    SierpinskiStep → Set X := by
  classical
  exact if h : IsClopen U ∧ U.Nonempty then
    (exists_sierpinskiSplit e he h.1 h.2 (e '' Iic n) ((finite_le_nat n).image e)
      (δ := 1 / ((n : ℝ) + 1)) (by positivity)).choose
  else fun _ ↦ ∅

private lemma sierpinskiChildren_spec {X : Type*} [MetricSpace X] [Countable X] [PerfectSpace X]
    (e : ℕ → X) (he : Surjective e) {U : Set X} (hU : IsClopen U) (hUne : U.Nonempty) (n : ℕ) :
    (∀ s, IsClopen (sierpinskiChildren e he U n s)) ∧
    (∀ s, sierpinskiChildren e he U n s ⊆ U) ∧
    Pairwise (Disjoint on sierpinskiChildren e he U n) ∧
    (⋃ s, sierpinskiChildren e he U n s) = U ∧
    (∀ s, ∀ a ∈ sierpinskiChildren e he U n s, ∀ b ∈ sierpinskiChildren e he U n s,
      dist a b < 1 / ((n : ℝ) + 1)) ∧
    (sierpinskiChildren e he U n (toLex (0, 0))).Nonempty ∧
    (sierpinskiChildren e he U n (toLex (2, 0))).Nonempty ∧
    (∃ k : ℕ, (sierpinskiChildren e he U n (toLex (1, k))).Nonempty) ∧
    (∀ k : ℕ, sierpinskiChildren e he U n (toLex (0, k + 1)) = ∅) ∧
    (∀ k : ℕ, sierpinskiChildren e he U n (toLex (2, k + 1)) = ∅) ∧
    Disjoint (sierpinskiChildren e he U n (toLex (0, 0))) (e '' Iic n) ∧
    Disjoint (sierpinskiChildren e he U n (toLex (2, 0))) (e '' Iic n) := by
  classical
  have hcond : IsClopen U ∧ U.Nonempty := ⟨hU, hUne⟩
  have heq : sierpinskiChildren e he U n =
      (exists_sierpinskiSplit e he hcond.1 hcond.2 (e '' Iic n) ((finite_le_nat n).image e)
        (δ := 1 / ((n : ℝ) + 1)) (by positivity)).choose :=
    dite_eq_left hcond
  rw [heq]
  exact (exists_sierpinskiSplit e he hcond.1 hcond.2 (e '' Iic n) ((finite_le_nat n).image e)
    (δ := 1 / ((n : ℝ) + 1)) (by positivity)).choose_spec

private lemma sierpinskiChildren_of_eq_empty {X : Type*} [MetricSpace X] [Countable X]
    [PerfectSpace X] (e : ℕ → X) (he : Surjective e) (n : ℕ) (s : SierpinskiStep) :
    sierpinskiChildren e he ∅ n s = ∅ := by
  classical
  have heq : sierpinskiChildren e he ∅ n = fun _ ↦ ∅ :=
    dite_eq_right fun ⟨_, hne⟩ ↦ not_nonempty_empty hne
  exact congr_fun heq s

/-- Recursive clopen tree nodes indexed by finite paths `Fin n → SierpinskiStep`. -/
private noncomputable def sierpinskiNode {X : Type*} [MetricSpace X] [Countable X]
    [PerfectSpace X] (e : ℕ → X) (he : Surjective e) :
    ∀ n : ℕ, (Fin n → SierpinskiStep) → Set X
  | 0, _ => univ
  | n + 1, w => sierpinskiChildren e he (sierpinskiNode e he n (Fin.init w)) n (w (Fin.last n))

private lemma isClopen_sierpinskiNode {X : Type*} [MetricSpace X] [Countable X] [PerfectSpace X]
    (e : ℕ → X) (he : Surjective e) :
    ∀ (n : ℕ) (w : Fin n → SierpinskiStep), IsClopen (sierpinskiNode e he n w)
  | 0, _ => isClopen_univ
  | n + 1, w => by
    let U := sierpinskiNode e he n (Fin.init w)
    rcases U.eq_empty_or_nonempty with hemp | hne
    · simp only [sierpinskiNode, U, hemp, sierpinskiChildren_of_eq_empty, isClopen_empty]
    · exact (sierpinskiChildren_spec e he (isClopen_sierpinskiNode e he n (Fin.init w))
        hne n).1 (w (Fin.last n))

private lemma sierpinskiNode_snoc {X : Type*} [MetricSpace X] [Countable X] [PerfectSpace X]
    (e : ℕ → X) (he : Surjective e) (n : ℕ) (w : Fin n → SierpinskiStep) (s : SierpinskiStep) :
    sierpinskiNode e he (n + 1) (Fin.snoc w s) =
      sierpinskiChildren e he (sierpinskiNode e he n w) n s := by
  simp only [sierpinskiNode, Fin.init_snoc, Fin.snoc_last]

private lemma sierpinskiNode_succ_subset {X : Type*} [MetricSpace X] [Countable X] [PerfectSpace X]
    (e : ℕ → X) (he : Surjective e) (n : ℕ) (w : Fin (n + 1) → SierpinskiStep) :
    sierpinskiNode e he (n + 1) w ⊆ sierpinskiNode e he n (Fin.init w) := by
  let U := sierpinskiNode e he n (Fin.init w)
  rcases U.eq_empty_or_nonempty with hemp | hne
  · simp only [sierpinskiNode, U, hemp, sierpinskiChildren_of_eq_empty, empty_subset]
  · exact (sierpinskiChildren_spec e he (isClopen_sierpinskiNode e he n (Fin.init w))
      hne n).2.1 (w (Fin.last n))

private lemma sierpinskiNode_diam_lt {X : Type*} [MetricSpace X] [Countable X] [PerfectSpace X]
    (e : ℕ → X) (he : Surjective e) (n : ℕ) (w : Fin (n + 1) → SierpinskiStep)
    {a b : X} (ha : a ∈ sierpinskiNode e he (n + 1) w)
    (hb : b ∈ sierpinskiNode e he (n + 1) w) :
    dist a b < 1 / ((n : ℝ) + 1) := by
  let U := sierpinskiNode e he n (Fin.init w)
  have hne : U.Nonempty := ⟨a, sierpinskiNode_succ_subset e he n w ha⟩
  exact (sierpinskiChildren_spec e he (isClopen_sierpinskiNode e he n (Fin.init w))
    hne n).2.2.2.2.1 (w (Fin.last n)) a ha b hb

private lemma sierpinskiNode_existsUnique {X : Type*} [MetricSpace X] [Countable X]
    [PerfectSpace X] (e : ℕ → X) (he : Surjective e) (x : X) :
    ∀ n : ℕ, ∃! w : Fin n → SierpinskiStep, x ∈ sierpinskiNode e he n w
  | 0 => ⟨Fin.elim0, mem_univ x, fun w _ ↦ Subsingleton.elim w Fin.elim0⟩
  | n + 1 => by
    obtain ⟨w₀, hw₀, hw₀_uniq⟩ := sierpinskiNode_existsUnique e he x n
    have hspec := sierpinskiChildren_spec e he (isClopen_sierpinskiNode e he n w₀) ⟨x, hw₀⟩ n
    have hcov : x ∈ ⋃ s, sierpinskiChildren e he (sierpinskiNode e he n w₀) n s :=
      hspec.2.2.2.1.symm ▸ hw₀
    obtain ⟨s₀, hs₀⟩ := mem_iUnion.mp hcov
    refine ⟨Fin.snoc w₀ s₀, ?_, fun w hw ↦ ?_⟩
    · dsimp only
      rwa [sierpinskiNode_snoc]
    · dsimp only at hw
      have hw_init : Fin.init w = w₀ :=
        hw₀_uniq (Fin.init w) (sierpinskiNode_succ_subset e he n w hw)
      have hs : w (Fin.last n) = s₀ := by
        by_contra hne
        have hmem : x ∈ sierpinskiChildren e he (sierpinskiNode e he n w₀) n (w (Fin.last n)) := by
          simpa only [sierpinskiNode, hw_init] using hw
        exact disjoint_left.mp (hspec.2.2.1 hne) hmem hs₀
      ext i
      refine Fin.lastCases (n := n)
        (motive := fun j ↦ w j = Fin.snoc (α := fun _ ↦ SierpinskiStep) w₀ s₀ j)
        ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last, hs]
      · rw [Fin.snoc_castSucc, ← hw_init, Fin.init_def]

/-- Underlying coordinate sequence of the canonical Sierpiński tree path for $x \in X$. -/
private noncomputable def sierpinskiSeq {X : Type*} [MetricSpace X] [Countable X]
    [PerfectSpace X] (e : ℕ → X) (he : Surjective e) (x : X) (n : ℕ) : SierpinskiStep :=
  (sierpinskiNode_existsUnique e he x (n + 1)).choose (Fin.last n)

/-- Canonical Sierpiński path encoding each point $x \in X$ in `Lex (ℕ → SierpinskiStep)`. -/
private noncomputable def sierpinskiCode {X : Type*} [MetricSpace X] [Countable X]
    [PerfectSpace X] (e : ℕ → X) (he : Surjective e) (x : X) : SierpinskiPath :=
  toLex (sierpinskiSeq e he x)

private lemma sierpinskiSeq_restrict_eq {X : Type*} [MetricSpace X] [Countable X]
    [PerfectSpace X] (e : ℕ → X) (he : Surjective e) (x : X) :
    ∀ n : ℕ, (fun i : Fin n ↦ sierpinskiSeq e he x i.val) =
      (sierpinskiNode_existsUnique e he x n).choose
  | 0 => Subsingleton.elim _ _
  | n + 1 => by
    have ih := sierpinskiSeq_restrict_eq e he x n
    let w₁ := (sierpinskiNode_existsUnique e he x (n + 1)).choose
    have hw₁ : x ∈ sierpinskiNode e he (n + 1) w₁ :=
      (sierpinskiNode_existsUnique e he x (n + 1)).choose_spec.1
    have hinit : Fin.init w₁ = (sierpinskiNode_existsUnique e he x n).choose :=
      (sierpinskiNode_existsUnique e he x n).choose_spec.2 (Fin.init w₁)
        (sierpinskiNode_succ_subset e he n w₁ hw₁)
    ext i
    refine Fin.lastCases (n := n)
      (motive := fun k ↦ sierpinskiSeq e he x k.val = w₁ k) rfl (fun j ↦ ?_) i
    have hj : (fun k : Fin n ↦ sierpinskiSeq e he x k.val) j = Fin.init w₁ j := by
      rw [ih, hinit]
    exact hj

private lemma mem_sierpinskiNode_seq {X : Type*} [MetricSpace X] [Countable X] [PerfectSpace X]
    (e : ℕ → X) (he : Surjective e) (x : X) (n : ℕ) :
    x ∈ sierpinskiNode e he n (fun i : Fin n ↦ sierpinskiSeq e he x i.val) := by
  rw [sierpinskiSeq_restrict_eq]
  exact (sierpinskiNode_existsUnique e he x n).choose_spec.1

private lemma mem_sierpinskiNode_iff_prefix_eq {X : Type*} [MetricSpace X] [Countable X]
    [PerfectSpace X] (e : ℕ → X) (he : Surjective e) (x : X) (n : ℕ)
    (w : Fin n → SierpinskiStep) :
    x ∈ sierpinskiNode e he n w ↔
      (fun i : Fin n ↦ sierpinskiSeq e he x i.val) = w := by
  refine ⟨fun hx ↦ ?_, fun heq ↦ heq ▸ mem_sierpinskiNode_seq e he x n⟩
  rw [sierpinskiSeq_restrict_eq]
  exact ((sierpinskiNode_existsUnique e he x n).choose_spec.2 w hx).symm

private lemma sierpinskiCode_injective {X : Type*} [MetricSpace X] [Countable X] [PerfectSpace X]
    (e : ℕ → X) (he : Surjective e) : Injective (sierpinskiCode e he) := by
  intro x y hxy
  have hseq : sierpinskiSeq e he x = sierpinskiSeq e he y := toLex.injective hxy
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
  have hx : x ∈ sierpinskiNode e he (n + 1) (fun i : Fin (n + 1) ↦ sierpinskiSeq e he x i.val) :=
    mem_sierpinskiNode_seq e he x (n + 1)
  have hy : y ∈ sierpinskiNode e he (n + 1) (fun i : Fin (n + 1) ↦ sierpinskiSeq e he x i.val) := by
    rw [hseq]
    exact mem_sierpinskiNode_seq e he y (n + 1)
  exact not_lt_of_ge (sierpinskiNode_diam_lt e he n _ hx hy).le hn

private lemma sierpinskiSeq_fst_two_imp_snd_zero {X : Type*} [MetricSpace X] [Countable X]
    [PerfectSpace X] (e : ℕ → X) (he : Surjective e) (x : X) (n : ℕ)
    (h2 : (ofLex (sierpinskiSeq e he x n)).1 = 2) :
    sierpinskiSeq e he x n = toLex (2, 0) := by
  let w : Fin n → SierpinskiStep := fun i ↦ sierpinskiSeq e he x i.val
  have hmem_n : x ∈ sierpinskiNode e he n w := mem_sierpinskiNode_seq e he x n
  let s := sierpinskiSeq e he x n
  have hmem_succ : x ∈ sierpinskiChildren e he (sierpinskiNode e he n w) n s := by
    rw [← sierpinskiNode_snoc, mem_sierpinskiNode_iff_prefix_eq]
    ext i
    refine Fin.lastCases (n := n)
      (motive := fun k ↦ sierpinskiSeq e he x k.val = Fin.snoc (α := fun _ ↦ SierpinskiStep) w s k)
      ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_last, Fin.snoc_last, s]
    · simp only [Fin.val_castSucc, Fin.snoc_castSucc, w]
  have hspec := sierpinskiChildren_spec e he (isClopen_sierpinskiNode e he n w) ⟨x, hmem_n⟩ n
  cases hk : (ofLex s).2 with
  | zero =>
    exact ofLex.injective (Prod.ext h2 hk)
  | succ m =>
    have hs_eq : s = toLex (2, m + 1) := ofLex.injective (Prod.ext h2 hk)
    rw [hs_eq, hspec.2.2.2.2.2.2.2.2.2.1 m] at hmem_succ
    exact (notMem_empty x hmem_succ).elim

private lemma toLex_zero_zero_le_sierpinskiSeq {X : Type*} [MetricSpace X] [Countable X]
    [PerfectSpace X] (e : ℕ → X) (he : Surjective e) (x : X) (n : ℕ) :
    toLex (0, 0) ≤ sierpinskiSeq e he x n := by
  rw [Prod.Lex.le_iff]
  have htri : (ofLex (sierpinskiSeq e he x n)).1 = 0 ∨
      0 < (ofLex (sierpinskiSeq e he x n)).1 := by
    rcases eq_or_ne (ofLex (sierpinskiSeq e he x n)).1 0 with h0 | hne
    · exact Or.inl h0
    · exact Or.inr ( Fin.pos_iff_ne_zero.mpr hne )
  rcases htri with h0 | hpos
  · right
    exact ⟨h0.symm, Nat.zero_le _⟩
  · left
    exact hpos

private lemma sierpinskiSeq_le_toLex_two_zero {X : Type*} [MetricSpace X] [Countable X]
    [PerfectSpace X] (e : ℕ → X) (he : Surjective e) (x : X) (n : ℕ) :
    sierpinskiSeq e he x n ≤ toLex (2, 0) := by
  have htri : (ofLex (sierpinskiSeq e he x n)).1 < 2 ∨
      (ofLex (sierpinskiSeq e he x n)).1 = 2 := by
    have hlt3 := (ofLex (sierpinskiSeq e he x n)).1.isLt
    have hval : (ofLex (sierpinskiSeq e he x n)).1.val < 2 ∨
        (ofLex (sierpinskiSeq e he x n)).1.val = 2 := by omega
    rcases hval with hl | heq
    · exact Or.inl hl
    · exact Or.inr (Fin.ext heq)
  rcases htri with hlt | heq
  · rw [Prod.Lex.le_iff]
    exact Or.inl hlt
  · rw [sierpinskiSeq_fst_two_imp_snd_zero e he x n heq]

/-- Every nonempty countable metrizable topological space $X$ with no isolated points
(`PerfectSpace X`) admits a dense linear order without endpoints whose order topology coincides
with the given topology of $X$. -/
theorem exists_linearOrder_orderTopology_of_countable_metrizable
    (X : Type*) [tX : TopologicalSpace X] [Nonempty X] [Countable X] [MetrizableSpace X]
    [PerfectSpace X] :
    ∃ _ : LinearOrder X, DenselyOrdered X ∧ NoMinOrder X ∧ NoMaxOrder X ∧ OrderTopology X := by
  classical
  let mX : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨e, he⟩ := exists_surjective_nat X
  let seq : X → ℕ → SierpinskiStep := sierpinskiSeq e he
  let f : X → SierpinskiPath := sierpinskiCode e he
  have hf_eq (z : X) : f z = toLex (seq z) := rfl
  have hf_inj : Injective f := sierpinskiCode_injective e he
  let linX : LinearOrder X := LinearOrder.lift' f hf_inj
  have hlt_iff (x y : X) :
      @LT.lt X linX.toLT x y ↔ Pi.Lex (· < ·) (· < ·) (seq x) (seq y) := Iff.rfl
  have hle_iff (x y : X) : @LE.le X linX.toLE x y ↔ toLex (seq x) ≤ toLex (seq y) := Iff.rfl
  have hex_left (n : ℕ) (w : Fin n → SierpinskiStep)
      (hne : (sierpinskiNode e he n w).Nonempty) :
      ∃ z ∈ sierpinskiNode e he n w, seq z n = toLex (0, 0) := by
    have hspec := sierpinskiChildren_spec e he (isClopen_sierpinskiNode e he n w) hne n
    obtain ⟨z, hz⟩ := hspec.2.2.2.2.2.1
    rw [← sierpinskiNode_snoc] at hz
    have hz_w : z ∈ sierpinskiNode e he n w := by
      simpa only [Fin.init_snoc] using sierpinskiNode_succ_subset e he n _ hz
    let w' : Fin (n + 1) → SierpinskiStep := Fin.snoc w (toLex (0, 0))
    have hpref := (mem_sierpinskiNode_iff_prefix_eq e he z (n + 1) w').mp hz
    have hlast := congr_fun hpref (Fin.last n)
    simp only [Fin.val_last, w', Fin.snoc_last] at hlast
    exact ⟨z, hz_w, hlast⟩
  have hex_right (n : ℕ) (w : Fin n → SierpinskiStep)
      (hne : (sierpinskiNode e he n w).Nonempty) :
      ∃ z ∈ sierpinskiNode e he n w, seq z n = toLex (2, 0) := by
    have hspec := sierpinskiChildren_spec e he (isClopen_sierpinskiNode e he n w) hne n
    obtain ⟨z, hz⟩ := hspec.2.2.2.2.2.2.1
    rw [← sierpinskiNode_snoc] at hz
    have hz_w : z ∈ sierpinskiNode e he n w := by
      simpa only [Fin.init_snoc] using sierpinskiNode_succ_subset e he n _ hz
    let w' : Fin (n + 1) → SierpinskiStep := Fin.snoc w (toLex (2, 0))
    have hpref := (mem_sierpinskiNode_iff_prefix_eq e he z (n + 1) w').mp hz
    have hlast := congr_fun hpref (Fin.last n)
    simp only [Fin.val_last, w', Fin.snoc_last] at hlast
    exact ⟨z, hz_w, hlast⟩
  have hex_bounds_in_node (x : X) (N : ℕ) :
      ∃ l r : X,
        l ∈ sierpinskiNode e he N (fun i : Fin N ↦ seq x i.val) ∧
        r ∈ sierpinskiNode e he N (fun i : Fin N ↦ seq x i.val) ∧
        Pi.Lex (· < ·) (· < ·) (seq l) (seq x) ∧
        Pi.Lex (· < ·) (· < ·) (seq x) (seq r) := by
    obtain ⟨m₁, hm₁⟩ := he x
    let n : ℕ := max N m₁
    have hN_le : N ≤ n := le_max_left N m₁
    have hm₁_le : m₁ ≤ n := le_max_right N m₁
    let wn : Fin n → SierpinskiStep := fun i ↦ seq x i.val
    have hxn : x ∈ sierpinskiNode e he n wn := mem_sierpinskiNode_seq e he x n
    have hspec := sierpinskiChildren_spec e he (isClopen_sierpinskiNode e he n wn) ⟨x, hxn⟩ n
    have hxF : x ∈ e '' Iic n := ⟨m₁, hm₁_le, hm₁⟩
    have hx_succ : x ∈ sierpinskiChildren e he (sierpinskiNode e he n wn) n (seq x n) := by
      rw [← sierpinskiNode_snoc, mem_sierpinskiNode_iff_prefix_eq]
      ext i
      refine Fin.lastCases (n := n)
        (motive := fun k ↦ sierpinskiSeq e he x k.val =
          Fin.snoc (α := fun _ ↦ SierpinskiStep) wn (seq x n) k) ?_ (fun j ↦ ?_) i
      · simp only [Fin.val_last, Fin.snoc_last, seq]
      · simp only [Fin.val_castSucc, Fin.snoc_castSucc, wn, seq]
    have hne0 : seq x n ≠ toLex (0, 0) := fun h0 ↦ by
      rw [h0] at hx_succ
      exact disjoint_left.mp hspec.2.2.2.2.2.2.2.2.2.2.1 hx_succ hxF
    have hne2 : seq x n ≠ toLex (2, 0) := fun h2 ↦ by
      rw [h2] at hx_succ
      exact disjoint_left.mp hspec.2.2.2.2.2.2.2.2.2.2.2 hx_succ hxF
    obtain ⟨l, hln, hl0⟩ := hex_left n wn ⟨x, hxn⟩
    obtain ⟨r, hrn, hr2⟩ := hex_right n wn ⟨x, hxn⟩
    have hl_pref := (mem_sierpinskiNode_iff_prefix_eq e he l n wn).mp hln
    have hr_pref := (mem_sierpinskiNode_iff_prefix_eq e he r n wn).mp hrn
    have hlN : l ∈ sierpinskiNode e he N (fun i : Fin N ↦ seq x i.val) := by
      rw [mem_sierpinskiNode_iff_prefix_eq]
      ext i
      exact congr_fun hl_pref ⟨i.val, i.isLt.trans_le hN_le⟩
    have hrN : r ∈ sierpinskiNode e he N (fun i : Fin N ↦ seq x i.val) := by
      rw [mem_sierpinskiNode_iff_prefix_eq]
      ext i
      exact congr_fun hr_pref ⟨i.val, i.isLt.trans_le hN_le⟩
    refine ⟨l, r, hlN, hrN, ?_, ?_⟩
    · refine ⟨n, fun j hj ↦ congr_fun hl_pref ⟨j, hj⟩, ?_⟩
      change seq l n < seq x n
      rw [hl0]
      exact lt_of_le_of_ne (toLex_zero_zero_le_sierpinskiSeq e he x n) hne0.symm
    · refine ⟨n, fun j hj ↦ (congr_fun hr_pref ⟨j, hj⟩).symm, ?_⟩
      change seq x n < seq r n
      rw [hr2]
      exact lt_of_le_of_ne (sierpinskiSeq_le_toLex_two_zero e he x n) hne2
  let _ : LinearOrder X := linX
  have hNoMin : NoMinOrder X := ⟨fun x ↦ by
    obtain ⟨l, _, _, _, hlx, _⟩ := hex_bounds_in_node x 0
    exact ⟨l, (hlt_iff l x).mpr hlx⟩⟩
  have hNoMax : NoMaxOrder X := ⟨fun x ↦ by
    obtain ⟨_, r, _, _, _, hxr⟩ := hex_bounds_in_node x 0
    exact ⟨r, (hlt_iff x r).mpr hxr⟩⟩
  have hDense : DenselyOrdered X := ⟨fun x y hxy ↦ by
    rcases (hlt_iff x y).mp hxy with ⟨n, hpref, hlt_n⟩
    obtain ⟨_, z, _, hz_mem, _, hxz⟩ := hex_bounds_in_node x (n + 1)
    have hz_pref := (mem_sierpinskiNode_iff_prefix_eq e he z (n + 1)
      (fun i : Fin (n + 1) ↦ seq x i.val)).mp hz_mem
    refine ⟨z, (hlt_iff x z).mpr hxz, (hlt_iff z y).mpr ⟨n, fun j hj ↦ ?_, ?_⟩⟩
    · have hj' : seq z j = seq x j := congr_fun hz_pref ⟨j, hj.trans (Nat.lt_succ_self n)⟩
      exact hj'.trans (hpref j hj)
    · have hn' : seq z n = seq x n := congr_fun hz_pref ⟨n, Nat.lt_succ_self n⟩
      change seq z n < seq y n
      rwa [hn']⟩
  have hOrderTop : OrderTopology X := by
    refine ⟨TopologicalSpace.ext_nhds fun x ↦ le_antisymm ?_ ?_⟩
    · rw [nhds_generateFrom]
      refine le_iInf₂ fun s hs ↦ ?_
      rcases hs with ⟨hx_s, a, rfl | rfl⟩
      · rcases (hlt_iff a x).mp hx_s with ⟨n, hpref, hlt_n⟩
        let U := sierpinskiNode e he (n + 1) (fun i : Fin (n + 1) ↦ seq x i.val)
        have hUo : IsOpen U := (isClopen_sierpinskiNode e he (n + 1) _).isOpen
        have hxU : x ∈ U := mem_sierpinskiNode_seq e he x (n + 1)
        rw [le_principal_iff]
        refine Filter.mem_of_superset (hUo.mem_nhds hxU) fun y hyU ↦ (hlt_iff a y).mpr ?_
        have hy_pref := (mem_sierpinskiNode_iff_prefix_eq e he y (n + 1) _).mp hyU
        refine ⟨n, fun j hj ↦ ?_, ?_⟩
        · have hj' : seq y j = seq x j := congr_fun hy_pref ⟨j, hj.trans (Nat.lt_succ_self n)⟩
          exact (hpref j hj).trans hj'.symm
        · have hn' : seq y n = seq x n := congr_fun hy_pref ⟨n, Nat.lt_succ_self n⟩
          change seq a n < seq y n
          rwa [hn']
      · rcases (hlt_iff x a).mp hx_s with ⟨n, hpref, hlt_n⟩
        let U := sierpinskiNode e he (n + 1) (fun i : Fin (n + 1) ↦ seq x i.val)
        have hUo : IsOpen U := (isClopen_sierpinskiNode e he (n + 1) _).isOpen
        have hxU : x ∈ U := mem_sierpinskiNode_seq e he x (n + 1)
        rw [le_principal_iff]
        refine Filter.mem_of_superset (hUo.mem_nhds hxU) fun y hyU ↦ (hlt_iff y a).mpr ?_
        have hy_pref := (mem_sierpinskiNode_iff_prefix_eq e he y (n + 1) _).mp hyU
        refine ⟨n, fun j hj ↦ ?_, ?_⟩
        · have hj' : seq y j = seq x j := congr_fun hy_pref ⟨j, hj.trans (Nat.lt_succ_self n)⟩
          exact hj'.trans (hpref j hj)
        · have hn' : seq y n = seq x n := congr_fun hy_pref ⟨n, Nat.lt_succ_self n⟩
          change seq y n < seq a n
          rwa [hn']
    · intro V hV
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      obtain ⟨l, r, hlN, hrN, hlx, hxr⟩ := hex_bounds_in_node x (N + 1)
      have hl_pref := (mem_sierpinskiNode_iff_prefix_eq e he l (N + 1) _).mp hlN
      have hr_pref := (mem_sierpinskiNode_iff_prefix_eq e he r (N + 1) _).mp hrN
      have hIoi_open : @IsOpen X (Preorder.topology X) (Ioi l) :=
        isOpen_generateFrom_of_mem ⟨l, Or.inl rfl⟩
      have hIio_open : @IsOpen X (Preorder.topology X) (Iio r) :=
        isOpen_generateFrom_of_mem ⟨r, Or.inr rfl⟩
      have hIoo_mem : Ioo l r ∈ @nhds X (Preorder.topology X) x :=
        @IsOpen.mem_nhds X (Preorder.topology X) x (Ioo l r)
          (@IsOpen.inter X (Preorder.topology X) _ _ hIoi_open hIio_open)
          ⟨(hlt_iff l x).mpr hlx, (hlt_iff x r).mpr hxr⟩
      refine Filter.mem_of_superset hIoo_mem fun y ⟨hly, hyr⟩ ↦ hball ?_
      have hyN : y ∈ sierpinskiNode e he (N + 1) (fun i : Fin (N + 1) ↦ seq x i.val) := by
        rw [mem_sierpinskiNode_iff_prefix_eq]
        ext ⟨i, hi⟩
        induction i using Nat.strong_induction_on with
        | ind i ihi =>
          have hpre_l : ∀ j < i, seq l j = seq y j := fun j hj ↦
            (congr_fun hl_pref ⟨j, hj.trans hi⟩).trans (ihi j hj (hj.trans hi)).symm
          have hpre_r : ∀ j < i, seq y j = seq r j := fun j hj ↦
            (ihi j hj (hj.trans hi)).trans (congr_fun hr_pref ⟨j, hj.trans hi⟩).symm
          have hle1 : seq l i ≤ seq y i :=
            Pi.apply_le_of_toLex ((hle_iff l y).mp hly.le) hpre_l
          have hle2 : seq y i ≤ seq r i :=
            Pi.apply_le_of_toLex ((hle_iff y r).mp hyr.le) hpre_r
          have hl_eq : seq l i = seq x i := congr_fun hl_pref ⟨i, hi⟩
          have hr_eq : seq r i = seq x i := congr_fun hr_pref ⟨i, hi⟩
          exact le_antisymm (hle2.trans_eq hr_eq) (hl_eq ▸ hle1)
      have hxN : x ∈ sierpinskiNode e he (N + 1) (fun i : Fin (N + 1) ↦ seq x i.val) :=
        mem_sierpinskiNode_seq e he x (N + 1)
      rw [Metric.mem_ball]
      exact (sierpinskiNode_diam_lt e he N _ hyN hxN).trans hN
  exact ⟨linX, hDense, hNoMin, hNoMax, hOrderTop⟩

end TreeConstruction

/-! ### Sierpiński's theorem and subspace variants -/

section SierpinskiTheorem

/-- **Sierpiński's Theorem** (constructive existence direction, 1920): every nonempty countable
metrizable topological space with no isolated points (`PerfectSpace`) is homeomorphic to the space
of rational numbers $\mathbb{Q}$. -/
theorem nonempty_homeomorph_rat_of_countable_metrizable
    (X : Type*) [TopologicalSpace X] [Nonempty X] [Countable X] [MetrizableSpace X]
    [PerfectSpace X] :
    Nonempty (X ≃ₜ ℚ) := by
  obtain ⟨linX, hDense, hNoMin, hNoMax, hOrderTop⟩ :=
    exists_linearOrder_orderTopology_of_countable_metrizable X
  obtain ⟨iso⟩ := Order.iso_of_countable_dense X ℚ
  exact ⟨iso.toHomeomorph⟩

/-- **Sierpiński's Topological Characterization of $\mathbb{Q}$** (1920): a topological space $X$
is homeomorphic to $\mathbb{Q}$ if and only if $X$ is nonempty, countable, metrizable, and has no
isolated points (`PerfectSpace X`). -/
theorem nonempty_homeomorph_rat_iff (X : Type*) [TopologicalSpace X] :
    Nonempty (X ≃ₜ ℚ) ↔ Nonempty X ∧ Countable X ∧ MetrizableSpace X ∧ PerfectSpace X where
  mp := fun ⟨e⟩ ↦
    ⟨⟨e.symm 0⟩,
      e.injective.countable,
      e.isEmbedding.metrizableSpace,
      e.perfectSpace_iff.mpr perfectSpace_rat⟩
  mpr := fun ⟨_, _, _, _⟩ ↦ nonempty_homeomorph_rat_of_countable_metrizable X

/-- Isolated-point formulation of Sierpiński's theorem: a topological space $X$ is homeomorphic to
$\mathbb{Q}$ if and only if $X$ is nonempty, countable, metrizable, and no singleton $\{x\}$ is
open in $X$. -/
theorem nonempty_homeomorph_rat_iff_forall_not_isOpen_singleton
    (X : Type*) [TopologicalSpace X] :
    Nonempty (X ≃ₜ ℚ) ↔
      Nonempty X ∧ Countable X ∧ MetrizableSpace X ∧ ∀ x : X, ¬ IsOpen ({x} : Set X) := by
  rw [nonempty_homeomorph_rat_iff, perfectSpace_iff_forall_not_isOpen_singleton]

/-- Subspace form of Sierpiński's theorem in a metrizable ambient space: a subset $Y \subseteq X$
is homeomorphic (in the subspace topology) to $\mathbb{Q}$ if and only if $Y$ is nonempty,
countable, and its subspace topology is a `PerfectSpace`. -/
theorem nonempty_subtype_homeomorph_rat_iff {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    (Y : Set X) :
    Nonempty (Y ≃ₜ ℚ) ↔ Y.Nonempty ∧ Y.Countable ∧ PerfectSpace Y := by
  rw [nonempty_homeomorph_rat_iff Y, nonempty_coe_sort, countable_coe_iff]
  exact ⟨fun ⟨hne, hcnt, _, hperf⟩ ↦ ⟨hne, hcnt, hperf⟩,
    fun ⟨hne, hcnt, hperf⟩ ↦ ⟨hne, hcnt, inferInstance, hperf⟩⟩

/-- Subspace `Preperfect` form of Sierpiński's theorem in a metrizable ambient space: a subset
$Y \subseteq X$ is homeomorphic to $\mathbb{Q}$ if and only if $Y$ is nonempty, countable, and
dense-in-itself (`Preperfect Y`). -/
theorem nonempty_subtype_homeomorph_rat_iff_preperfect {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] (Y : Set X) :
    Nonempty (Y ≃ₜ ℚ) ↔ Y.Nonempty ∧ Y.Countable ∧ Preperfect Y := by
  rw [nonempty_subtype_homeomorph_rat_iff, preperfect_iff_perfectSpace_subtype]

end SierpinskiTheorem

/-! ### Positive and negative concrete witnesses -/

section ConcreteWitnesses

/-- Positive witness: $\mathbb{Q}$ is homeomorphic to itself. -/
theorem nonempty_homeomorph_rat_self : Nonempty (ℚ ≃ₜ ℚ) :=
  ⟨Homeomorph.refl ℚ⟩

/-- Positive subspace witness: the rational numbers in the open unit interval
$(0, 1) \cap \mathbb{Q} \subseteq \mathbb{R}$ are homeomorphic to $\mathbb{Q}$. -/
theorem nonempty_ratInIooZeroOne_homeomorph_rat :
    Nonempty ((Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ) : Set ℝ) ≃ₜ ℚ) := by
  rw [nonempty_subtype_homeomorph_rat_iff_preperfect]
  refine ⟨⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ⟨1 / 2, by push_cast; rfl⟩⟩, ?_, ?_⟩
  · exact (countable_range ((↑) : ℚ → ℝ)).mono inter_subset_right
  · rw [preperfect_iff_nhds]
    rintro x ⟨hxIoo, q, rfl⟩ U hU
    have hmem : Ioo (0 : ℝ) 1 ∩ U ∈ 𝓝 (q : ℝ) := inter_mem (isOpen_Ioo.mem_nhds hxIoo) hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
    obtain ⟨r, hqr, hrlt⟩ := exists_rat_btwn (lt_add_of_pos_right (q : ℝ) hε)
    have hqr_cast : (q : ℝ) < (r : ℝ) := Rat.cast_lt.mpr
      (by exact_mod_cast hqr)
    have hdist : (r : ℝ) ∈ Metric.ball (q : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hqr)]
      linarith
    have hr_mem : (r : ℝ) ∈ Ioo (0 : ℝ) 1 ∩ U := hball hdist
    exact ⟨(r : ℝ), ⟨hr_mem.2, ⟨hr_mem.1, ⟨r, rfl⟩⟩⟩, ne_of_gt hqr⟩

/-- Negative witness (failure of `PerfectSpace`): the discrete space $\mathbb{N}$ is not
homeomorphic to $\mathbb{Q}$. -/
theorem not_nonempty_nat_homeomorph_rat : ¬ Nonempty (ℕ ≃ₜ ℚ) := by
  rw [nonempty_homeomorph_rat_iff_forall_not_isOpen_singleton]
  rintro ⟨_, _, _, hno⟩
  exact hno 0 (isOpen_discrete {0})

/-- Negative witness (failure of `Countable`): the real line $\mathbb{R}$ is not homeomorphic to
$\mathbb{Q}$. -/
theorem not_nonempty_real_homeomorph_rat : ¬ Nonempty (ℝ ≃ₜ ℚ) := by
  rw [nonempty_homeomorph_rat_iff]
  rintro ⟨_, hcnt, _, _⟩
  have hIoo : (Ioo (0 : ℝ) 1).Countable := to_countable (Ioo (0 : ℝ) 1)
  rw [Cardinal.Real.Ioo_countable_iff] at hIoo
  linarith

end ConcreteWitnesses

end TopologicalSpace
