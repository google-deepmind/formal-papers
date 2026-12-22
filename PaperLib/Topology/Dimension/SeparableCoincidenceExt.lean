/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Dimension.InductiveDimension

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.LocalDimension
import PaperLib.Topology.Dimension.MetricCompactification
import PaperLib.Topology.Dimension.OstrandColoring
import PaperLib.Topology.Dimension.TotallyNormal
import PaperLib.Topology.Dimension.ZeroDimensional
import PaperLib.Topology.Metrizable.HilbertCube

/-!
# Coincidence of Topological Dimensions on Separable Metrizable Spaces

On every separable metrizable space $X$, the small inductive dimension $\mathrm{ind}(X)$, the large
inductive dimension $\mathrm{Ind}(X)$, and the Lebesgue covering dimension $\dim X$ coincide. All
results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Ostrand separator theorem** on compact pseudometric spaces:
   $\dim X < m \implies \mathrm{Ind}(X) < m$, and hence $\mathrm{Ind}(X) = \dim X$.
2. **Separable metrizable coincidence**: $\dim < m \implies \mathrm{ind} < m$ via Hurewicz's
   dimension-preserving metric compactification, $\mathrm{ind} < m \implies \mathrm{Ind} < m$
   via Lindelöf countable covers and Kuratowski–Sierpiński open subtraction, together with all six
   `LT`/`LE` equivalences and all three `WithBot ℕ∞` dimension equalities.
3. **Countable closed sum theorems** for `HasSmallInductiveDimensionLT`/`LE`,
   `HasLargeInductiveDimensionLT`/`LE`, `smallInductiveDimension`, and `largeInductiveDimension`.
4. **Dimension evaluations on standard metric spaces**: compact intervals $[a, b]$ ($a < b$),
   Cantor space $\mathbb{N} \to \mathrm{Bool}$, unit $k$-cubes $[0, 1]^k$, and failure of
   zero-dimensionality on $[0, 1]^2$.

## Main results

- `HasCoveringDimLT.hasLargeInductiveDimensionLT_of_compactSpace`,
  `Topology.largeInductiveDimension_eq_coveringDim_of_compactSpace`: Ostrand's separator theorem
  and $\mathrm{Ind}(X) = \dim X$ on compact pseudometric spaces.
- `HasCoveringDimLT.hasSmallInductiveDimensionLT_of_separable_metrizable`,
  `HasSmallInductiveDimensionLT.hasLargeInductiveDimensionLT_of_separable_metrizable`: the two
  nontrivial implications closing $\mathrm{ind} \le \mathrm{Ind} \le \dim \le \mathrm{ind}$ on
  separable metrizable spaces.
- `Topology.smallInductiveDimension_eq_largeInductiveDimension`,
  `Topology.largeInductiveDimension_eq_coveringDim`,
  `Topology.smallInductiveDimension_eq_coveringDim`: full equality
  $\mathrm{ind}(X) = \mathrm{Ind}(X) = \dim X$ in `WithBot ℕ∞`.
- `Topology.smallInductiveDimension_eq_iSup_of_countable_isClosed_cover`,
  `Topology.largeInductiveDimension_eq_iSup_of_countable_isClosed_cover`: countable closed sum
  theorems for small and large inductive dimensions.

## Implementation notes

The compact pseudometric separator construction inductively refines a pair of open sets with
disjoint closures against shrinking Ostrand colorings of mesh $< (k + 1)^{-1}$, forcing the
frontier of the limiting open set to avoid color $0$ at every scale and hence to satisfy the
compact pseudometric mesh criterion for $\dim < n$. Order equalities in `WithBot ℕ∞` are deduced
from mutual equivalences of strict natural-number upper bounds.

## References

- R. Engelking, *Theory of Dimensions, Finite and Infinite*, Sigma Series in Pure Mathematics,
  vol. 10, Heldermann Verlag, Lemgo, 1995. ISBN `3-88538-010-2`, Zbl `0872.54002`.
- W. Hurewicz and H. Wallman, *Dimension Theory*, Princeton Mathematical Series, vol. 4,
  Princeton University Press, Princeton, NJ, 1941. DOI `10.1515/9781400875665`.
- P. A. Ostrand, *Covering dimension in general spaces*, General Topology and its Applications 1
  (1971), 209–221. DOI `10.1016/0016-660x(71)90093-6`.
- A. R. Pears, *Dimension Theory of General Spaces*, Cambridge University Press, Cambridge, 1975.
  ISBN `0-521-20515-8`.
* Ivan Mitrofanov, *Total orders on compact metric spaces and covering dimension*,
  arXiv:2206.06099 (2022) (source licensed under CC BY 4.0).

## Tags

dimension theory, small inductive dimension, large inductive dimension, covering dimension,
separable metrizable space, Ostrand separator, countable closed sum theorem
-/

public section

open Function Set Filter Topology TopologicalSpace

universe u

/-! ### 1. Ostrand separator theorem on compact pseudometric spaces -/

private lemma withBot_enat_le_of_lt_imp {a b : WithBot ℕ∞}
    (h : ∀ m : ℕ, b < m → a < m) : a ≤ b := by
  induction b using WithBot.recBotCoe with
  | bot =>
    have ha : a < ((0 : ℕ∞) : WithBot ℕ∞) := h 0 (WithBot.bot_lt_coe 0)
    induction a using WithBot.recBotCoe with
    | bot => exact le_rfl
    | coe a' =>
      exact False.elim (not_lt_of_ge (WithBot.coe_le_coe.mpr (bot_le : (0 : ℕ∞) ≤ a')) ha)
  | coe b' =>
    by_cases hb : b' = ⊤
    · subst hb; exact le_top
    · obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hb
      have ha : a < ((k + 1 : ℕ) : WithBot ℕ∞) := h (k + 1) (by exact_mod_cast k.lt_add_one)
      induction a using WithBot.recBotCoe with
      | bot => exact bot_le
      | coe a' =>
        by_cases ha' : a' = ⊤
        · subst ha'; exact False.elim (not_lt_of_ge (WithBot.coe_le_coe.mpr le_top) ha)
        · obtain ⟨j, rfl⟩ := ENat.ne_top_iff_exists.mp ha'
          exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast ha : j < k + 1)

private lemma withBot_enat_eq_of_lt_iff {a b : WithBot ℕ∞}
    (h : ∀ m : ℕ, a < m ↔ b < m) : a = b :=
  le_antisymm (withBot_enat_le_of_lt_imp fun m hm ↦ (h m).mpr hm)
    (withBot_enat_le_of_lt_imp fun m hm ↦ (h m).mp hm)

section OstrandSeparator

private lemma exists_pos_forall_le_dist_of_isClosed_disjoint {X : Type u} [PseudoMetricSpace X]
    [CompactSpace X] {P Q : Set X} (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : Disjoint P Q) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ P, ∀ y ∈ Q, d ≤ dist x y := by
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · exact ⟨1, zero_lt_one, fun _ _ _ hy ↦ False.elim hy⟩
  obtain ⟨x₀, hx₀P, hx₀min⟩ :=
    hP.isCompact.exists_isMinOn hPne (Metric.continuous_infDist_pt Q).continuousOn
  exact ⟨Metric.infDist x₀ Q,
    (hQ.notMem_iff_infDist_pos hQne).mp (Set.disjoint_left.mp hPQ hx₀P),
    fun x hxP y hyQ ↦ (hx₀min hxP).trans (Metric.infDist_le_dist_of_mem hyQ)⟩

private structure DisjointClosurePair (X : Type u) [TopologicalSpace X] where
  left : Set X
  right : Set X
  isOpen_left : IsOpen left
  isOpen_right : IsOpen right
  disjoint_closure : Disjoint (closure left) (closure right)

private lemma exists_disjoint_closure_open_sep {X : Type u} [TopologicalSpace X] [NormalSpace X]
    {P Q : Set X} (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : Disjoint P Q) :
    ∃ p : DisjointClosurePair X, P ⊆ p.left ∧ Q ⊆ p.right := by
  obtain ⟨U, hUo, hPU, hUclQ⟩ :=
    normal_exists_closure_subset hP hQ.isOpen_compl hPQ.subset_compl_right
  obtain ⟨W, hWo, hQW, hWclU⟩ := normal_exists_closure_subset hQ isClosed_closure.isOpen_compl
    fun y hy hycl ↦ hUclQ hycl hy
  exact ⟨⟨U, W, hUo, hWo, Set.disjoint_left.mpr fun x hxU hxW ↦ hWclU hxW hxU⟩, hPU, hQW⟩

private structure OstrandSeparatorStep {X : Type u} [PseudoMetricSpace X] (n k : ℕ)
    (st : DisjointClosurePair X) where
  next : DisjointClosurePair X
  coloring : Fin (n + 1) → Finset (Set X)
  left_subset : st.left ⊆ next.left
  right_subset : st.right ⊆ next.right
  pairwise_disjoint : ∀ c, (coloring c : Set (Set X)).Pairwise Disjoint
  mem_spec : ∀ c, ∀ F ∈ coloring c,
    IsClosed F ∧ Bornology.IsBounded F ∧ Metric.diam F < 1 / (k + 1 : ℝ)
  covers : ∀ x : X,
    1 ≤ ({c : Fin (n + 1) | ∃ F ∈ coloring c, x ∈ F} : Set (Fin (n + 1))).ncard
  color_zero_subset : ∀ F ∈ coloring 0, F ⊆ next.left ∪ next.right

private lemma exists_ostrand_separator_step {X : Type u} [PseudoMetricSpace X] [CompactSpace X]
    {n : ℕ} (h : HasCoveringDimLT X (n + 1)) (k : ℕ) (st : DisjointClosurePair X) :
    Nonempty (OstrandSeparatorStep n k st) := by
  classical
  let P := closure st.left
  let Q := closure st.right
  obtain ⟨d, hd_pos, hd_le⟩ := exists_pos_forall_le_dist_of_isClosed_disjoint
    isClosed_closure isClosed_closure st.disjoint_closure
  let δ : ℝ := min (1 / (k + 1 : ℝ)) d
  have hδ : 0 < δ := lt_min (by positivity) hd_pos
  obtain ⟨C, hCdisj, hCprop, hCcov⟩ := h.exists_finset_ostrand_diam_lt hδ 0
  let C0P := (C 0).filter fun F ↦ Disjoint F Q
  let C0Q := (C 0).filter fun F ↦ ¬ Disjoint F Q
  let P' := P ∪ ⋃ F ∈ C0P, F
  let Q' := Q ∪ ⋃ F ∈ C0Q, F
  have hP'c : IsClosed P' := isClosed_closure.union <|
    C0P.finite_toSet.isClosed_biUnion fun F hF ↦ (hCprop 0 F (Finset.mem_filter.mp hF).1).1
  have hQ'c : IsClosed Q' := isClosed_closure.union <|
    C0Q.finite_toSet.isClosed_biUnion fun F hF ↦ (hCprop 0 F (Finset.mem_filter.mp hF).1).1
  have hP'Q' : Disjoint P' Q' := by
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨st.disjoint_closure, ?_⟩,
      disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · refine Set.disjoint_iUnion₂_right.mpr fun F hFQ ↦
        Set.disjoint_left.mpr fun x hxP hxF ↦ ?_
      obtain ⟨y, hyF, hyQ⟩ := Set.not_disjoint_iff.mp (Finset.mem_filter.mp hFQ).2
      obtain ⟨-, hFbdd, hFdiam⟩ := hCprop 0 F (Finset.mem_filter.mp hFQ).1
      exact ((Metric.dist_le_diam_of_mem hFbdd hxF hyF).trans_lt
        (hFdiam.trans_le (min_le_right _ _))).not_ge (hd_le x hxP y hyQ)
    · exact Set.disjoint_iUnion₂_left.mpr fun F hFP ↦ (Finset.mem_filter.mp hFP).2
    · refine Set.disjoint_iUnion₂_left.mpr fun F₁ hF₁ ↦ Set.disjoint_iUnion₂_right.mpr
        fun F₂ hF₂ ↦ hCdisj 0 (Finset.mem_filter.mp hF₁).1 (Finset.mem_filter.mp hF₂).1
          fun heq ↦ (Finset.mem_filter.mp hF₂).2 (heq ▸ (Finset.mem_filter.mp hF₁).2)
  obtain ⟨next, hP'U', hQ'W'⟩ := exists_disjoint_closure_open_sep hP'c hQ'c hP'Q'
  refine ⟨⟨next, C,
    subset_closure.trans (subset_union_left.trans hP'U'),
    subset_closure.trans (subset_union_left.trans hQ'W'),
    hCdisj, fun c F hF ↦ ?_, hCcov, fun F hF x hxF ↦ ?_⟩⟩
  · obtain ⟨hFc, hFbdd, hFdiam⟩ := hCprop c F hF
    exact ⟨hFc, hFbdd, hFdiam.trans_le (min_le_left (1 / (k + 1 : ℝ)) d)⟩
  · by_cases hFQ : Disjoint F Q
    · exact Or.inl <|
        hP'U' (Or.inr (mem_iUnion₂.mpr ⟨F, Finset.mem_filter.mpr ⟨hF, hFQ⟩, hxF⟩))
    · exact Or.inr <|
        hQ'W' (Or.inr (mem_iUnion₂.mpr ⟨F, Finset.mem_filter.mpr ⟨hF, hFQ⟩, hxF⟩))

private lemma ostrand_frontier_hasCoveringDimLT {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {n : ℕ} (S : Set X) (hS : IsClosed S)
    (hcover : ∀ k : ℕ, ∃ C : Fin (n + 1) → Finset (Set X),
      (∀ c, (C c : Set (Set X)).Pairwise Disjoint) ∧
      (∀ c, ∀ F ∈ C c, IsClosed F ∧ Bornology.IsBounded F ∧
        Metric.diam F < 1 / (k + 1 : ℝ)) ∧
      (∀ x : X, 1 ≤ ({c : Fin (n + 1) | ∃ F ∈ C c, x ∈ F} : Set (Fin (n + 1))).ncard) ∧
      ∀ x ∈ S, ∀ F ∈ C 0, x ∉ F) :
    HasCoveringDimLT S n := by
  classical
  cases n with
  | zero =>
    obtain ⟨C, -, -, hcov, hmiss⟩ := hcover 0
    have : IsEmpty S := ⟨fun x ↦ by
      obtain ⟨c, F, hFC, hxF⟩ :=
        (Set.ncard_pos (toFinite _)).mp (lt_of_lt_of_le Nat.zero_lt_one (hcov x.val))
      exact hmiss x.val x.property F ((Fin.ext (by omega) : c = 0) ▸ hFC) hxF⟩
    exact hasCoveringDimLT_of_isEmpty S 0
  | succ m =>
    have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
    refine Metric.hasCoveringDimLT_iff_forall_pos_exists_isOpen_cover.mpr fun ε hε ↦ ?_
    -- Step 1: pick a coloring of mesh `< ε / 2` and swell each nonzero color class in `S`.
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨C, hCdisj, hCprop, hCcov, hCmiss⟩ := hcover k
    let CF : Fin (m + 1) → Finset (Set X) := fun c ↦ (C c.succ).filter Set.Nonempty
    let ι := Σ c : Fin (m + 1), {F : Set X // F ∈ CF c}
    let Uraw : ι → Set S := fun i ↦ {y : S | Metric.infDist y.val i.2.val < ε / 4}
    have hsw (c : Fin (m + 1)) : ∃ Vc : {F : Set X // F ∈ CF c} → Set S,
        (∀ F, IsOpen (Vc F)) ∧ (∀ F, (Subtype.val : S → X) ⁻¹' F.val ⊆ Vc F) ∧
        (∀ F, closure (Vc F) ⊆ Uraw ⟨c, F⟩) ∧ ∀ y : S, {F | y ∈ Vc F}.ncard ≤ 1 := by
      obtain ⟨Vc, hVc_o, hVc_s, hVc_cl, -, hVc_card⟩ := exists_open_swelling_of_isClosed
        (C := fun F : {F : Set X // F ∈ CF c} ↦ (Subtype.val : S → X) ⁻¹' F.val)
        (U := fun F ↦ Uraw ⟨c, F⟩)
        (fun F ↦ (hCprop c.succ F.val (Finset.mem_filter.mp F.property).1).1.preimage
          continuous_subtypeVal)
        (fun F ↦ isOpen_Iio.preimage ((Metric.continuous_infDist_pt F.val).comp
          continuous_subtypeVal))
        (fun F y hy ↦ by
          change Metric.infDist y.val F.val < ε / 4
          rw [Metric.infDist_zero_of_mem (mem_preimage.mp hy)]; linarith)
        fun y ↦ by
          by_cases hex : ∃ F : {F : Set X // F ∈ CF c}, y.val ∈ F.val
          · obtain ⟨F₀, hF₀⟩ := hex
            refine (Set.ncard_le_ncard (t := {F₀}) fun F hF ↦ mem_singleton_iff.mpr ?_
              ).trans_eq (Set.ncard_singleton F₀)
            by_contra hne
            exact Set.disjoint_left.mp (hCdisj c.succ (Finset.mem_filter.mp F.property).1
              (Finset.mem_filter.mp F₀.property).1 fun h ↦ hne (Subtype.ext h)) hF hF₀
          · rw [show {F : {F : Set X // F ∈ CF c} | y ∈ Subtype.val ⁻¹' F.val} = ∅ from
              eq_empty_iff_forall_notMem.mpr fun F hF ↦ hex ⟨F, hF⟩, Set.ncard_empty]
            exact Nat.zero_le 1
      exact ⟨Vc, hVc_o, hVc_s, hVc_cl, hVc_card⟩
    choose Vc hVc_open hVc_sup hVc_cl hVc_card using hsw
    let e := Fintype.equivFin ι
    refine ⟨Fintype.card ι, fun j ↦ Vc (e.symm j).1 (e.symm j).2,
      fun j ↦ hVc_open _ _, eq_univ_of_forall fun y ↦ ?_, fun y ↦ ?_, fun j y hy z hz ↦ ?_⟩
    · -- Step 2: every point of `S` avoids color `0` and is covered by some nonzero color class.
      obtain ⟨c, F, hFC, hyF⟩ :=
        (Set.ncard_pos (toFinite _)).mp (lt_of_lt_of_le Nat.zero_lt_one (hCcov y.val))
      rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c', rfl⟩
      · exact False.elim (hCmiss y.val y.property F hFC hyF)
      · have hFCF : F ∈ CF c' := Finset.mem_filter.mpr ⟨hFC, ⟨y.val, hyF⟩⟩
        let i₀ : ι := ⟨c', ⟨F, hFCF⟩⟩
        refine mem_iUnion.mpr ⟨e i₀, ?_⟩
        rw [e.symm_apply_apply i₀]; exact hVc_sup c' ⟨F, hFCF⟩ hyF
    · -- Step 3: pointwise multiplicity is at most `m + 1`, one set per nonzero color.
      let Sfin := Finset.univ.filter fun j : Fin (Fintype.card ι) ↦
        y ∈ Vc (e.symm j).1 (e.symm j).2
      let Ifin : Finset ι := Finset.univ.filter fun i : ι ↦ y ∈ Vc i.1 i.2
      have hcard_eq : {j : Fin (Fintype.card ι) |
          y ∈ Vc (e.symm j).1 (e.symm j).2}.ncard = Sfin.card := by
        rw [← Set.ncard_coe_finset Sfin]; congr 1; ext j; simp [Sfin]
      have hSfin_le : Sfin.card ≤ Ifin.card := Finset.card_le_card_of_injOn e.symm
        (fun j hj ↦ by simpa [Sfin, Ifin] using hj) fun _ _ _ _ h ↦ e.symm.injective h
      have hIfin_eq : Ifin = (Finset.univ : Finset (Fin (m + 1))).sigma fun c ↦
          Finset.univ.filter fun F : {F : Set X // F ∈ CF c} ↦ y ∈ Vc c F := by
        ext ⟨c, F⟩; dsimp only [Ifin]
        rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter]; simp
      rw [hcard_eq]; refine hSfin_le.trans ?_; rw [hIfin_eq, Finset.card_sigma]
      have hsum (c : Fin (m + 1)) :
          (Finset.univ.filter fun F : {F : Set X // F ∈ CF c} ↦ y ∈ Vc c F).card ≤ 1 := by
        rw [← Set.ncard_coe_finset]; simpa [Finset.coe_filter] using hVc_card c y
      exact (Finset.sum_le_sum fun c _ ↦ hsum c).trans_eq (by simp)
    · -- Step 4: each swelled neighborhood has diameter `< ε / 4 + ε / 2 + ε / 4 = ε`.
      let i := e.symm j
      obtain ⟨-, hFbdd, hFdiam⟩ := hCprop i.1.succ i.2.val (Finset.mem_filter.mp i.2.property).1
      obtain ⟨a, haF, hya⟩ := (Metric.infDist_lt_iff (Finset.mem_filter.mp i.2.property).2).mp
        ((subset_closure.trans (hVc_cl i.1 i.2)) hy)
      obtain ⟨b, hbF, hzb⟩ := (Metric.infDist_lt_iff (Finset.mem_filter.mp i.2.property).2).mp
        ((subset_closure.trans (hVc_cl i.1 i.2)) hz)
      have hab : dist a b < ε / 2 :=
        (Metric.dist_le_diam_of_mem hFbdd haF hbF).trans_lt (hFdiam.trans hk)
      change dist y.val z.val < ε
      linarith [dist_triangle y.val a z.val, dist_triangle a b z.val, dist_comm b z.val]

namespace HasCoveringDimLT

/-- **Ostrand separator theorem** (`HasCoveringDimLT` form): every compact pseudometric space
$X$ of covering dimension strictly less than $m$ satisfies `HasLargeInductiveDimensionLT X m`. -/
theorem hasLargeInductiveDimensionLT_of_compactSpace {X : Type u} [PseudoMetricSpace X]
    [CompactSpace X] {m : ℕ} (h : HasCoveringDimLT X m) : HasLargeInductiveDimensionLT X m := by
  classical
  induction m generalizing X with
  | zero => exact hasLargeInductiveDimensionLT_zero_iff.mpr (hasCoveringDimLT_zero_iff.mp h)
  | succ n ih =>
    rw [hasLargeInductiveDimensionLT_succ_iff]; intro A B hA hB hAB
    rcases A.eq_empty_or_nonempty with rfl | _
    · refine ⟨∅, isOpen_empty, Subset.rfl, by simp, ?_⟩; rw [frontier_empty]; infer_instance
    rcases B.eq_empty_or_nonempty with rfl | _
    · refine ⟨univ, isOpen_univ, subset_univ _, by simp, ?_⟩; rw [frontier_univ]; infer_instance
    -- Step 1: build an increasing sequence of disjoint-closure open pairs absorbing color `0`.
    obtain ⟨st₀, hAU₀, hBW₀⟩ := exists_disjoint_closure_open_sep hA hB hAB
    let step (k : ℕ) (st : DisjointClosurePair X) : OstrandSeparatorStep n k st :=
      Classical.choice (exists_ostrand_separator_step h k st)
    let seq : ℕ → DisjointClosurePair X := Nat.rec st₀ fun k st ↦ (step k st).next
    have hU_mono {r s : ℕ} (hrs : r ≤ s) : (seq r).left ⊆ (seq s).left := by
      induction hrs with
      | refl => exact Subset.rfl
      | @step s _ ih => exact ih.trans (step s _).left_subset
    have hW_mono {r s : ℕ} (hrs : r ≤ s) : (seq r).right ⊆ (seq s).right := by
      induction hrs with
      | refl => exact Subset.rfl
      | @step s _ ih => exact ih.trans (step s _).right_subset
    -- Step 2: take the limiting disjoint open sets `Ulim` and `Wlim`.
    let Ulim : Set X := ⋃ k : ℕ, (seq k).left
    let Wlim : Set X := ⋃ k : ℕ, (seq k).right
    have hUlim_open : IsOpen Ulim := isOpen_iUnion fun k ↦ (seq k).isOpen_left
    have hWlim_open : IsOpen Wlim := isOpen_iUnion fun k ↦ (seq k).isOpen_right
    have hdisj_UW : Disjoint Ulim Wlim := Set.disjoint_left.mpr fun x hxU hxW ↦ by
      obtain ⟨k₁, hk₁⟩ := mem_iUnion.mp hxU
      obtain ⟨k₂, hk₂⟩ := mem_iUnion.mp hxW
      exact Set.disjoint_left.mp (seq (max k₁ k₂)).disjoint_closure
        (subset_closure (hU_mono (le_max_left k₁ k₂) hk₁))
        (subset_closure (hW_mono (le_max_right k₁ k₂) hk₂))
    have hcl_sub : closure Ulim ⊆ Wlimᶜ :=
      closure_minimal hdisj_UW.subset_compl_right hWlim_open.isClosed_compl
    -- Step 3: `frontier Ulim` avoids color `0` at every scale, so `dim (frontier Ulim) < n`.
    have hmiss (k : ℕ) : ∀ x ∈ frontier Ulim, ∀ F ∈ (step k (seq k)).coloring 0, x ∉ F := by
      intro x hxF F hFC hx
      rcases (step k (seq k)).color_zero_subset F hFC hx with hxU | hxW
      · exact (hUlim_open.frontier_eq ▸ hxF).2 (mem_iUnion.mpr ⟨k + 1, hxU⟩)
      · exact hcl_sub hxF.1 (mem_iUnion.mpr ⟨k + 1, hxW⟩)
    refine ⟨Ulim, hUlim_open, hAU₀.trans (subset_iUnion (fun k ↦ (seq k).left) 0),
      Set.disjoint_left.mpr fun x hxcl hxB ↦
        hcl_sub hxcl (mem_iUnion.mpr ⟨0, hBW₀ hxB⟩), ?_⟩
    have : CompactSpace (frontier Ulim) :=
      isCompact_iff_compactSpace.mp isClosed_frontier.isCompact
    exact ih (ostrand_frontier_hasCoveringDimLT (frontier Ulim) isClosed_frontier fun k ↦
      ⟨(step k (seq k)).coloring, (step k (seq k)).pairwise_disjoint,
        (step k (seq k)).mem_spec, (step k (seq k)).covers, hmiss k⟩)

end HasCoveringDimLT

namespace HasCoveringDimLE

/-- **Ostrand separator theorem** (`HasCoveringDimLE` form): every compact pseudometric space
$X$ of covering dimension at most $n$ satisfies `HasLargeInductiveDimensionLE X n`. -/
theorem hasLargeInductiveDimensionLE_of_compactSpace {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {n : ℕ} (h : HasCoveringDimLE X n) : HasLargeInductiveDimensionLE X n :=
  HasCoveringDimLT.hasLargeInductiveDimensionLT_of_compactSpace h

end HasCoveringDimLE

namespace Topology

section CompactPseudometricCoincidence

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- On every compact pseudometric space $X$,
`HasLargeInductiveDimensionLT X m ↔ HasCoveringDimLT X m`. -/
theorem hasLargeInductiveDimensionLT_iff_hasCoveringDimLT_of_compactSpace {m : ℕ} :
    HasLargeInductiveDimensionLT X m ↔ HasCoveringDimLT X m :=
  ⟨HasLargeInductiveDimensionLT.hasCoveringDimLT,
    HasCoveringDimLT.hasLargeInductiveDimensionLT_of_compactSpace⟩

/-- On every compact pseudometric space $X$,
`HasLargeInductiveDimensionLE X n ↔ HasCoveringDimLE X n`. -/
theorem hasLargeInductiveDimensionLE_iff_hasCoveringDimLE_of_compactSpace {n : ℕ} :
    HasLargeInductiveDimensionLE X n ↔ HasCoveringDimLE X n :=
  hasLargeInductiveDimensionLT_iff_hasCoveringDimLT_of_compactSpace

variable (X) in
/-- On every compact pseudometric space $X$, $\mathrm{Ind}(X) = \dim X$. -/
theorem largeInductiveDimension_eq_coveringDim_of_compactSpace :
    largeInductiveDimension X = coveringDim X :=
  withBot_enat_eq_of_lt_iff fun _ ↦ largeInductiveDimension_lt_iff.trans
    (hasLargeInductiveDimensionLT_iff_hasCoveringDimLT_of_compactSpace.trans
      coveringDim_lt_iff.symm)

end CompactPseudometricCoincidence

end Topology

end OstrandSeparator

/-! ### 2. Coincidence of `ind`, `Ind`, and `dim` on separable metrizable spaces -/

section SeparableMetrizableCoincidence

namespace HasCoveringDimLT

/-- On every separable metrizable space $X$, `HasCoveringDimLT X m` implies
`HasSmallInductiveDimensionLT X m`. -/
theorem hasSmallInductiveDimensionLT_of_separable_metrizable {X : Type u} [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] {m : ℕ} (h : HasCoveringDimLT X m) :
    HasSmallInductiveDimensionLT X m := by
  cases m with
  | zero => exact hasSmallInductiveDimensionLT_zero_iff.mpr (hasCoveringDimLT_zero_iff.mp h)
  | succ n =>
    obtain ⟨Z, _, _, j, hj_emb, -, hZ_dim⟩ :=
      exists_compactMetric_denseEmbedding_hasCoveringDimLE h
    exact hj_emb.isInducing.hasSmallInductiveDimensionLE
      hZ_dim.hasLargeInductiveDimensionLE_of_compactSpace.hasSmallInductiveDimensionLE

end HasCoveringDimLT

namespace HasCoveringDimLE

/-- On every separable metrizable space $X$, `HasCoveringDimLE X n` implies
`HasSmallInductiveDimensionLE X n`. -/
theorem hasSmallInductiveDimensionLE_of_separable_metrizable {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] {n : ℕ} (h : HasCoveringDimLE X n) :
    HasSmallInductiveDimensionLE X n :=
  HasCoveringDimLT.hasSmallInductiveDimensionLT_of_separable_metrizable h

end HasCoveringDimLE

namespace HasSmallInductiveDimensionLT

/-- On every separable metrizable space $X$, `HasSmallInductiveDimensionLT X m` implies
`HasLargeInductiveDimensionLT X m`. -/
theorem hasLargeInductiveDimensionLT_of_separable_metrizable {X : Type u} [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] {m : ℕ} (h : HasSmallInductiveDimensionLT X m) :
    HasLargeInductiveDimensionLT X m := by
  classical
  induction m generalizing X with
  | zero =>
    exact hasLargeInductiveDimensionLT_zero_iff.mpr (hasSmallInductiveDimensionLT_zero_iff.mp h)
  | succ n ih =>
    rcases isEmpty_or_nonempty X with _ | _
    · infer_instance
    have : SecondCountableTopology X :=
      TopologicalSpace.secondCountable_of_separable_metrizable X
    rw [hasLargeInductiveDimensionLT_succ_iff]
    intro A B hA hB hAB
    -- Step 1: cover `X` by countably many open sets avoiding `A` or `B` with `ind (∂W_k) < n`.
    have hpt (x : X) : ∃ Wx : Set X, IsOpen Wx ∧ x ∈ Wx ∧
        (Disjoint (closure Wx) B ∨ Disjoint (closure Wx) A) ∧
        HasSmallInductiveDimensionLT (frontier Wx) n := by
      by_cases hxB : x ∈ B
      · have hxA : x ∉ A := fun hxA ↦ Set.disjoint_left.mp hAB hxA hxB
        obtain ⟨Wx, hWo, hxW, hWcl, hfW⟩ :=
          hasSmallInductiveDimensionLT_succ_iff_closure_subset.mp h x Aᶜ hA.isOpen_compl hxA
        exact ⟨Wx, hWo, hxW, Or.inr (Set.disjoint_left.mpr fun _ hx ha ↦ hWcl hx ha), hfW⟩
      · obtain ⟨Wx, hWo, hxW, hWcl, hfW⟩ :=
          hasSmallInductiveDimensionLT_succ_iff_closure_subset.mp h x Bᶜ hB.isOpen_compl hxB
        exact ⟨Wx, hWo, hxW, Or.inl (Set.disjoint_left.mpr fun _ hx hb ↦ hWcl hx hb), hfW⟩
    choose Wx hWxo hxWx hWxdisj hWxf using hpt
    obtain ⟨s, hscnt, hscov⟩ := isLindelof_univ.elim_countable_subcover Wx hWxo
      fun x _ ↦ mem_iUnion.mpr ⟨x, hxWx x⟩
    have hsne : s.Nonempty := by
      obtain ⟨x₀⟩ := ‹Nonempty X›
      obtain ⟨x, hxs, -⟩ := mem_iUnion₂.mp (hscov (mem_univ x₀))
      exact ⟨x, hxs⟩
    have : Countable s := hscnt.to_subtype
    have : Nonempty s := hsne.to_subtype
    obtain ⟨g, hg⟩ := exists_surjective_nat s
    let W : ℕ → Set X := fun k ↦ Wx (g k).val
    have hWo : ∀ k, IsOpen (W k) := fun k ↦ hWxo (g k).val
    have hWcov : (⋃ k : ℕ, W k) = univ := eq_univ_of_forall fun x ↦ by
      obtain ⟨y, hys, hyx⟩ := mem_iUnion₂.mp (hscov (mem_univ x))
      obtain ⟨k, hk⟩ := hg ⟨y, hys⟩
      exact mem_iUnion.mpr ⟨k, by simpa [W, hk] using hyx⟩
    -- Step 2: separate `A` and `B` by Kuratowski–Sierpiński open subtraction.
    let P : ℕ → Set X := fun k ↦ if Disjoint (closure (W k)) B then W k else ∅
    let Q : ℕ → Set X := fun k ↦ if Disjoint (closure (W k)) B then ∅ else W k
    have hPo : ∀ k, IsOpen (P k) := fun k ↦ by dsimp [P]; split_ifs <;> simp [hWo k]
    have hQo : ∀ k, IsOpen (Q k) := fun k ↦ by dsimp [Q]; split_ifs <;> simp [hWo k]
    have hPQ_union : ∀ k, P k ∪ Q k = W k := fun k ↦ by dsimp [P, Q]; split_ifs <;> simp
    have hPB : ∀ k, Disjoint (closure (P k)) B := fun k ↦ by
      dsimp [P]; split_ifs with hd <;> [exact hd; simp]
    have hQA : ∀ k, Disjoint (closure (Q k)) A := fun k ↦ by
      dsimp [Q]; split_ifs with hd <;> [simp; exact (hWxdisj (g k).val).resolve_left hd]
    let G : ℕ → Set X := fun k ↦ P k \ ⋃ j ≤ k, closure (Q j)
    let H : ℕ → Set X := fun k ↦ Q k \ ⋃ j ≤ k, closure (P j)
    let U : Set X := ⋃ k, G k
    let V : Set X := ⋃ k, H k
    have hUo : IsOpen U := isOpen_iUnion fun k ↦ (hPo k).sdiff <|
      (Set.finite_le_nat k).isClosed_biUnion fun _ _ ↦ isClosed_closure
    have hVo : IsOpen V := isOpen_iUnion fun k ↦ (hQo k).sdiff <|
      (Set.finite_le_nat k).isClosed_biUnion fun _ _ ↦ isClosed_closure
    have hAU : A ⊆ U := fun a ha ↦ by
      obtain ⟨k, hka⟩ := mem_iUnion.mp (hWcov ▸ mem_univ a)
      have hnaQ : a ∉ Q k := fun hq ↦ Set.disjoint_left.mp (hQA k) (subset_closure hq) ha
      refine mem_iUnion.mpr ⟨k, ((hPQ_union k ▸ hka) : a ∈ P k ∪ Q k).resolve_right hnaQ,
        fun hq ↦ ?_⟩
      obtain ⟨j, -, haj⟩ := mem_iUnion₂.mp hq
      exact Set.disjoint_left.mp (hQA j) haj ha
    have hBV : B ⊆ V := fun b hb ↦ by
      obtain ⟨k, hkb⟩ := mem_iUnion.mp (hWcov ▸ mem_univ b)
      have hnbP : b ∉ P k := fun hp ↦ Set.disjoint_left.mp (hPB k) (subset_closure hp) hb
      refine mem_iUnion.mpr ⟨k, ((hPQ_union k ▸ hkb) : b ∈ P k ∪ Q k).resolve_left hnbP,
        fun hp ↦ ?_⟩
      obtain ⟨j, -, hbj⟩ := mem_iUnion₂.mp hp
      exact Set.disjoint_left.mp (hPB j) hbj hb
    have hUV : Disjoint U V := Set.disjoint_left.mpr fun x hxU hxV ↦ by
      obtain ⟨k, hxPk, hxnotQ⟩ := mem_iUnion.mp hxU
      obtain ⟨l, hxQl, hxnotP⟩ := mem_iUnion.mp hxV
      rcases le_total k l with hkl | hlk
      · exact hxnotP (mem_iUnion₂.mpr ⟨k, hkl, subset_closure hxPk⟩)
      · exact hxnotQ (mem_iUnion₂.mpr ⟨l, hlk, subset_closure hxQl⟩)
    have hclU_V : closure U ⊆ Vᶜ := closure_minimal hUV.subset_compl_right hVo.isClosed_compl
    -- Step 3: show `frontier U ⊆ ⋃ k, frontier (W k)` via the least `r` with `x ∈ closure (W r)`.
    have hfr_sub : frontier U ⊆ ⋃ k, frontier (W k) := by
      intro x hxfr
      have hxnU : x ∉ U := (hUo.frontier_eq ▸ hxfr).2
      have hxnV : x ∉ V := hclU_V hxfr.1
      have hexW : ∃ k : ℕ, x ∈ closure (W k) :=
        let ⟨k, hkx⟩ := mem_iUnion.mp (hWcov ▸ mem_univ x); ⟨k, subset_closure hkx⟩
      let r := Nat.find hexW
      have hrmin : ∀ j < r, x ∉ closure (W j) := fun j hj ↦ Nat.find_min hexW hj
      have hxnW : x ∉ W r := by
        by_cases hdisj : Disjoint (closure (W r)) B
        · intro hxWr; apply hxnU; refine mem_iUnion.mpr ⟨r, by simp [P, hdisj, hxWr], fun hq ↦ ?_⟩
          obtain ⟨j, hjr, hxj⟩ := mem_iUnion₂.mp hq
          rcases hjr.lt_or_eq with hlt | rfl
          · exact hrmin j hlt (closure_mono (by dsimp only [Q]; split_ifs <;> simp) hxj)
          · simp [Q, hdisj] at hxj
        · intro hxWr; apply hxnV; refine mem_iUnion.mpr ⟨r, by simp [Q, hdisj, hxWr], fun hp ↦ ?_⟩
          obtain ⟨j, hjr, hxj⟩ := mem_iUnion₂.mp hp
          rcases hjr.lt_or_eq with hlt | rfl
          · exact hrmin j hlt (closure_mono (by dsimp only [P]; split_ifs <;> simp) hxj)
          · simp [P, hdisj] at hxj
      exact mem_iUnion.mpr ⟨r, Nat.find_spec hexW, fun h ↦ hxnW ((hWo r).interior_eq ▸ h)⟩
    -- Step 4: apply the countable closed sum theorem for `dim` on `frontier U` and induct.
    have hfr_cov : HasCoveringDimLT (frontier U) n := by
      refine hasCoveringDimLT_of_countable_isClosed_cover
        (F := fun k : ℕ ↦ (Subtype.val : frontier U → X) ⁻¹' frontier (W k))
        (fun k ↦ isClosed_frontier.preimage continuous_subtypeVal)
        (eq_univ_of_forall fun ⟨_, hx⟩ ↦ by simpa using hfr_sub hx) fun k ↦ ?_
      have hDimWk : HasCoveringDimLT (frontier (W k)) n := (ih (hWxf (g k).val)).hasCoveringDimLT
      let e := (Set.subtypeInterHomeomorph (frontier U) (frontier (W k))).trans
        ((Homeomorph.setCongr (inter_comm (frontier U) (frontier (W k)))).trans
          (Set.subtypeInterHomeomorph (frontier (W k)) (frontier U)).symm)
      exact (e.hasCoveringDimLT n).mpr
        ((isClosed_frontier.preimage continuous_subtypeVal).hasCoveringDimLT hDimWk)
    exact ⟨U, hUo, hAU, Set.disjoint_left.mpr fun x hxcl hxB ↦ hclU_V hxcl (hBV hxB),
      ih hfr_cov.hasSmallInductiveDimensionLT_of_separable_metrizable⟩

/-- On every separable metrizable space $X$, `HasSmallInductiveDimensionLT X m` implies
`HasCoveringDimLT X m`. -/
theorem hasCoveringDimLT_of_separable_metrizable {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] {m : ℕ} (h : HasSmallInductiveDimensionLT X m) :
    HasCoveringDimLT X m :=
  h.hasLargeInductiveDimensionLT_of_separable_metrizable.hasCoveringDimLT

end HasSmallInductiveDimensionLT

namespace HasSmallInductiveDimensionLE

/-- On every separable metrizable space $X$, `HasSmallInductiveDimensionLE X n` implies
`HasLargeInductiveDimensionLE X n`. -/
theorem hasLargeInductiveDimensionLE_of_separable_metrizable {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] {n : ℕ} (h : HasSmallInductiveDimensionLE X n) :
    HasLargeInductiveDimensionLE X n :=
  HasSmallInductiveDimensionLT.hasLargeInductiveDimensionLT_of_separable_metrizable h

/-- On every separable metrizable space $X$, `HasSmallInductiveDimensionLE X n` implies
`HasCoveringDimLE X n`. -/
theorem hasCoveringDimLE_of_separable_metrizable {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] {n : ℕ} (h : HasSmallInductiveDimensionLE X n) :
    HasCoveringDimLE X n :=
  HasSmallInductiveDimensionLT.hasCoveringDimLT_of_separable_metrizable h

end HasSmallInductiveDimensionLE

namespace HasCoveringDimLT

/-- On every separable metrizable space $X$, `HasCoveringDimLT X m` implies
`HasLargeInductiveDimensionLT X m`. -/
theorem hasLargeInductiveDimensionLT_of_separable_metrizable {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] {m : ℕ} (h : HasCoveringDimLT X m) :
    HasLargeInductiveDimensionLT X m :=
  h.hasSmallInductiveDimensionLT_of_separable_metrizable
    |>.hasLargeInductiveDimensionLT_of_separable_metrizable

end HasCoveringDimLT

namespace HasCoveringDimLE

/-- On every separable metrizable space $X$, `HasCoveringDimLE X n` implies
`HasLargeInductiveDimensionLE X n`. -/
theorem hasLargeInductiveDimensionLE_of_separable_metrizable {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] {n : ℕ} (h : HasCoveringDimLE X n) :
    HasLargeInductiveDimensionLE X n :=
  HasCoveringDimLT.hasLargeInductiveDimensionLT_of_separable_metrizable h

end HasCoveringDimLE

namespace Topology

section CoincidenceEquivalences

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X]

/-- On every separable metrizable space $X$,
`HasSmallInductiveDimensionLT X m ↔ HasLargeInductiveDimensionLT X m`. -/
theorem hasSmallInductiveDimensionLT_iff_hasLargeInductiveDimensionLT {m : ℕ} :
    HasSmallInductiveDimensionLT X m ↔ HasLargeInductiveDimensionLT X m :=
  ⟨HasSmallInductiveDimensionLT.hasLargeInductiveDimensionLT_of_separable_metrizable,
    HasLargeInductiveDimensionLT.hasSmallInductiveDimensionLT⟩

/-- On every separable metrizable space $X$,
`HasLargeInductiveDimensionLT X m ↔ HasCoveringDimLT X m`. -/
theorem hasLargeInductiveDimensionLT_iff_hasCoveringDimLT {m : ℕ} :
    HasLargeInductiveDimensionLT X m ↔ HasCoveringDimLT X m :=
  ⟨HasLargeInductiveDimensionLT.hasCoveringDimLT,
    HasCoveringDimLT.hasLargeInductiveDimensionLT_of_separable_metrizable⟩

/-- On every separable metrizable space $X$,
`HasSmallInductiveDimensionLT X m ↔ HasCoveringDimLT X m`. -/
theorem hasSmallInductiveDimensionLT_iff_hasCoveringDimLT {m : ℕ} :
    HasSmallInductiveDimensionLT X m ↔ HasCoveringDimLT X m :=
  hasSmallInductiveDimensionLT_iff_hasLargeInductiveDimensionLT.trans
    hasLargeInductiveDimensionLT_iff_hasCoveringDimLT

/-- On every separable metrizable space $X$,
`HasSmallInductiveDimensionLE X n ↔ HasLargeInductiveDimensionLE X n`. -/
theorem hasSmallInductiveDimensionLE_iff_hasLargeInductiveDimensionLE {n : ℕ} :
    HasSmallInductiveDimensionLE X n ↔ HasLargeInductiveDimensionLE X n :=
  hasSmallInductiveDimensionLT_iff_hasLargeInductiveDimensionLT

/-- On every separable metrizable space $X$,
`HasLargeInductiveDimensionLE X n ↔ HasCoveringDimLE X n`. -/
theorem hasLargeInductiveDimensionLE_iff_hasCoveringDimLE {n : ℕ} :
    HasLargeInductiveDimensionLE X n ↔ HasCoveringDimLE X n :=
  hasLargeInductiveDimensionLT_iff_hasCoveringDimLT

/-- On every separable metrizable space $X$,
`HasSmallInductiveDimensionLE X n ↔ HasCoveringDimLE X n`. -/
theorem hasSmallInductiveDimensionLE_iff_hasCoveringDimLE {n : ℕ} :
    HasSmallInductiveDimensionLE X n ↔ HasCoveringDimLE X n :=
  hasSmallInductiveDimensionLT_iff_hasCoveringDimLT

variable (X)

/-- Separable metric coincidence ($\mathrm{ind} = \mathrm{Ind}$):
`smallInductiveDimension X = largeInductiveDimension X`. -/
theorem smallInductiveDimension_eq_largeInductiveDimension :
    smallInductiveDimension X = largeInductiveDimension X :=
  withBot_enat_eq_of_lt_iff fun _ ↦ smallInductiveDimension_lt_iff.trans
    (hasSmallInductiveDimensionLT_iff_hasLargeInductiveDimensionLT.trans
      largeInductiveDimension_lt_iff.symm)

/-- Separable metric coincidence ($\mathrm{Ind} = \dim$):
`largeInductiveDimension X = coveringDim X`. -/
theorem largeInductiveDimension_eq_coveringDim :
    largeInductiveDimension X = coveringDim X :=
  withBot_enat_eq_of_lt_iff fun _ ↦ largeInductiveDimension_lt_iff.trans
    (hasLargeInductiveDimensionLT_iff_hasCoveringDimLT.trans coveringDim_lt_iff.symm)

/-- Separable metric coincidence ($\mathrm{ind} = \dim$):
`smallInductiveDimension X = coveringDim X`. -/
theorem smallInductiveDimension_eq_coveringDim :
    smallInductiveDimension X = coveringDim X :=
  (smallInductiveDimension_eq_largeInductiveDimension X).trans
    (largeInductiveDimension_eq_coveringDim X)

end CoincidenceEquivalences

/-! ### 3. Countable closed sum theorems for inductive dimensions -/

section CountableClosedSum

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X]

/-- **Countable closed sum theorem** (`HasSmallInductiveDimensionLT` form) on separable
metrizable spaces. -/
theorem hasSmallInductiveDimensionLT_of_countable_isClosed_cover {ι : Type*} [Countable ι]
    {F : ι → Set X} (hF_closed : ∀ a, IsClosed (F a)) (hF_cov : ⋃ a, F a = univ) {m : ℕ}
    (hF_dim : ∀ a, HasSmallInductiveDimensionLT (F a) m) : HasSmallInductiveDimensionLT X m := by
  have : SecondCountableTopology X := TopologicalSpace.secondCountable_of_separable_metrizable X
  refine (hasCoveringDimLT_of_countable_isClosed_cover hF_closed hF_cov fun a ↦
    (hF_dim a).hasCoveringDimLT_of_separable_metrizable
      ).hasSmallInductiveDimensionLT_of_separable_metrizable

/-- **Countable closed sum theorem** (`HasSmallInductiveDimensionLE` form). -/
theorem hasSmallInductiveDimensionLE_of_countable_isClosed_cover {ι : Type*} [Countable ι]
    {F : ι → Set X} (hF_closed : ∀ a, IsClosed (F a)) (hF_cov : ⋃ a, F a = univ) {n : ℕ}
    (hF_dim : ∀ a, HasSmallInductiveDimensionLE (F a) n) : HasSmallInductiveDimensionLE X n :=
  hasSmallInductiveDimensionLT_of_countable_isClosed_cover hF_closed hF_cov hF_dim

/-- **Countable closed sum theorem** (`HasLargeInductiveDimensionLT` form) on separable
metrizable spaces. -/
theorem hasLargeInductiveDimensionLT_of_countable_isClosed_cover {ι : Type*} [Countable ι]
    {F : ι → Set X} (hF_closed : ∀ a, IsClosed (F a)) (hF_cov : ⋃ a, F a = univ) {m : ℕ}
    (hF_dim : ∀ a, HasLargeInductiveDimensionLT (F a) m) : HasLargeInductiveDimensionLT X m := by
  have : SecondCountableTopology X := TopologicalSpace.secondCountable_of_separable_metrizable X
  exact (hasCoveringDimLT_of_countable_isClosed_cover hF_closed hF_cov fun a ↦
    (hF_dim a).hasCoveringDimLT).hasLargeInductiveDimensionLT_of_separable_metrizable

/-- **Countable closed sum theorem** (`HasLargeInductiveDimensionLE` form). -/
theorem hasLargeInductiveDimensionLE_of_countable_isClosed_cover {ι : Type*} [Countable ι]
    {F : ι → Set X} (hF_closed : ∀ a, IsClosed (F a)) (hF_cov : ⋃ a, F a = univ) {n : ℕ}
    (hF_dim : ∀ a, HasLargeInductiveDimensionLE (F a) n) : HasLargeInductiveDimensionLE X n :=
  hasLargeInductiveDimensionLT_of_countable_isClosed_cover hF_closed hF_cov hF_dim

/-- **Countable closed sum theorem** ($\mathrm{ind}(X) = \sup_a \mathrm{ind}(F_a)$). -/
theorem smallInductiveDimension_eq_iSup_of_countable_isClosed_cover {ι : Type*} [Countable ι]
    {F : ι → Set X} (hF_closed : ∀ a, IsClosed (F a)) (hF_cov : ⋃ a, F a = univ) :
    smallInductiveDimension X = ⨆ a, smallInductiveDimension (F a) := by
  have : SecondCountableTopology X := TopologicalSpace.secondCountable_of_separable_metrizable X
  rw [smallInductiveDimension_eq_coveringDim X,
    coveringDim_eq_iSup_of_countable_isClosed_cover hF_closed hF_cov]
  exact iSup_congr fun a ↦ (smallInductiveDimension_eq_coveringDim (F a)).symm

/-- **Countable closed sum theorem** ($\mathrm{Ind}(X) = \sup_a \mathrm{Ind}(F_a)$). -/
theorem largeInductiveDimension_eq_iSup_of_countable_isClosed_cover {ι : Type*} [Countable ι]
    {F : ι → Set X} (hF_closed : ∀ a, IsClosed (F a)) (hF_cov : ⋃ a, F a = univ) :
    largeInductiveDimension X = ⨆ a, largeInductiveDimension (F a) := by
  have : SecondCountableTopology X := TopologicalSpace.secondCountable_of_separable_metrizable X
  rw [largeInductiveDimension_eq_coveringDim X,
    coveringDim_eq_iSup_of_countable_isClosed_cover hF_closed hF_cov]
  exact iSup_congr fun a ↦ (largeInductiveDimension_eq_coveringDim (F a)).symm

end CountableClosedSum

/-! ### 4. Dimension evaluations on standard metric spaces -/

section StandardMetricEvaluations

/-- Every nondegenerate compact interval $[a, b]$ ($a < b$) has small inductive dimension $1$. -/
theorem smallInductiveDimension_Icc_of_lt {a b : ℝ} (hab : a < b) :
    smallInductiveDimension (Icc a b) = 1 :=
  (smallInductiveDimension_eq_coveringDim (Icc a b)).trans (coveringDim_Icc_of_lt hab)

/-- Every nondegenerate compact interval $[a, b]$ ($a < b$) has large inductive dimension $1$. -/
theorem largeInductiveDimension_Icc_of_lt {a b : ℝ} (hab : a < b) :
    largeInductiveDimension (Icc a b) = 1 :=
  (largeInductiveDimension_eq_coveringDim (Icc a b)).trans (coveringDim_Icc_of_lt hab)

/-- The unit interval $[0, 1]$ has small inductive dimension $1$. -/
theorem smallInductiveDimension_Icc_zero_one :
    smallInductiveDimension (Icc (0 : ℝ) 1) = 1 :=
  smallInductiveDimension_Icc_of_lt zero_lt_one

/-- The unit interval $[0, 1]$ has large inductive dimension $1$. -/
theorem largeInductiveDimension_Icc_zero_one :
    largeInductiveDimension (Icc (0 : ℝ) 1) = 1 :=
  largeInductiveDimension_Icc_of_lt zero_lt_one

/-- Cantor space $\mathbb{N} \to \mathrm{Bool}$ has large inductive dimension $0$. -/
theorem largeInductiveDimension_cantor :
    largeInductiveDimension (ℕ → Bool) = 0 :=
  (smallInductiveDimension_eq_largeInductiveDimension (ℕ → Bool)).symm.trans
    smallInductiveDimension_cantor

/-- Cantor space $\mathbb{N} \to \mathrm{Bool}$ has covering dimension $0$. -/
theorem coveringDim_cantor : coveringDim (ℕ → Bool) = 0 :=
  (smallInductiveDimension_eq_coveringDim (ℕ → Bool)).symm.trans smallInductiveDimension_cantor

/-- The unit $k$-cube $[0, 1]^k$ has small inductive dimension $k$. -/
theorem smallInductiveDimension_unitCube_pi (k : ℕ) :
    smallInductiveDimension (Icc (0 : Fin k → ℝ) 1) = k :=
  (smallInductiveDimension_eq_coveringDim (Icc (0 : Fin k → ℝ) 1)).trans
    (coveringDim_unitCube_pi k)

/-- The unit $k$-cube $[0, 1]^k$ has large inductive dimension $k$. -/
theorem largeInductiveDimension_unitCube_pi (k : ℕ) :
    largeInductiveDimension (Icc (0 : Fin k → ℝ) 1) = k :=
  (largeInductiveDimension_eq_coveringDim (Icc (0 : Fin k → ℝ) 1)).trans
    (coveringDim_unitCube_pi k)

/-- The unit square $[0, 1]^2$ does not have covering dimension at most $0$. -/
theorem not_hasCoveringDimLE_unitCube_pi_two_zero :
    ¬ HasCoveringDimLE (Icc (0 : Fin 2 → ℝ) 1) 0 := fun h ↦
  not_hasCoveringDimLT_unitCube_pi 2 (h.mono (Nat.zero_le 1))

/-- The unit square $[0, 1]^2$ does not have large inductive dimension at most $0$. -/
theorem not_hasLargeInductiveDimensionLE_unitCube_pi_two_zero :
    ¬ HasLargeInductiveDimensionLE (Icc (0 : Fin 2 → ℝ) 1) 0 := fun h ↦
  not_hasCoveringDimLE_unitCube_pi_two_zero h.hasCoveringDimLE

/-- The unit square $[0, 1]^2$ does not have small inductive dimension at most $0$. -/
theorem not_hasSmallInductiveDimensionLE_unitCube_pi_two_zero :
    ¬ HasSmallInductiveDimensionLE (Icc (0 : Fin 2 → ℝ) 1) 0 := fun h ↦
  not_hasCoveringDimLE_unitCube_pi_two_zero h.hasCoveringDimLE_of_separable_metrizable

end StandardMetricEvaluations

end Topology

end SeparableMetrizableCoincidence
