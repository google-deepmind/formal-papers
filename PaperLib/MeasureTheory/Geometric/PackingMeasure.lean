module

public import PaperLib.MeasureTheory.Geometric.PackingPreMeasure
public import PaperLib.Topology.MetricSpace.BoxDimension
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Tricot–Sullivan Packing Measures and Metric Dimension Hierarchy

Building on `PaperLib.MeasureTheory.Geometric.PackingPreMeasure`, this module constructs the
$s$-dimensional Tricot–Sullivan packing outer measure $\mathcal{P}^s$, the Borel packing measure on
Borel pseudometric spaces, and the packing dimension $\dim_{\mathrm{P}}(E) \in [0, \infty]$ of an
arbitrary subset $E \subseteq X$.

Regularizing $P^s_0$ via countable coverings yields a metric outer measure whose Carathéodory
$\sigma$-algebra contains all Borel sets and whose Borel trim equals $\mathcal{P}^s$ identically.
We prove vanishing on countable sets for $s > 0$, global and subset Lipschitz distortion bounds,
bi-Lipschitz invariance and countable union stability of $\dim_{\mathrm{P}}$, Tricot's dimension
hierarchy $\dim_{\mathrm{H}}(E) \le \dim_{\mathrm{P}}(E) \le \overline{\dim}_{\mathrm{B}}(E)$,
$\dim_{\mathrm{P}}([0, 1]) = 1$, and strict separation on $\mathbb{Q} \cap [0, 1]$.

## Main declarations

- `MeasureTheory.packingOuterMeasure`, `MeasureTheory.packingMeasure`, `Metric.packingDim`:
  the $s$-dimensional packing outer measure, Borel packing measure, and packing dimension.
- `MeasureTheory.packingOuterMeasure_union_of_areSeparated`,
  `MeasureTheory.borel_le_caratheodory_packingOuterMeasure`,
  `MeasureTheory.isMetric_packingOuterMeasure`, `MeasureTheory.trim_packingOuterMeasure`,
  `MeasureTheory.packingMeasure_apply`: metric outer measure additivity and Borel regularity.
- `Set.Countable.packingOuterMeasure_eq_zero`, `Set.Countable.packingMeasure_eq_zero`,
  `Set.Countable.packingDim_eq_zero`, `Metric.packingDim_iUnion`, `Metric.packingDim_union`:
  vanishing on countable sets and countable union stability of packing dimension.
- `LipschitzWith.packingPreMeasure_image_le`, `LipschitzWith.packingOuterMeasure_image_le`,
  `LipschitzOnWith.packingPreMeasure_image_le`, `LipschitzOnWith.packingOuterMeasure_image_le`,
  `LipschitzOnWith.packingDim_image_le`, `AntilipschitzOnWith.packingDim_le_image`,
  `BiLipschitzOnWith.packingDim_image`: Lipschitz distortion and bi-Lipschitz invariance.
- `Metric.packingDim_le_upperBoxDim`, `Metric.dimH_le_packingDim`, `Metric.dimH_le_upperBoxDim`,
  `Metric.packingDim_Icc_zero_one`,
  `Metric.dimH_and_packingDim_and_upperBoxDim_rat_Icc_zero_one`: Tricot's dimension hierarchy and
  strict separation on $\mathbb{Q} \cap [0, 1] \subseteq \mathbb{R}$.

## References

* Céline Esser, Béatrice Vedel, *Constructing self-similar subsets within the fractal support of
  Lacunary Wavelet Series for their multifractal analysis*, arXiv:2501.17712 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### Packing Outer Measure and Borel Packing Measure -/

namespace MeasureTheory

section PackingOuterMeasure

variable {X : Type*} [PseudoMetricSpace X]

/-- The $s$-dimensional Tricot–Sullivan packing outer measure $\mathcal{P}^s$ on a pseudometric
space $X$, generated via countable coverings weighted by `MeasureTheory.packingPreMeasure`. -/
noncomputable def packingOuterMeasure (s : ℝ) : OuterMeasure X :=
  OuterMeasure.ofFunction (packingPreMeasure s) (packingPreMeasure_empty s)

/-- Definitional unfolding of `MeasureTheory.packingOuterMeasure`. -/
theorem packingOuterMeasure_def (s : ℝ) :
    (packingOuterMeasure s : OuterMeasure X) =
      OuterMeasure.ofFunction (packingPreMeasure s) (packingPreMeasure_empty s) := rfl

/-- Evaluation of `MeasureTheory.packingOuterMeasure` as the infimum of countable covering sums of
`MeasureTheory.packingPreMeasure`. -/
@[grind =] theorem packingOuterMeasure_apply (s : ℝ) (E : Set X) :
    packingOuterMeasure s E =
      ⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n), ∑' n, packingPreMeasure s (t n) :=
  OuterMeasure.ofFunction_apply _ _ _

/-- The packing outer measure is bounded above by the packing pre-measure:
$\mathcal{P}^s(E) \le P^s_0(E)$. -/
theorem packingOuterMeasure_le_packingPreMeasure (s : ℝ) (E : Set X) :
    packingOuterMeasure s E ≤ packingPreMeasure s E := OuterMeasure.ofFunction_le E

/-- Universal property of `MeasureTheory.packingOuterMeasure` as the largest outer measure bounded
above by `MeasureTheory.packingPreMeasure`. -/
theorem le_packingOuterMeasure_iff {μ : OuterMeasure X} {s : ℝ} :
    μ ≤ packingOuterMeasure s ↔ ∀ E, μ E ≤ packingPreMeasure s E := OuterMeasure.le_ofFunction

/-- Exponent antitonicity: for $s_1 \le s_2$, $\mathcal{P}^{s_2}(E) \le \mathcal{P}^{s_1}(E)$. -/
theorem packingOuterMeasure_anti_exp {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (E : Set X) :
    packingOuterMeasure s₂ E ≤ packingOuterMeasure s₁ E := by
  rw [packingOuterMeasure_apply, packingOuterMeasure_apply]
  exact iInf₂_mono fun t _ ↦ tsum_le_tsum fun n ↦ packingPreMeasure_anti_exp hs (t n)

/-- Zero-or-infinity dichotomy across exponents for `MeasureTheory.packingOuterMeasure`: for
$s < t$, either $\mathcal{P}^t(E) = 0$ or $\mathcal{P}^s(E) = \infty$. -/
theorem packingOuterMeasure_zero_or_top {s t : ℝ} (hst : s < t) (E : Set X) :
    packingOuterMeasure t E = 0 ∨ packingOuterMeasure s E = ⊤ := by
  rw [or_iff_not_imp_right]; intro hs_ne
  obtain ⟨u, hEu, hsum_lt⟩ :
      ∃ u : ℕ → Set X, E ⊆ ⋃ n, u n ∧ (∑' n, packingPreMeasure s (u n)) < ⊤ := by
    simpa only [packingOuterMeasure_apply, iInf_lt_top, exists_prop] using
      lt_top_iff_ne_top.mpr hs_ne
  refine le_antisymm (((measure_mono hEu).trans (measure_iUnion_le u)).trans ?_) zero_le
  refine (tsum_le_tsum fun n ↦ packingOuterMeasure_le_packingPreMeasure t (u n)).trans_eq ?_
  refine tsum_eq_zero_iff.mpr fun n ↦ packingPreMeasure_eq_zero_of_lt hst ?_
  exact ((le_tsum (fun k ↦ packingPreMeasure s (u k)) n).trans_lt hsum_lt).ne

/-- Metric outer measure additivity of `MeasureTheory.packingOuterMeasure`: for metrically
separated $A, B \subseteq X$, $\mathcal{P}^s(A \cup B) = \mathcal{P}^s(A) + \mathcal{P}^s(B)$. -/
theorem packingOuterMeasure_union_of_areSeparated (s : ℝ) {A B : Set X}
    (hAB : Metric.AreSeparated A B) :
    packingOuterMeasure s (A ∪ B) = packingOuterMeasure s A + packingOuterMeasure s B := by
  refine le_antisymm (measure_union_le A B) ?_
  rw [packingOuterMeasure_apply s (A ∪ B)]; refine le_iInf₂ fun t ht ↦ ?_
  have htA : A ⊆ ⋃ n, t n ∩ A := fun x hx ↦
    let ⟨n, hn⟩ := mem_iUnion.mp (ht (Or.inl hx)); mem_iUnion.mpr ⟨n, hn, hx⟩
  have htB : B ⊆ ⋃ n, t n ∩ B := fun x hx ↦
    let ⟨n, hn⟩ := mem_iUnion.mp (ht (Or.inr hx)); mem_iUnion.mpr ⟨n, hn, hx⟩
  exact ((add_le_add (iInf₂_le (fun n ↦ t n ∩ A) htA)
    (iInf₂_le (fun n ↦ t n ∩ B) htB)).trans_eq tsum_add.symm).trans
    (tsum_le_tsum fun n ↦ packingPreMeasure_inter_add_inter_le_of_areSeparated s hAB (t n))

private lemma finset_iUnion_of_areSeparated {ι : Type*} {μ : OuterMeasure X}
    (hm : ∀ A B : Set X, Metric.AreSeparated A B → μ (A ∪ B) = μ A + μ B)
    {I : Finset ι} {u : ι → Set X}
    (hI : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Metric.AreSeparated (u i) (u j)) :
    μ (⋃ i ∈ I, u i) = ∑ i ∈ I, μ (u i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hiI ih =>
    simp only [Finset.mem_insert] at hI
    rw [Finset.set_biUnion_insert, hm, ih, Finset.sum_insert hiI]
    · exact fun a ha b hb hab ↦ hI a (Or.inr ha) b (Or.inr hb) hab
    · exact Metric.AreSeparated.finset_iUnion_right fun j hj ↦
        hI i (Or.inl rfl) j (Or.inr hj) (ne_of_mem_of_not_mem hj hiI).symm

private lemma borel_le_caratheodory_of_areSeparated (μ : OuterMeasure X)
    (hm : ∀ A B : Set X, Metric.AreSeparated A B → μ (A ∪ B) = μ A + μ B) :
    borel X ≤ μ.caratheodory := by
  rw [borel_eq_generateFrom_isClosed]
  refine MeasurableSpace.generateFrom_le fun t ht ↦ μ.isCaratheodory_iff_le.mpr fun u ↦ ?_
  set S : ℕ → Set X := fun n ↦ {x ∈ u | (↑n)⁻¹ ≤ infEDist x t}
  have Ssep (n) : Metric.AreSeparated (S n) t :=
    ⟨n⁻¹, ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _),
      fun _ hx _ hy ↦ hx.2.trans <| infEDist_le_edist_of_mem hy⟩
  have Ssep' (n) : Metric.AreSeparated (S n) (u ∩ t) := (Ssep n).mono Subset.rfl inter_subset_right
  have S_sub (n) : S n ⊆ u \ t := fun x hx ↦ ⟨hx.1, (Ssep n).subset_compl_right hx⟩
  have hSu (n) : μ (u ∩ t) + μ (S n) ≤ μ u := calc
    μ (u ∩ t) + μ (S n) = μ (u ∩ t ∪ S n) := (hm _ _ (Ssep' n).symm).symm
    _ ≤ μ (u ∩ t ∪ u \ t) := μ.mono <| union_subset_union_right _ <| S_sub n
    _ = μ u := by rw [inter_union_sdiff]
  have iUnion_S : ⋃ n, S n = u \ t := by
    refine Subset.antisymm (iUnion_subset S_sub) fun x ⟨hxu, hxt⟩ ↦ ?_
    rw [mem_iff_infEDist_zero_of_closed ht] at hxt
    rcases ENNReal.exists_inv_nat_lt hxt with ⟨n, hn⟩
    exact mem_iUnion.2 ⟨n, hxu, hn.le⟩
  by_cases htop : μ (u \ t) = ∞
  · rw [htop, add_top, ← htop]; exact μ.mono sdiff_subset
  suffices μ (⋃ n, S n) ≤ ⨆ n, μ (S n) by calc
    μ (u ∩ t) + μ (u \ t) = μ (u ∩ t) + μ (⋃ n, S n) := by rw [iUnion_S]
    _ ≤ μ (u ∩ t) + ⨆ n, μ (S n) := by gcongr
    _ = ⨆ n, μ (u ∩ t) + μ (S n) := ENNReal.add_iSup ..
    _ ≤ μ u := iSup_le hSu
  have hmono : ∀ n, S n ⊆ S (n + 1) := fun n x hx ↦
    ⟨hx.1, le_trans (ENNReal.inv_le_inv.2 <| Nat.cast_le.2 n.le_succ) hx.2⟩
  refine (μ.iUnion_nat_of_monotone_of_tsum_ne_top hmono ?_).le
  rw [← tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable, ENNReal.add_ne_top]
  suffices ∀ a, (∑' k : ℕ, μ (S (2 * k + 1 + a) \ S (2 * k + a))) ≠ ∞ from
    ⟨by simpa using this 0, by simpa using this 1⟩
  refine fun r ↦ ne_top_of_le_ne_top htop ?_
  rw [← iUnion_S, ENNReal.tsum_eq_iSup_nat, iSup_le_iff]; intro n
  rw [← finset_iUnion_of_areSeparated hm]
  · exact μ.mono (iUnion_subset fun _ ↦ iUnion_subset fun _ _ hx ↦ mem_iUnion.2 ⟨_, hx.1⟩)
  suffices ∀ i j, i < j → Metric.AreSeparated (S (2 * i + 1 + r)) (u \ S (2 * j + r)) from
    fun i _ j _ hij ↦ hij.lt_or_gt.elim
      (fun h ↦ (this i j h).mono sdiff_subset fun _ hx ↦ by exact ⟨hx.1.1, hx.2⟩)
      (fun h ↦ (this j i h).symm.mono (fun _ hx ↦ by exact ⟨hx.1.1, hx.2⟩) sdiff_subset)
  intro i j hij
  have A : ((↑(2 * j + r))⁻¹ : ℝ≥0∞) < (↑(2 * i + 1 + r))⁻¹ := by
    rw [ENNReal.inv_lt_inv, Nat.cast_lt]; omega
  refine ⟨(↑(2 * i + 1 + r))⁻¹ - (↑(2 * j + r))⁻¹, by simpa [tsub_eq_zero_iff_le] using A,
    fun x hx y hy ↦ ?_⟩
  have hlt_inf : infEDist y t < (↑(2 * j + r))⁻¹ := not_le.1 fun hle ↦ hy.2 ⟨hy.1, hle⟩
  rcases infEDist_lt_iff.mp hlt_inf with ⟨z, hzt, hyz⟩
  have hxz : (↑(2 * i + 1 + r))⁻¹ ≤ edist x z := le_infEDist.1 hx.2 _ hzt
  apply ENNReal.le_of_add_le_add_right hyz.ne_top
  refine le_trans ?_ (edist_triangle _ _ _)
  refine (add_le_add le_rfl hyz.le).trans (Eq.trans_le ?_ hxz)
  rw [tsub_add_cancel_of_le A.le]

/-- Every Borel subset of a pseudometric space $X$ is Carathéodory measurable with respect to
`MeasureTheory.packingOuterMeasure`. -/
theorem borel_le_caratheodory_packingOuterMeasure (s : ℝ) :
    borel X ≤ (packingOuterMeasure s : OuterMeasure X).caratheodory :=
  borel_le_caratheodory_of_areSeparated (packingOuterMeasure s)
    fun _ _ ↦ packingOuterMeasure_union_of_areSeparated s

/-- Every measurable subset of a Borel pseudometric space is $\mathcal{P}^s$-measurable. -/
theorem le_caratheodory_packingOuterMeasure [MeasurableSpace X] [BorelSpace X] (s : ℝ) :
    ‹MeasurableSpace X› ≤ (packingOuterMeasure s : OuterMeasure X).caratheodory :=
  BorelSpace.measurable_eq (α := X) ▸ borel_le_caratheodory_packingOuterMeasure s

/-- The $s$-dimensional Borel Tricot–Sullivan packing measure on a Borel pseudometric space $X$. -/
noncomputable def packingMeasure [MeasurableSpace X] [BorelSpace X] (s : ℝ) : Measure X :=
  (packingOuterMeasure s).toMeasure (le_caratheodory_packingOuterMeasure s)

/-- Definitional unfolding of `MeasureTheory.packingMeasure`. -/
theorem packingMeasure_def [MeasurableSpace X] [BorelSpace X] (s : ℝ) :
    (packingMeasure s : Measure X) =
      (packingOuterMeasure s).toMeasure (le_caratheodory_packingOuterMeasure s) := rfl

/-- Borel regularity of `MeasureTheory.packingOuterMeasure`: trimming to the Borel $\sigma$-algebra
leaves `MeasureTheory.packingOuterMeasure` unchanged. -/
@[simp] theorem trim_packingOuterMeasure [MeasurableSpace X] [BorelSpace X] (s : ℝ) :
    (packingOuterMeasure s : OuterMeasure X).trim = packingOuterMeasure s := by
  refine le_antisymm (fun E ↦ ?_) (OuterMeasure.le_trim _)
  rw [packingOuterMeasure_apply]; refine le_iInf₂ fun t ht ↦ ?_
  calc
    (packingOuterMeasure s).trim E
      ≤ (packingOuterMeasure s).trim (⋃ n, closure (t n)) :=
        ((packingOuterMeasure s).trim).mono (ht.trans (iUnion_mono fun _ ↦ subset_closure))
    _ = packingOuterMeasure s (⋃ n, closure (t n)) :=
        OuterMeasure.trim_eq _ (MeasurableSet.iUnion fun _ ↦ isClosed_closure.measurableSet)
    _ ≤ ∑' n, packingOuterMeasure s (closure (t n)) := measure_iUnion_le _
    _ ≤ ∑' n, packingPreMeasure s (closure (t n)) :=
        tsum_le_tsum fun _ ↦ packingOuterMeasure_le_packingPreMeasure s _
    _ = ∑' n, packingPreMeasure s (t n) := by simp_rw [packingPreMeasure_closure]

/-- The underlying outer measure of `MeasureTheory.packingMeasure` coincides with
`MeasureTheory.packingOuterMeasure`. -/
@[simp] theorem packingMeasure_toOuterMeasure [MeasurableSpace X] [BorelSpace X] (s : ℝ) :
    (packingMeasure s : Measure X).toOuterMeasure = packingOuterMeasure s :=
  trim_packingOuterMeasure s

/-- By Borel regularity, `MeasureTheory.packingMeasure` agrees with
`MeasureTheory.packingOuterMeasure` on all subsets $E \subseteq X$. -/
@[simp, grind =]
theorem packingMeasure_apply [MeasurableSpace X] [BorelSpace X] (s : ℝ) (E : Set X) :
    packingMeasure s E = packingOuterMeasure s E := by
  rw [← Measure.coe_toOuterMeasure, packingMeasure_toOuterMeasure]

/-- On a Borel pseudometric space, `packingMeasure s E` is bounded above by $P^s_0(E)$. -/
theorem packingMeasure_le_packingPreMeasure [MeasurableSpace X] [BorelSpace X] (s : ℝ)
    (E : Set X) : packingMeasure s E ≤ packingPreMeasure s E :=
  (packingMeasure_apply s E).trans_le (packingOuterMeasure_le_packingPreMeasure s E)

private lemma packingOuterMeasure_eq_zero_of_forall_dist_eq_zero {s : ℝ} (hs : 0 < s) {E : Set X}
    (h0 : ∀ u ∈ E, ∀ v ∈ E, dist u v = 0) : packingOuterMeasure s E = 0 :=
  le_antisymm ((packingOuterMeasure_le_packingPreMeasure s E).trans_eq
    (packingPreMeasure_eq_zero_of_forall_dist_eq_zero hs h0)) zero_le

/-- At $s = 0$, every nonempty subset $E \subseteq X$ satisfies $1 \le \mathcal{P}^0(E)$. -/
theorem one_le_packingOuterMeasure_zero_of_nonempty {E : Set X} (hE : E.Nonempty) :
    1 ≤ packingOuterMeasure 0 E := by
  obtain ⟨x₀, hx₀⟩ := hE
  rw [packingOuterMeasure_apply]; refine le_iInf₂ fun t ht ↦ ?_
  obtain ⟨k, hk⟩ := mem_iUnion.mp (ht hx₀)
  exact (one_le_packingPreMeasure_zero_of_nonempty ⟨x₀, hk⟩).trans
    (le_tsum (fun n ↦ packingPreMeasure 0 (t n)) k)

/-- At exponent $s = 0$, every singleton $\{x\} \subseteq X$ has $\mathcal{P}^0(\{x\}) = 1$. -/
@[simp] theorem packingOuterMeasure_zero_singleton (x : X) :
    packingOuterMeasure 0 ({x} : Set X) = 1 :=
  le_antisymm
    ((packingOuterMeasure_le_packingPreMeasure 0 {x}).trans_eq (packingPreMeasure_zero_singleton x))
    (one_le_packingOuterMeasure_zero_of_nonempty (singleton_nonempty x))

/-- For $s > 0$ and $x \in X$, $\mathcal{P}^s(\{x\}) = 0$. -/
theorem packingOuterMeasure_singleton {s : ℝ} (hs : 0 < s) (x : X) :
    packingOuterMeasure s ({x} : Set X) = 0 :=
  le_antisymm ((packingOuterMeasure_le_packingPreMeasure s {x}).trans_eq
    (packingPreMeasure_singleton hs x)) zero_le

/-- On a Borel pseudometric space, singletons have Borel packing measure $0$ for $s > 0$. -/
theorem packingMeasure_singleton [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 < s) (x : X) :
    packingMeasure s ({x} : Set X) = 0 := by
  rw [packingMeasure_apply, packingOuterMeasure_singleton hs x]

/-- For $s > 0$ on a Borel pseudometric space, `packingMeasure s` has null singletons. -/
theorem nullSingletonClass_packingMeasure [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 < s) :
    NullSingletonClass (packingMeasure s : Measure X) := ⟨packingMeasure_singleton hs⟩

/-- For $s > 0$, every countable subset $C \subseteq X$ has $\mathcal{P}^s(C) = 0$. -/
theorem _root_.Set.Countable.packingOuterMeasure_eq_zero {C : Set X} (hC : C.Countable) {s : ℝ}
    (hs : 0 < s) : packingOuterMeasure s C = 0 := by
  have : Countable C := hC.to_subtype
  have hcov : C = ⋃ x : C, ({(x : X)} : Set X) := by ext; simp
  exact hcov ▸ measure_iUnion_null fun x ↦ packingOuterMeasure_singleton hs x.val

/-- For $s > 0$, every countable subset $C \subseteq X$ has Borel packing measure $0$. -/
theorem _root_.Set.Countable.packingMeasure_eq_zero [MeasurableSpace X] [BorelSpace X]
    {C : Set X} (hC : C.Countable) {s : ℝ} (hs : 0 < s) : packingMeasure s C = 0 := by
  rw [packingMeasure_apply, hC.packingOuterMeasure_eq_zero hs]

end PackingOuterMeasure

/-- On any metric space $Y$, `MeasureTheory.packingOuterMeasure` is a metric outer measure. -/
theorem isMetric_packingOuterMeasure {Y : Type*} [MetricSpace Y] (s : ℝ) :
    (packingOuterMeasure s : OuterMeasure Y).IsMetric :=
  fun _ _ ↦ packingOuterMeasure_union_of_areSeparated s

end MeasureTheory

/-! ### Packing Dimension and Countable Union Stability -/

namespace Metric

section PackingDim

variable {X : Type*} [PseudoMetricSpace X]

/-- The packing dimension $\dim_{\mathrm{P}}(E) \in [0, \infty]$ of a subset $E \subseteq X$,
defined as $\inf\{s \in \mathbb{R}_{\ge 0} : \mathcal{P}^s(E) = 0\}$. -/
noncomputable def packingDim (E : Set X) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : MeasureTheory.packingOuterMeasure (s : ℝ) E = 0), (s : ℝ≥0∞)

/-- Definitional unfolding of `Metric.packingDim`. -/
theorem packingDim_def (E : Set X) :
    packingDim E =
      ⨅ (s : ℝ≥0) (_ : MeasureTheory.packingOuterMeasure (s : ℝ) E = 0), (s : ℝ≥0∞) := rfl

/-- For $s \in \mathbb{R}_{\ge 0}$, $\mathcal{P}^s(E) = 0$ implies $\dim_{\mathrm{P}}(E) \le s$. -/
theorem packingDim_le_of_packingOuterMeasure_eq_zero {s : ℝ≥0} {E : Set X}
    (h : MeasureTheory.packingOuterMeasure (s : ℝ) E = 0) : packingDim E ≤ s := iInf₂_le s h

/-- For $\dim_{\mathrm{P}}(E) < t$, there exists $s \in [0, t)$ with $\mathcal{P}^s(E) = 0$. -/
theorem exists_packingOuterMeasure_eq_zero_of_packingDim_lt {t : ℝ≥0∞} {E : Set X}
    (ht : packingDim E < t) :
    ∃ s : ℝ≥0, (s : ℝ≥0∞) < t ∧ MeasureTheory.packingOuterMeasure (s : ℝ) E = 0 := by
  simp only [packingDim_def, iInf_lt_iff, exists_prop] at ht
  rcases ht with ⟨s, hs0, hst⟩; exact ⟨s, hst, hs0⟩

/-- For $s \in \mathbb{R}_{\ge 0}$ with $\dim_{\mathrm{P}}(E) < s$, $\mathcal{P}^s(E) = 0$. -/
theorem packingOuterMeasure_of_packingDim_lt {s : ℝ≥0} {E : Set X} (h : packingDim E < s) :
    MeasureTheory.packingOuterMeasure (s : ℝ) E = 0 := by
  obtain ⟨s', hs's, hs'0⟩ := exists_packingOuterMeasure_eq_zero_of_packingDim_lt h
  exact le_antisymm ((MeasureTheory.packingOuterMeasure_anti_exp
    (by exact_mod_cast hs's.le) E).trans_eq hs'0) zero_le

/-- If $\mathcal{P}^s(E) \ne 0$ for $s \in [0, \infty)$, then $s \le \dim_{\mathrm{P}}(E)$. -/
theorem le_packingDim_of_packingOuterMeasure_ne_zero {s : ℝ≥0} {E : Set X}
    (h : MeasureTheory.packingOuterMeasure (s : ℝ) E ≠ 0) : (s : ℝ≥0∞) ≤ packingDim E :=
  le_of_not_gt (mt packingOuterMeasure_of_packingDim_lt h)

/-- If $\mathcal{P}^s(E) < \infty$ for $s \in [0, \infty)$, then $\dim_{\mathrm{P}}(E) \le s$. -/
theorem packingDim_le_of_packingOuterMeasure_ne_top {s : ℝ≥0} {E : Set X}
    (h : MeasureTheory.packingOuterMeasure (s : ℝ) E ≠ ⊤) : packingDim E ≤ s := by
  by_contra! hgt; obtain ⟨t, hst, ht_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hgt
  exact ht_lt.not_ge (packingDim_le_of_packingOuterMeasure_eq_zero
    ((MeasureTheory.packingOuterMeasure_zero_or_top (by exact_mod_cast hst) E).resolve_right h))

/-- If $s < \dim_{\mathrm{P}}(E)$ for $s \in [0, \infty)$, then $\mathcal{P}^s(E) = \infty$. -/
theorem packingOuterMeasure_of_lt_packingDim {s : ℝ≥0} {E : Set X}
    (h : (s : ℝ≥0∞) < packingDim E) : MeasureTheory.packingOuterMeasure (s : ℝ) E = ⊤ :=
  by_contra fun hne ↦ h.not_ge (packingDim_le_of_packingOuterMeasure_ne_top hne)

/-- If $0 < \mathcal{P}^s(E) < \infty$ for $s \in [0, \infty)$, then $\dim_{\mathrm{P}}(E) = s$. -/
theorem packingDim_of_packingOuterMeasure_ne_zero_ne_top {s : ℝ≥0} {E : Set X}
    (h0 : MeasureTheory.packingOuterMeasure (s : ℝ) E ≠ 0)
    (htop : MeasureTheory.packingOuterMeasure (s : ℝ) E ≠ ⊤) : packingDim E = s :=
  le_antisymm (packingDim_le_of_packingOuterMeasure_ne_top htop)
    (le_packingDim_of_packingOuterMeasure_ne_zero h0)

/-- Monotonicity: $E \subseteq F$ implies $\dim_{\mathrm{P}}(E) \le \dim_{\mathrm{P}}(F)$. -/
@[gcongr] theorem packingDim_mono {E F : Set X} (hEF : E ⊆ F) : packingDim E ≤ packingDim F :=
  le_iInf₂ fun _ hs ↦ packingDim_le_of_packingOuterMeasure_eq_zero
    (MeasureTheory.measure_mono_null hEF hs)

private lemma packingDim_eq_zero_of_forall_dist_eq_zero {E : Set X}
    (h0 : ∀ u ∈ E, ∀ v ∈ E, dist u v = 0) : packingDim E = 0 := by
  refine le_antisymm ?_ zero_le; by_contra! hpos
  obtain ⟨s, hs_pos, hs_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  exact hs_lt.not_ge (packingDim_le_of_packingOuterMeasure_eq_zero
    (MeasureTheory.packingOuterMeasure_eq_zero_of_forall_dist_eq_zero (by exact_mod_cast hs_pos)
      h0))

/-- Every countable subset $C \subseteq X$ has packing dimension $0$. -/
theorem _root_.Set.Countable.packingDim_eq_zero {C : Set X} (hC : C.Countable) :
    packingDim C = 0 := by
  refine le_antisymm ?_ zero_le; by_contra! hpos
  obtain ⟨s, hs_pos, hs_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  exact hs_lt.not_ge (packingDim_le_of_packingOuterMeasure_eq_zero
    (hC.packingOuterMeasure_eq_zero (by exact_mod_cast hs_pos)))

/-- Every finite subset $C \subseteq X$ has packing dimension $0$. -/
theorem _root_.Set.Finite.packingDim_eq_zero {C : Set X} (hC : C.Finite) : packingDim C = 0 :=
  hC.countable.packingDim_eq_zero

/-- Every subsingleton subset $C \subseteq X$ has packing dimension $0$. -/
theorem _root_.Set.Subsingleton.packingDim_eq_zero {C : Set X} (hC : C.Subsingleton) :
    packingDim C = 0 := hC.countable.packingDim_eq_zero

/-- The empty set has packing dimension $0$. -/
@[simp, grind =] theorem packingDim_empty : packingDim (∅ : Set X) = 0 :=
  finite_empty.packingDim_eq_zero

/-- Every singleton $\{x\} \subseteq X$ has packing dimension $0$. -/
@[simp, grind =] theorem packingDim_singleton (x : X) : packingDim ({x} : Set X) = 0 :=
  (finite_singleton x).packingDim_eq_zero

/-- Countable union stability of packing dimension:
$\dim_{\mathrm{P}}\bigl(\bigcup_i E_i\bigr) = \sup_i \dim_{\mathrm{P}}(E_i)$. -/
@[simp, grind =]
theorem packingDim_iUnion {ι : Sort*} [Countable ι] (E : ι → Set X) :
    packingDim (⋃ i, E i) = ⨆ i, packingDim (E i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ packingDim_mono (subset_iUnion E i))
  by_contra! hgt
  obtain ⟨t, hsup_lt, ht_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hgt
  exact ht_lt.not_ge (packingDim_le_of_packingOuterMeasure_eq_zero
    (MeasureTheory.measure_iUnion_null fun i ↦ packingOuterMeasure_of_packingDim_lt
      ((le_iSup (fun j ↦ packingDim (E j)) i).trans_lt hsup_lt)))

/-- Binary union formula for `Metric.packingDim`. -/
@[simp, grind =]
theorem packingDim_union (E F : Set X) :
    packingDim (E ∪ F) = max (packingDim E) (packingDim F) := by
  rw [union_eq_iUnion, packingDim_iUnion, iSup_bool_eq, cond, cond]

end PackingDim

end Metric

/-! ### Lipschitz, Antilipschitz, and Bi-Lipschitz Distortion -/

section LipschitzDistortion

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private lemma nnreal_rpow_ne_zero_and_ne_top {L : ℝ≥0} (hL : L ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    (L : ℝ≥0∞) ^ s ≠ 0 ∧ (L : ℝ≥0∞) ^ s ≠ ⊤ :=
  ⟨(ENNReal.rpow_pos (ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL)) ENNReal.coe_ne_top).ne',
    ENNReal.rpow_ne_top_of_nonneg hs ENNReal.coe_ne_top⟩

private lemma sum_scale_rpow_eq {n : ℕ} (r : Fin n → ℝ) {L : ℝ≥0} (hL : 0 < (L : ℝ)) {s : ℝ}
    (hs : 0 ≤ s) :
    (∑ i : Fin n, ENNReal.ofReal (2 * r i) ^ s) =
      (L : ℝ≥0∞) ^ s * ∑ i : Fin n, ENNReal.ofReal (2 * (r i / L)) ^ s := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2r : 2 * r i = (L : ℝ) * (2 * (r i / L)) := by field_simp
  rw [h2r, ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.mul_rpow_of_nonneg _ _ hs]

private lemma packingPreMeasure_image_le_of_zero_dist {f : X → Y} {E : Set X} {s : ℝ} (hs : 0 ≤ s)
    {c : ℝ≥0} (hc0 : c = 0) (hf0 : ∀ u ∈ f '' E, ∀ v ∈ f '' E, dist u v = 0) :
    MeasureTheory.packingPreMeasure s (f '' E) ≤
      (c : ℝ≥0∞) ^ s * MeasureTheory.packingPreMeasure s E := by
  subst hc0; rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp only [ENNReal.rpow_zero, one_mul]
    rcases eq_empty_or_nonempty E with rfl | hE
    · simp
    · rw [MeasureTheory.packingPreMeasure_zero_eq_one_of_forall_dist_eq_zero (hE.image f) hf0]
      exact MeasureTheory.one_le_packingPreMeasure_zero_of_nonempty hE
  · rw [MeasureTheory.packingPreMeasure_eq_zero_of_forall_dist_eq_zero hs_pos hf0]; exact zero_le

private lemma packingOuterMeasure_image_le_of_zero_dist {f : X → Y} {E : Set X} {s : ℝ}
    (hs : 0 ≤ s) {c : ℝ≥0} (hc0 : c = 0) (hf0 : ∀ u ∈ f '' E, ∀ v ∈ f '' E, dist u v = 0) :
    MeasureTheory.packingOuterMeasure s (f '' E) ≤
      (c : ℝ≥0∞) ^ s * MeasureTheory.packingOuterMeasure s E := by
  subst hc0; rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp only [ENNReal.rpow_zero, one_mul]
    rcases eq_empty_or_nonempty E with rfl | hE
    · simp
    · exact ((MeasureTheory.packingOuterMeasure_le_packingPreMeasure 0 (f '' E)).trans_eq
        (MeasureTheory.packingPreMeasure_zero_eq_one_of_forall_dist_eq_zero
          (hE.image f) hf0)).trans
        (MeasureTheory.one_le_packingOuterMeasure_zero_of_nonempty hE)
  · rw [MeasureTheory.packingOuterMeasure_eq_zero_of_forall_dist_eq_zero hs_pos hf0]; exact zero_le

private lemma packingPreMeasure_le_mul_of_scale {X₁ X₂ : Type*}
    [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] {A : Set X₁} {B : Set X₂}
    {L : ℝ≥0} (hL0 : L ≠ 0) {α : ℝ} (hα : 0 < α) {s : ℝ} (hs : 0 ≤ s)
    (hpack : ∀ {δ : ℝ}, 0 < δ → ∀ {n : ℕ} {x : Fin n → X₁} {r : Fin n → ℝ},
      Metric.IsClosedBallPacking (α * δ) A x r →
      ∃ y : Fin n → X₂, Metric.IsClosedBallPacking δ B y (fun i ↦ r i / L)) :
    MeasureTheory.packingPreMeasure s A ≤
      (L : ℝ≥0∞) ^ s * MeasureTheory.packingPreMeasure s B := by
  obtain ⟨hc0, hctop⟩ := nnreal_rpow_ne_zero_and_ne_top hL0 hs
  have hL_pos : (0 : ℝ) < L := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL0)
  have : Nonempty {δ : ℝ // 0 < δ} := ⟨⟨1, zero_lt_one⟩⟩
  rw [MeasureTheory.packingPreMeasure_def s B, iInf_subtype', ENNReal.mul_iInf_of_ne hc0 hctop]
  refine le_iInf fun ⟨δ, hδ⟩ ↦
    (MeasureTheory.packingPreMeasure_le_packingPreMeasureAux (mul_pos hα hδ) A).trans
      (MeasureTheory.packingPreMeasureAux_le fun n x r hp ↦ ?_)
  obtain ⟨y, hp'⟩ := hpack hδ hp
  rw [sum_scale_rpow_eq r hL_pos hs]
  exact mul_right_mono (MeasureTheory.le_packingPreMeasureAux_of_isClosedBallPacking hp')

private lemma packingOuterMeasure_image_le_of_preMeasure_le {f : X → Y} {E : Set X} {s : ℝ}
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (hpre : ∀ S ⊆ E, MeasureTheory.packingPreMeasure s (f '' S) ≤
      c * MeasureTheory.packingPreMeasure s S) :
    MeasureTheory.packingOuterMeasure s (f '' E) ≤
      c * MeasureTheory.packingOuterMeasure s E := by
  have : Nonempty {t : ℕ → Set X // E ⊆ ⋃ n, t n} := ⟨⟨fun _ ↦ E, subset_iUnion (fun _ ↦ E) 0⟩⟩
  rw [MeasureTheory.packingOuterMeasure_apply s E, iInf_subtype', ENNReal.mul_iInf_of_ne hc0 hctop]
  refine le_iInf fun ⟨t, ht⟩ ↦ ?_
  have hcov : f '' E ⊆ ⋃ n, f '' (E ∩ t n) := by
    rintro _ ⟨x, hxE, rfl⟩
    obtain ⟨n, hxt⟩ := mem_iUnion.mp (ht hxE)
    exact mem_iUnion.mpr ⟨n, mem_image_of_mem f ⟨hxE, hxt⟩⟩
  refine ((MeasureTheory.packingOuterMeasure_apply s (f '' E)).trans_le
    (iInf₂_le (fun n ↦ f '' (E ∩ t n)) hcov)).trans ?_
  refine ((tsum_le_tsum fun n ↦ hpre (E ∩ t n) inter_subset_left).trans
    (tsum_le_tsum fun n ↦
      mul_right_mono (MeasureTheory.packingPreMeasure_mono inter_subset_right))).trans_eq
    ENNReal.tsum_mul_left

namespace LipschitzWith

/-- Global $K$-Lipschitz bound for `MeasureTheory.packingPreMeasure`: for $s \ge 0$,
$P^s_0(f(E)) \le K^s P^s_0(E)$. -/
theorem packingPreMeasure_image_le {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) {s : ℝ}
    (hs : 0 ≤ s) (E : Set X) :
    MeasureTheory.packingPreMeasure s (f '' E) ≤
      (K : ℝ≥0∞) ^ s * MeasureTheory.packingPreMeasure s E := by
  rcases eq_or_ne K 0 with hK0 | hK0
  · refine packingPreMeasure_image_le_of_zero_dist hs hK0 ?_
    rintro _ ⟨x, _, rfl⟩ _ ⟨x', _, rfl⟩
    exact le_antisymm (by simpa [hK0] using hf.dist_le_mul x x') dist_nonneg
  · have hK_pos : (0 : ℝ) < K := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)
    refine packingPreMeasure_le_mul_of_scale hK0 hK_pos hs fun {δ} _ {n y r} hp ↦ ?_
    choose x hxE hfx using fun i : Fin n ↦ hp.center_mem i
    have hsub : ∀ i : Fin n, f '' closedBall (x i) (r i / K) ⊆ closedBall (y i) (r i) := by
      rintro i _ ⟨z, hz, rfl⟩; rw [mem_closedBall] at hz ⊢
      exact (hfx i ▸ hf.dist_le_mul z (x i)).trans
        ((mul_le_mul_of_nonneg_left hz K.coe_nonneg).trans_eq (mul_div_cancel₀ (r i) hK_pos.ne'))
    exact ⟨x, hxE,
      fun i ↦ ⟨div_pos (hp.radius_pos i) hK_pos, (div_le_iff₀' hK_pos).mpr (hp.radius_le i)⟩,
      fun i j hij ↦ disjoint_left.mpr fun z hzi hzj ↦
        disjoint_left.mp (hp.pairwise_disjoint hij)
          (hsub i (mem_image_of_mem f hzi)) (hsub j (mem_image_of_mem f hzj))⟩

/-- Global $K$-Lipschitz bound for `MeasureTheory.packingOuterMeasure`: for $s \ge 0$,
$\mathcal{P}^s(f(E)) \le K^s \mathcal{P}^s(E)$. -/
theorem packingOuterMeasure_image_le {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) {s : ℝ}
    (hs : 0 ≤ s) (E : Set X) :
    MeasureTheory.packingOuterMeasure s (f '' E) ≤
      (K : ℝ≥0∞) ^ s * MeasureTheory.packingOuterMeasure s E := by
  rcases eq_or_ne K 0 with hK0 | hK0
  · refine packingOuterMeasure_image_le_of_zero_dist hs hK0 ?_
    rintro _ ⟨x, _, rfl⟩ _ ⟨x', _, rfl⟩
    exact le_antisymm (by simpa [hK0] using hf.dist_le_mul x x') dist_nonneg
  · obtain ⟨hc0, hctop⟩ := nnreal_rpow_ne_zero_and_ne_top hK0 hs
    exact packingOuterMeasure_image_le_of_preMeasure_le hc0 hctop
      fun S _ ↦ hf.packingPreMeasure_image_le hs S

/-- Global $K$-Lipschitz bound for `packingMeasure` ($s \ge 0$) on Borel pseudometric spaces. -/
theorem packingMeasure_image_le [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    [BorelSpace Y] {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) {s : ℝ} (hs : 0 ≤ s)
    (E : Set X) :
    MeasureTheory.packingMeasure s (f '' E) ≤
      (K : ℝ≥0∞) ^ s * MeasureTheory.packingMeasure s E := by
  simp only [MeasureTheory.packingMeasure_apply]; exact hf.packingOuterMeasure_image_le hs E

end LipschitzWith

namespace LipschitzOnWith

/-- Subset $K$-Lipschitz bound for `MeasureTheory.packingPreMeasure`: if $f$ is $K$-Lipschitz on
$E \subseteq X$ and $s \ge 0$, then $P^s_0(f(E)) \le (2 K)^s P^s_0(E)$. -/
theorem packingPreMeasure_image_le {K : ℝ≥0} {f : X → Y} {E : Set X} (hf : LipschitzOnWith K f E)
    {s : ℝ} (hs : 0 ≤ s) :
    MeasureTheory.packingPreMeasure s (f '' E) ≤
      (2 * (K : ℝ≥0∞)) ^ s * MeasureTheory.packingPreMeasure s E := by
  have hcoe : (2 * (K : ℝ≥0∞)) = ((2 * K : ℝ≥0) : ℝ≥0∞) := by simp
  rw [hcoe]; rcases eq_or_ne K 0 with hK0 | hK0
  · refine packingPreMeasure_image_le_of_zero_dist hs (by simp [hK0]) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact le_antisymm (by simpa [hK0] using hf.dist_le_mul x hx x' hx') dist_nonneg
  · have hK_pos : (0 : ℝ) < K := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)
    have h2K_pos : (0 : ℝ) < (2 * K : ℝ≥0) := by push_cast; exact mul_pos zero_lt_two hK_pos
    refine packingPreMeasure_le_mul_of_scale (mul_ne_zero two_ne_zero hK0) hK_pos hs
      fun {δ} _ {n y r} hp ↦ ?_
    choose x hxE hfx using fun i : Fin n ↦ hp.center_mem i
    refine ⟨x, hxE, fun i ↦ ⟨div_pos (hp.radius_pos i) h2K_pos, ?_⟩, fun i j hij ↦ ?_⟩
    · have hle1 := div_le_div_of_nonneg_right (hp.radius_le i) h2K_pos.le
      have hle2 : ((K : ℝ) * δ) / (2 * K : ℝ≥0) = δ / 2 := by push_cast; field_simp
      linarith
    · refine disjoint_left.mpr fun z hzi hzj ↦ ?_
      rw [mem_closedBall] at hzi hzj
      have hsum_lt_y : (r i + r j) / 2 < dist (y i) (y j) := by
        linarith [hp.max_radius_lt_dist hij, le_max_left (r i) (r j), le_max_right (r i) (r j)]
      have hlip_ij := hfx i ▸ hfx j ▸ hf.dist_le_mul (x i) (hxE i) (x j) (hxE j)
      have hcalc : r i / (2 * K : ℝ≥0) + r j / (2 * K : ℝ≥0) = ((r i + r j) / 2) / K := by
        push_cast; field_simp
      have hsum_r' := hcalc.trans_lt ((div_lt_iff₀' hK_pos).mpr (hsum_lt_y.trans_le hlip_ij))
      have htri := dist_triangle (x i) z (x j); rw [dist_comm (x i) z] at htri; linarith

/-- Subset $K$-Lipschitz bound for `MeasureTheory.packingOuterMeasure`: if $f$ is $K$-Lipschitz on
$E \subseteq X$ and $s \ge 0$, then $\mathcal{P}^s(f(E)) \le (2 K)^s \mathcal{P}^s(E)$. -/
theorem packingOuterMeasure_image_le {K : ℝ≥0} {f : X → Y} {E : Set X}
    (hf : LipschitzOnWith K f E) {s : ℝ} (hs : 0 ≤ s) :
    MeasureTheory.packingOuterMeasure s (f '' E) ≤
      (2 * (K : ℝ≥0∞)) ^ s * MeasureTheory.packingOuterMeasure s E := by
  have hcoe : (2 * (K : ℝ≥0∞)) = ((2 * K : ℝ≥0) : ℝ≥0∞) := by simp
  rw [hcoe]; rcases eq_or_ne K 0 with hK0 | hK0
  · refine packingOuterMeasure_image_le_of_zero_dist hs (by simp [hK0]) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact le_antisymm (by simpa [hK0] using hf.dist_le_mul x hx x' hx') dist_nonneg
  · obtain ⟨hc0, hctop⟩ := nnreal_rpow_ne_zero_and_ne_top (mul_ne_zero two_ne_zero hK0) hs
    exact packingOuterMeasure_image_le_of_preMeasure_le hc0 hctop fun S hSE ↦ by
      rw [← hcoe]; exact (hf.mono hSE).packingPreMeasure_image_le hs

/-- Subset $K$-Lipschitz bound for `packingMeasure` ($s \ge 0$) on Borel pseudometric spaces. -/
theorem packingMeasure_image_le [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    [BorelSpace Y] {K : ℝ≥0} {f : X → Y} {E : Set X} (hf : LipschitzOnWith K f E) {s : ℝ}
    (hs : 0 ≤ s) :
    MeasureTheory.packingMeasure s (f '' E) ≤
      (2 * (K : ℝ≥0∞)) ^ s * MeasureTheory.packingMeasure s E := by
  simp only [MeasureTheory.packingMeasure_apply]; exact hf.packingOuterMeasure_image_le hs

/-- Subset Lipschitz maps do not increase packing dimension:
$\dim_{\mathrm{P}}(f(E)) \le \dim_{\mathrm{P}}(E)$. -/
theorem packingDim_image_le {K : ℝ≥0} {f : X → Y} {E : Set X} (hf : LipschitzOnWith K f E) :
    Metric.packingDim (f '' E) ≤ Metric.packingDim E :=
  le_iInf₂ fun s hs ↦ Metric.packingDim_le_of_packingOuterMeasure_eq_zero
    (le_antisymm ((hf.packingOuterMeasure_image_le s.coe_nonneg).trans (by simp [hs])) zero_le)

end LipschitzOnWith

/-- Global Lipschitz maps satisfy $\dim_{\mathrm{P}}(f(E)) \le \dim_{\mathrm{P}}(E)$. -/
theorem LipschitzWith.packingDim_image_le {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f)
    (E : Set X) : Metric.packingDim (f '' E) ≤ Metric.packingDim E :=
  hf.lipschitzOnWith.packingDim_image_le

/-- Subset $K$-antilipschitz maps satisfy $\dim_{\mathrm{P}}(E) \le \dim_{\mathrm{P}}(f(E))$. -/
theorem AntilipschitzOnWith.packingDim_le_image {K : ℝ≥0} {f : X → Y} {E : Set X}
    (hf : AntilipschitzOnWith K f E) : Metric.packingDim E ≤ Metric.packingDim (f '' E) := by
  rcases eq_or_ne K 0 with rfl | hK0
  · rw [Metric.packingDim_eq_zero_of_forall_dist_eq_zero fun x hx y hy ↦
      le_antisymm (by simpa using hf.le_mul_dist hx hy) dist_nonneg]; exact zero_le
  · have hK_pos : (0 : ℝ) < K := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)
    have h2K_pos : (0 : ℝ) < (2 * K : ℝ≥0) := by push_cast; exact mul_pos zero_lt_two hK_pos
    have hpre : ∀ {S : Set X}, S ⊆ E → ∀ {s : ℝ}, 0 ≤ s →
        MeasureTheory.packingPreMeasure s S ≤
          ((2 * K : ℝ≥0) : ℝ≥0∞) ^ s * MeasureTheory.packingPreMeasure s (f '' S) :=
      fun {S} hSE {s} hs ↦ packingPreMeasure_le_mul_of_scale (mul_ne_zero two_ne_zero hK0) h2K_pos
        hs fun {δ} _ {n x r} hp ↦ ⟨fun i ↦ f (x i), fun i ↦ mem_image_of_mem f (hp.center_mem i),
          fun i ↦ ⟨div_pos (hp.radius_pos i) h2K_pos, (div_le_iff₀' h2K_pos).mpr (hp.radius_le i)⟩,
          fun i j hij ↦ disjoint_left.mpr fun z hzi hzj ↦ by
            rw [mem_closedBall] at hzi hzj
            have hsum_lt_x : (r i + r j) / 2 < dist (x i) (x j) := by
              linarith [hp.max_radius_lt_dist hij, le_max_left (r i) (r j),
                le_max_right (r i) (r j)]
            have hanti := hf.le_mul_dist (hSE (hp.center_mem i)) (hSE (hp.center_mem j))
            have hcalc : r i / (2 * K : ℝ≥0) + r j / (2 * K : ℝ≥0) = ((r i + r j) / 2) / K := by
              push_cast; field_simp
            have hsum_r' := hcalc.trans_lt ((div_lt_iff₀' hK_pos).mpr (hsum_lt_x.trans_le hanti))
            have htri := dist_triangle (f (x i)) z (f (x j)); rw [dist_comm (f (x i)) z] at htri
            linarith⟩
    refine le_iInf₂ fun s hs ↦ Metric.packingDim_le_of_packingOuterMeasure_eq_zero ?_
    obtain ⟨hc0, hctop⟩ :=
      nnreal_rpow_ne_zero_and_ne_top (mul_ne_zero two_ne_zero hK0) s.coe_nonneg
    refine le_antisymm ?_ zero_le
    suffices hle : MeasureTheory.packingOuterMeasure (s : ℝ) E ≤
        ((2 * K : ℝ≥0) : ℝ≥0∞) ^ (s : ℝ) * MeasureTheory.packingOuterMeasure (s : ℝ) (f '' E) by
      simpa [hs] using hle
    have : Nonempty {t : ℕ → Set Y // f '' E ⊆ ⋃ n, t n} :=
      ⟨⟨fun _ ↦ f '' E, subset_iUnion (fun _ ↦ f '' E) 0⟩⟩
    rw [MeasureTheory.packingOuterMeasure_apply (s : ℝ) (f '' E), iInf_subtype',
      ENNReal.mul_iInf_of_ne hc0 hctop]
    refine le_iInf fun ⟨t, ht⟩ ↦ ?_
    have hcovE : E ⊆ ⋃ n, E ∩ f ⁻¹' t n := fun x hxE ↦
      let ⟨n, hfx⟩ := mem_iUnion.mp (ht (mem_image_of_mem f hxE)); mem_iUnion.mpr ⟨n, hxE, hfx⟩
    calc
      MeasureTheory.packingOuterMeasure (s : ℝ) E
        ≤ ∑' n, MeasureTheory.packingPreMeasure (s : ℝ) (E ∩ f ⁻¹' t n) :=
          (MeasureTheory.packingOuterMeasure_apply (s : ℝ) E).trans_le
            (iInf₂_le (fun n ↦ E ∩ f ⁻¹' t n) hcovE)
      _ ≤ ∑' n, ((2 * K : ℝ≥0) : ℝ≥0∞) ^ (s : ℝ) *
            MeasureTheory.packingPreMeasure (s : ℝ) (f '' (E ∩ f ⁻¹' t n)) :=
          tsum_le_tsum fun _ ↦ hpre inter_subset_left s.coe_nonneg
      _ ≤ ∑' n, ((2 * K : ℝ≥0) : ℝ≥0∞) ^ (s : ℝ) * MeasureTheory.packingPreMeasure (s : ℝ) (t n) :=
          tsum_le_tsum fun n ↦ mul_right_mono (MeasureTheory.packingPreMeasure_mono
            ((image_mono (inter_subset_right (s := E))).trans (image_preimage_subset f (t n))))
      _ = ((2 * K : ℝ≥0) : ℝ≥0∞) ^ (s : ℝ) *
            ∑' n, MeasureTheory.packingPreMeasure (s : ℝ) (t n) := ENNReal.tsum_mul_left

/-- Bi-Lipschitz invariance of packing dimension on subsets: if $f : X \to Y$ is
$(K_1, K_2)$-bi-Lipschitz on $E$, then $\dim_{\mathrm{P}}(f(E)) = \dim_{\mathrm{P}}(E)$. -/
theorem BiLipschitzOnWith.packingDim_image {K₁ K₂ : ℝ≥0} {f : X → Y} {E : Set X}
    (hf : BiLipschitzOnWith K₁ K₂ f E) : Metric.packingDim (f '' E) = Metric.packingDim E :=
  le_antisymm hf.lipschitzOnWith.packingDim_image_le hf.antilipschitzOnWith.packingDim_le_image

/-- Global bi-Lipschitz maps satisfy $\dim_{\mathrm{P}}(f(E)) = \dim_{\mathrm{P}}(E)$. -/
theorem BiLipschitzWith.packingDim_image {K₁ K₂ : ℝ≥0} {f : X → Y} (hf : BiLipschitzWith K₁ K₂ f)
    (E : Set X) : Metric.packingDim (f '' E) = Metric.packingDim E :=
  hf.biLipschitzOnWith.packingDim_image

/-- Isometries preserve packing dimension: $\dim_{\mathrm{P}}(f(E)) = \dim_{\mathrm{P}}(E)$. -/
theorem Isometry.packingDim_image {f : X → Y} (hf : Isometry f) (E : Set X) :
    Metric.packingDim (f '' E) = Metric.packingDim E := hf.biLipschitzOnWith.packingDim_image

end LipschitzDistortion

/-! ### Tricot's Dimension Hierarchy and Countable Dense Separation -/

namespace Metric

section DimensionHierarchy

private lemma sum_Icc_pow_le {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (m M : ℕ) :
    (∑ k ∈ Finset.Icc m M, θ ^ k) ≤ θ ^ m / (1 - θ) := by
  rw [le_div_iff₀ (sub_pos.mpr hθ₁)]
  rcases lt_or_ge M m with hlt | hle
  · rw [Finset.Icc_eq_empty (not_le.mpr hlt), Finset.sum_empty, zero_mul]; exact pow_nonneg hθ₀ m
  · have htelesc : ∀ d : ℕ, (∑ j ∈ Finset.Icc m (m + d), θ ^ j) * (1 - θ) =
        θ ^ m - θ ^ (m + d + 1) := fun d ↦ by
      induction d with
      | zero => rw [add_zero, Finset.Icc_self, Finset.sum_singleton]; ring
      | succ d ihd =>
        have hins : Finset.Icc m (m + (d + 1)) = insert (m + d + 1) (Finset.Icc m (m + d)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp), add_mul, ihd]; ring
    rw [show M = m + (M - m) from (Nat.add_sub_of_le hle).symm, htelesc (M - m)]
    linarith [pow_nonneg hθ₀ (m + (M - m) + 1)]

/-- Tricot's upper bound on any pseudometric space $X$: for every subset $E \subseteq X$,
$\dim_{\mathrm{P}}(E) \le \overline{\dim}_{\mathrm{B}}(E)$. -/
theorem packingDim_le_upperBoxDim {X : Type*} [PseudoMetricSpace X] (E : Set X) :
    packingDim E ≤ upperBoxDim E := by
  by_contra! hlt
  obtain ⟨s, hub_lt, hs_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  obtain ⟨q, hqs, C, hC⟩ := exists_hasBoxScaling_of_upperBoxDim_lt hub_lt
  obtain ⟨_, hcov⟩ := hasBoxScaling_iff.mp hC
  have hqs_real : (q : ℝ) < (s : ℝ) := by exact_mod_cast hqs
  suffices hpre0 : MeasureTheory.packingPreMeasure (s : ℝ) E = 0 from
    hs_lt.not_ge (packingDim_le_of_packingOuterMeasure_eq_zero (le_antisymm
      ((MeasureTheory.packingOuterMeasure_le_packingPreMeasure (s : ℝ) E).trans_eq hpre0) zero_le))
  let θ : ℝ := (1 / 2 : ℝ) ^ ((s : ℝ) - (q : ℝ))
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ_lt_one : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hqs_real)
  let K₀ : ℝ := (C : ℝ) * (4 : ℝ) ^ (q : ℝ) * (2 : ℝ) ^ (s : ℝ)
  have hK₀_nonneg : 0 ≤ K₀ := by positivity
  have hshell_bound : ∀ m : ℕ, 1 ≤ m →
      MeasureTheory.packingPreMeasureAux (s : ℝ) ((1 / 2 : ℝ) ^ m) E ≤
        ENNReal.ofReal (K₀ * (θ ^ m / (1 - θ))) := by
    intro m hm; refine MeasureTheory.packingPreMeasureAux_le fun n x r hp ↦ ?_
    classical
    have hex_k : ∀ i : Fin n, ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) < r i := fun i ↦
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds (hp.radius_pos i))).exists
    let kFn : Fin n → ℕ := fun i ↦ Nat.find (hex_k i)
    have hk_gt : ∀ i : Fin n, (1 / 2 : ℝ) ^ (kFn i + 1) < r i := fun i ↦ Nat.find_spec (hex_k i)
    have hm_le_k : ∀ i : Fin n, m ≤ kFn i := fun i ↦ by
      by_contra! hkm
      have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (kFn i + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [hk_gt i, hp.radius_le i]
    have hk_le : ∀ i : Fin n, r i ≤ (1 / 2 : ℝ) ^ kFn i := fun i ↦ by
      have hk_pos : 1 ≤ kFn i := hm.trans (hm_le_k i)
      have hmin := Nat.find_min (hex_k i) (Nat.sub_lt hk_pos Nat.zero_lt_one)
      rwa [Nat.sub_add_cancel hk_pos, not_lt] at hmin
    let M : ℕ := max m (Finset.univ.sup kFn)
    have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), kFn i ∈ Finset.Icc m M := fun i _ ↦
      Finset.mem_Icc.mpr ⟨hm_le_k i, (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hterm : ∀ k ∈ Finset.Icc m M,
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ kFn i = k),
          ENNReal.ofReal (2 * r i) ^ (s : ℝ)) ≤ ENNReal.ofReal (K₀ * θ ^ k) := by
      intro k _
      set Ik := Finset.univ.filter (fun i : Fin n ↦ kFn i = k)
      let εk : ℝ≥0 := (1 / 2 : ℝ≥0) ^ (k + 2)
      have hinj_Ik : InjOn x (Ik : Set (Fin n)) := fun i _ j _ hxy ↦ by
        by_contra hij
        have hlt_ij := hp.max_radius_lt_dist hij; rw [hxy, dist_self] at hlt_ij
        linarith [hp.radius_pos i, le_max_left (r i) (r j)]
      have hsep_Ik : IsSeparated ((2 * εk : ℝ≥0) : ℝ≥0∞) (x '' (Ik : Set (Fin n))) := by
        rintro _ ⟨i, hi, rfl⟩ _ ⟨j, _, rfl⟩ hne
        have hri_strict : (1 / 2 : ℝ) ^ (k + 1) < dist (x i) (x j) :=
          ((Finset.mem_filter.mp hi).2 ▸ hk_gt i).trans_le ((le_max_left _ _).trans
            (hp.max_radius_lt_dist fun h ↦ hne (congrArg x h)).le)
        have h2εk_eq : ((2 * εk : ℝ≥0) : ℝ) = (1 / 2 : ℝ) ^ (k + 1) := by
          simp only [εk, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
            NNReal.coe_ofNat]; rw [pow_succ']; ring
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, h2εk_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff
          (lt_of_le_of_lt (by positivity) hri_strict)).mpr hri_strict
      have hIk_sub : x '' (Ik : Set (Fin n)) ⊆ E := by rintro _ ⟨i, _, rfl⟩; exact hp.center_mem i
      have hcard_cov : (Ik.card : ℕ∞) ≤ coveringNumber εk E := calc
        (Ik.card : ℕ∞) = (x '' (Ik : Set (Fin n))).encard := by
          rw [hinj_Ik.encard_image, Set.encard_coe_eq_coe_finsetCard]
        _ ≤ packingNumber (2 * εk) E := hsep_Ik.encard_le_packingNumber hIk_sub
        _ ≤ coveringNumber εk E := (packingNumber_two_mul_le_externalCoveringNumber εk E).trans
          (externalCoveringNumber_le_coveringNumber εk E)
      have hcard_ennreal : (Ik.card : ℝ≥0∞) ≤ ↑(C * εk⁻¹ ^ (q : ℝ)) :=
        (ENat.toENNReal_mono hcard_cov).trans
          (hcov (pow_pos (by norm_num) _) (pow_le_one₀ (by norm_num) (by norm_num)))
      have hcard_real : (Ik.card : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ ((k + 2 : ℕ) * (q : ℝ)) := by
        rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hcard_ennreal
        have hεk_inv : (εk⁻¹ : ℝ≥0) = (2 : ℝ≥0) ^ (k + 2) := by
          dsimp [εk]; rw [← inv_pow, one_div, inv_inv]
        rw [hεk_inv, ← NNReal.rpow_natCast, ← NNReal.rpow_mul] at hcard_ennreal
        exact_mod_cast hcard_ennreal
      have hsum_Ik : (∑ i ∈ Ik, ENNReal.ofReal (2 * r i) ^ (s : ℝ)) ≤
          (Ik.card : ℝ≥0∞) * ENNReal.ofReal ((2 * (1 / 2 : ℝ) ^ k) ^ (s : ℝ)) := by
        refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
        have hpos : 0 < 2 * r i := by linarith [hp.radius_pos i]
        rw [ENNReal.ofReal_rpow_of_pos hpos]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hpos.le
          (by linarith [(Finset.mem_filter.mp hi).2 ▸ hk_le i]) s.coe_nonneg)
      refine hsum_Ik.trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_rad : (2 * (1 / 2 : ℝ) ^ k) ^ (s : ℝ) =
          (2 : ℝ) ^ (s : ℝ) * ((1 / 2 : ℝ) ^ (s : ℝ)) ^ k := by
        rw [Real.mul_rpow zero_le_two (by positivity),
          ← Real.rpow_natCast (1 / 2 : ℝ) k, ← Real.rpow_mul (by norm_num),
          mul_comm (k : ℝ) (s : ℝ), Real.rpow_mul (by norm_num),
          Real.rpow_natCast ((1 / 2 : ℝ) ^ (s : ℝ)) k]
      have hpow_cov : (2 : ℝ) ^ ((k + 2 : ℕ) * (q : ℝ)) =
          (4 : ℝ) ^ (q : ℝ) * ((2 : ℝ) ^ (q : ℝ)) ^ k := by
        have h4 : (4 : ℝ) ^ (q : ℝ) = (2 : ℝ) ^ ((2 : ℝ) * (q : ℝ)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
        rw [Nat.cast_add, Nat.cast_ofNat, add_mul, Real.rpow_add zero_lt_two, ← h4,
          mul_comm _ ((4 : ℝ) ^ (q : ℝ)), mul_comm (k : ℝ) (q : ℝ),
          Real.rpow_mul zero_le_two, Real.rpow_natCast]
      have hθ_pow : ((2 : ℝ) ^ (q : ℝ)) ^ k * ((1 / 2 : ℝ) ^ (s : ℝ)) ^ k = θ ^ k := by
        rw [← mul_pow]; congr 1; dsimp [θ]
        rw [show (2 : ℝ) ^ (q : ℝ) = (1 / 2 : ℝ) ^ (-(q : ℝ)) by
          rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv],
          ← Real.rpow_add (by norm_num), neg_add_eq_sub]
      rw [hpow_rad]
      refine (mul_le_mul_of_nonneg_right hcard_real
        (mul_nonneg (Real.rpow_nonneg zero_le_two _)
          (pow_nonneg (Real.rpow_nonneg (by norm_num) _) k))).trans_eq ?_
      rw [hpow_cov, show ((C : ℝ) * ((4 : ℝ) ^ (q : ℝ) * ((2 : ℝ) ^ (q : ℝ)) ^ k)) *
          ((2 : ℝ) ^ (s : ℝ) * ((1 / 2 : ℝ) ^ (s : ℝ)) ^ k) =
          K₀ * (((2 : ℝ) ^ (q : ℝ)) ^ k * ((1 / 2 : ℝ) ^ (s : ℝ)) ^ k) by dsimp [K₀]; ring,
        hθ_pow]
    refine ((Finset.sum_le_sum hterm).trans_eq (ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      mul_nonneg hK₀_nonneg (pow_nonneg hθ_pos.le k)).symm).trans ?_
    rw [← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (sum_Icc_pow_le hθ_pos.le hθ_lt_one m M) hK₀_nonneg)
  refine le_antisymm ?_ zero_le
  have htend0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (K₀ * (θ ^ (m + 1) / (1 - θ))))
      atTop (𝓝 0) := by
    have hp0 : Tendsto (fun m : ℕ ↦ θ ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt_one).comp (tendsto_add_atTop_nat 1)
    have hreal0 : Tendsto (fun m : ℕ ↦ K₀ * (θ ^ (m + 1) / (1 - θ))) atTop (𝓝 0) := by
      simpa using (hp0.div_const (1 - θ)).const_mul K₀
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal0
  refine le_of_tendsto_of_tendsto tendsto_const_nhds htend0 (Eventually.of_forall fun m ↦ ?_)
  exact (MeasureTheory.packingPreMeasure_le_packingPreMeasureAux (pow_pos (by norm_num) _) E).trans
    (hshell_bound (m + 1) (Nat.succ_pos m))

/-- Tricot's lower bound on any metric space $X$: for every subset $E \subseteq X$,
$\dim_{\mathrm{H}}(E) \le \dim_{\mathrm{P}}(E)$. -/
theorem dimH_le_packingDim {X : Type*} [MetricSpace X] (E : Set X) :
    dimH E ≤ packingDim E := by
  borelize X; by_contra! hlt
  obtain ⟨s, hp_lt, hs_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  obtain ⟨t, hst, ht_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs_lt
  have hst_real : (s : ℝ) < (t : ℝ) := by exact_mod_cast hst
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_lt s.coe_nonneg hst_real
  have hts_pos : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hst_real
  suffices hH0 : μH[(t : ℝ)] E = 0 from
    ht_lt.not_ge (dimH_le_of_hausdorffMeasure_ne_top (by simp [hH0]))
  obtain ⟨A, hEA, hA_sum⟩ :
      ∃ A : ℕ → Set X, E ⊆ ⋃ m, A m ∧
        (∑' m, MeasureTheory.packingPreMeasure (s : ℝ) (A m)) < 1 := by
    simpa only [MeasureTheory.packingOuterMeasure_apply, iInf_lt_iff, exists_prop] using
      (show MeasureTheory.packingOuterMeasure (s : ℝ) E < 1 by
        simp [packingOuterMeasure_of_packingDim_lt hp_lt])
  suffices hAm0 : ∀ m, μH[(t : ℝ)] (A m) = 0 from
    MeasureTheory.measure_mono_null hEA (MeasureTheory.measure_iUnion_null hAm0)
  intro m
  obtain ⟨δ₀, hδ₀_pos, hM_lt1⟩ := MeasureTheory.packingPreMeasure_lt_iff.mp
    ((le_tsum (fun k ↦ MeasureTheory.packingPreMeasure (s : ℝ) (A k)) m).trans_lt hA_sum)
  have hfin_sep : ∀ {ρ : ℝ≥0}, 0 < ρ → (ρ : ℝ) ≤ δ₀ → ∀ F : Finset X,
      (F : Set X) ⊆ A m → IsSeparated ((2 * ρ : ℝ≥0) : ℝ≥0∞) (F : Set X) →
      (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * (ρ : ℝ)) ^ (s : ℝ) ≤ 1 := by
    intro ρ hρ_pos hρ_le F hFA hF_sep
    let e : Fin F.card ≃ F := (Finset.equivFin F).symm
    let x : Fin F.card → X := fun i ↦ (e i).val
    have hp : IsClosedBallPacking δ₀ (A m) x (fun _ ↦ (ρ : ℝ)) := by
      refine ⟨fun i ↦ hFA (e i).property, fun _ ↦ ⟨hρ_pos, hρ_le⟩,
        fun i j hij ↦ disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
      rw [mem_closedBall] at hzi hzj
      have hx_ne : x i ≠ x j := (Subtype.val_injective.comp e.injective).ne hij
      have hsep_ij : ((2 * ρ : ℝ≥0) : ℝ≥0∞) < edist (x i) (x j) :=
          hF_sep (e i).property (e j).property hx_ne
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_ofNat] at hsep_ij
      have h2ρ_lt := (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hx_ne)).mp hsep_ij
      have htri := dist_triangle (x i) z (x j); rw [dist_comm (x i) z] at htri; linarith
    have hsum : (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * (ρ : ℝ)) ^ (s : ℝ) =
        ∑ _ : Fin F.card, ENNReal.ofReal (2 * (ρ : ℝ)) ^ (s : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (hsum ▸ MeasureTheory.le_packingPreMeasureAux_of_isClosedBallPacking hp).trans hM_lt1.le
  have hpack_ne_top : ∀ {ρ : ℝ≥0}, 0 < ρ → (ρ : ℝ) ≤ δ₀ → packingNumber (2 * ρ) (A m) ≠ ⊤ := by
    intro ρ hρ_pos hρ_le
    have h2ρ_pos : 0 < 2 * (ρ : ℝ) := mul_pos zero_lt_two hρ_pos
    let B : ℕ := ⌊((2 * (ρ : ℝ)) ^ (s : ℝ))⁻¹⌋₊
    suffices hle_B : packingNumber (2 * ρ) (A m) ≤ B from
      (hle_B.trans_lt (ENat.natCast_lt_top B)).ne
    refine iSup₂_le fun S hSA ↦ iSup_le fun hS_sep ↦ ?_
    have hcard_le_B : ∀ F : Finset X, (F : Set X) ⊆ S → F.card ≤ B := fun F hFS ↦ by
      have hmul_le := hfin_sep hρ_pos hρ_le F (hFS.trans hSA) (hS_sep.subset hFS)
      rw [ENNReal.ofReal_rpow_of_pos h2ρ_pos, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hmul_le
      refine Nat.le_floor ?_
      rw [inv_eq_one_div, le_div_iff₀ (Real.rpow_pos_of_pos h2ρ_pos _)]
      exact ENNReal.ofReal_le_one.mp hmul_le
    by_cases hS_fin : S.Finite
    · rw [hS_fin.encard_eq_coe_toFinset_card]
      exact Nat.cast_le.mpr (hcard_le_B hS_fin.toFinset (by simp))
    · obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hS_fin (B + 1)
      exact absurd (hFcard ▸ hcard_le_B F hFS) (by omega)
  rw [← nonpos_iff_eq_zero]
  refine TauCeti.hausdorffMeasure_le_of_forall_exists_closedBall_cover
    fun δ hδ ε hε_top ↦ ?_
  have hminε_ne_top : min ε 1 ≠ ⊤ := ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne
  let ε₀ : ℝ≥0 := (min ε 1).toNNReal
  have hε₀_pos : (0 : ℝ) < ε₀ := ENNReal.toReal_pos (lt_min hε_top zero_lt_one).ne' hminε_ne_top
  have hε₀_le : (ε₀ : ℝ≥0∞) ≤ ε := (ENNReal.coe_toNNReal hminε_ne_top).trans_le (min_le_left ε 1)
  let r₂ : ℝ := ((ε₀ : ℝ) / (2 : ℝ) ^ (t : ℝ)) ^ ((t : ℝ) - (s : ℝ))⁻¹ / 2
  let ρ_real : ℝ := min δ₀ (min (δ / 2) r₂)
  have hρ_real_pos : 0 < ρ_real := lt_min hδ₀_pos (lt_min (half_pos hδ)
    (div_pos (Real.rpow_pos_of_pos (div_pos hε₀_pos (by positivity)) _) zero_lt_two))
  let ρ : ℝ≥0 := Real.toNNReal ρ_real
  have hρ_coe : (ρ : ℝ) = ρ_real := Real.coe_toNNReal ρ_real hρ_real_pos.le
  have hρ_pos : 0 < ρ := Real.toNNReal_pos.mpr hρ_real_pos
  have hρ_le_δ₀ : (ρ : ℝ) ≤ δ₀ := hρ_coe.trans_le (min_le_left _ _)
  have hρ_le_δ2 : (ρ : ℝ) ≤ δ / 2 := hρ_coe.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_le_r₂ : (ρ : ℝ) ≤ r₂ := hρ_coe.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hp_ne_top : packingNumber (2 * ρ) (A m) ≠ ⊤ := hpack_ne_top hρ_pos hρ_le_δ₀
  have hC_fin : (maximalSeparatedSet (2 * ρ) (A m)).Finite :=
    Set.encard_ne_top_iff.mp (encard_maximalSeparatedSet hp_ne_top ▸ hp_ne_top)
  let F : Finset X := hC_fin.toFinset
  have hFC : (F : Set X) = maximalSeparatedSet (2 * ρ) (A m) := hC_fin.coe_toFinset
  have hF_cov : IsCover (2 * ρ) (A m) (F : Set X) := hFC ▸ isCover_maximalSeparatedSet hp_ne_top
  have hF_card_bound : (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * (ρ : ℝ)) ^ (s : ℝ) ≤ 1 :=
    hfin_sep hρ_pos hρ_le_δ₀ F (hFC ▸ maximalSeparatedSet_subset)
      (hFC ▸ isSeparated_maximalSeparatedSet)
  refine ⟨F, inferInstance, fun i ↦ i.val, fun _ ↦ 2 * (ρ : ℝ), fun _ ↦ by linarith, ?_, ?_⟩
  · rw [isCover_iff_subset_iUnion_closedBall] at hF_cov; intro z hz
    rcases mem_iUnion₂.mp (hF_cov hz) with ⟨y, hyF, hzy⟩
    exact mem_iUnion.mpr ⟨⟨y, hyF⟩, by simpa [NNReal.coe_mul] using hzy⟩
  · rw [zero_add, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    set c₀ : ℝ≥0∞ := ENNReal.ofReal (2 * (ρ : ℝ))
    have hc₀_ne0 : c₀ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have h4ρ : ENNReal.ofReal (2 * (2 * (ρ : ℝ))) ^ (t : ℝ) =
        (2 : ℝ≥0∞) ^ (t : ℝ) * (c₀ ^ (s : ℝ) * c₀ ^ ((t : ℝ) - (s : ℝ))) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.mul_rpow_of_nonneg _ _ ht_pos.le]; congr 1
      conv_lhs =>
        rw [show (t : ℝ) = (s : ℝ) + ((t : ℝ) - (s : ℝ)) from (add_sub_cancel _ _).symm]
      exact ENNReal.rpow_add _ _ hc₀_ne0 ENNReal.ofReal_ne_top
    have h2ρ_le : 2 * (ρ : ℝ) ≤ 2 * r₂ := by linarith
    calc
      (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * (2 * (ρ : ℝ))) ^ (t : ℝ)
        = (2 : ℝ≥0∞) ^ (t : ℝ) * ((F.card : ℝ≥0∞) * c₀ ^ (s : ℝ)) *
            c₀ ^ ((t : ℝ) - (s : ℝ)) := by rw [h4ρ]; ring
      _ ≤ (2 : ℝ≥0∞) ^ (t : ℝ) * 1 * ENNReal.ofReal (2 * r₂) ^ ((t : ℝ) - (s : ℝ)) :=
          mul_le_mul' (mul_right_mono hF_card_bound)
            (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h2ρ_le) hts_pos.le)
      _ = (ε₀ : ℝ≥0∞) := by
          rw [mul_one]
          have h2r₂ : 2 * r₂ = ((ε₀ : ℝ) / (2 : ℝ) ^ (t : ℝ)) ^ ((t : ℝ) - (s : ℝ))⁻¹ := by
            dsimp [r₂]; ring
          have hdiv_pos : 0 < (ε₀ : ℝ) / (2 : ℝ) ^ (t : ℝ) := div_pos hε₀_pos (by positivity)
          rw [show (2 : ℝ≥0∞) ^ (t : ℝ) = ENNReal.ofReal ((2 : ℝ) ^ (t : ℝ)) by
            rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos zero_lt_two],
            h2r₂, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hdiv_pos _),
            ← Real.rpow_mul hdiv_pos.le, inv_mul_cancel₀ hts_pos.ne', Real.rpow_one,
            ← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ (by positivity),
            ENNReal.ofReal_coe_nnreal]
      _ ≤ ε := hε₀_le

/-- Hausdorff-to-upper-box bound $\dim_{\mathrm{H}}(E) \le \overline{\dim}_{\mathrm{B}}(E)$ on any
metric space. -/
theorem dimH_le_upperBoxDim {X : Type*} [MetricSpace X] (E : Set X) : dimH E ≤ upperBoxDim E :=
  (dimH_le_packingDim E).trans (packingDim_le_upperBoxDim E)

/-- Exact evaluation $\dim_{\mathrm{P}}([0, 1]) = 1$ on $\mathbb{R}$. -/
theorem packingDim_Icc_zero_one : packingDim (Icc (0 : ℝ) 1) = 1 := by
  have hdimH : dimH (Icc (0 : ℝ) 1) = 1 := by
    have hne : (interior (Icc (0 : ℝ) 1)).Nonempty := by
      rw [interior_Icc]; exact nonempty_Ioo.mpr zero_lt_one
    rw [Real.dimH_of_nonempty_interior hne, Module.finrank_self, Nat.cast_one]
  exact le_antisymm ((packingDim_le_upperBoxDim _).trans_eq upperBoxDim_Icc_zero_one)
    (hdimH ▸ dimH_le_packingDim (Icc (0 : ℝ) 1))

/-- Strict separation in Tricot's hierarchy on $Q := \mathbb{Q} \cap [0, 1] \subseteq \mathbb{R}$:
$\dim_{\mathrm{H}}(Q) = \dim_{\mathrm{P}}(Q) = 0 < 1 = \overline{\dim}_{\mathrm{B}}(Q)$. -/
theorem dimH_and_packingDim_and_upperBoxDim_rat_Icc_zero_one :
    dimH {x : ℝ | x ∈ Icc 0 1 ∧ ∃ q : ℚ, (q : ℝ) = x} = 0 ∧
      packingDim {x : ℝ | x ∈ Icc 0 1 ∧ ∃ q : ℚ, (q : ℝ) = x} = 0 ∧
      upperBoxDim {x : ℝ | x ∈ Icc 0 1 ∧ ∃ q : ℚ, (q : ℝ) = x} = 1 := by
  set Q : Set ℝ := {x : ℝ | x ∈ Icc 0 1 ∧ ∃ q : ℚ, (q : ℝ) = x}
  have hQ_cnt : Q.Countable := (countable_range ((↑) : ℚ → ℝ)).mono fun _ hx ↦ hx.2
  refine ⟨hQ_cnt.dimH_zero, hQ_cnt.packingDim_eq_zero, ?_⟩
  rw [← upperBoxDim_closure, MeasureTheory.closure_rat_Icc_zero_one, upperBoxDim_Icc_zero_one]

end DimensionHierarchy

end Metric

end
