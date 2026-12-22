module

public import PaperLib.MeasureTheory.Function.GlobalAbsoluteContinuity.Defs
public import PaperLib.MeasureTheory.Function.GlobalAbsoluteContinuity.FunctionSpaces

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation

/-!
# Characterization of Global Absolute Continuity on Intervals

This module establishes the fundamental characterization of global absolute continuity on arbitrary
order-connected subsets (intervals) $\mathbb{I} \subseteq \mathbb{R}$: a function $f$ belongs to
$AC(\mathbb{I})$ if and only if $f \in AC_{\mathrm{loc}}(\mathbb{I})$ and its derivative
satisfies $f' \in L^1_G(\mathbb{I})$ (`MeasureTheory.MemFiniteMeasureIntegrableOn`).

## Main declarations

- `MeasureTheory.volume_sdiff_interior_of_ordConnected`: the non-interior boundary points of any
  order-connected set $I \subseteq \mathbb{R}$ have Lebesgue measure zero.
- `MeasureTheory.LocallyAbsolutelyContinuousOn.ae_differentiableAt_of_finiteDimensional`,
  `MeasureTheory.LocallyAbsolutelyContinuousOn.ae_differentiableAt`: every locally absolutely
  continuous function on an interval $I \subseteq \mathbb{R}$ is differentiable almost everywhere
  on $I$.
- `MeasureTheory.AbsolutelyContinuousOn.memFiniteMeasureIntegrableOn_deriv`: if
  $f \in AC(I)$ on an interval $I \subseteq \mathbb{R}$, then $f' \in L^1_G(I)$.
- `MeasureTheory.absolutelyContinuousOn_of_locallyAbsolutelyContinuousOn_of_deriv`: if
  $f \in AC_{\mathrm{loc}}(I)$ and $f' \in L^1_G(I)$ on an interval $I \subseteq \mathbb{R}$,
  then $f \in AC(I)$.
- `MeasureTheory.absolutelyContinuousOn_iff_locallyAbsolutelyContinuousOn_and_deriv`:
  for any order-connected set $I \subseteq \mathbb{R}$,
  $f \in AC(I) \iff f \in AC_{\mathrm{loc}}(I) \wedge f' \in L^1_G(I)$.
- Finite-dimensional vector-valued extensions (`..._of_finiteDimensional`), specializations to
  standard intervals (`univ`, `Ici`, `Ioi`, `Iic`, `Iio`, `Ioo`), $L^1_H(I)$ necessary criterion
  (`MeasureTheory.AbsolutelyContinuousOn.memSuperlevelFiniteOn_deriv`), $L^1 + L^\infty$
  sufficient criteria, global fundamental theorem of calculus and indefinite-integral
  construction from $L^1_G(I)$, and concrete separation benchmarks (`Real.sin`, $x^2$, and
  $\sin(x^2)$).

## References

* Gourav Banerjee, *Necessary And Sufficient Characterization Of Absolutely Continuous Functions
  Defined Over Unbounded Intervals*, arXiv:2510.20843 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology Metric
open scoped ENNReal NNReal Interval

namespace MeasureTheory

/-! ### 1. Boundary Nullity and Almost-Everywhere Differentiability on Intervals -/

section IntervalPreliminaries

/-- The non-interior boundary points `I \ interior I` of an order-connected subset `I ⊆ ℝ` form a
finite set (of at most two points) and hence have Lebesgue measure zero. -/
theorem volume_sdiff_interior_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected) :
    volume (I \ interior I) = 0 := by
  refine Set.Finite.measure_zero ?_ volume
  by_cases hne : (I \ interior I).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hsub_lt : Set.Subsingleton {y ∈ I \ interior I | y < x₀} := by
      intro y hy z hz
      by_contra hyz
      rcases lt_trichotomy y z with hlt | heq | hgt
      · refine hz.1.2 (mem_interior.mpr ⟨Ioo y x₀, ?_, isOpen_Ioo, ⟨hlt, hz.2⟩⟩)
        exact Ioo_subset_Icc_self.trans (hI.out hy.1.1 hx₀.1)
      · exact hyz heq
      · refine hy.1.2 (mem_interior.mpr ⟨Ioo z x₀, ?_, isOpen_Ioo, ⟨hgt, hy.2⟩⟩)
        exact Ioo_subset_Icc_self.trans (hI.out hz.1.1 hx₀.1)
    have hsub_gt : Set.Subsingleton {y ∈ I \ interior I | x₀ < y} := by
      intro y hy z hz
      by_contra hyz
      rcases lt_trichotomy y z with hlt | heq | hgt
      · refine hy.1.2 (mem_interior.mpr ⟨Ioo x₀ z, ?_, isOpen_Ioo, ⟨hy.2, hlt⟩⟩)
        exact Ioo_subset_Icc_self.trans (hI.out hx₀.1 hz.1.1)
      · exact hyz heq
      · refine hz.1.2 (mem_interior.mpr ⟨Ioo x₀ y, ?_, isOpen_Ioo, ⟨hz.2, hgt⟩⟩)
        exact Ioo_subset_Icc_self.trans (hI.out hx₀.1 hy.1.1)
    have hcov : I \ interior I ⊆
        ({x₀} ∪ {y ∈ I \ interior I | y < x₀}) ∪ {y ∈ I \ interior I | x₀ < y} := by
      intro y hy
      rcases lt_trichotomy y x₀ with h | rfl | h
      · exact Or.inl (Or.inr ⟨hy, h⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨hy, h⟩
    exact (((Set.finite_singleton x₀).union hsub_lt.finite).union hsub_gt.finite).subset hcov
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- Any point in `interior I` lies inside a closed interval with rational endpoints contained
in `I`. -/
private lemma exists_rat_Icc_mem_of_mem_interior {I : Set ℝ} {x : ℝ} (hx : x ∈ interior I) :
    ∃ p q : ℚ, (p : ℝ) ≤ q ∧ Icc (p : ℝ) q ⊆ I ∧ x ∈ Icc (p : ℝ) q := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨p, hxp, hpx⟩ := exists_rat_btwn (sub_lt_self x hr_pos)
  obtain ⟨q, hxq, hqx⟩ := exists_rat_btwn (lt_add_of_pos_right x hr_pos)
  refine ⟨p, q, (hpx.trans hxq).le, fun y hy ↦ hr_sub ?_, ⟨hpx.le, hxq.le⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

/-- A locally absolutely continuous curve on an interval `I ⊆ ℝ` valued in a finite-dimensional
real normed space is differentiable almost everywhere on `I`. -/
theorem LocallyAbsolutelyContinuousOn.ae_differentiableAt_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hI : I.OrdConnected) (hf : LocallyAbsolutelyContinuousOn f I) :
    ∀ᵐ x ∂volume.restrict I, DifferentiableAt ℝ f x := by
  let P := {r : ℚ × ℚ // (r.1 : ℝ) ≤ r.2 ∧ Icc (r.1 : ℝ) r.2 ⊆ I}
  have hP : ∀ r : P, ∀ᵐ x, x ∈ Icc (r.val.1 : ℝ) r.val.2 → DifferentiableAt ℝ f x := fun r ↦ by
    have hAC := locallyAbsolutelyContinuousOn_iff.mp hf r.property.1 r.property.2
    simpa only [uIcc_of_le r.property.1] using
        hAC.boundedVariationOn'.ae_differentiableAt_of_mem_uIcc
  have hae_not_bdy : ∀ᵐ x, x ∉ I \ interior I :=
    measure_eq_zero_iff_ae_notMem.mp (volume_sdiff_interior_of_ordConnected hI)
  rw [ae_restrict_iff' hI.measurableSet]
  filter_upwards [ae_all_iff.mpr hP, hae_not_bdy] with x hx_all hx_bdy hxI
  have hx_int : x ∈ interior I := by_contra fun hnot ↦ hx_bdy ⟨hxI, hnot⟩
  obtain ⟨p, q, hpq, hsub, hx_mem⟩ := exists_rat_Icc_mem_of_mem_interior hx_int
  exact hx_all ⟨⟨p, q⟩, hpq, hsub⟩ hx_mem

/-- A locally absolutely continuous real function on an interval `I ⊆ ℝ` is differentiable almost
everywhere on `I`. -/
theorem LocallyAbsolutelyContinuousOn.ae_differentiableAt {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hf : LocallyAbsolutelyContinuousOn f I) :
    ∀ᵐ x ∂volume.restrict I, DifferentiableAt ℝ f x :=
  hf.ae_differentiableAt_of_finiteDimensional hI

end IntervalPreliminaries

/-! ### 2. Forward Direction: `AC(I) ⇒ f' ∈ L¹_G(I)` -/

section ForwardDirection

/-- Commuting a finite sum over `s` past coordinatewise suprema in `ℝ≥0∞`. -/
private lemma sum_iSup_le_iSup_sum {ι : Type*} {P : ι → Type*} [∀ i, Nonempty (P i)]
    (s : Finset ι) (g : ∀ i, P i → ℝ≥0∞) :
    ∑ i ∈ s, ⨆ x : P i, g i x ≤ ⨆ p : (∀ i, P i), ∑ i ∈ s, g i (p i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, ENNReal.iSup_add]
    refine iSup_le fun x ↦ ?_
    calc
      g a x + ∑ i ∈ s, ⨆ y : P i, g i y
        ≤ g a x + ⨆ q : (∀ i, P i), ∑ i ∈ s, g i (q i) := add_le_add le_rfl ih
      _ = ⨆ q : (∀ i, P i), (g a x + ∑ i ∈ s, g i (q i)) := ENNReal.add_iSup _
      _ ≤ ⨆ p : (∀ i, P i), ∑ i ∈ Finset.cons a s ha, g i (p i) := by
        refine iSup_le fun q ↦ ?_
        let p : ∀ i, P i := Function.update q a x
        have hsum_eq : ∑ i ∈ s, g i (q i) = ∑ i ∈ s, g i (p i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i ≠ a := by rintro rfl; exact ha hi
          simp [p, Function.update_of_ne hne]
        have hpa : g a x = g a (p a) := by simp [p]
        rw [hsum_eq, hpa]
        have hcons : g a (p a) + ∑ i ∈ s, g i (p i) = ∑ i ∈ Finset.cons a s ha, g i (p i) :=
          (Finset.sum_cons (f := fun i ↦ g i (p i)) ha).symm
        exact hcons ▸ le_iSup (fun p : (∀ i, P i) ↦ ∑ i ∈ Finset.cons a s ha, g i (p i)) p

private lemma pairwiseDisjoint_Ioc_of_Ioo {ι : Type*} {s : Set ι} {a b : ι → ℝ}
    (hdisj : s.PairwiseDisjoint (fun i ↦ Ioo (a i) (b i))) :
    s.PairwiseDisjoint (fun i ↦ Ioc (a i) (b i)) := by
  intro i hi j hj hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hy : (max (a i) (a j) + x) / 2 ∈ Ioo (a i) (b i) ∩ Ioo (a j) (b j) := by
    have ha_lt : max (a i) (a j) < x := max_lt hxi.1 hxj.1
    exact ⟨⟨by linarith [le_max_left (a i) (a j)], by linarith [hxi.2]⟩,
      ⟨by linarith [le_max_right (a i) (a j)], by linarith [hxj.2]⟩⟩
  exact Set.disjoint_left.mp (hdisj hi hj hij) hy.1 hy.2

/-- If `f ∈ AC(I)` and `δ > 0` corresponds to `ε = 1`, then any list `xs` of pairwise disjoint
open intervals `(p.1, p.2)` in `I` of total length `< δ` has
`(xs.map fun p ↦ ∫⁻ t in Ioo p.1 p.2, ‖deriv f t‖ₑ).sum ≤ 1`. -/
private lemma list_lintegral_enorm_deriv_le_one {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hf : AbsolutelyContinuousOn f I) {δ : ℝ}
    (hδ : ∀ (m : ℕ) (u v : ℕ → ℝ),
      (∀ i < m, u i ∈ I ∧ v i ∈ I) →
      Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ) (fun i ↦ Set.uIoc (u i) (v i)) →
      ∑ i ∈ Finset.range m, dist (u i) (v i) < δ →
      ∑ i ∈ Finset.range m, dist (f (u i)) (f (v i)) < 1)
    {xs : List (ℝ × ℝ)} (hxs_mem : ∀ p ∈ xs, p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∈ I)
    (hxs_disj : xs.Pairwise (fun p q ↦ Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2)))
    (hlen : (xs.map (fun p ↦ p.2 - p.1)).sum < δ) :
    (xs.map (fun p ↦ ∫⁻ t in Ioo p.1 p.2, ‖deriv f t‖ₑ)).sum ≤ 1 := by
  classical
  rcases Nat.eq_zero_or_pos xs.length with hlen0 | hm_pos
  · rw [List.length_eq_zero_iff.mp hlen0]
    simp
  let a : Fin xs.length → ℝ := fun i ↦ xs[i].1
  let b : Fin xs.length → ℝ := fun i ↦ xs[i].2
  have hab : ∀ i : Fin xs.length, a i < b i ∧ a i ∈ I ∧ b i ∈ I := fun i ↦
    hxs_mem xs[i] (List.getElem_mem i.isLt)
  have hsum_eq_fin :
      (xs.map (fun p ↦ ∫⁻ t in Ioo p.1 p.2, ‖deriv f t‖ₑ)).sum =
        ∑ i : Fin xs.length, ∫⁻ t in Ioo (a i) (b i), ‖deriv f t‖ₑ := by
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    rfl
  rw [hsum_eq_fin]
  have hloc := hf.locallyAbsolutelyContinuousOn
  have hstep1 : ∀ i : Fin xs.length,
      ∫⁻ t in Ioo (a i) (b i), ‖deriv f t‖ₑ ≤ eVariationOn f (Icc (a i) (b i)) := fun i ↦ by
    have hi := hab i
    have hAC := locallyAbsolutelyContinuousOn_iff.mp hloc hi.1.le (hI.out hi.2.1 hi.2.2)
    have heq := hAC.eVariationOn_eq_lintegral_enorm_deriv
    rw [uIcc_of_le hi.1.le, uIoc_of_le hi.1.le] at heq
    exact heq ▸ lintegral_mono_set Ioo_subset_Ioc_self
  refine (Finset.sum_le_sum fun i _ ↦ hstep1 i).trans ?_
  let P : Fin xs.length → Type :=
    fun i ↦ ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ k, u k ∈ Icc (a i) (b i) }
  have hP_ne : ∀ i : Fin xs.length, Nonempty (P i) := fun i ↦
    ⟨(0, ⟨fun _ ↦ a i, monotone_const, fun _ ↦ ⟨le_rfl, (hab i).1.le⟩⟩)⟩
  let g : ∀ i : Fin xs.length, P i → ℝ≥0∞ := fun _ p ↦
    ∑ k ∈ Finset.range p.1, edist (f (p.2.val (k + 1))) (f (p.2.val k))
  have hev : ∀ i : Fin xs.length, eVariationOn f (Icc (a i) (b i)) = ⨆ x : P i, g i x := fun _ ↦
    rfl
  simp_rw [hev]
  refine (sum_iSup_le_iSup_sum Finset.univ g).trans (iSup_le fun p ↦ ?_)
  let n : Fin xs.length → ℕ := fun i ↦ (p i).1
  let u : Fin xs.length → ℕ → ℝ := fun i ↦ (p i).2.val
  have hu_mono : ∀ i, Monotone (u i) := fun i ↦ (p i).2.property.1
  have hu_mem : ∀ i k, u i k ∈ Icc (a i) (b i) := fun i k ↦ (p i).2.property.2 k
  let S : Finset ((i : Fin xs.length) × ℕ) := Finset.univ.sigma (fun i ↦ Finset.range (n i))
  let e : Fin S.card ≃ S := S.equivFin.symm
  let x : ℕ → ℝ :=
    fun t ↦ if ht : t < S.card then u (e ⟨t, ht⟩).val.1 (e ⟨t, ht⟩).val.2 else a ⟨0, hm_pos⟩
  let y : ℕ → ℝ :=
    fun t ↦ if ht : t < S.card then u (e ⟨t, ht⟩).val.1 ((e ⟨t, ht⟩).val.2 + 1) else a ⟨0, hm_pos⟩
  have hmem_I : ∀ t < S.card, x t ∈ I ∧ y t ∈ I := fun t ht ↦ by
    have hsub := hI.out (hab (e ⟨t, ht⟩).val.1).2.1 (hab (e ⟨t, ht⟩).val.1).2.2
    simp only [x, y, ht, ↓reduceDIte]
    exact ⟨hsub (hu_mem _ _), hsub (hu_mem _ _)⟩
  have hIoo_disj : (univ : Set (Fin xs.length)).PairwiseDisjoint (fun i ↦ Ioo (a i) (b i)) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hxs_disj) i.val j.val i.isLt j.isLt hlt
    · exact ((List.pairwise_iff_getElem.mp hxs_disj) j.val i.val j.isLt i.isLt hgt).symm
  have hIoc_disj := pairwiseDisjoint_Ioc_of_Ioo hIoo_disj
  have hdisj_uIoc :
      Set.PairwiseDisjoint (↑(Finset.range S.card) : Set ℕ) (fun t ↦ Set.uIoc (x t) (y t)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    have ht₁' := Finset.mem_range.mp ht₁
    have ht₂' := Finset.mem_range.mp ht₂
    let z₁ := e ⟨t₁, ht₁'⟩
    let z₂ := e ⟨t₂, ht₂'⟩
    have hz_ne : z₁.val ≠ z₂.val := fun heq ↦
      hne (congrArg Fin.val (e.injective (Subtype.ext heq)))
    have hsub₁ : uIoc (x t₁) (y t₁) = Ioc (u z₁.val.1 z₁.val.2) (u z₁.val.1 (z₁.val.2 + 1)) := by
      simp only [x, y, ht₁', ↓reduceDIte, z₁]; exact uIoc_of_le (hu_mono z₁.val.1 (Nat.le_succ _))
    have hsub₂ : uIoc (x t₂) (y t₂) = Ioc (u z₂.val.1 z₂.val.2) (u z₂.val.1 (z₂.val.2 + 1)) := by
      simp only [x, y, ht₂', ↓reduceDIte, z₂]; exact uIoc_of_le (hu_mono z₂.val.1 (Nat.le_succ _))
    dsimp only [Function.onFun]
    rw [hsub₁, hsub₂]
    by_cases hi_eq : z₁.val.1 = z₂.val.1
    · have hk_ne : z₁.val.2 ≠ z₂.val.2 := fun hk ↦ hz_ne (Sigma.ext hi_eq (heq_of_eq hk))
      rw [← hi_eq]
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
        linarith [hw₁.2, hw₂.1, hu_mono z₁.val.1 (Nat.succ_le_of_lt hlt)]
      · refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
        linarith [hw₁.1, hw₂.2, hu_mono z₁.val.1 (Nat.succ_le_of_lt hgt)]
    · have hinc₁ : Ioc (u z₁.val.1 z₁.val.2) (u z₁.val.1 (z₁.val.2 +
        1)) ⊆ Ioc (a z₁.val.1) (b z₁.val.1) :=
        fun _ hw ↦ ⟨(hu_mem _ _).1.trans_lt hw.1, hw.2.trans (hu_mem _ _).2⟩
      have hinc₂ : Ioc (u z₂.val.1 z₂.val.2) (u z₂.val.1 (z₂.val.2 +
          1)) ⊆ Ioc (a z₂.val.1) (b z₂.val.1) :=
        fun _ hw ↦ ⟨(hu_mem _ _).1.trans_lt hw.1, hw.2.trans (hu_mem _ _).2⟩
      exact (hIoc_disj (mem_univ _) (mem_univ _) hi_eq).mono hinc₁ hinc₂
  have hsum_len :
      ∑ t ∈ Finset.range S.card, dist (x t) (y t) ≤ (xs.map (fun p ↦ p.2 - p.1)).sum := by
    have hreindex :
        ∑ t ∈ Finset.range S.card, dist (x t) (y t) =
          ∑ q ∈ S, (u q.1 (q.2 + 1) - u q.1 q.2) := by
      rw [← Fin.sum_univ_eq_sum_range]
      calc
        ∑ t : Fin S.card, dist (x t.val) (y t.val)
          = ∑ q : S, (u q.val.1 (q.val.2 + 1) - u q.val.1 q.val.2) := by
            refine Fintype.sum_equiv e _ _ fun t ↦ ?_
            simp only [x, y, t.isLt, ↓reduceDIte, Fin.eta, Real.dist_eq]
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hu_mono _ (Nat.le_succ _)))]
        _ = ∑ q ∈ S, (u q.1 (q.2 + 1) - u q.1 q.2) :=
            Finset.sum_coe_sort S (fun q ↦ u q.1 (q.2 + 1) - u q.1 q.2)
    rw [hreindex, Finset.sum_sigma, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_range_sub (u i)]
    exact sub_le_sub (hu_mem i (n i)).2 (hu_mem i 0).1
  have hdist_lt := hδ S.card x y hmem_I hdisj_uIoc (hsum_len.trans_lt hlen)
  have hsum_edist :
      (∑ i : Fin xs.length, g i (p i)) =
        ENNReal.ofReal (∑ t ∈ Finset.range S.card, dist (f (x t)) (f (y t))) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg), ← Fin.sum_univ_eq_sum_range]
    have h1 :
        ∑ t : Fin S.card, ENNReal.ofReal (dist (f (x t.val)) (f (y t.val))) =
          ∑ q : S, edist (f (u q.val.1 (q.val.2 + 1))) (f (u q.val.1 q.val.2)) := by
      refine Fintype.sum_equiv e _ _ fun t ↦ ?_
      simp only [x, y, t.isLt, ↓reduceDIte, Fin.eta, ← edist_dist]
      rw [edist_comm]
    rw [h1, Finset.sum_coe_sort S (fun q ↦ edist (f (u q.1 (q.2 + 1))) (f (u q.1 q.2)))]
    change ∑ i, ∑ k ∈ Finset.range (n i), edist (f (u i (k + 1))) (f (u i k)) =
      ∑ q ∈ S, edist (f (u q.1 (q.2 + 1))) (f (u q.1 q.2))
    exact (Finset.sum_sigma (s := Finset.univ) (t := fun i ↦ Finset.range (n i))
      (f := fun q ↦ edist (f (u q.1 (q.2 + 1))) (f (u q.1 q.2)))).symm
  rw [hsum_edist]
  exact ENNReal.ofReal_le_one.mpr hdist_lt.le

/-- Inductive batching bound on lists of disjoint open intervals in `I` with lengths `< δ / 2`. -/
private lemma list_lintegral_enorm_deriv_le_batch {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hf : AbsolutelyContinuousOn f I) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ : ∀ (m : ℕ) (u v : ℕ → ℝ),
      (∀ i < m, u i ∈ I ∧ v i ∈ I) →
      Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ) (fun i ↦ Set.uIoc (u i) (v i)) →
      ∑ i ∈ Finset.range m, dist (u i) (v i) < δ →
      ∑ i ∈ Finset.range m, dist (f (u i)) (f (v i)) < 1) :
    ∀ (B : ℕ) (xs : List (ℝ × ℝ)),
      (∀ p ∈ xs, p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∈ I) →
      xs.Pairwise (fun p q ↦ Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2)) →
      (∀ p ∈ xs, p.2 - p.1 < δ / 2) →
      (xs.map (fun p ↦ p.2 - p.1)).sum < (B : ℝ) * (δ / 2) →
      (xs.map (fun p ↦ ∫⁻ t in Ioo p.1 p.2, ‖deriv f t‖ₑ)).sum ≤ (B : ℝ≥0∞) := by
  classical
  intro B
  induction B with
  | zero =>
    intro xs hmem _ _ hsum
    simp only [Nat.cast_zero, zero_mul] at hsum
    have hnonneg : 0 ≤ (xs.map (fun p ↦ p.2 - p.1)).sum :=
      List.sum_nonneg fun r hr ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        exact sub_nonneg.mpr (hmem p hp).1.le
    exact False.elim (hsum.not_ge hnonneg)
  | succ B ih =>
    intro xs hmem hdisj hsmall hsum
    by_cases hlt_δ : (xs.map (fun p ↦ p.2 - p.1)).sum < δ
    · have h1 := list_lintegral_enorm_deriv_le_one hI hf hδ hmem hdisj hlt_δ
      exact h1.trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le B))
    · push Not at hlt_δ
      have hex : ∃ m : ℕ, m ≤ xs.length ∧ δ / 2 ≤ ((xs.take m).map (fun p ↦ p.2 - p.1)).sum :=
        ⟨xs.length, le_rfl, by simpa using (by linarith : δ / 2 ≤ δ).trans hlt_δ⟩
      let m := Nat.find hex
      have hm_spec := Nat.find_spec hex
      have hm_le : m ≤ xs.length := hm_spec.1
      have hm_ge : δ / 2 ≤ ((xs.take m).map (fun p ↦ p.2 - p.1)).sum := hm_spec.2
      have hm_ne0 : m ≠ 0 := by
        intro hm0
        rw [hm0] at hm_ge
        simp only [List.take_zero, List.map_nil, List.sum_nil] at hm_ge
        linarith
      obtain ⟨m', hm'_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
      have hm'_lt : m' < xs.length := by omega
      have hm'_lt_sum : ((xs.take m').map (fun p ↦ p.2 - p.1)).sum < δ / 2 := by
        by_contra hge'
        push Not at hge'
        exact Nat.find_min hex (by omega : m' < m) ⟨hm'_lt.le, hge'⟩
      have htake_eq : xs.take m = xs.take m' ++ [xs.get ⟨m', hm'_lt⟩] := by
        rw [hm'_eq, List.take_add_one, List.getElem?_eq_getElem hm'_lt, Option.toList_some]
        rfl
      have hm_lt_δ : ((xs.take m).map (fun p ↦ p.2 - p.1)).sum < δ := by
        rw [htake_eq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        linarith [hsmall (xs.get ⟨m', hm'_lt⟩) (List.get_mem xs ⟨m', hm'_lt⟩)]
      have hpref := list_lintegral_enorm_deriv_le_one hI hf hδ
        (fun p hp ↦ hmem p (List.mem_of_mem_take hp))
        (hdisj.sublist (List.take_sublist m xs)) hm_lt_δ
      have hsplit_len :
          (xs.map (fun p ↦ p.2 - p.1)).sum =
            ((xs.take m).map (fun p ↦ p.2 - p.1)).sum +
              ((xs.drop m).map (fun p ↦ p.2 - p.1)).sum := by
        conv_lhs => rw [← List.take_append_drop m xs]
        rw [List.map_append, List.sum_append]
      have hdrop_sum : ((xs.drop m).map (fun p ↦ p.2 - p.1)).sum < (B : ℝ) * (δ / 2) := by
        have hcast : ((B + 1 : ℕ) : ℝ) * (δ / 2) = (B : ℝ) * (δ / 2) + δ / 2 := by
          push_cast; ring
        linarith
      have hsuff := ih (xs.drop m) (fun p hp ↦ hmem p (List.mem_of_mem_drop hp))
        (hdisj.sublist (List.drop_sublist m xs))
        (fun p hp ↦ hsmall p (List.mem_of_mem_drop hp)) hdrop_sum
      have hsplit_int :
          (xs.map (fun p ↦ ∫⁻ t in Ioo p.1 p.2, ‖deriv f t‖ₑ)).sum =
            ((xs.take m).map (fun p ↦ ∫⁻ t in Ioo p.1 p.2, ‖deriv f t‖ₑ)).sum +
              ((xs.drop m).map (fun p ↦ ∫⁻ t in Ioo p.1 p.2, ‖deriv f t‖ₑ)).sum := by
        conv_lhs => rw [← List.take_append_drop m xs]
        rw [List.map_append, List.sum_append]
      rw [hsplit_int]
      calc
        ((xs.take m).map (fun p ↦ ∫⁻ t in Ioo p.1 p.2, ‖deriv f t‖ₑ)).sum +
            ((xs.drop m).map (fun p ↦ ∫⁻ t in Ioo p.1 p.2, ‖deriv f t‖ₑ)).sum
          ≤ 1 + (B : ℝ≥0∞) := add_le_add hpref hsuff
        _ = ((B + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring

private lemma list_range_map_sum {β : Type*} [AddCommMonoid β] (n : ℕ) (F : ℕ → β) :
    ((List.range n).map F).sum = ∑ r ∈ Finset.range n, F r := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

/-- Uniform `N`-subdivision of `(a, b)` as a list of open intervals with `lintegral` splitting. -/
private lemma list_subdivide_Ioo_spec {I : Set ℝ} (hI : I.OrdConnected) (g : ℝ → ℝ≥0∞)
    {a b : ℝ} (hab : a < b) (ha : a ∈ I) (hb : b ∈ I) {δ : ℝ} (hδ_pos : 0 < δ) :
    ∃ l : List (ℝ × ℝ),
      (∀ p ∈ l, p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∈ I) ∧
      (∀ p ∈ l, Ioo p.1 p.2 ⊆ Ioo a b) ∧
      l.Pairwise (fun p q ↦ Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2)) ∧
      (∀ p ∈ l, p.2 - p.1 < δ / 2) ∧
      (l.map (fun p ↦ p.2 - p.1)).sum = b - a ∧
      (l.map (fun p ↦ ∫⁻ x in Ioo p.1 p.2, g x)).sum = ∫⁻ x in Ioo a b, g x := by
  classical
  let N : ℕ := ⌊(b - a) / (δ / 2)⌋₊ + 1
  have hN : 0 < N := Nat.succ_pos _
  let t : ℕ → ℝ := fun r ↦ a + (r : ℝ) / (N : ℝ) * (b - a)
  have ht0 : t 0 = a := by simp [t]
  have htN : t N = b := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp [t]
  have ht_mono : Monotone t := fun i j hij ↦ by
    dsimp only [t]
    have hdiv : (i : ℝ) / (N : ℝ) ≤ (j : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg N)
    nlinarith [sub_pos.mpr hab]
  have ht_strict : StrictMono t := fun i j hij ↦ by
    dsimp only [t]
    have hdiv : (i : ℝ) / (N : ℝ) < (j : ℝ) / (N : ℝ) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr hN)
    nlinarith [sub_pos.mpr hab]
  let l : List (ℝ × ℝ) := (List.range N).map (fun r ↦ (t r, t (r + 1)))
  refine ⟨l, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    have hr' := List.mem_range.mp hr
    have hIcc := hI.out ha hb
    exact ⟨ht_strict (Nat.lt_succ_self r),
      hIcc ⟨ht0 ▸ ht_mono (Nat.zero_le r), htN ▸ ht_mono hr'.le⟩,
      hIcc ⟨ht0 ▸ ht_mono (Nat.zero_le _), htN ▸ ht_mono (Nat.succ_le_of_lt hr')⟩⟩
  · intro p hp x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    have hr' := List.mem_range.mp hr
    exact ⟨(ht0 ▸ ht_mono (Nat.zero_le r)).trans_lt hx.1,
      hx.2.trans_le (htN ▸ ht_mono (Nat.succ_le_of_lt hr'))⟩
  · rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_range]
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    linarith [hx₁.2, hx₂.1, ht_mono (Nat.succ_le_of_lt hij)]
  · intro p hp
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
    have hstep : t (r + 1) - t r = (b - a) / (N : ℝ) := by
      dsimp only [t]; push_cast; ring
    rw [hstep]
    have hN_gt : (b - a) / (δ / 2) < (N : ℝ) := by
      dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
    have hlt := (div_lt_iff₀ (half_pos hδ_pos)).mp hN_gt
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hN)).mpr (by linarith)
  · simp only [l, List.map_map, Function.comp_def]
    erw [list_range_map_sum N (fun r ↦ t (r + 1) - t r)]
    rw [Finset.sum_range_sub t, ht0, htN]
  · simp only [l, List.map_map, Function.comp_def]
    erw [list_range_map_sum N (fun r ↦ ∫⁻ x in Ioo (t r) (t (r + 1)), g x)]
    have hIoc_union : Ioc a b = ⋃ r ∈ Finset.range N, Ioc (t r) (t (r + 1)) := by
      ext x
      simp only [mem_Ioc, mem_iUnion, Finset.mem_range, exists_prop]
      constructor
      · rintro ⟨hax, hxb⟩
        have hex : ∃ r : ℕ, x ≤ t (r + 1) := ⟨N - 1, by rwa [Nat.sub_add_cancel hN, htN]⟩
        let r := Nat.find hex
        have hr_lt : r < N := by
          have := Nat.find_min' hex (by rwa [Nat.sub_add_cancel hN, htN])
          omega
        refine ⟨r, hr_lt, ?_, Nat.find_spec hex⟩
        rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
        · rwa [hr0, ht0]
        · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
          have hk_lt : k < r := by omega
          have hnot : ¬ (x ≤ t (k + 1)) := Nat.find_min hex hk_lt
          rw [hk_eq]
          exact lt_of_not_ge hnot
      · rintro ⟨r, hr_lt, h1, h2⟩
        exact ⟨(ht0 ▸ ht_mono (Nat.zero_le r)).trans_lt h1,
          h2.trans (htN ▸ ht_mono (Nat.succ_le_of_lt hr_lt))⟩
    have hdisj :
        Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) (fun r ↦ Ioc (t r) (t (r + 1))) := by
      intro r₁ _ r₂ _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        linarith [hx₁.2, hx₂.1, ht_mono (Nat.succ_le_of_lt hlt)]
      · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        linarith [hx₁.1, hx₂.2, ht_mono (Nat.succ_le_of_lt hgt)]
    rw [setLIntegral_congr Ioo_ae_eq_Ioc, hIoc_union,
      lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)]
    exact Finset.sum_congr rfl fun _ _ ↦ setLIntegral_congr Ioo_ae_eq_Ioc

/-- Every connected component of an open set `U : Set ℝ` of finite Lebesgue measure is a nonempty
bounded open interval `Ioo (sInf C) (sSup C)` with `sInf C < sSup C`. -/
private lemma connectedComponentIn_eq_Ioo_of_isOpen {U : Set ℝ} (hU_open : IsOpen U)
    (hU_fin : volume U < ∞) {x : ℝ} (hx : x ∈ U) :
    IsOpen (connectedComponentIn U x) ∧
      connectedComponentIn U x = Ioo (sInf (connectedComponentIn U x))
        (sSup (connectedComponentIn U x)) ∧
      sInf (connectedComponentIn U x) < sSup (connectedComponentIn U x) := by
  let C := connectedComponentIn U x
  have hC_conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  have hC_open : IsOpen C := by
    rw [Metric.isOpen_iff]
    intro y hy
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.isOpen_iff.mp hU_open y (connectedComponentIn_subset U x hy)
    refine ⟨r, hr_pos, fun z hz ↦ ?_⟩
    have hball_eq : Metric.ball y r = Ioo (y - r) (y + r) := by
      ext w
      simp only [Metric.mem_ball, Real.dist_eq, abs_lt, mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    have hsub := (hball_eq ▸ isPreconnected_Ioo).subset_connectedComponentIn
      (Metric.mem_ball_self hr_pos) hr_sub
    dsimp only [C] at hy ⊢
    rw [connectedComponentIn_eq hy]
    exact hsub hz
  have hC_bddBelow : BddBelow C := by
    by_contra hnb
    obtain ⟨y, hyC, hy_lt⟩ := not_bddBelow_iff.mp hnb (x - ((volume U).toReal + 1))
    have hsub : Icc y x ⊆ U :=
      (hC_conn.isPreconnected.Icc_subset hyC (mem_connectedComponentIn hx)).trans
        (connectedComponentIn_subset U x)
    have hvol : volume (Icc y x) ≤ volume U := measure_mono hsub
    rw [Real.volume_Icc] at hvol
    linarith [(ENNReal.ofReal_le_iff_le_toReal hU_fin.ne).mp hvol]
  have hC_bddAbove : BddAbove C := by
    by_contra hnb
    obtain ⟨y, hyC, hy_gt⟩ := not_bddAbove_iff.mp hnb (x + ((volume U).toReal + 1))
    have hsub : Icc x y ⊆ U :=
      (hC_conn.isPreconnected.Icc_subset (mem_connectedComponentIn hx) hyC).trans
        (connectedComponentIn_subset U x)
    have hvol : volume (Icc x y) ≤ volume U := measure_mono hsub
    rw [Real.volume_Icc] at hvol
    linarith [(ENNReal.ofReal_le_iff_le_toReal hU_fin.ne).mp hvol]
  have hsInf_notMem : sInf C ∉ C := fun hmem ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hC_open (sInf C) hmem
    have hmem' : sInf C - r / 2 ∈ C := hr_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    linarith [csInf_le hC_bddBelow hmem']
  have hsSup_notMem : sSup C ∉ C := fun hmem ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hC_open (sSup C) hmem
    have hmem' : sSup C + r / 2 ∈ C := hr_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    linarith [le_csSup hC_bddAbove hmem']
  have hC_eq_Ioo : C = Ioo (sInf C) (sSup C) := by
    refine Subset.antisymm (fun y hy ↦ ?_) (hC_conn.Ioo_csInf_csSup_subset hC_bddBelow hC_bddAbove)
    have hyIcc := subset_Icc_csInf_csSup hC_bddBelow hC_bddAbove hy
    exact ⟨lt_of_le_of_ne hyIcc.1 (fun heq ↦ hsInf_notMem (heq ▸ hy)),
      lt_of_le_of_ne hyIcc.2 (fun heq ↦ hsSup_notMem (heq.symm ▸ hy))⟩
  have hx_mem : x ∈ Ioo (sInf C) (sSup C) := hC_eq_Ioo ▸ mem_connectedComponentIn hx
  exact ⟨hC_open, hC_eq_Ioo, hx_mem.1.trans hx_mem.2⟩

private lemma finset_sum_map_toList {α β : Type*} [AddCommMonoid β] (s : Finset α)
    (F : α → β) : (s.toList.map F).sum = ∑ C ∈ s, F C := by
  rw [Finset.sum_eq_multiset_sum, ← s.coe_toList, Multiset.map_coe, Multiset.sum_coe]

/-- Bounding `∫⁻ t in U, ‖deriv f t‖ₑ` on any open set `U ⊆ interior I` of finite measure when `f`
is globally AC on `I`. -/
private lemma lintegral_enorm_deriv_lt_top_of_isOpen {f : ℝ → ℝ} {I U : Set ℝ}
    (hI : I.OrdConnected) (hf : AbsolutelyContinuousOn f I) (hU_open : IsOpen U)
    (hU_sub : U ⊆ interior I) (hU_fin : volume U < ∞) :
    ∫⁻ t in U, ‖deriv f t‖ₑ < ∞ := by
  classical
  obtain ⟨δ, hδ_pos, hδ⟩ := absolutelyContinuousOn_iff.mp hf 1 one_pos
  let S : Set (Set ℝ) := connectedComponentIn U '' U
  have hS_spec : ∀ C ∈ S, IsOpen C ∧ C.Nonempty ∧ C ⊆ U ∧
      C = Ioo (sInf C) (sSup C) ∧ sInf C < sSup C := by
    rintro C ⟨x, hxU, rfl⟩
    obtain ⟨h1, h2, h3⟩ := connectedComponentIn_eq_Ioo_of_isOpen hU_open hU_fin hxU
    exact ⟨h1, ⟨x, mem_connectedComponentIn hxU⟩, connectedComponentIn_subset U x, h2, h3⟩
  have hS_disj : S.PairwiseDisjoint id := by
    rintro C₁ ⟨x₁, _, rfl⟩ C₂ ⟨x₂, _, rfl⟩ hne
    rw [Function.onFun, id, id, Set.disjoint_left]
    intro z hz₁ hz₂
    exact hne ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)
  have hS_count : S.Countable :=
    hS_disj.countable_of_isOpen (fun C hC ↦ (hS_spec C hC).1) (fun C hC ↦ (hS_spec C hC).2.1)
  have hS_union : ⋃ C ∈ S, C = U := by
    ext x
    simp only [mem_iUnion, exists_prop, S]
    exact ⟨fun ⟨_, ⟨y, _, rfl⟩, hxC⟩ ↦ connectedComponentIn_subset U y hxC,
      fun hxU ↦ ⟨connectedComponentIn U x, ⟨x, hxU, rfl⟩, mem_connectedComponentIn hxU⟩⟩
  rw [← hS_union, lintegral_biUnion hS_count (fun C hC ↦ (hS_spec C hC).1.measurableSet) hS_disj,
    tsum_eq_iSup_sum]
  refine lt_of_le_of_lt (iSup_le fun s ↦ ?_)
    (ENNReal.natCast_lt_top (⌊2 * (volume U).toReal / δ⌋₊ + 1))
  let shrink : S → ℕ → ℝ × ℝ := fun C k ↦
    (sInf (C : Set ℝ) + (sSup (C : Set ℝ) - sInf (C : Set ℝ)) / ((k : ℝ) + 3),
     sSup (C : Set ℝ) - (sSup (C : Set ℝ) - sInf (C : Set ℝ)) / ((k : ℝ) + 3))
  have hsh_sub : ∀ (C : S) k, Ioo (shrink C k).1 (shrink C k).2 ⊆ (C : Set ℝ) := by
    intro C k w hw
    obtain ⟨_, _, _, hC_eq, hlt⟩ := hS_spec C.val C.property
    have hdiv_pos : 0 < (sSup (C : Set ℝ) - sInf (C : Set ℝ)) / ((k : ℝ) + 3) :=
      div_pos (sub_pos.mpr hlt) (by positivity)
    rw [hC_eq, mem_Ioo]
    exact ⟨(lt_add_of_pos_right _ hdiv_pos).trans hw.1, hw.2.trans (sub_lt_self _ hdiv_pos)⟩
  have hsh_mono : ∀ C : S, Monotone (fun k ↦ Ioo (shrink C k).1 (shrink C k).2) := by
    intro C k₁ k₂ hk
    obtain ⟨_, _, _, _, hlt⟩ := hS_spec C.val C.property
    have hdiv :
        (sSup (C : Set ℝ) - sInf (C : Set ℝ)) / ((k₂ : ℝ) + 3) ≤
          (sSup (C : Set ℝ) - sInf (C : Set ℝ)) / ((k₁ : ℝ) + 3) :=
      div_le_div_of_nonneg_left (sub_pos.mpr hlt).le (by positivity) (by gcongr)
    exact Ioo_subset_Ioo (by linarith) (by linarith)
  have hsh_union : ∀ C : S, (⋃ k : ℕ, Ioo (shrink C k).1 (shrink C k).2) = (C : Set ℝ) := by
    intro C
    obtain ⟨_, _, _, hC_eq, hlt⟩ := hS_spec C.val C.property
    conv_rhs => rw [hC_eq]
    ext t
    simp only [mem_iUnion, mem_Ioo]
    refine ⟨fun ⟨k, h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have hpos : 0 < (sSup (C : Set ℝ) - sInf (C : Set ℝ)) / ((k : ℝ) + 3) :=
        div_pos (sub_pos.mpr hlt) (by positivity)
      exact ⟨(lt_add_of_pos_right _ hpos).trans h1, h2.trans (sub_lt_self _ hpos)⟩
    · let d := min (t - sInf (C : Set ℝ)) (sSup (C : Set ℝ) - t)
      have hd_pos : 0 < d := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
      obtain ⟨k, hk⟩ := exists_nat_gt ((sSup (C : Set ℝ) - sInf (C : Set ℝ)) / d)
      have hk3 : (sSup (C : Set ℝ) - sInf (C : Set ℝ)) / d < (k : ℝ) + 3 :=
        hk.trans (by linarith)
      have hdiv_lt : (sSup (C : Set ℝ) - sInf (C : Set ℝ)) / ((k : ℝ) + 3) < d :=
        (div_lt_comm₀ (show (0 : ℝ) < (k : ℝ) + 3 by positivity) hd_pos).mpr hk3
      exact ⟨k, by linarith [min_le_left (t - sInf (C : Set ℝ)) (sSup (C : Set ℝ) - t)],
        by linarith [min_le_right (t - sInf (C : Set ℝ)) (sSup (C : Set ℝ) - t)]⟩
  have hint_eq_iSup : ∀ C ∈ s,
      ∫⁻ t in (C : Set ℝ), ‖deriv f t‖ₑ =
        ⨆ k : ℕ, ∫⁻ t in Ioo (shrink C k).1 (shrink C k).2, ‖deriv f t‖ₑ := by
    intro C _
    nth_rw 1 [← hsh_union C]
    rw [← lintegral_indicator (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)]
    have hind : ∀ t,
        (⋃ k : ℕ, Ioo (shrink C k).1 (shrink C k).2).indicator (fun u ↦ ‖deriv f u‖ₑ) t =
          ⨆ k : ℕ, (Ioo (shrink C k).1 (shrink C k).2).indicator (fun u ↦ ‖deriv f u‖ₑ) t := by
      intro t
      by_cases ht : t ∈ ⋃ k : ℕ, Ioo (shrink C k).1 (shrink C k).2
      · rw [indicator_of_mem ht]
        obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp ht
        exact le_antisymm (le_iSup_of_le k₀ (by rw [indicator_of_mem hk₀]))
          (iSup_le fun k ↦ indicator_le_self _ _ _)
      · rw [indicator_of_notMem ht]
        exact (bot_unique (iSup_le fun k ↦ by
          rw [indicator_of_notMem (fun htk ↦ ht (mem_iUnion.mpr ⟨k, htk⟩))]; rfl)).symm
    simp_rw [hind]
    rw [lintegral_iSup (fun k ↦ (measurable_deriv f).eNorm.indicator measurableSet_Ioo)
      (fun k₁ k₂ hk t ↦ indicator_le_indicator_of_subset (hsh_mono C hk) (fun _ ↦ zero_le) _)]
    exact iSup_congr fun k ↦ lintegral_indicator measurableSet_Ioo (fun u ↦ ‖deriv f u‖ₑ)
  rw [Finset.sum_congr rfl hint_eq_iSup, ENNReal.finsetSum_iSup_of_monotone
    (fun C _ _ hk ↦ lintegral_mono_set (hsh_mono C hk))]
  refine iSup_le fun k ↦ ?_
  choose subl hsub_mem hsub_in hsub_disj hsub_small hsub_len hsub_int using
    fun C : S ↦ by
      obtain ⟨_, _, hCU, hC_eq, hlt⟩ := hS_spec C.val C.property
      have hdiv_pos : 0 < (sSup (C : Set ℝ) - sInf (C : Set ℝ)) / ((k : ℝ) + 3) :=
        div_pos (sub_pos.mpr hlt) (by positivity)
      have h2div : 2 * ((sSup (C : Set ℝ) - sInf (C : Set ℝ)) / ((k : ℝ) + 3)) <
          sSup (C : Set ℝ) - sInf (C : Set ℝ) := by
        have hfrac : 2 / ((k : ℝ) + 3) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        have hmul := mul_lt_mul_of_pos_left hfrac (sub_pos.mpr hlt)
        have hmul_eq : 2 * ((sSup (C : Set ℝ) - sInf (C : Set ℝ)) / ((k : ℝ) + 3)) =
            (sSup (C : Set ℝ) - sInf (C : Set ℝ)) * (2 / ((k : ℝ) + 3)) := by ring
        linarith
      have hlt' : (shrink C k).1 < (shrink C k).2 := by dsimp only [shrink]; linarith
      have ha_mem : (shrink C k).1 ∈ I :=
        interior_subset (hU_sub (hCU (by
          rw [hC_eq]; exact ⟨lt_add_of_pos_right _ hdiv_pos, by linarith⟩)))
      have hb_mem : (shrink C k).2 ∈ I :=
        interior_subset (hU_sub (hCU (by
          rw [hC_eq]; exact ⟨by linarith, sub_lt_self _ hdiv_pos⟩)))
      exact list_subdivide_Ioo_spec hI (fun x ↦ ‖deriv f x‖ₑ) hlt' ha_mem hb_mem hδ_pos
  let L : List (ℝ × ℝ) := (s.toList.map subl).flatten
  have hL_mem : ∀ p ∈ L, p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∈ I := by
    intro p hp
    obtain ⟨l, hl, hpl⟩ := List.mem_flatten.mp hp
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hl
    exact hsub_mem C p hpl
  have hL_small : ∀ p ∈ L, p.2 - p.1 < δ / 2 := by
    intro p hp
    obtain ⟨l, hl, hpl⟩ := List.mem_flatten.mp hp
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hl
    exact hsub_small C p hpl
  have hL_disj : L.Pairwise (fun p q ↦ Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2)) := by
    rw [List.pairwise_flatten]
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · obtain ⟨C, _, rfl⟩ := List.mem_map.mp hl
      exact hsub_disj C
    · rw [List.pairwise_map]
      refine s.nodup_toList.imp ?_
      intro C₁ C₂ hne p hp q hq
      have hC_disj : Disjoint (C₁ : Set ℝ) (C₂ : Set ℝ) :=
        hS_disj C₁.property C₂.property (Subtype.coe_ne_coe.mpr hne)
      exact hC_disj.mono ((hsub_in C₁ p hp).trans (hsh_sub C₁ k))
        ((hsub_in C₂ q hq).trans (hsh_sub C₂ k))
  have hL_sum_int :
      ∑ C ∈ s, ∫⁻ t in Ioo (shrink C k).1 (shrink C k).2, ‖deriv f t‖ₑ =
        (L.map (fun p ↦ ∫⁻ t in Ioo p.1 p.2, ‖deriv f t‖ₑ)).sum := by
    simp only [L, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def, hsub_int]
    exact (finset_sum_map_toList s _).symm
  have hL_sum_len :
      (L.map (fun p ↦ p.2 - p.1)).sum < ((⌊2 * (volume U).toReal / δ⌋₊ + 1 : ℕ) : ℝ) * (δ / 2) := by
    have hsum1 :
        (L.map (fun p ↦ p.2 - p.1)).sum = ∑ C ∈ s, ((shrink C k).2 - (shrink C k).1) := by
      simp only [L, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def, hsub_len]
      exact finset_sum_map_toList s _
    have hsum2 :
        ∑ C ∈ s, ((shrink C k).2 - (shrink C k).1) ≤
          ∑ C ∈ s, (sSup (C : Set ℝ) - sInf (C : Set ℝ)) :=
      Finset.sum_le_sum fun C _ ↦ by
        obtain ⟨_, _, _, _, hlt⟩ := hS_spec C.val C.property
        have hpos : 0 ≤ (sSup (C : Set ℝ) - sInf (C : Set ℝ)) / ((k : ℝ) + 3) :=
          div_nonneg (sub_nonneg.mpr hlt.le) (by positivity)
        dsimp only [shrink]
        linarith
    have hvol_sum : ENNReal.ofReal (∑ C ∈ s, (sSup (C : Set ℝ) - sInf (C : Set ℝ))) ≤ volume U := by
      have hnonneg : ∀ C ∈ s, 0 ≤ sSup (C : Set ℝ) - sInf (C : Set ℝ) := fun C _ ↦
        sub_nonneg.mpr (hS_spec C.val C.property).2.2.2.2.le
      rw [ENNReal.ofReal_sum_of_nonneg hnonneg]
      have hvol_eq : ∑ C ∈ s, ENNReal.ofReal (sSup (C : Set ℝ) - sInf (C : Set ℝ)) =
          ∑ C ∈ s, volume (C : Set ℝ) := by
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        have hC_eq := (hS_spec C.val C.property).2.2.2.1
        conv_rhs => rw [hC_eq, Real.volume_Ioo]
      rw [hvol_eq, ← measure_biUnion_finset]
      · exact measure_mono (iUnion₂_subset fun C _ ↦ (hS_spec C.val C.property).2.2.1)
      · intro C₁ _ C₂ _ hne
        exact hS_disj C₁.property C₂.property (Subtype.coe_ne_coe.mpr hne)
      · intro C _
        exact (hS_spec C.val C.property).1.measurableSet
    have hle_U : (L.map (fun p ↦ p.2 - p.1)).sum ≤ (volume U).toReal :=
      hsum1 ▸ hsum2.trans ((ENNReal.ofReal_le_iff_le_toReal hU_fin.ne).mp hvol_sum)
    have hlt_B :
        (volume U).toReal < ((⌊2 * (volume U).toReal / δ⌋₊ + 1 : ℕ) : ℝ) * (δ / 2) := by
      have hlt : 2 * (volume U).toReal / δ < ((⌊2 * (volume U).toReal / δ⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      linarith [(div_lt_iff₀ hδ_pos).mp hlt]
    exact hle_U.trans_lt hlt_B
  rw [hL_sum_int]
  exact list_lintegral_enorm_deriv_le_batch hI hf hδ_pos hδ (⌊2 * (volume U).toReal / δ⌋₊ + 1) L
    hL_mem hL_disj hL_small hL_sum_len

/-- **Necessary condition for global absolute continuity on an interval**: if `f : ℝ → ℝ` is
globally absolutely continuous on an order-connected set `I ⊆ ℝ`, then `deriv f` belongs to
$L^1_G(I)$ (`MeasureTheory.MemFiniteMeasureIntegrableOn`). -/
theorem AbsolutelyContinuousOn.memFiniteMeasureIntegrableOn_deriv {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hf : AbsolutelyContinuousOn f I) :
    MemFiniteMeasureIntegrableOn (deriv f) I volume := by
  refine ⟨(measurable_deriv f).aestronglyMeasurable, fun K _ hKI hK_fin ↦ ?_⟩
  let K₀ := K ∩ interior I
  have hK_diff : volume (K \ K₀) = 0 := by
    refine measure_mono_null ?_ (volume_sdiff_interior_of_ordConnected hI)
    exact fun x hx ↦ ⟨hKI hx.1, fun hx_int ↦ hx.2 (mem_inter hx.1 hx_int)⟩
  have hK_ae : K =ᵐ[volume] K₀ :=
    ae_eq_set.mpr ⟨hK_diff, by
      dsimp only [K₀]
      rw [Set.sdiff_eq_empty.mpr inter_subset_left, measure_empty]⟩
  rw [integrableOn_congr_set_ae hK_ae]
  have hK₀_fin : volume K₀ < ∞ := (measure_mono inter_subset_left).trans_lt hK_fin
  obtain ⟨U₀, hK₀_U₀, hU₀_open, hU₀_fin⟩ := K₀.exists_isOpen_lt_add hK₀_fin.ne one_ne_zero
  let U := U₀ ∩ interior I
  have hU_fin : volume U < ∞ :=
    (measure_mono inter_subset_left).trans_lt
      (hU₀_fin.trans (ENNReal.add_lt_top.mpr ⟨hK₀_fin, by simp⟩))
  have hInt_U : IntegrableOn (deriv f) U volume :=
    ⟨(measurable_deriv f).aestronglyMeasurable,
      lintegral_enorm_deriv_lt_top_of_isOpen hI hf (hU₀_open.inter isOpen_interior)
        inter_subset_right hU_fin⟩
  exact hInt_U.mono_set (subset_inter hK₀_U₀ inter_subset_right)

end ForwardDirection

/-! ### 3. Reverse Direction: `AC_loc(I) ∧ f' ∈ L¹_G(I) ⇒ AC(I)` -/

section ReverseDirection

/-- Assuming `f ∈ AC_loc(I)` and `¬ AC(I)` on an interval `I ⊆ ℝ`, there exists `ε > 0` such that
every `δ > 0` admits a bounded open set `S ⊆ Icc c d ⊆ I` of measure `< ENNReal.ofReal δ` on which
`∫⁻ x in S, ‖deriv f x‖ₑ ≥ ENNReal.ofReal ε`. -/
private lemma exists_witness_set_of_not_absolutelyContinuousOn {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hloc : LocallyAbsolutelyContinuousOn f I)
    (hnot : ¬ AbsolutelyContinuousOn f I) :
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ S : Set ℝ, ∃ c d : ℝ,
      IsOpen S ∧ c ∈ I ∧ d ∈ I ∧ c ≤ d ∧ S ⊆ Icc c d ∧
      volume S < ENNReal.ofReal δ ∧ ENNReal.ofReal ε ≤ ∫⁻ x in S, ‖deriv f x‖ₑ := by
  rw [absolutelyContinuousOn_iff_strict_Ioo] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hnot_ε⟩ := hnot
  refine ⟨ε, hε, fun δ hδ ↦ ?_⟩
  obtain ⟨k, a, b, hab, hdisj, hlen, hdist⟩ := hnot_ε δ hδ
  have hk_pos : 0 < k := by
    by_contra hk0
    rw [Nat.eq_zero_of_not_pos hk0, Finset.range_zero, Finset.sum_empty] at hdist
    linarith
  have hk_ne : (Finset.range k).Nonempty := Finset.nonempty_range_iff.mpr hk_pos.ne'
  let c : ℝ := ((Finset.range k).image a).min' (hk_ne.image a)
  let d : ℝ := ((Finset.range k).image b).max' (hk_ne.image b)
  have hc_mem : c ∈ I := by
    obtain ⟨i, hi, hic⟩ := Finset.mem_image.mp (Finset.min'_mem ((Finset.range k).image a) _)
    dsimp only [c]
    rw [← hic]
    exact (hab i (Finset.mem_range.mp hi)).2.1
  have hd_mem : d ∈ I := by
    obtain ⟨i, hi, hid⟩ := Finset.mem_image.mp (Finset.max'_mem ((Finset.range k).image b) _)
    dsimp only [d]
    rw [← hid]
    exact (hab i (Finset.mem_range.mp hi)).2.2
  have hc_le_a : ∀ i < k, c ≤ a i := fun i hi ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem a (Finset.mem_range.mpr hi))
  have hb_le_d : ∀ i < k, b i ≤ d := fun i hi ↦
    Finset.le_max' _ _ (Finset.mem_image_of_mem b (Finset.mem_range.mpr hi))
  have hcd : c ≤ d := (hc_le_a 0 hk_pos).trans ((hab 0 hk_pos).1.le.trans (hb_le_d 0 hk_pos))
  let S : Set ℝ := ⋃ i ∈ Finset.range k, Ioo (a i) (b i)
  have hS_vol : volume S < ENNReal.ofReal δ := by
    dsimp only [S]
    rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo)]
    have hnonneg : ∀ i ∈ Finset.range k, 0 ≤ b i - a i := fun i hi ↦
      sub_nonneg.mpr (hab i (Finset.mem_range.mp hi)).1.le
    simp_rw [Real.volume_Ioo]
    rw [← ENNReal.ofReal_sum_of_nonneg hnonneg]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hlen
  have hS_int : ENNReal.ofReal ε ≤ ∫⁻ x in S, ‖deriv f x‖ₑ := by
    have hterm : ∀ i ∈ Finset.range k,
        ENNReal.ofReal (dist (f (a i)) (f (b i))) ≤ ∫⁻ x in Ioo (a i) (b i), ‖deriv f x‖ₑ := by
      intro i hi
      have hi' := hab i (Finset.mem_range.mp hi)
      have hAC := locallyAbsolutelyContinuousOn_iff.mp hloc hi'.1.le (hI.out hi'.2.1 hi'.2.2)
      rw [Real.dist_eq, abs_sub_comm, ← Real.norm_eq_abs, ← hAC.integral_deriv_eq_sub,
        intervalIntegral.integral_of_le hi'.1.le, setLIntegral_congr Ioo_ae_eq_Ioc, ofReal_norm]
      exact eNorm_integral_le_lintegral_eNorm _
    calc
      ENNReal.ofReal ε
        ≤ ENNReal.ofReal (∑ i ∈ Finset.range k, dist (f (a i)) (f (b i))) :=
          ENNReal.ofReal_le_ofReal hdist
      _ = ∑ i ∈ Finset.range k, ENNReal.ofReal (dist (f (a i)) (f (b i))) :=
          ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg)
      _ ≤ ∑ i ∈ Finset.range k, ∫⁻ x in Ioo (a i) (b i), ‖deriv f x‖ₑ :=
          Finset.sum_le_sum hterm
      _ = ∫⁻ x in S, ‖deriv f x‖ₑ :=
          (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo) _).symm
  exact ⟨S, c, d, isOpen_biUnion fun _ _ ↦ isOpen_Ioo, hc_mem, hd_mem, hcd,
    iUnion₂_subset fun i hi _ hx ↦ ⟨(hc_le_a i (Finset.mem_range.mp hi)).trans_lt hx.1 |>.le,
      hx.2.le.trans (hb_le_d i (Finset.mem_range.mp hi))⟩,
    hS_vol, hS_int⟩

private structure WitnessState (I : Set ℝ) where
  S : Set ℝ
  c : ℝ
  d : ℝ
  hopen : IsOpen S
  hc : c ∈ I
  hd : d ∈ I
  hcd : c ≤ d
  hsub : S ⊆ Icc c d

private lemma witnessStep_exists {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hderiv : MemFiniteMeasureIntegrableOn (deriv f) I volume) (ε : ℝ) (hε : 0 < ε)
    (hwit : ∀ δ > (0 : ℝ), ∃ S : Set ℝ, ∃ c d : ℝ,
      IsOpen S ∧ c ∈ I ∧ d ∈ I ∧ c ≤ d ∧ S ⊆ Icc c d ∧
      volume S < ENNReal.ofReal δ ∧ ENNReal.ofReal ε ≤ ∫⁻ x in S, ‖deriv f x‖ₑ)
    (n : ℕ) (w : WitnessState I) :
    ∃ w' : WitnessState I,
      Icc w.c w.d ⊆ Icc w'.c w'.d ∧
      volume w'.S < ENNReal.ofReal (1 / ((n : ℝ) + 2) ^ 2) ∧
      ∫⁻ x in w'.S ∩ Icc w.c w.d, ‖deriv f x‖ₑ < ENNReal.ofReal (ε / 4) ∧
      ENNReal.ofReal ε ≤ ∫⁻ x in w'.S, ‖deriv f x‖ₑ := by
  let L : Set ℝ := Icc w.c w.d
  have hL_fin : volume L < ∞ := by dsimp [L]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hInt_L := hderiv.integrableOn measurableSet_Icc (hI.out w.hc w.hd) hL_fin
  obtain ⟨δ', hδ'_pos, hδ'⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    hInt_L.2.ne (ENNReal.ofReal_pos.mpr (show 0 < ε / 4 by linarith)).ne'
  obtain ⟨t, ht0, ht_lt⟩ := exists_between hδ'_pos
  let δ : ℝ := min t.toReal (1 / ((n : ℝ) + 2) ^ 2)
  have hδ_pos : 0 < δ := lt_min (ENNReal.toReal_pos ht0.ne' ht_lt.ne_top) (by positivity)
  obtain ⟨S', c', d', hS'_open, hc', hd', _, hS'_sub, hS'_vol, hS'_int⟩ := hwit δ hδ_pos
  have hc'' : min w.c c' ∈ I := by
    rcases min_cases w.c c' with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact w.hc
    · rw [h]; exact hc'
  have hd'' : max w.d d' ∈ I := by
    rcases max_cases w.d d' with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact w.hd
    · rw [h]; exact hd'
  have hvol_t : volume S' < t := by
    have h1 := ENNReal.ofReal_le_ofReal (min_le_left t.toReal (1 / ((n : ℝ) + 2) ^ 2))
    rw [ENNReal.ofReal_toReal ht_lt.ne_top] at h1
    exact hS'_vol.trans_le h1
  have hint_small : ∫⁻ x in S' ∩ L, ‖deriv f x‖ₑ < ENNReal.ofReal (ε / 4) := by
    rw [← Measure.restrict_restrict hS'_open.measurableSet]
    exact hδ' S' (((Measure.restrict_apply_le L S').trans_lt hvol_t).trans ht_lt)
  exact ⟨⟨S', min w.c c', max w.d d', hS'_open, hc'', hd'',
      (min_le_left _ _).trans (w.hcd.trans (le_max_left _ _)),
      hS'_sub.trans (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))⟩,
    Icc_subset_Icc (min_le_left _ _) (le_max_left _ _),
    hS'_vol.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)), hint_small, hS'_int⟩

/-- **Sufficient condition for global absolute continuity on an interval**: if `f : ℝ → ℝ` is
locally absolutely continuous on an order-connected set `I ⊆ ℝ` and `deriv f` belongs to
$L^1_G(I)$, then `f` is globally absolutely continuous on `I`. -/
theorem absolutelyContinuousOn_of_locallyAbsolutelyContinuousOn_of_deriv
    {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hloc : LocallyAbsolutelyContinuousOn f I)
    (hderiv : MemFiniteMeasureIntegrableOn (deriv f) I volume) :
    AbsolutelyContinuousOn f I := by
  classical
  by_contra hnot
  obtain ⟨ε, hε, hwit⟩ := exists_witness_set_of_not_absolutelyContinuousOn hI hloc hnot
  obtain ⟨S₀, c₀, d₀, hS₀_open, hc₀, hd₀, hc₀d₀, hS₀_sub, hS₀_vol, hS₀_int⟩ := hwit 1 one_pos
  let seq : ℕ → WitnessState I :=
    Nat.rec ⟨S₀, c₀, d₀, hS₀_open, hc₀, hd₀, hc₀d₀, hS₀_sub⟩
      fun n w ↦ Classical.choose (witnessStep_exists hI hderiv ε hε hwit n w)
  have hseq_spec : ∀ n,
      Icc (seq n).c (seq n).d ⊆ Icc (seq (n + 1)).c (seq (n + 1)).d ∧
      volume (seq (n + 1)).S < ENNReal.ofReal (1 / ((n : ℝ) + 2) ^ 2) ∧
      ∫⁻ x in (seq (n + 1)).S ∩ Icc (seq n).c (seq n).d, ‖deriv f x‖ₑ < ENNReal.ofReal (ε / 4) ∧
      ENNReal.ofReal ε ≤ ∫⁻ x in (seq (n + 1)).S, ‖deriv f x‖ₑ := fun n ↦
    Classical.choose_spec (witnessStep_exists hI hderiv ε hε hwit n (seq n))
  have hL_mono := monotone_nat_of_le_succ fun n ↦ (hseq_spec n).1
  let A : ℕ → Set ℝ := fun
    | 0 => (seq 0).S
    | n + 1 => (seq (n + 1)).S \ Icc (seq n).c (seq n).d
  have hA_meas : ∀ n, MeasurableSet (A n) := fun
    | 0 => (seq 0).hopen.measurableSet
    | n + 1 => (seq (n + 1)).hopen.measurableSet.diff measurableSet_Icc
  have hA_sub_L : ∀ n, A n ⊆ Icc (seq n).c (seq n).d := fun
    | 0 => (seq 0).hsub
    | n + 1 => Set.sdiff_subset.trans (seq (n + 1)).hsub
  have hA_disj : Pairwise (Disjoint on A) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hlt).ne'
    exact Set.disjoint_left.mpr fun _ hxi hxj ↦
      hxj.2 (hL_mono (Nat.lt_succ_iff.mp hlt) (hA_sub_L i hxi))
  have hSummSq : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2) := by
    have h1 := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa [Nat.cast_add] using h1
  let U : Set ℝ := ⋃ n : ℕ, A n
  have hU_fin : volume U < ∞ := by
    rw [measure_iUnion hA_disj hA_meas, tsum_eq_zero_add' CompleteLattice.summable]
    refine ENNReal.add_lt_top.mpr ⟨hS₀_vol.trans ENNReal.ofReal_lt_top, ?_⟩
    have hbound :
        ∑' n : ℕ, volume (A (n + 1)) ≤ ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 2) ^ 2) :=
      tsum_le_tsum fun n ↦ (measure_mono Set.sdiff_subset).trans (hseq_spec n).2.1.le
    refine hbound.trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hSummSq]
    exact ENNReal.ofReal_lt_top
  have hA_int : ∀ n : ℕ, ENNReal.ofReal (ε / 2) ≤ ∫⁻ x in A n, ‖deriv f x‖ₑ := by
    intro n
    cases n with
    | zero => exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hS₀_int
    | succ n =>
      have hsp := hseq_spec n
      have hS_eq :
          ∫⁻ x in (seq (n + 1)).S, ‖deriv f x‖ₑ =
            (∫⁻ x in A (n + 1), ‖deriv f x‖ₑ) +
              ∫⁻ x in (seq (n + 1)).S ∩ Icc (seq n).c (seq n).d, ‖deriv f x‖ₑ := by
        have hU_eq :
            (seq (n + 1)).S = A (n + 1) ∪ ((seq (n + 1)).S ∩ Icc (seq n).c (seq n).d) := by
          ext x; simp only [A, mem_union, Set.mem_sdiff, mem_inter_iff]; tauto
        nth_rw 1 [hU_eq]
        exact lintegral_union ((seq (n + 1)).hopen.measurableSet.inter measurableSet_Icc)
          (Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2 hx2.2)
      by_contra hlt_half
      push Not at hlt_half
      have hcontra : ∫⁻ x in (seq (n + 1)).S, ‖deriv f x‖ₑ < ENNReal.ofReal ε := by
        rw [hS_eq]
        calc
          (∫⁻ x in A (n + 1), ‖deriv f x‖ₑ) +
              ∫⁻ x in (seq (n + 1)).S ∩ Icc (seq n).c (seq n).d, ‖deriv f x‖ₑ
            < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 4) :=
              ENNReal.add_lt_add hlt_half hsp.2.2.1
          _ = ENNReal.ofReal (ε / 2 + ε / 4) :=
              (ENNReal.ofReal_add (by linarith) (by linarith)).symm
          _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)
      exact hcontra.not_ge hsp.2.2.2
  have hInt_U := hderiv.integrableOn (MeasurableSet.iUnion hA_meas)
    (iUnion_subset fun n ↦ (hA_sub_L n).trans (hI.out (seq n).hc (seq n).hd)) hU_fin
  have hU_lint_top : ∫⁻ x in U, ‖deriv f x‖ₑ = ∞ := by
    rw [eq_top_iff]
    have hε2_pos : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hinf : ∑' _ : ℕ, ENNReal.ofReal (ε / 2) = ∞ :=
      ENNReal.tsum_const_eq_top_of_ne_zero hε2_pos
    calc
      ∞ = ∑' _ : ℕ, ENNReal.ofReal (ε / 2) := hinf.symm
      _ ≤ ∑' n : ℕ, ∫⁻ x in A n, ‖deriv f x‖ₑ := tsum_le_tsum hA_int
      _ = ∫⁻ x in U, ‖deriv f x‖ₑ := (lintegral_iUnion hA_meas hA_disj _).symm
  exact hInt_U.2.ne hU_lint_top

/-- **Main Characterization Theorem**: on any order-connected set (interval) `I ⊆ ℝ`, a real
function `f : ℝ → ℝ` is globally absolutely continuous on `I` if and only if it is locally
absolutely continuous on `I` and `deriv f` belongs to $L^1_G(I)$
(`MeasureTheory.MemFiniteMeasureIntegrableOn`). -/
theorem absolutelyContinuousOn_iff_locallyAbsolutelyContinuousOn_and_deriv
    {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) :
    AbsolutelyContinuousOn f I ↔
      LocallyAbsolutelyContinuousOn f I ∧ MemFiniteMeasureIntegrableOn (deriv f) I volume :=
  ⟨fun hf ↦ ⟨hf.locallyAbsolutelyContinuousOn, hf.memFiniteMeasureIntegrableOn_deriv hI⟩,
   fun ⟨hloc, hderiv⟩ ↦
     absolutelyContinuousOn_of_locallyAbsolutelyContinuousOn_of_deriv hI hloc hderiv⟩

end ReverseDirection

/-! ### 4. Finite-Dimensional Vector-Valued Extension -/

section FiniteDimensionalExtension

private lemma memFiniteMeasureIntegrableOn_comp_linearMap
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hg : MemFiniteMeasureIntegrableOn g S μ) :
    MemFiniteMeasureIntegrableOn (L ∘ g) S μ :=
  ⟨L.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable,
    fun _ hK hKS hKfin ↦ L.integrable_comp (hg.integrableOn hK hKS hKfin)⟩

private lemma absolutelyContinuousOn_pi_iff {ι : Type*} [Fintype ι]
    {f : ℝ → ι → ℝ} {S : Set ℝ} :
    AbsolutelyContinuousOn f S ↔ ∀ i : ι, AbsolutelyContinuousOn (fun x ↦ f x i) S := by
  constructor
  · intro hf i
    let L : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i
    exact L.lipschitzWith.comp_absolutelyContinuousOn hf
  · intro hcomp
    rcases isEmpty_or_nonempty ι with _ | _
    · intro ε hε
      refine ⟨1, one_pos, fun n a b _ _ _ ↦ ?_⟩
      have hzero : ∑ j ∈ Finset.range n, dist (f (a j)) (f (b j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [dist_eq_norm, Subsingleton.elim (f (a j) - f (b j)) 0, norm_zero]
      simpa [hzero] using hε
    · intro ε hε
      let d : ℕ := Fintype.card ι
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Fintype.card_pos
      choose δ hδ_pos hδ using fun i ↦ (hcomp i) (ε / d) (div_pos hε hd_pos)
      let δ₀ : ℝ := (Finset.univ : Finset ι).inf' Finset.univ_nonempty δ
      refine ⟨δ₀, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_pos i,
        fun n a b hab hdisj hsum ↦ ?_⟩
      have hstep : ∀ i : ι, ∑ j ∈ Finset.range n, dist (f (a j) i) (f (b j) i) < ε / d := fun i ↦
        hδ i n a b hab hdisj (hsum.trans_le (Finset.inf'_le δ (Finset.mem_univ i)))
      calc
        ∑ j ∈ Finset.range n, dist (f (a j)) (f (b j))
          ≤ ∑ j ∈ Finset.range n, ∑ i : ι, dist (f (a j) i) (f (b j) i) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [dist_eq_norm]
            refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)).mpr
              fun i ↦ ?_
            rw [Pi.sub_apply, Real.norm_eq_abs, ← Real.dist_eq]
            exact Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_univ i)
        _ = ∑ i : ι, ∑ j ∈ Finset.range n, dist (f (a j) i) (f (b j) i) := Finset.sum_comm
        _ < ∑ _i : ι, (ε / d) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hstep i
        _ = ε := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact mul_div_cancel₀ ε hd_pos.ne'

/-- **Finite-dimensional forward characterization**: if `f : ℝ → E` takes values in a
finite-dimensional real normed space and is globally absolutely continuous on an interval `I ⊆ ℝ`,
then `deriv f` belongs to $L^1_G(I)$. -/
theorem AbsolutelyContinuousOn.memFiniteMeasureIntegrableOn_deriv_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hI : I.OrdConnected) (hf : AbsolutelyContinuousOn f I) :
    MemFiniteMeasureIntegrableOn (deriv f) I volume := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let L : Fin (Module.finrank ℝ E) → (E →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp (e : E →L[ℝ] _)
  have hae_coord : ∀ i, ∀ᵐ x ∂volume.restrict I, deriv (L i ∘ f) x = L i (deriv f x) := fun i ↦ by
    filter_upwards [hf.locallyAbsolutelyContinuousOn.ae_differentiableAt_of_finiteDimensional hI]
      with x hx
    exact ((L i).hasFDerivAt.comp_hasDerivAt x hx.hasDerivAt).deriv
  have he_meas : AEStronglyMeasurable (e ∘ deriv f) (volume.restrict I) := by
    have hsum_eq : e ∘ deriv f = fun x ↦ ∑ i, Pi.single i (L i (deriv f x)) := by
      ext x i
      simp [L, Pi.single_apply]
    rw [hsum_eq]
    refine Finset.univ.aestronglyMeasurable_fun_sum fun i _ ↦ ?_
    have hi_meas : AEStronglyMeasurable (fun x ↦ L i (deriv f x)) (volume.restrict I) :=
      (measurable_deriv (L i ∘ f)).aestronglyMeasurable.congr (hae_coord i)
    let S_i := ContinuousLinearMap.single ℝ (fun _ : Fin (Module.finrank ℝ E) ↦ ℝ) i
    exact S_i.continuous.comp_aestronglyMeasurable hi_meas
  have hf_meas : AEStronglyMeasurable (deriv f) (volume.restrict I) := by
    have hcomp :
        (e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E) ∘ (e ∘ deriv f) = deriv f := by
      ext x; simp
    rw [← hcomp]
    exact (e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E).continuous.comp_aestronglyMeasurable
      he_meas
  refine ⟨hf_meas, fun K hK_meas hKI hK_fin ↦ ?_⟩
  have he_int : IntegrableOn (e ∘ deriv f) K volume := by
    rw [IntegrableOn, integrable_pi_iff]
    intro i
    have hcomp_int := ((L i).lipschitzWith.comp_absolutelyContinuousOn
      hf).memFiniteMeasureIntegrableOn_deriv hI |>.integrableOn hK_meas hKI hK_fin
    exact hcomp_int.congr_fun_ae (ae_mono (Measure.restrict_mono hKI le_rfl) (hae_coord i))
  simpa [IntegrableOn, Function.comp_def] using
    (e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E).integrable_comp he_int

/-- **Finite-dimensional sufficient characterization**: if `f : ℝ → E` takes values in a
finite-dimensional real normed space, is locally absolutely continuous on an interval `I ⊆ ℝ`, and
`deriv f ∈ L^1_G(I)`, then `f` is globally absolutely continuous on `I`. -/
theorem absolutelyContinuousOn_of_loc_of_deriv_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hI : I.OrdConnected)
    (hloc : LocallyAbsolutelyContinuousOn f I)
    (hderiv : MemFiniteMeasureIntegrableOn (deriv f) I volume) :
    AbsolutelyContinuousOn f I := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have he_ac : AbsolutelyContinuousOn (e ∘ f) I := by
    rw [absolutelyContinuousOn_pi_iff]
    intro i
    let L : E →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp (e : E →L[ℝ] _)
    have hae_I : L ∘ deriv f =ᵐ[volume.restrict I] deriv (L ∘ f) := by
      filter_upwards [hloc.ae_differentiableAt_of_finiteDimensional hI] with x hx
      exact (L.hasFDerivAt.comp_hasDerivAt x hx.hasDerivAt).deriv.symm
    exact absolutelyContinuousOn_of_locallyAbsolutelyContinuousOn_of_deriv hI
      (L.lipschitzWith.comp_locallyAbsolutelyContinuousOn hloc)
      ((memFiniteMeasureIntegrableOn_comp_linearMap L hderiv).congr_ae hae_I)
  simpa only [Function.comp_def, e.symm_apply_apply] using
    e.symm.lipschitzWith.comp_absolutelyContinuousOn he_ac

/-- **Finite-dimensional characterization theorem**: for any finite-dimensional real normed space
`E` and any order-connected set `I ⊆ ℝ`, `f : ℝ → E` is globally absolutely continuous on `I` if
and only if `f` is locally absolutely continuous on `I` and `deriv f ∈ L^1_G(I)`. -/
theorem absolutelyContinuousOn_iff_loc_and_deriv_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hI : I.OrdConnected) :
    AbsolutelyContinuousOn f I ↔
      LocallyAbsolutelyContinuousOn f I ∧ MemFiniteMeasureIntegrableOn (deriv f) I volume :=
  ⟨fun hf ↦ ⟨hf.locallyAbsolutelyContinuousOn,
      hf.memFiniteMeasureIntegrableOn_deriv_of_finiteDimensional hI⟩,
   fun ⟨hloc, hderiv⟩ ↦
      absolutelyContinuousOn_of_loc_of_deriv_of_finiteDimensional
        hI hloc hderiv⟩

end FiniteDimensionalExtension

/-! ### 5. Interval Specializations, `L¹_H` Criterion, `L¹ + L^∞` Splitting, and Global FTC -/

section Corollaries

/-- Whole-line characterization of global absolute continuity on `ℝ`. -/
theorem absolutelyContinuousOn_univ_iff {f : ℝ → ℝ} :
    AbsolutelyContinuousOn f Set.univ ↔
      LocallyAbsolutelyContinuousOn f Set.univ ∧
        MemFiniteMeasureIntegrableOn (deriv f) Set.univ volume :=
  absolutelyContinuousOn_iff_locallyAbsolutelyContinuousOn_and_deriv ordConnected_univ

/-- Characterization of global absolute continuity on `[a, ∞)`. -/
theorem absolutelyContinuousOn_Ici_iff {f : ℝ → ℝ} (a : ℝ) :
    AbsolutelyContinuousOn f (Set.Ici a) ↔
      LocallyAbsolutelyContinuousOn f (Set.Ici a) ∧
        MemFiniteMeasureIntegrableOn (deriv f) (Set.Ici a) volume :=
  absolutelyContinuousOn_iff_locallyAbsolutelyContinuousOn_and_deriv ordConnected_Ici

/-- Characterization of global absolute continuity on `(a, ∞)`. -/
theorem absolutelyContinuousOn_Ioi_iff {f : ℝ → ℝ} (a : ℝ) :
    AbsolutelyContinuousOn f (Set.Ioi a) ↔
      LocallyAbsolutelyContinuousOn f (Set.Ioi a) ∧
        MemFiniteMeasureIntegrableOn (deriv f) (Set.Ioi a) volume :=
  absolutelyContinuousOn_iff_locallyAbsolutelyContinuousOn_and_deriv ordConnected_Ioi

/-- Characterization of global absolute continuity on `(-∞, b]`. -/
theorem absolutelyContinuousOn_Iic_iff {f : ℝ → ℝ} (b : ℝ) :
    AbsolutelyContinuousOn f (Set.Iic b) ↔
      LocallyAbsolutelyContinuousOn f (Set.Iic b) ∧
        MemFiniteMeasureIntegrableOn (deriv f) (Set.Iic b) volume :=
  absolutelyContinuousOn_iff_locallyAbsolutelyContinuousOn_and_deriv ordConnected_Iic

/-- Characterization of global absolute continuity on `(-∞, b)`. -/
theorem absolutelyContinuousOn_Iio_iff {f : ℝ → ℝ} (b : ℝ) :
    AbsolutelyContinuousOn f (Set.Iio b) ↔
      LocallyAbsolutelyContinuousOn f (Set.Iio b) ∧
        MemFiniteMeasureIntegrableOn (deriv f) (Set.Iio b) volume :=
  absolutelyContinuousOn_iff_locallyAbsolutelyContinuousOn_and_deriv ordConnected_Iio

/-- Characterization of global absolute continuity on `(a, b)`. -/
theorem absolutelyContinuousOn_Ioo_iff {f : ℝ → ℝ} (a b : ℝ) :
    AbsolutelyContinuousOn f (Set.Ioo a b) ↔
      LocallyAbsolutelyContinuousOn f (Set.Ioo a b) ∧
        MemFiniteMeasureIntegrableOn (deriv f) (Set.Ioo a b) volume :=
  absolutelyContinuousOn_iff_locallyAbsolutelyContinuousOn_and_deriv ordConnected_Ioo

/-- Necessary superlevel-finiteness criterion (`L¹_H` contrapositive test): if `f : ℝ → ℝ` is
globally absolutely continuous on an interval `I ⊆ ℝ`, then `deriv f` belongs to $L^1_H(I)$
(`MeasureTheory.MemSuperlevelFiniteOn`). -/
theorem AbsolutelyContinuousOn.memSuperlevelFiniteOn_deriv {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hf : AbsolutelyContinuousOn f I) :
    MemSuperlevelFiniteOn (deriv f) I volume :=
  (hf.memFiniteMeasureIntegrableOn_deriv hI).memSuperlevelFiniteOn_of_measurableSet hI.measurableSet

/-- Sufficient criterion via integrable derivative: a locally absolutely continuous function on an
interval `I` with `deriv f ∈ L¹(I)` is globally absolutely continuous on `I`. -/
theorem absolutelyContinuousOn_of_locallyAbsolutelyContinuousOn_of_integrableOn_deriv
    {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hloc : LocallyAbsolutelyContinuousOn f I) (hderiv : IntegrableOn (deriv f) I volume) :
    AbsolutelyContinuousOn f I :=
  absolutelyContinuousOn_of_locallyAbsolutelyContinuousOn_of_deriv hI hloc
    hderiv.memFiniteMeasureIntegrableOn

/-- Sufficient criterion via essentially bounded derivative: a locally absolutely continuous
function on an interval `I` with `deriv f ∈ L^∞(I)` is globally absolutely continuous on `I`. -/
theorem absolutelyContinuousOn_of_locallyAbsolutelyContinuousOn_of_memLp_top_deriv
    {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hloc : LocallyAbsolutelyContinuousOn f I)
    (hderiv : MemLp (deriv f) ∞ (volume.restrict I)) :
    AbsolutelyContinuousOn f I :=
  absolutelyContinuousOn_of_locallyAbsolutelyContinuousOn_of_deriv hI hloc
    hderiv.memFiniteMeasureIntegrableOn_top

/-- Sufficient criterion via $L^1(I) + L^\infty(I)$ derivative decomposition: if `f` is locally
absolutely continuous on an interval `I` and `deriv f = g + h` almost everywhere on `I` with
`g ∈ L¹(I)` and `h ∈ L^∞(I)`, then `f` is globally absolutely continuous on `I`. -/
theorem absolutelyContinuousOn_of_locallyAbsolutelyContinuousOn_of_deriv_ae_eq_add
    {f g h : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hloc : LocallyAbsolutelyContinuousOn f I) (hg : IntegrableOn g I volume)
    (hh : MemLp h ∞ (volume.restrict I)) (hderiv : deriv f =ᵐ[volume.restrict I] g + h) :
    AbsolutelyContinuousOn f I := by
  have hGH := (hg.memFiniteMeasureIntegrableOn.add hh.memFiniteMeasureIntegrableOn_top).congr_ae
    hderiv.symm
  exact absolutelyContinuousOn_of_locallyAbsolutelyContinuousOn_of_deriv hI hloc hGH

/-- Characterization of global absolute continuity on an interval `I` via `AC_loc(I)` and the
$L^1(I) + L^\infty(I)$ splitting of `deriv f`. -/
theorem absolutelyContinuousOn_iff_loc_and_exists_integrableOn_add_memLp_top_deriv
    {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) :
    AbsolutelyContinuousOn f I ↔
      LocallyAbsolutelyContinuousOn f I ∧
        ∃ g h : ℝ → ℝ,
          IntegrableOn g I volume ∧ MemLp h ∞ (volume.restrict I) ∧
            deriv f =ᵐ[volume.restrict I] g + h := by
  rw [absolutelyContinuousOn_iff_locallyAbsolutelyContinuousOn_and_deriv hI,
    memFiniteMeasureIntegrableOn_iff_exists_integrableOn_add_memLp_top hI.measurableSet]

/-- Global fundamental theorem of calculus for globally absolutely continuous functions on an
interval `I`: for any `a, b ∈ I`, `∫ t in a..b, deriv f t = f b - f a`. -/
theorem AbsolutelyContinuousOn.integral_deriv_eq_sub {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hf : AbsolutelyContinuousOn f I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    ∫ t in a..b, deriv f t = f b - f a := by
  have hsub : uIcc a b ⊆ I := by
    rw [uIcc]; exact hI.out (min_rec' (· ∈ I) ha hb) (max_rec' (· ∈ I) ha hb)
  have hAC : AbsolutelyContinuousOnInterval f a b := by
    rcases le_total a b with hab | hba
    · exact locallyAbsolutelyContinuousOn_iff.mp hf.locallyAbsolutelyContinuousOn hab
        (uIcc_of_le hab ▸ hsub)
    · exact (locallyAbsolutelyContinuousOn_iff.mp hf.locallyAbsolutelyContinuousOn hba
        (uIcc_of_ge hba ▸ hsub)).symm
  exact hAC.integral_deriv_eq_sub

/-- Integral representation of a globally absolutely continuous function on an interval `I` from any
base point `a ∈ I`: `f x = f a + ∫ t in a..x, deriv f t` for every `x ∈ I`. -/
theorem AbsolutelyContinuousOn.eq_add_integral_deriv {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hf : AbsolutelyContinuousOn f I) {a x : ℝ} (ha : a ∈ I) (hx : x ∈ I) :
    f x = f a + ∫ t in a..x, deriv f t := by
  rw [hf.integral_deriv_eq_sub hI ha hx]
  ring

/-- Global bounded variation when `f ∈ AC(I)` has integrable derivative `deriv f ∈ L¹(I)`: in that
case `eVariationOn f I ≤ ∫⁻ t in I, ‖deriv f t‖ₑ < ∞`. -/
theorem AbsolutelyContinuousOn.boundedVariationOn_of_integrableOn_deriv {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hf : AbsolutelyContinuousOn f I)
    (hderiv : IntegrableOn (deriv f) I volume) :
    BoundedVariationOn f I := by
  have hle : eVariationOn f I ≤ ∫⁻ t in I, ‖deriv f t‖ₑ := by
    rw [eVariationOn]
    refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
    have hterm : ∀ i ∈ Finset.range n,
        edist (f (u (i + 1))) (f (u i)) ≤ ∫⁻ t in Ioc (u i) (u (i + 1)), ‖deriv f t‖ₑ := by
      intro i _
      have hle_i : u i ≤ u (i + 1) := hu_mono (Nat.le_succ i)
      have hAC := locallyAbsolutelyContinuousOn_iff.mp hf.locallyAbsolutelyContinuousOn hle_i
        (hI.out (hu_mem i) (hu_mem (i + 1)))
      rw [edist_dist, Real.dist_eq, ← Real.norm_eq_abs, ← hAC.integral_deriv_eq_sub,
        intervalIntegral.integral_of_le hle_i, ofReal_norm]
      exact eNorm_integral_le_lintegral_eNorm _
    have hdisj :
        Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun i ↦ Ioc (u i) (u (i + 1))) := by
      intro i₁ _ i₂ _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ ?_
        linarith [hx₁.2, hx₂.1, hu_mono (Nat.succ_le_of_lt hlt)]
      · refine Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ ?_
        linarith [hx₁.1, hx₂.2, hu_mono (Nat.succ_le_of_lt hgt)]
    have hsub : (⋃ i ∈ Finset.range n, Ioc (u i) (u (i + 1))) ⊆ I :=
      iUnion₂_subset fun i _ _ hx ↦
        hI.out (hu_mem i) (hu_mem (i + 1)) (Ioc_subset_Icc_self hx)
    calc
      ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
        ≤ ∑ i ∈ Finset.range n, ∫⁻ t in Ioc (u i) (u (i + 1)), ‖deriv f t‖ₑ :=
          Finset.sum_le_sum hterm
      _ = ∫⁻ t in ⋃ i ∈ Finset.range n, Ioc (u i) (u (i + 1)), ‖deriv f t‖ₑ :=
          (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc) _).symm
      _ ≤ ∫⁻ t in I, ‖deriv f t‖ₑ := lintegral_mono_set hsub
  exact ne_top_of_le_ne_top hderiv.2.ne hle

/-- If `f` is globally absolutely continuous on `[a, ∞)` with integrable derivative
`deriv f ∈ L¹([a, ∞))`, then `f x` converges at `+∞` to `f a + ∫ t in (a, ∞), deriv f t`. -/
theorem AbsolutelyContinuousOn.tendsto_atTop_of_integrableOn_deriv_Ici {f : ℝ → ℝ} {a : ℝ}
    (hf : AbsolutelyContinuousOn f (Set.Ici a))
    (hderiv : IntegrableOn (deriv f) (Set.Ici a) volume) :
    Tendsto f atTop (𝓝 (f a + ∫ t in Set.Ioi a, deriv f t)) := by
  have htend :
      Tendsto (fun x : ℝ ↦ f a + ∫ t in a..x, deriv f t) atTop
        (𝓝 (f a + ∫ t in Set.Ioi a, deriv f t)) :=
    tendsto_const_nhds.add
      (intervalIntegral_tendsto_integral_Ioi a (hderiv.mono_set Ioi_subset_Ici_self) tendsto_id)
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop a] with x hx
  exact (hf.eq_add_integral_deriv ordConnected_Ici (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx)).symm

/-- Indefinite integral construction: if `I ⊆ ℝ` is order-connected, `a ∈ I`, and `g ∈ L¹_G(I)`,
then `x ↦ c + ∫ t in a..x, g t` is globally absolutely continuous on `I` for every `c : ℝ`. -/
theorem absolutelyContinuousOn_intervalIntegral {g : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) {a : ℝ} (ha : a ∈ I)
    (hg : MemFiniteMeasureIntegrableOn g I volume) (c : ℝ) :
    AbsolutelyContinuousOn (fun x ↦ c + ∫ t in a..x, g t) I := by
  let F : ℝ → ℝ := fun x ↦ c + ∫ t in a..x, g t
  have hloc : LocallyAbsolutelyContinuousOn F I := by
    rw [locallyAbsolutelyContinuousOn_iff]
    intro u v huv huvI
    let p := min a u
    let q := max a v
    have hpq : p ≤ q := (min_le_left a u).trans (le_max_left a v)
    have hIcc_fin : volume (Icc p q) < ∞ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hint_pq : IntervalIntegrable g volume p q :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr
        (hg.integrableOn measurableSet_Icc
          (hI.out (min_rec' (· ∈ I) ha (huvI ⟨le_rfl, huv⟩))
            (max_rec' (· ∈ I) ha (huvI ⟨huv, le_rfl⟩))) hIcc_fin)
    have ha_mem : a ∈ uIcc p q := by
      rw [uIcc_of_le hpq]; exact ⟨min_le_left a u, le_max_left a v⟩
    have hF_pq : AbsolutelyContinuousOnInterval F p q :=
      (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval.add
        (hint_pq.absolutelyContinuousOnInterval_intervalIntegral ha_mem)
    exact hF_pq.mono (by
      rw [uIcc_of_le huv, uIcc_of_le hpq]
      exact Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))
  have hae_deriv : deriv F =ᵐ[volume.restrict I] g := by
    let P := {r : ℚ × ℚ // (r.1 : ℝ) ≤ r.2 ∧ Icc (r.1 : ℝ) r.2 ⊆ I}
    have hP : ∀ r : P, ∀ᵐ x, x ∈ Icc (r.val.1 : ℝ) r.val.2 → deriv F x = g x := fun r ↦ by
      let p := min a (r.val.1 : ℝ)
      let q := max a (r.val.2 : ℝ)
      have hpq : p ≤ q := (min_le_left a _).trans (le_max_left a _)
      have hIcc_fin : volume (Icc p q) < ∞ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      have hint_pq : IntervalIntegrable g volume p q :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr
          (hg.integrableOn measurableSet_Icc
            (hI.out (min_rec' (· ∈ I) ha (r.property.2 ⟨le_rfl, r.property.1⟩))
              (max_rec' (· ∈ I) ha (r.property.2 ⟨r.property.1, le_rfl⟩))) hIcc_fin)
      have ha_mem : a ∈ uIcc p q := by
        rw [uIcc_of_le hpq]; exact ⟨min_le_left a _, le_max_left a _⟩
      filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hint_pq] with x hx hx_mem
      have hx_pq : x ∈ uIcc p q := by
        rw [uIcc_of_le hpq]
        exact ⟨(min_le_right a _).trans hx_mem.1, hx_mem.2.trans (le_max_right a _)⟩
      exact ((hx hx_pq a ha_mem).const_add c).deriv
    have hae_not_bdy : ∀ᵐ x, x ∉ I \ interior I :=
      measure_eq_zero_iff_ae_notMem.mp (volume_sdiff_interior_of_ordConnected hI)
    rw [EventuallyEq, ae_restrict_iff' hI.measurableSet]
    filter_upwards [ae_all_iff.mpr hP, hae_not_bdy] with x hx_all hx_bdy hxI
    have hx_int : x ∈ interior I := by_contra fun hnot ↦ hx_bdy ⟨hxI, hnot⟩
    obtain ⟨p, q, hpq, hsub, hx_mem⟩ := exists_rat_Icc_mem_of_mem_interior hx_int
    exact hx_all ⟨⟨p, q⟩, hpq, hsub⟩ hx_mem
  exact absolutelyContinuousOn_of_locallyAbsolutelyContinuousOn_of_deriv hI hloc
    (hg.congr_ae hae_deriv.symm)

end Corollaries

/-! ### 6. Concrete Non-Vacuity and Separation Benchmarks -/

section Benchmarks

/-- Positive benchmark on `ℝ`: `Real.sin` is globally absolutely continuous on `Set.univ`
(obtained via `absolutelyContinuousOn_of_locallyAbsolutelyContinuousOn_of_memLp_top_deriv`, since
`deriv Real.sin = Real.cos` is bounded in $L^\infty(\mathbb{R})$ while failing to lie in
$L^1(\mathbb{R})$). -/
theorem absolutelyContinuousOn_sin_univ :
    AbsolutelyContinuousOn Real.sin Set.univ := by
  have hloc : LocallyAbsolutelyContinuousOn Real.sin Set.univ := by
    rw [locallyAbsolutelyContinuousOn_iff]
    intro a b _ _
    exact Real.contDiff_sin.contDiffOn.absolutelyContinuousOnInterval
  have hderiv : MemLp (deriv Real.sin) ∞ (volume.restrict Set.univ) := by
    refine memLp_top_of_bound (measurable_deriv Real.sin).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.deriv_sin, Real.norm_eq_abs]
    exact Real.abs_cos_le_one x
  exact absolutelyContinuousOn_of_locallyAbsolutelyContinuousOn_of_memLp_top_deriv
    ordConnected_univ hloc hderiv

/-- Negative superlevel-finiteness benchmark: `deriv (fun x : ℝ ↦ x ^ 2)` does not belong to
$L^1_H(\mathbb{R})$, giving an immediate obstruction to global absolute continuity of
$x \mapsto x^2$ on $\mathbb{R}$ via `AbsolutelyContinuousOn.memSuperlevelFiniteOn_deriv`. -/
theorem not_memSuperlevelFiniteOn_deriv_sq_univ :
    ¬ MemSuperlevelFiniteOn (deriv (fun x : ℝ ↦ x ^ 2)) Set.univ volume := by
  intro h
  have hderiv_eq : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ (2 : ℝ) * x := by
    ext x
    simp [(hasDerivAt_pow 2 x).deriv]
  rw [hderiv_eq] at h
  have hid : MemSuperlevelFiniteOn (fun x : ℝ ↦ x) Set.univ volume := by
    convert h.const_smul (2⁻¹ : ℝ) using 1
    ext x
    simp
  exact not_memSuperlevelFiniteOn_id_univ hid

/-- Positive local benchmark for a bounded $C^\infty$ function: `x ↦ Real.sin (x ^ 2)` is
locally absolutely continuous on `ℝ`. -/
theorem locallyAbsolutelyContinuousOn_sin_sq_univ :
    LocallyAbsolutelyContinuousOn (fun x : ℝ ↦ Real.sin (x ^ 2)) Set.univ := by
  rw [locallyAbsolutelyContinuousOn_iff]
  intro a b _ _
  exact (Real.contDiff_sin.comp (contDiff_id.pow 2)).contDiffOn.absolutelyContinuousOnInterval

/-- Bounded $C^\infty$ separation benchmark: `x ↦ Real.sin (x ^ 2)` is not globally absolutely
continuous on `ℝ` (even though it is bounded by `1` and locally absolutely continuous on `ℝ`). -/
theorem not_absolutelyContinuousOn_sin_sq_univ :
    ¬ AbsolutelyContinuousOn (fun x : ℝ ↦ Real.sin (x ^ 2)) Set.univ := by
  intro hf
  obtain ⟨δ, hδ, hstep⟩ := hf 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt ((Real.pi / 2) / (2 * δ))
  let t : ℝ := 2 * Real.pi * ((n : ℝ) ^ 2)
  have ht_nonneg : 0 ≤ t := by positivity
  let a : ℝ := Real.sqrt t
  let b : ℝ := Real.sqrt (t + Real.pi / 2)
  have hab_lt : a < b := Real.sqrt_lt_sqrt ht_nonneg (by linarith [Real.pi_pos])
  have hdiff_lt : b - a < δ := by
    have hmul : (b - a) * (b + a) = Real.pi / 2 := by
      have ha2 : a ^ 2 = t := Real.sq_sqrt ht_nonneg
      have hb2 : b ^ 2 = t + Real.pi / 2 := Real.sq_sqrt (by linarith [Real.pi_pos])
      nlinarith
    have hn_le_a : (n : ℝ) ≤ a := by
      have hsq : (n : ℝ) ^ 2 ≤ t := by
        dsimp only [t]; nlinarith [Real.two_le_pi, sq_nonneg (n : ℝ)]
      exact (Real.sqrt_sq (Nat.cast_nonneg n)).symm ▸ Real.sqrt_le_sqrt hsq
    have hbound : Real.pi / 2 < δ * (b + a) := by
      have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp hn
      have hba_ge : 2 * (n : ℝ) ≤ b + a := by linarith [hab_lt.le, hn_le_a]
      nlinarith
    nlinarith
  have hdist_lt : ∑ _i ∈ Finset.range 1, dist a b < δ := by
    rw [Finset.sum_range_one, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab_lt.le)]
    exact hdiff_lt
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range 1) : Set ℕ) (fun _ ↦ Set.uIoc a b) := by
    rw [Finset.range_one, Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton 0 _
  have hres := hstep 1 (fun _ ↦ a) (fun _ ↦ b) (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩) hdisj hdist_lt
  rw [Finset.sum_range_one, Real.dist_eq] at hres
  have hfa : Real.sin (a ^ 2) = 0 := by
    rw [Real.sq_sqrt ht_nonneg]
    have hEq : t = (((2 * n ^ 2 : ℕ) : ℝ) * Real.pi) := by dsimp only [t]; push_cast; ring
    rw [hEq, Real.sin_nat_mul_pi]
  have hfb : Real.sin (b ^ 2) = 1 := by
    rw [Real.sq_sqrt (by linarith [Real.pi_pos])]
    have hEq : t + Real.pi / 2 = Real.pi / 2 + ((n ^ 2 : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [t]; push_cast; ring
    rw [hEq, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
  change |Real.sin (a ^ 2) - Real.sin (b ^ 2)| < 1 at hres
  rw [hfa, hfb] at hres
  norm_num at hres

/-- Derivative separation benchmark: `deriv (fun x : ℝ ↦ Real.sin (x ^ 2))` does not belong to
$L^1_G(\mathbb{R})$, deduced immediately via
`absolutelyContinuousOn_iff_locallyAbsolutelyContinuousOn_and_deriv`. -/
theorem not_memFiniteMeasureIntegrableOn_deriv_sin_sq_univ :
    ¬ MemFiniteMeasureIntegrableOn (deriv (fun x : ℝ ↦ Real.sin (x ^ 2))) Set.univ volume := by
  intro hderiv
  exact not_absolutelyContinuousOn_sin_sq_univ
    ((absolutelyContinuousOn_iff_locallyAbsolutelyContinuousOn_and_deriv ordConnected_univ).mpr
      ⟨locallyAbsolutelyContinuousOn_sin_sq_univ, hderiv⟩)

end Benchmarks

end MeasureTheory
