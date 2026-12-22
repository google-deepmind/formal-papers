module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Interval.Set.OrdConnectedComponent
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Connected Components and Perfect Kernels on Real Intervals

This module develops foundational infrastructure for open interval components of subsets of `ℝ`,
measure-theoretic perfect kernels of real sets, and interval-integral agreement on closed subsets
of compact intervals:

1. **Maximal bounded open interval components** (`Real.OpenIntervalComponent`): open subintervals
   `(fst, snd) ⊆ A` with `fst < snd` and `fst, snd ∉ A`, pairwise disjointness
   (`Real.OpenIntervalComponent.eq_of_not_disjoint`,
   `Real.OpenIntervalComponent.pairwise_disjoint`), countability
   (`Real.OpenIntervalComponent.countable`), endpoint bounds
   (`Real.OpenIntervalComponent.mem_Icc_of_subset`), decomposition of bounded open sets
   (`Real.OpenIntervalComponent.iUnion_eq`), length summability and cofinite decay
   (`Real.OpenIntervalComponent.summable_length`,
   `Real.OpenIntervalComponent.tendsto_length_cofinite_zero`), and closed-interval disjointness
   when the complement has no isolated interior points
   (`Real.OpenIntervalComponent.disjoint_Icc_of_no_isolated`).
2. **Measure-theoretic perfect kernels** (`Real.perfectKernel`): the set of points `x ∈ E₀` every
   open neighborhood of which meets `E₀` in positive Lebesgue measure, together with closedness
   (`Real.isClosed_perfectKernel`), compactness (`Real.isCompact_perfectKernel`), nullity of the
   excised set (`Real.volume_sdiff_perfectKernel_eq_zero`), nonemptiness under positive measure
   (`Real.nonempty_perfectKernel_of_volume_pos`), and absence of isolated points
   (`Real.no_isolated_points_perfectKernel`).
3. **Interval-integral agreement across complementary components**
   (`MeasureTheory.intervalIntegral_eq_of_eqOn_of_component_eq`): if `E ⊆ Set.Icc t T` is closed
   with `t, T ∈ E` and two integrable functions agree pointwise on `E` and in interval integral
   over every open interval component of `Set.Ioo t T \ E`, then their cumulative interval
   integrals from `t` agree at every point of `E`.

## Main declarations

* `Real.OpenIntervalComponent`, `Real.OpenIntervalComponent.eq_of_not_disjoint`,
  `Real.OpenIntervalComponent.pairwise_disjoint`, `Real.OpenIntervalComponent.countable`,
  `Real.OpenIntervalComponent.mem_Icc_of_subset`, `Real.OpenIntervalComponent.iUnion_eq`,
  `Real.OpenIntervalComponent.summable_length`,
  `Real.OpenIntervalComponent.tendsto_length_cofinite_zero`,
  `Real.OpenIntervalComponent.disjoint_Icc_of_no_isolated`.
* `Real.perfectKernel`, `Real.perfectKernel_def`, `Real.mem_perfectKernel_iff`,
  `Real.perfectKernel_subset`, `Real.isClosed_perfectKernel`, `Real.isCompact_perfectKernel`,
  `Real.volume_sdiff_perfectKernel_eq_zero`, `Real.nonempty_perfectKernel_of_volume_pos`,
  `Real.no_isolated_points_perfectKernel`.
* `MeasureTheory.intervalIntegral_eq_of_eqOn_of_component_eq`.

## References

* Paweł Goldstein, Piotr Hajłasz, *$\mathbf{C^2}$-Lusin approximation of convex functions: one
  variable case*, arXiv:2505.22975 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Interval Topology

namespace Real

/-! ### 1. Open Interval Components -/

/-- A maximal bounded open subinterval `(fst, snd)` of a subset `A : Set ℝ`, characterized by
`fst < snd`, `Set.Ioo fst snd ⊆ A`, and endpoints `fst, snd ∉ A`. -/
@[ext]
structure OpenIntervalComponent (A : Set ℝ) where
  /-- Left endpoint of the open interval component. -/
  fst : ℝ
  /-- Right endpoint of the open interval component. -/
  snd : ℝ
  /-- Strict ordering `fst < snd`. -/
  lt : fst < snd
  /-- Inclusion `Set.Ioo fst snd ⊆ A`. -/
  subset : Set.Ioo fst snd ⊆ A
  /-- Maximality at the left endpoint: `fst ∉ A`. -/
  fst_notMem : fst ∉ A
  /-- Maximality at the right endpoint: `snd ∉ A`. -/
  snd_notMem : snd ∉ A

namespace OpenIntervalComponent

/-- The length `c.snd - c.fst` of an open interval component is strictly positive. -/
theorem length_pos {A : Set ℝ} (c : OpenIntervalComponent A) : 0 < c.snd - c.fst :=
  sub_pos.mpr c.lt

/-- The length `c.snd - c.fst` of an open interval component is nonnegative. -/
theorem length_nonneg {A : Set ℝ} (c : OpenIntervalComponent A) : 0 ≤ c.snd - c.fst :=
  c.length_pos.le

/-- Two open interval components of `A` that are not disjoint must be equal. -/
theorem eq_of_not_disjoint {A : Set ℝ} {c₁ c₂ : OpenIntervalComponent A}
    (h : ¬ Disjoint (Set.Ioo c₁.fst c₁.snd) (Set.Ioo c₂.fst c₂.snd)) : c₁ = c₂ := by
  obtain ⟨x, hx₁, hx₂⟩ := Set.not_disjoint_iff.mp h
  have hfst : c₁.fst = c₂.fst := by
    rcases lt_trichotomy c₁.fst c₂.fst with h12 | h12 | h21
    · exact False.elim (c₂.fst_notMem (c₁.subset ⟨h12, hx₂.1.trans hx₁.2⟩))
    · exact h12
    · exact False.elim (c₁.fst_notMem (c₂.subset ⟨h21, hx₁.1.trans hx₂.2⟩))
  have hsnd : c₁.snd = c₂.snd := by
    rcases lt_trichotomy c₁.snd c₂.snd with h12 | h12 | h21
    · exact False.elim (c₁.snd_notMem (c₂.subset ⟨hx₂.1.trans hx₁.2, h12⟩))
    · exact h12
    · exact False.elim (c₂.snd_notMem (c₁.subset ⟨hx₁.1.trans hx₂.2, h21⟩))
  exact OpenIntervalComponent.ext hfst hsnd

/-- Distinct open interval components of `A` have disjoint open intervals. -/
theorem pairwise_disjoint {A : Set ℝ} :
    Pairwise (Disjoint on fun c : OpenIntervalComponent A ↦ Set.Ioo c.fst c.snd) := by
  intro c₁ c₂ hne
  by_contra hdisj
  exact hne (eq_of_not_disjoint hdisj)

/-- Two open interval components of `A` with the same left endpoint are equal. -/
theorem ext_fst {A : Set ℝ} {c₁ c₂ : OpenIntervalComponent A} (h : c₁.fst = c₂.fst) :
    c₁ = c₂ := by
  refine eq_of_not_disjoint (Set.not_disjoint_iff.mpr ⟨(c₁.fst + min c₁.snd c₂.snd) / 2, ?_, ?_⟩)
  · have hmin : c₁.fst < min c₁.snd c₂.snd := lt_min c₁.lt (h ▸ c₂.lt)
    exact ⟨by linarith, by linarith [min_le_left c₁.snd c₂.snd]⟩
  · have hmin : c₂.fst < min c₁.snd c₂.snd := lt_min (h ▸ c₁.lt) c₂.lt
    exact ⟨by linarith, by linarith [min_le_right c₁.snd c₂.snd]⟩

/-- Two open interval components of `A` with the same right endpoint are equal. -/
theorem ext_snd {A : Set ℝ} {c₁ c₂ : OpenIntervalComponent A} (h : c₁.snd = c₂.snd) :
    c₁ = c₂ := by
  refine eq_of_not_disjoint (Set.not_disjoint_iff.mpr ⟨(max c₁.fst c₂.fst + c₁.snd) / 2, ?_, ?_⟩)
  · have hmax : max c₁.fst c₂.fst < c₁.snd := max_lt c₁.lt (h ▸ c₂.lt)
    exact ⟨by linarith [le_max_left c₁.fst c₂.fst], by linarith⟩
  · have hmax : max c₁.fst c₂.fst < c₂.snd := max_lt (h ▸ c₁.lt) c₂.lt
    exact ⟨by linarith [le_max_right c₁.fst c₂.fst], by linarith⟩

/-- The type of open interval components of any subset `A : Set ℝ` is countable. -/
theorem countable {A : Set ℝ} : Countable (OpenIntervalComponent A) := by
  classical
  let f : OpenIntervalComponent A → ℚ := fun c ↦ Classical.choose (exists_rat_btwn c.lt)
  refine Function.Injective.countable (f := f) fun c₁ c₂ heq ↦ ?_
  have h₁ : (f c₁ : ℝ) ∈ Set.Ioo c₁.fst c₁.snd := Classical.choose_spec (exists_rat_btwn c₁.lt)
  have h₂ : (f c₂ : ℝ) ∈ Set.Ioo c₂.fst c₂.snd := Classical.choose_spec (exists_rat_btwn c₂.lt)
  rw [heq] at h₁
  exact eq_of_not_disjoint (Set.not_disjoint_iff.mpr ⟨(f c₂ : ℝ), h₁, h₂⟩)

/-- Countability instance for `Real.OpenIntervalComponent A`. -/
instance instCountable (A : Set ℝ) : Countable (OpenIntervalComponent A) :=
  countable

/-- If `A ⊆ Set.Icc t T`, then every open interval component `c` of `A` satisfies
`t ≤ c.fst ∧ c.snd ≤ T`. -/
theorem mem_Icc_of_subset_Icc {A : Set ℝ} {t T : ℝ} (c : OpenIntervalComponent A)
    (hA : A ⊆ Set.Icc t T) : t ≤ c.fst ∧ c.snd ≤ T := by
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have hmin : c.fst < min t c.snd := lt_min hlt c.lt
    let x : ℝ := (c.fst + min t c.snd) / 2
    have hx_mem : x ∈ Set.Ioo c.fst c.snd :=
      ⟨by dsimp [x]; linarith, by dsimp [x]; linarith [min_le_right t c.snd]⟩
    have hx_Icc : x ∈ Set.Icc t T := hA (c.subset hx_mem)
    have hx_lt : x < t := by dsimp [x]; linarith [min_le_left t c.snd]
    linarith [hx_Icc.1]
  · by_contra! hlt
    have hmax : max c.fst T < c.snd := max_lt c.lt hlt
    let x : ℝ := (max c.fst T + c.snd) / 2
    have hx_mem : x ∈ Set.Ioo c.fst c.snd :=
      ⟨by dsimp [x]; linarith [le_max_left c.fst T], by dsimp [x]; linarith⟩
    have hx_Icc : x ∈ Set.Icc t T := hA (c.subset hx_mem)
    have hx_gt : T < x := by dsimp [x]; linarith [le_max_right c.fst T]
    linarith [hx_Icc.2]

/-- If `A ⊆ Set.Ioo t T`, then every open interval component `c` of `A` satisfies
`t ≤ c.fst ∧ c.snd ≤ T`. -/
theorem mem_Icc_of_subset {A : Set ℝ} {t T : ℝ} (c : OpenIntervalComponent A)
    (hA : A ⊆ Set.Ioo t T) : t ≤ c.fst ∧ c.snd ≤ T :=
  c.mem_Icc_of_subset_Icc (hA.trans Set.Ioo_subset_Icc_self)

/-- Every open subset `A ⊆ Set.Ioo t T` is the union of `Set.Ioo c.fst c.snd` over all
`c : Real.OpenIntervalComponent A`. -/
theorem iUnion_eq {A : Set ℝ} {t T : ℝ} (hA : IsOpen A) (hsub : A ⊆ Set.Ioo t T) :
    (⋃ c : OpenIntervalComponent A, Set.Ioo c.fst c.snd) = A := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun c ↦ c.subset) fun x hxA ↦ ?_
  let C : Set ℝ := Set.ordConnectedComponent A x
  have hxC : x ∈ C := Set.self_mem_ordConnectedComponent.mpr hxA
  have hC_ne : C.Nonempty := ⟨x, hxC⟩
  have hC_sub : C ⊆ Set.Ioo t T := Set.ordConnectedComponent_subset.trans hsub
  have hC_bddBelow : BddBelow C := ⟨t, fun _ hy ↦ (hC_sub hy).1.le⟩
  have hC_bddAbove : BddAbove C := ⟨T, fun _ hy ↦ (hC_sub hy).2.le⟩
  let a : ℝ := sInf C
  let b : ℝ := sSup C
  obtain ⟨u₁, v₁, hxu₁v₁, huv₁A⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hA.mem_nhds hxA)
  have ha_lt_x : a < x := by
    let x₁ : ℝ := (u₁ + x) / 2
    have hx₁_mem : x₁ ∈ C := by
      rw [Set.mem_ordConnectedComponent, Set.uIcc_of_ge (by dsimp [x₁]; linarith [hxu₁v₁.1])]
      exact fun z hz ↦ huv₁A ⟨by dsimp [x₁] at hz; linarith [hxu₁v₁.1, hz.1],
        by linarith [hz.2, hxu₁v₁.2]⟩
    exact (csInf_le hC_bddBelow hx₁_mem).trans_lt (by dsimp [x₁]; linarith [hxu₁v₁.1])
  have hx_lt_b : x < b := by
    let x₂ : ℝ := (x + v₁) / 2
    have hx₂_mem : x₂ ∈ C := by
      rw [Set.mem_ordConnectedComponent, Set.uIcc_of_le (by dsimp [x₂]; linarith [hxu₁v₁.2])]
      exact fun z hz ↦ huv₁A ⟨by linarith [hxu₁v₁.1, hz.1],
        by dsimp [x₂] at hz; linarith [hxu₁v₁.2, hz.2]⟩
    have hx_lt_x₂ : x < x₂ := by dsimp [x₂]; linarith [hxu₁v₁.2]
    exact hx_lt_x₂.trans_le (le_csSup hC_bddAbove hx₂_mem)
  have hab_sub : Set.Ioo a b ⊆ A := by
    intro z hz
    obtain ⟨y₁, hy₁C, hy₁z⟩ := exists_lt_of_csInf_lt hC_ne hz.1
    obtain ⟨y₂, hy₂C, hzy₂⟩ := exists_lt_of_lt_csSup hC_ne hz.2
    exact Set.ordConnectedComponent_subset
      (OrdConnected.out inferInstance hy₁C hy₂C ⟨hy₁z.le, hzy₂.le⟩)
  have ha_notMem : a ∉ A := by
    intro haA
    obtain ⟨u, v, hauv, huvA⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hA.mem_nhds haA)
    let a' : ℝ := (u + a) / 2
    have ha_lt_min : a < min v (a + 1) := lt_min hauv.2 (by linarith)
    obtain ⟨y₁, hy₁C, hy₁_lt⟩ := exists_lt_of_csInf_lt hC_ne ha_lt_min
    have hay₁ : a ≤ y₁ := csInf_le hC_bddBelow hy₁C
    have hy₁v : y₁ < v := lt_of_lt_of_le hy₁_lt (min_le_left _ _)
    have ha'_le : a' ≤ y₁ := by dsimp [a']; linarith [hauv.1]
    have ha'_mem : a' ∈ C := by
      rw [Set.mem_ordConnectedComponent]
      refine (Set.uIcc_subset_uIcc_union_uIcc (b := y₁)).trans (Set.union_subset hy₁C ?_)
      rw [Set.uIcc_comm, Set.uIcc_of_le ha'_le]
      exact fun z hz ↦ huvA ⟨by dsimp [a'] at hz; linarith [hauv.1, hz.1],
        by linarith [hz.2, hy₁v]⟩
    have ha_le_a' : a ≤ a' := csInf_le hC_bddBelow ha'_mem
    dsimp [a'] at ha_le_a'
    linarith [hauv.1]
  have hb_notMem : b ∉ A := by
    intro hbA
    obtain ⟨u, v, hbuv, huvA⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hA.mem_nhds hbA)
    let b' : ℝ := (b + v) / 2
    have hmax_lt_b : max u (b - 1) < b := max_lt hbuv.1 (by linarith)
    obtain ⟨y₂, hy₂C, hy₂_gt⟩ := exists_lt_of_lt_csSup hC_ne hmax_lt_b
    have hy₂b : y₂ ≤ b := le_csSup hC_bddAbove hy₂C
    have huy₂ : u < y₂ := lt_of_le_of_lt (le_max_left _ _) hy₂_gt
    have hy₂_le_b' : y₂ ≤ b' := by dsimp [b']; linarith [hbuv.2]
    have hb'_mem : b' ∈ C := by
      rw [Set.mem_ordConnectedComponent]
      refine (Set.uIcc_subset_uIcc_union_uIcc (b := y₂)).trans (Set.union_subset hy₂C ?_)
      rw [Set.uIcc_of_le hy₂_le_b']
      exact fun z hz ↦ huvA ⟨by linarith [huy₂, hz.1],
        by dsimp [b'] at hz; linarith [hbuv.2, hz.2]⟩
    have hb'_le_b : b' ≤ b := le_csSup hC_bddAbove hb'_mem
    dsimp [b'] at hb'_le_b
    linarith [hbuv.2]
  exact Set.mem_iUnion.mpr
    ⟨⟨a, b, ha_lt_x.trans hx_lt_b, hab_sub, ha_notMem, hb_notMem⟩, ⟨ha_lt_x, hx_lt_b⟩⟩

/-- For an open subset `A ⊆ Set.Ioo t T`, the lengths `c.snd - c.fst` of its open interval
components are summable. -/
theorem summable_length {A : Set ℝ} {t T : ℝ} (hA : IsOpen A) (hsub : A ⊆ Set.Ioo t T) :
    Summable (fun c : OpenIntervalComponent A ↦ c.snd - c.fst) := by
  have hmeas : ∀ c : OpenIntervalComponent A, MeasurableSet (Set.Ioo c.fst c.snd) :=
    fun _ ↦ measurableSet_Ioo
  have hvol : ∑' c : OpenIntervalComponent A, MeasureTheory.volume (Set.Ioo c.fst c.snd) =
      MeasureTheory.volume (⋃ c : OpenIntervalComponent A, Set.Ioo c.fst c.snd) :=
    (MeasureTheory.measure_iUnion pairwise_disjoint hmeas).symm
  rw [iUnion_eq hA hsub] at hvol
  have hle : ∑' c : OpenIntervalComponent A, MeasureTheory.volume (Set.Ioo c.fst c.snd) ≤
      ENNReal.ofReal (T - t) := by
    rw [hvol, ← Real.volume_Ioo]
    exact MeasureTheory.measure_mono hsub
  have hne_top :
      ∑' c : OpenIntervalComponent A, MeasureTheory.volume (Set.Ioo c.fst c.snd) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine (ENNReal.summable_toReal hne_top).congr fun c ↦ ?_
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal c.length_nonneg]

/-- For an open subset `A ⊆ Set.Ioo t T`, the lengths `c.snd - c.fst` of its open interval
components tend to `0` along `Filter.cofinite`. -/
theorem tendsto_length_cofinite_zero {A : Set ℝ} {t T : ℝ} (hA : IsOpen A)
    (hsub : A ⊆ Set.Ioo t T) :
    Filter.Tendsto (fun c : OpenIntervalComponent A ↦ c.snd - c.fst)
      Filter.cofinite (nhds 0) :=
  (summable_length hA hsub).tendsto_cofinite_zero

private lemma snd_le_fst_or_snd_le_fst_of_disjoint_Ioo {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (hdisj : Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂)) :
    b₁ ≤ a₂ ∨ b₂ ≤ a₁ := by
  by_contra! h
  have hmax_lt_min : max a₁ a₂ < min b₁ b₂ := max_lt (lt_min h₁ h.2) (lt_min h.1 h₂)
  let x : ℝ := (max a₁ a₂ + min b₁ b₂) / 2
  have hx₁ : x ∈ Set.Ioo a₁ b₁ :=
    ⟨by dsimp [x]; linarith [le_max_left a₁ a₂], by dsimp [x]; linarith [min_le_left b₁ b₂]⟩
  have hx₂ : x ∈ Set.Ioo a₂ b₂ :=
    ⟨by dsimp [x]; linarith [le_max_right a₁ a₂], by dsimp [x]; linarith [min_le_right b₁ b₂]⟩
  exact Set.disjoint_left.mp hdisj hx₁ hx₂

private lemma not_mem_Icc_inter_Icc_of_snd_le_fst {E : Set ℝ} {t T : ℝ} (hE : E ⊆ Set.Icc t T)
    (hno : ∀ x ∈ E ∩ Set.Ioo t T, ∀ r > 0, ((Set.Ioo (x - r) (x + r) ∩ E) \ {x}).Nonempty)
    {c₁ c₂ : OpenIntervalComponent (Set.Ioo t T \ E)} (hle : c₁.snd ≤ c₂.fst)
    {x : ℝ} (hx₁ : x ∈ Set.Icc c₁.fst c₁.snd) (hx₂ : x ∈ Set.Icc c₂.fst c₂.snd) : False := by
  have hxeq1 : x = c₁.snd := le_antisymm hx₁.2 (hle.trans hx₂.1)
  have hxeq2 : x = c₂.fst := le_antisymm (hx₁.2.trans hle) hx₂.1
  have hmem₁ := c₁.mem_Icc_of_subset Set.sdiff_subset
  have hmem₂ := c₂.mem_Icc_of_subset Set.sdiff_subset
  have htx_lt : t < x := lt_of_le_of_lt hmem₁.1 (hxeq1 ▸ c₁.lt)
  have hxT_lt : x < T := lt_of_lt_of_le (hxeq2 ▸ c₂.lt) hmem₂.2
  have hxE : x ∈ E := by
    by_contra hxnE
    exact c₁.snd_notMem (hxeq1 ▸ ⟨⟨htx_lt, hxT_lt⟩, hxnE⟩)
  have hxIcc : x ∈ Set.Icc t T := hE hxE
  have hxIoo : x ∈ Set.Ioo t T :=
    ⟨lt_of_le_of_ne hxIcc.1 htx_lt.ne, lt_of_le_of_ne hxIcc.2 hxT_lt.ne⟩
  let r : ℝ := min (c₁.snd - c₁.fst) (c₂.snd - c₂.fst)
  have hr : 0 < r := lt_min c₁.length_pos c₂.length_pos
  obtain ⟨y, ⟨hyIoo, hyE⟩, hyne⟩ := hno x ⟨hxE, hxIoo⟩ r hr
  rcases lt_or_gt_of_ne hyne with hyx | hxy
  · have hy_mem : y ∈ Set.Ioo c₁.fst c₁.snd :=
      ⟨by linarith [hyIoo.1, hxeq1, min_le_left (c₁.snd - c₁.fst) (c₂.snd - c₂.fst)],
        hxeq1 ▸ hyx⟩
    exact (c₁.subset hy_mem).2 hyE
  · have hy_mem : y ∈ Set.Ioo c₂.fst c₂.snd :=
      ⟨hxeq2 ▸ hxy,
        by linarith [hyIoo.2, hxeq2, min_le_right (c₁.snd - c₁.fst) (c₂.snd - c₂.fst)]⟩
    exact (c₂.subset hy_mem).2 hyE

/-- If `E ⊆ Set.Icc t T` has no isolated points in `Set.Ioo t T`, then distinct open interval
components `c₁ ≠ c₂` of `Set.Ioo t T \ E` have disjoint closed intervals
`Set.Icc c₁.fst c₁.snd` and `Set.Icc c₂.fst c₂.snd`. -/
theorem disjoint_Icc_of_no_isolated {E : Set ℝ} {t T : ℝ} (hE : E ⊆ Set.Icc t T)
    (hno : ∀ x ∈ E ∩ Set.Ioo t T, ∀ r > 0, ((Set.Ioo (x - r) (x + r) ∩ E) \ {x}).Nonempty)
    {c₁ c₂ : OpenIntervalComponent (Set.Ioo t T \ E)} (hne : c₁ ≠ c₂) :
    Disjoint (Set.Icc c₁.fst c₁.snd) (Set.Icc c₂.fst c₂.snd) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rcases snd_le_fst_or_snd_le_fst_of_disjoint_Ioo c₁.lt c₂.lt (pairwise_disjoint hne) with
    hle | hle
  · exact not_mem_Icc_inter_Icc_of_snd_le_fst hE hno hle hx₁ hx₂
  · exact not_mem_Icc_inter_Icc_of_snd_le_fst hE hno hle hx₂ hx₁

end OpenIntervalComponent

/-! ### 2. Measure-Theoretic Perfect Kernel -/

/-- The measure-theoretic perfect kernel of `E₀ : Set ℝ`, consisting of all points `x ∈ E₀`
every open neighborhood `(x - r, x + r)` (`r > 0`) of which meets `E₀` in strictly positive
Lebesgue measure. -/
def perfectKernel (E₀ : Set ℝ) : Set ℝ :=
  {x ∈ E₀ | ∀ r > 0, 0 < MeasureTheory.volume (Set.Ioo (x - r) (x + r) ∩ E₀)}

/-- Definitional expansion of `Real.perfectKernel`. -/
theorem perfectKernel_def (E₀ : Set ℝ) :
    perfectKernel E₀ =
      {x ∈ E₀ | ∀ r > 0, 0 < MeasureTheory.volume (Set.Ioo (x - r) (x + r) ∩ E₀)} :=
  rfl

/-- Membership characterization for `Real.perfectKernel`. -/
@[simp, grind =]
theorem mem_perfectKernel_iff {E₀ : Set ℝ} {x : ℝ} :
    x ∈ perfectKernel E₀ ↔
      x ∈ E₀ ∧ ∀ r > 0, 0 < MeasureTheory.volume (Set.Ioo (x - r) (x + r) ∩ E₀) :=
  Iff.rfl

/-- Every point of `Real.perfectKernel E₀` belongs to `E₀`. -/
theorem perfectKernel_subset (E₀ : Set ℝ) : perfectKernel E₀ ⊆ E₀ :=
  fun _ hx ↦ hx.1

/-- Monotonicity of `Real.perfectKernel`. -/
theorem perfectKernel_mono {E₀ E₁ : Set ℝ} (h : E₀ ⊆ E₁) :
    perfectKernel E₀ ⊆ perfectKernel E₁ := by
  intro x hx
  rw [mem_perfectKernel_iff] at hx ⊢
  refine ⟨h hx.1, fun r hr ↦ lt_of_lt_of_le (hx.2 r hr) ?_⟩
  exact MeasureTheory.measure_mono (Set.inter_subset_inter_right _ h)

/-- If `E₀ : Set ℝ` is closed, then `Real.perfectKernel E₀` is closed. -/
theorem isClosed_perfectKernel {E₀ : Set ℝ} (hE₀ : IsClosed E₀) :
    IsClosed (perfectKernel E₀) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  rw [Set.mem_compl_iff, mem_perfectKernel_iff, not_and] at hx
  by_cases hxE : x ∈ E₀
  · have hex := hx hxE
    push Not at hex
    obtain ⟨r, hr, hvol⟩ := hex
    have hvol0 : MeasureTheory.volume (Set.Ioo (x - r) (x + r) ∩ E₀) = 0 :=
      le_antisymm hvol zero_le
    refine Filter.mem_of_superset
      ((isOpen_Ioo (a := x - r) (b := x + r)).mem_nhds ⟨by linarith, by linarith⟩) ?_
    intro y hy hyP
    rw [mem_perfectKernel_iff] at hyP
    let δ : ℝ := min (y - (x - r)) ((x + r) - y)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)
    have hsub : Set.Ioo (y - δ) (y + δ) ∩ E₀ ⊆ Set.Ioo (x - r) (x + r) ∩ E₀ := by
      refine Set.inter_subset_inter_left E₀ fun z hz ↦ ⟨?_, ?_⟩
      · linarith [hz.1, min_le_left (y - (x - r)) ((x + r) - y)]
      · linarith [hz.2, min_le_right (y - (x - r)) ((x + r) - y)]
    have hpos := hyP.2 δ hδ
    have hle : MeasureTheory.volume (Set.Ioo (y - δ) (y + δ) ∩ E₀) ≤ 0 :=
      hvol0 ▸ MeasureTheory.measure_mono hsub
    exact hpos.not_ge hle
  · exact Filter.mem_of_superset (hE₀.isOpen_compl.mem_nhds hxE)
      (Set.compl_subset_compl.mpr (perfectKernel_subset E₀))

/-- If `E₀ : Set ℝ` is compact, then `Real.perfectKernel E₀` is compact. -/
theorem isCompact_perfectKernel {E₀ : Set ℝ} (hE₀ : IsCompact E₀) :
    IsCompact (perfectKernel E₀) :=
  hE₀.of_isClosed_subset (isClosed_perfectKernel hE₀.isClosed) (perfectKernel_subset E₀)

/-- The set `E₀ \ Real.perfectKernel E₀` has Lebesgue measure zero. -/
theorem volume_sdiff_perfectKernel_eq_zero (E₀ : Set ℝ) :
    MeasureTheory.volume (E₀ \ perfectKernel E₀) = 0 := by
  classical
  let S : Set (ℚ × ℚ) :=
    {p : ℚ × ℚ | MeasureTheory.volume (Set.Ioo (p.1 : ℝ) (p.2 : ℝ) ∩ E₀) = 0}
  refine MeasureTheory.measure_mono_null (fun x hx ↦ ?_)
    (MeasureTheory.measure_iUnion_null fun p : S ↦ p.property)
  obtain ⟨hxE, hxP⟩ := hx
  rw [mem_perfectKernel_iff, not_and] at hxP
  have hex := hxP hxE
  push Not at hex
  obtain ⟨r, hr, hvol⟩ := hex
  have hvol0 : MeasureTheory.volume (Set.Ioo (x - r) (x + r) ∩ E₀) = 0 :=
    le_antisymm hvol zero_le
  obtain ⟨q₁, hq₁_lt, hq₁_gt⟩ := exists_rat_btwn (sub_lt_self x hr)
  obtain ⟨q₂, hq₂_lt, hq₂_gt⟩ := exists_rat_btwn (lt_add_of_pos_right x hr)
  have hsub : Set.Ioo (q₁ : ℝ) (q₂ : ℝ) ∩ E₀ ⊆ Set.Ioo (x - r) (x + r) ∩ E₀ :=
    Set.inter_subset_inter_left E₀ fun z hz ↦ ⟨hq₁_lt.trans hz.1, hz.2.trans hq₂_gt⟩
  have hpS : (q₁, q₂) ∈ S := le_antisymm (hvol0 ▸ MeasureTheory.measure_mono hsub) zero_le
  exact Set.mem_iUnion.mpr ⟨⟨(q₁, q₂), hpS⟩, ⟨⟨hq₁_gt, hq₂_lt⟩, hxE⟩⟩

/-- If `E₀ : Set ℝ` has strictly positive Lebesgue measure, then `Real.perfectKernel E₀` is
nonempty. -/
theorem nonempty_perfectKernel_of_volume_pos {E₀ : Set ℝ}
    (hE₀ : 0 < MeasureTheory.volume E₀) : (perfectKernel E₀).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hdiff : E₀ \ perfectKernel E₀ = E₀ := by rw [hempty, Set.sdiff_empty]
  have hzero : MeasureTheory.volume E₀ = 0 := by
    rw [← hdiff]
    exact volume_sdiff_perfectKernel_eq_zero E₀
  exact hE₀.ne' hzero

/-- Every point `x ∈ Real.perfectKernel E₀` is non-isolated in `Real.perfectKernel E₀`. -/
theorem no_isolated_points_perfectKernel (E₀ : Set ℝ) :
    ∀ x ∈ perfectKernel E₀, ∀ r > 0,
      ((Set.Ioo (x - r) (x + r) ∩ perfectKernel E₀) \ {x}).Nonempty := by
  intro x hx r hr
  rw [mem_perfectKernel_iff] at hx
  have hpos := hx.2 r hr
  refine MeasureTheory.nonempty_of_measure_ne_zero (μ := MeasureTheory.volume) fun hzero ↦ ?_
  have hsub : Set.Ioo (x - r) (x + r) ∩ E₀ ⊆
      ((Set.Ioo (x - r) (x + r) ∩ perfectKernel E₀) \ {x}) ∪
        ({x} ∪ (E₀ \ perfectKernel E₀)) := by
    intro y ⟨hyIoo, hyE⟩
    by_cases hyx : y = x
    · exact Or.inr (Or.inl hyx)
    · by_cases hyP : y ∈ perfectKernel E₀
      · exact Or.inl ⟨⟨hyIoo, hyP⟩, hyx⟩
      · exact Or.inr (Or.inr ⟨hyE, hyP⟩)
  have hle : MeasureTheory.volume (Set.Ioo (x - r) (x + r) ∩ E₀) ≤ 0 := by
    calc
      MeasureTheory.volume (Set.Ioo (x - r) (x + r) ∩ E₀)
          ≤ MeasureTheory.volume (((Set.Ioo (x - r) (x + r) ∩ perfectKernel E₀) \ {x}) ∪
              ({x} ∪ (E₀ \ perfectKernel E₀))) := MeasureTheory.measure_mono hsub
      _ ≤ MeasureTheory.volume ((Set.Ioo (x - r) (x + r) ∩ perfectKernel E₀) \ {x}) +
            MeasureTheory.volume ({x} ∪ (E₀ \ perfectKernel E₀)) :=
          MeasureTheory.measure_union_le _ _
      _ ≤ MeasureTheory.volume ({x} ∪ (E₀ \ perfectKernel E₀)) := by
          rw [hzero, zero_add]
      _ ≤ MeasureTheory.volume ({x} : Set ℝ) +
            MeasureTheory.volume (E₀ \ perfectKernel E₀) :=
          MeasureTheory.measure_union_le _ _
      _ = 0 := by
          rw [Real.volume_singleton, volume_sdiff_perfectKernel_eq_zero, add_zero]
  exact hpos.not_ge hle

end Real

/-! ### 3. Interval-Integral Agreement Across Complementary Components -/

namespace MeasureTheory

/-- If `E ⊆ Set.Icc t T` is closed with `t ∈ E` and `T ∈ E`, `g₁, g₂ : ℝ → ℝ` are integrable on
`Set.Icc t T` with respect to `volume`, `g₁ = g₂` on `E`, and `g₁` and `g₂` have equal interval
integrals over every open interval component of `Set.Ioo t T \ E`, then
`∫ s in t..x, g₁ s = ∫ s in t..x, g₂ s` for every `x ∈ E`. -/
theorem intervalIntegral_eq_of_eqOn_of_component_eq {E : Set ℝ} {t T : ℝ}
    (hE_sub : E ⊆ Set.Icc t T) (hE_closed : IsClosed E) (htE : t ∈ E) (hTE : T ∈ E)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : IntegrableOn g₁ (Set.Icc t T)) (hg₂ : IntegrableOn g₂ (Set.Icc t T))
    (hEq : Set.EqOn g₁ g₂ E)
    (hcomp : ∀ c : Real.OpenIntervalComponent (Set.Ioo t T \ E),
      ∫ x in c.fst..c.snd, g₁ x = ∫ x in c.fst..c.snd, g₂ x) :
    ∀ x ∈ E, ∫ s in t..x, g₁ s = ∫ s in t..x, g₂ s := by
  intro x hxE
  have hxIcc : x ∈ Set.Icc t T := hE_sub hxE
  rcases hxIcc.1.eq_or_lt with rfl | htx
  · simp only [intervalIntegral.integral_same]
  let A : Set ℝ := Set.Ioo t T \ E
  have hA_open : IsOpen A := isOpen_Ioo.sdiff hE_closed
  have hA_union : (⋃ c : Real.OpenIntervalComponent A, Set.Ioo c.fst c.snd) = A :=
    Real.OpenIntervalComponent.iUnion_eq hA_open Set.sdiff_subset
  let ι := Option {c : Real.OpenIntervalComponent A // c.snd ≤ x}
  let S : ι → Set ℝ := fun
    | none => Set.Icc t x ∩ E
    | some c => Set.Ioo c.val.fst c.val.snd
  have hS_meas : ∀ i : ι, MeasurableSet (S i) := by
    rintro (_ | c)
    · exact measurableSet_Icc.inter hE_closed.measurableSet
    · exact measurableSet_Ioo
  have hS_disj : Pairwise (Disjoint on S) := by
    rintro (_ | c₁) (_ | c₂) hne
    · exact False.elim (hne rfl)
    · exact Set.disjoint_left.mpr fun _ hs₁ hs₂ ↦ (c₂.val.subset hs₂).2 hs₁.2
    · exact Set.disjoint_left.mpr fun _ hs₁ hs₂ ↦ (c₁.val.subset hs₁).2 hs₂.2
    · exact Real.OpenIntervalComponent.pairwise_disjoint
        (fun h ↦ hne (congrArg some (Subtype.ext h)))
  have hS_union : (⋃ i : ι, S i) = Set.Icc t x := by
    refine Set.Subset.antisymm (Set.iUnion_subset ?_) fun s hs ↦ ?_
    · rintro (_ | c)
      · exact Set.inter_subset_left
      · have hmem := c.val.mem_Icc_of_subset Set.sdiff_subset
        exact fun _ hs ↦ ⟨hmem.1.trans hs.1.le, (hs.2.trans_le c.property).le⟩
    · by_cases hsE : s ∈ E
      · exact Set.mem_iUnion.mpr ⟨none, hs, hsE⟩
      · have hts : t < s := lt_of_le_of_ne hs.1 (fun h ↦ hsE (h ▸ htE))
        have hsT : s < T := lt_of_le_of_ne (hs.2.trans hxIcc.2) (fun h ↦ hsE (h ▸ hTE))
        have hsA : s ∈ A := ⟨⟨hts, hsT⟩, hsE⟩
        rw [← hA_union, Set.mem_iUnion] at hsA
        obtain ⟨c, hsc⟩ := hsA
        have hcx : c.snd ≤ x := by
          by_contra! hxc
          have hfx : x ≤ c.fst := by
            by_contra! hcfx
            exact (c.subset ⟨hcfx, hxc⟩).2 hxE
          linarith [hsc.1, hs.2]
        exact Set.mem_iUnion.mpr ⟨some ⟨c, hcx⟩, hsc⟩
  have hIcc_sub : Set.Icc t x ⊆ Set.Icc t T := fun _ hs ↦ ⟨hs.1, hs.2.trans hxIcc.2⟩
  have hg₁_union : IntegrableOn g₁ (⋃ i : ι, S i) := hS_union ▸ hg₁.mono_set hIcc_sub
  have hg₂_union : IntegrableOn g₂ (⋃ i : ι, S i) := hS_union ▸ hg₂.mono_set hIcc_sub
  have hterm : ∀ i : ι, ∫ s in S i, g₁ s = ∫ s in S i, g₂ s := by
    rintro (_ | c)
    · exact setIntegral_congr_fun (hS_meas none) (hEq.mono Set.inter_subset_right)
    · have h1 : ∫ s in Set.Ioo c.val.fst c.val.snd, g₁ s = ∫ s in c.val.fst..c.val.snd, g₁ s := by
        rw [intervalIntegral.integral_of_le c.val.lt.le]
        exact setIntegral_congr_set Ioo_ae_eq_Ioc
      have h2 : ∫ s in Set.Ioo c.val.fst c.val.snd, g₂ s = ∫ s in c.val.fst..c.val.snd, g₂ s := by
        rw [intervalIntegral.integral_of_le c.val.lt.le]
        exact setIntegral_congr_set Ioo_ae_eq_Ioc
      exact h1.trans ((hcomp c.val).trans h2.symm)
  have hint₁ : ∫ s in t..x, g₁ s = ∫ s in Set.Icc t x, g₁ s := by
    rw [intervalIntegral.integral_of_le htx.le]
    exact setIntegral_congr_set Ioc_ae_eq_Icc
  have hint₂ : ∫ s in t..x, g₂ s = ∫ s in Set.Icc t x, g₂ s := by
    rw [intervalIntegral.integral_of_le htx.le]
    exact setIntegral_congr_set Ioc_ae_eq_Icc
  rw [hint₁, hint₂, ← hS_union, integral_iUnion hS_meas hS_disj hg₁_union,
    integral_iUnion hS_meas hS_disj hg₂_union]
  simp_rw [hterm]

end MeasureTheory
