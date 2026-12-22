module

public import PaperLib.MeasureTheory.Geometric.MetricDensity
public import PaperLib.MeasureTheory.Geometric.PurelyUnrectifiable

import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Covering.HausdorffDensity

/-!
# One-Lipschitz Map Space, Hausdorff Content, and Radial Contraction

This module provides the metric-analytic infrastructure for `1`-Lipschitz maps, Hausdorff content,
Baire category reductions, and radial ball contractions:

1. **Complete metric space `OneLipschitzMap`**: the space `OneLipschitzMap X V` of `1`-Lipschitz
   maps equipped with the truncated uniform metric `dist f g = ⨆ x : X, min 1 (dist (f x) (g x))`,
   establishing `MetricSpace`, `CompleteSpace`, and hence `BaireSpace`.
2. **Hausdorff content, finite open-cover openness, and Baire reduction**: `hausdorffContent`,
   monotonicity, finite/countable subadditivity, Lipschitz scaling, the `Finset` open-cover
   characterization `hausdorffContent_lt_iff_exists_finset_open_cover`, openness of
   `{f | hausdorffContent d (f '' K) < c}` for compact `K`, and inner-regularity reduction from
   finite-`μH[n]` sets in complete spaces to compact subsets preserving `PurelyUnrectifiable` and
   a.e. positive `lowerBallDensity`.
3. **Global radial contraction `Φ_R` and `s₀`-band gluing**: explicit nearest-point projection
   `closedBallProj` onto `closedBall c₀ R` in a real inner product space, firm nonexpansiveness,
   global `1`-Lipschitzness and local `(1 - δ)`-contraction of `radialBallContraction c₀ R δ`,
   outside-the-ball contraction gap, and `1`-Lipschitz `s₀`-band gluing via `Set.piecewise`.

## Main declarations

- `OneLipschitzMap`, `OneLipschitzMap.instMetricSpace`, `OneLipschitzMap.instCompleteSpace`.
- `MeasureTheory.hausdorffContent`,
  `MeasureTheory.hausdorffContent_lt_iff_exists_finset_open_cover`,
  `MeasureTheory.isOpen_setOf_hausdorffContent_image_lt`.
- `MeasureTheory.exists_isCompact_subset_toMeasurable_hausdorffMeasure`,
  `MeasureTheory.purelyUnrectifiable_toMeasurable_of_ne_top`,
  `MeasureTheory.ae_lowerBallDensity_restrict_pos_of_subset_toMeasurable`.
- `MeasureTheory.closedBallProj`, `MeasureTheory.radialBallContraction`,
  `MeasureTheory.lipschitzWith_radialBallContraction`,
  `MeasureTheory.lipschitzOnWith_radialBallContraction`,
  `MeasureTheory.norm_radialBallContraction_sub_le`,
  `MeasureTheory.norm_radialBallContraction_sub_le_of_not_mem_closedBall`,
  `MeasureTheory.lipschitzOnWith_piecewise_radialBallContraction`.

## References

* David Bate, *Characterising rectifiable metric spaces using tangent spaces*, arXiv:2109.12371
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### Part 1: `OneLipschitzMap` Space -/

/-- A bundled `1`-Lipschitz mapping between pseudometric spaces. -/
@[ext]
structure OneLipschitzMap (X V : Type*) [PseudoMetricSpace X] [PseudoMetricSpace V] where
  /-- The underlying `1`-Lipschitz function. -/
  toFun : X → V
  /-- Proof that `toFun` is `1`-Lipschitz. -/
  lipschitzWith : LipschitzWith 1 toFun

namespace OneLipschitzMap

section Basic

variable {X V : Type*} [PseudoMetricSpace X] [PseudoMetricSpace V]

instance instFunLike : FunLike (OneLipschitzMap X V) X V where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

instance instContinuousMapClass : ContinuousMapClass (OneLipschitzMap X V) X V where
  map_continuous f := f.lipschitzWith.continuous

@[simp]
theorem toFun_eq_coe {f : OneLipschitzMap X V} : f.toFun = f := rfl

theorem coe_mk (f : X → V) (hf : LipschitzWith 1 f) : ⇑(OneLipschitzMap.mk f hf) = f := rfl

@[simp, grind =]
theorem mk_apply (f : X → V) (hf : LipschitzWith 1 f) (x : X) :
    OneLipschitzMap.mk f hf x = f x := rfl

/-- Pointwise `1`-Lipschitz distance bound. -/
protected theorem dist_le (f : OneLipschitzMap X V) (x y : X) : dist (f x) (f y) ≤ dist x y := by
  simpa using f.lipschitzWith.dist_le_mul x y

/-- Pointwise `1`-Lipschitz extended-distance bound. -/
protected theorem edist_le (f : OneLipschitzMap X V) (x y : X) :
    edist (f x) (f y) ≤ edist x y := by
  simpa using f.lipschitzWith x y

/-- Identity `1`-Lipschitz map. -/
def id : OneLipschitzMap X X where
  toFun x := x
  lipschitzWith := LipschitzWith.id

@[simp, grind =]
theorem id_apply (x : X) : (OneLipschitzMap.id (X := X)) x = x := rfl

/-- Constant `1`-Lipschitz map. -/
def const (c : V) : OneLipschitzMap X V where
  toFun _ := c
  lipschitzWith := (LipschitzWith.const c).weaken (by simp)

@[simp, grind =]
theorem const_apply (c : V) (x : X) : (const (X := X) c) x = c := rfl

/-- Composition of `1`-Lipschitz maps. -/
def comp {W : Type*} [PseudoMetricSpace W]
    (g : OneLipschitzMap V W) (f : OneLipschitzMap X V) : OneLipschitzMap X W where
  toFun x := g (f x)
  lipschitzWith := by simpa [Function.comp_def] using g.lipschitzWith.comp f.lipschitzWith

@[simp, grind =]
theorem comp_apply {W : Type*} [PseudoMetricSpace W]
    (g : OneLipschitzMap V W) (f : OneLipschitzMap X V) (x : X) :
    (g.comp f) x = g (f x) := rfl

end Basic

section PseudoMetric

variable {X V : Type*} [PseudoMetricSpace X] [PseudoMetricSpace V]

private lemma bddAbove_min_dist (f g : OneLipschitzMap X V) :
    BddAbove (Set.range fun x : X ↦ min 1 (dist (f x) (g x))) :=
  ⟨1, forall_mem_range.mpr fun _ ↦ min_le_left _ _⟩

private lemma min_one_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by
  rcases le_total 1 a with ha1 | ha1
  · exact (min_le_left _ _).trans
      ((min_eq_left ha1).symm ▸ le_add_of_nonneg_right (le_min zero_le_one hb))
  · rcases le_total 1 b with hb1 | hb1
    · exact (min_le_left _ _).trans
        ((min_eq_left hb1).symm ▸ le_add_of_nonneg_left (le_min zero_le_one ha))
    · rw [min_eq_right ha1, min_eq_right hb1]; exact min_le_right _ _

/-- Truncated uniform pseudometric structure on `OneLipschitzMap X V`:
`dist f g = ⨆ x : X, min 1 (dist (f x) (g x))`. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (OneLipschitzMap X V) where
  dist f g := ⨆ x : X, min 1 (dist (f x) (g x))
  dist_self f := by
    simp only [dist_self, min_eq_right zero_le_one]
    rcases isEmpty_or_nonempty X with _ | _ <;> simp [ciSup_const]
  dist_comm f g := by simp_rw [dist_comm (f _) (g _)]
  dist_triangle f g h := by
    rcases isEmpty_or_nonempty X with _ | _
    · simp
    · refine ciSup_le fun x ↦ ?_
      have htri := (min_le_min_left 1 (dist_triangle (f x) (g x) (h x))).trans
        (min_one_add_le (dist (f x) (g x)) (dist (g x) (h x)) dist_nonneg dist_nonneg)
      exact htri.trans (add_le_add (le_ciSup (bddAbove_min_dist f g) x)
        (le_ciSup (bddAbove_min_dist g h) x))

/-- Definitional formula for the truncated uniform metric on `OneLipschitzMap X V`. -/
theorem dist_def (f g : OneLipschitzMap X V) :
    dist f g = ⨆ x : X, min 1 (dist (f x) (g x)) := rfl

/-- The truncated uniform distance never exceeds `1`. -/
theorem dist_le_one (f g : OneLipschitzMap X V) : dist f g ≤ 1 := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp [dist_def]
  · exact ciSup_le fun _ ↦ min_le_left _ _

/-- Pointwise truncated distance is bounded by `dist f g`. -/
theorem min_one_dist_apply_le_dist (f g : OneLipschitzMap X V) (x : X) :
    min 1 (dist (f x) (g x)) ≤ dist f g := le_ciSup (bddAbove_min_dist f g) x

/-- If `dist f g < r` with `r ≤ 1`, then `dist (f x) (g x) < r` for every `x`. -/
theorem dist_apply_lt_of_dist_lt {f g : OneLipschitzMap X V} {r : ℝ} (hr : r ≤ 1)
    (h : dist f g < r) (x : X) : dist (f x) (g x) < r := by
  rcases min_lt_iff.mp ((min_one_dist_apply_le_dist f g x).trans_lt h) with h1 | hx
  · linarith
  · exact hx

/-- If `dist f g < 1`, then `dist (f x) (g x) ≤ dist f g` for every `x`. -/
theorem dist_apply_le_of_dist_lt_one {f g : OneLipschitzMap X V} (h : dist f g < 1) (x : X) :
    dist (f x) (g x) ≤ dist f g := by
  have hmin := min_one_dist_apply_le_dist f g x
  rwa [min_eq_right (dist_apply_lt_of_dist_lt le_rfl h x).le] at hmin

/-- A uniform pointwise bound `≤ C` (with `0 ≤ C`) implies `dist f g ≤ C`. -/
theorem dist_le_of_forall_dist_le {f g : OneLipschitzMap X V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : X, dist (f x) (g x) ≤ C) : dist f g ≤ C := by
  rcases isEmpty_or_nonempty X with _ | _
  · simpa [dist_def] using hC
  · exact ciSup_le fun x ↦ (min_le_right 1 _).trans (h x)

/-- A strict uniform pointwise bound `< ε` (with `0 < ε`) implies `dist f g < ε` whenever `X`
is nonempty, or even on any `X` (since `dist f g = 0 < ε` when `X` is empty). -/
theorem dist_lt_of_forall_dist_le {f g : OneLipschitzMap X V} {C ε : ℝ} (hC : 0 ≤ C)
    (hCε : C < ε) (h : ∀ x : X, dist (f x) (g x) ≤ C) : dist f g < ε :=
  (dist_le_of_forall_dist_le hC h).trans_lt hCε

end PseudoMetric

section Metric

variable {X V : Type*} [PseudoMetricSpace X] [MetricSpace V]

/-- Metric space structure on `OneLipschitzMap X V` when `V` is a metric space. -/
noncomputable instance instMetricSpace : MetricSpace (OneLipschitzMap X V) where
  eq_of_dist_eq_zero {f g} hfg := by
    ext x
    have hlt := dist_apply_lt_of_dist_lt le_rfl (hfg ▸ zero_lt_one) x
    have hle := min_one_dist_apply_le_dist f g x
    rw [min_eq_right hlt.le, hfg] at hle
    exact eq_of_dist_eq_zero (le_antisymm hle dist_nonneg)

/-- Completeness of `OneLipschitzMap X V` when `V` is a complete metric space (which also
automatically supplies `BaireSpace (OneLipschitzMap X V)`). -/
instance instCompleteSpace [CompleteSpace V] : CompleteSpace (OneLipschitzMap X V) :=
  complete_of_cauchySeq_tendsto fun u hu ↦ by
    have h_cau : ∀ x : X, CauchySeq fun n ↦ u n x := fun x ↦
      Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (min (1 / 2) ε) (lt_min (by norm_num) hε)
        exact ⟨N, fun m hm n hn ↦
          (dist_apply_lt_of_dist_lt ((min_le_left _ _).trans (by norm_num))
            (hN m hm n hn) x).trans_le (min_le_right _ _)⟩
    choose F hF using fun x ↦ cauchySeq_tendsto_of_complete (h_cau x)
    have hF_lip : LipschitzWith 1 F := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul]
      exact le_of_tendsto' ((hF x).dist (hF y)) fun n ↦ (u n).dist_le x y
    refine ⟨⟨F, hF_lip⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    let δ : ℝ := min (1 / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu δ hδ_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpt : ∀ x : X, dist (u n x) (F x) ≤ δ := fun x ↦ le_of_tendsto
      (tendsto_const_nhds.dist (hF x)) (eventually_atTop.mpr ⟨N, fun m hm ↦
        (dist_apply_lt_of_dist_lt ((min_le_left _ _).trans (by norm_num)) (hN n hn m hm) x).le⟩)
    exact (dist_le_of_forall_dist_le hδ_pos.le hpt).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hε))

end Metric

end OneLipschitzMap

namespace MeasureTheory

/-! ### Part 2: Hausdorff Content, Openness on Compacta, and Baire Reduction -/

section HausdorffContent

/-- The `d`-dimensional Hausdorff content $\mathcal{H}^d_\infty(S)$ of a subset `S` of an
extended metric space: the infimum of `∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d` over all
countable covers `S ⊆ ⋃ n, t n`. -/
noncomputable def hausdorffContent {Y : Type*} [EMetricSpace Y] (d : ℝ) (S : Set Y) :
    ℝ≥0∞ :=
  ⨅ (t : ℕ → Set Y) (_ : S ⊆ ⋃ n, t n), ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d

/-- Definitional unfolding of `MeasureTheory.hausdorffContent`. -/
theorem hausdorffContent_def {Y : Type*} [EMetricSpace Y] (d : ℝ) (S : Set Y) :
    hausdorffContent d S = ⨅ (t : ℕ → Set Y) (_ : S ⊆ ⋃ n, t n),
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d := rfl

/-- The empty set has zero `d`-dimensional Hausdorff content. -/
@[simp]
theorem hausdorffContent_empty {Y : Type*} [EMetricSpace Y] (d : ℝ) :
    hausdorffContent d (∅ : Set Y) = 0 :=
  nonpos_iff_eq_zero.mp <| iInf₂_le_of_le (fun _ ↦ (∅ : Set Y)) (by simp) (by simp)

/-- Monotonicity of `hausdorffContent` under set inclusion. -/
theorem hausdorffContent_mono {Y : Type*} [EMetricSpace Y] (d : ℝ) {S T : Set Y}
    (hST : S ⊆ T) : hausdorffContent d S ≤ hausdorffContent d T :=
  le_iInf₂ fun t ht ↦ iInf₂_le t (hST.trans ht)

/-- Upper bound on `hausdorffContent` from any finite cover. -/
theorem hausdorffContent_le_sum_finset {Y ι : Type*} [EMetricSpace Y] (d : ℝ) {S : Set Y}
    {I : Finset ι} {U : ι → Set Y} (hcov : S ⊆ ⋃ i ∈ I, U i) :
    hausdorffContent d S ≤ ∑ i ∈ I, ⨆ _ : (U i).Nonempty, ediam (U i) ^ d := by
  classical
  let e : Fin I.card ≃ I := I.equivFin.symm
  let t : ℕ → Set Y := fun n ↦ if hn : n < I.card then U (e ⟨n, hn⟩).val else ∅
  have ht_cov : S ⊆ ⋃ n, t n := hcov.trans <| iUnion₂_subset fun i hi ↦
    subset_iUnion_of_subset (I.equivFin ⟨i, hi⟩).val (by simp [t, e])
  refine (iInf₂_le t ht_cov).trans_eq ?_
  rw [tsum_eq_sum (s := Finset.range I.card) fun n hn ↦ by
    have hnot : ¬ n < I.card := by simpa [Finset.mem_range] using hn
    simp [t, hnot]]
  have hsum : ∑ n ∈ Finset.range I.card, (⨆ _ : (t n).Nonempty, ediam (t n) ^ d) =
      ∑ k : Fin I.card, ⨆ _ : (U (e k).val).Nonempty, ediam (U (e k).val) ^ d :=
    (Finset.sum_bij (fun k _ ↦ k.val) (fun k _ ↦ Finset.mem_range.mpr k.isLt)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun n hn ↦ ⟨⟨n, Finset.mem_range.mp hn⟩, Finset.mem_univ _, rfl⟩)
      (fun k _ ↦ by simp [t, k.isLt])).symm
  rw [hsum, Fintype.sum_equiv e _ (fun i ↦ ⨆ _ : (U i.val).Nonempty, ediam (U i.val) ^ d)
    (fun _ ↦ rfl), Finset.univ_eq_attach,
    Finset.sum_attach I (fun i ↦ ⨆ _ : (U i).Nonempty, ediam (U i) ^ d)]

/-- Upper bound on `hausdorffContent` from any countable cover. -/
theorem hausdorffContent_le_tsum_of_countable {Y ι : Type*} [EMetricSpace Y] [Countable ι]
    (d : ℝ) {S : Set Y} {U : ι → Set Y} (hcov : S ⊆ ⋃ i, U i) :
    hausdorffContent d S ≤ ∑' i, ⨆ _ : (U i).Nonempty, ediam (U i) ^ d := by
  classical
  let enc : Encodable ι := Encodable.ofCountable ι
  let t : ℕ → Set Y := fun n ↦ if h : ∃ i : ι, enc.encode i = n then U h.choose else ∅
  have ht_eq : ∀ i : ι, t (enc.encode i) = U i := fun i ↦ by
    have hex : ∃ j : ι, enc.encode j = enc.encode i := ⟨i, rfl⟩
    simp only [t, dite_eq_left hex, enc.encode_injective hex.choose_spec]
  have ht_cov : S ⊆ ⋃ n, t n := hcov.trans (iUnion_subset fun i ↦
    subset_iUnion_of_subset (enc.encode i) (ht_eq i).symm.subset)
  refine (iInf₂_le t ht_cov).trans ?_
  let g : ι → ℝ≥0∞ := fun i ↦ ⨆ _ : (U i).Nonempty, ediam (U i) ^ d
  let f : ℕ → ℝ≥0∞ := fun n ↦ ⨆ _ : (t n).Nonempty, ediam (t n) ^ d
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let s' : Finset ι := s.preimage enc.encode fun _ _ _ _ h ↦ enc.encode_injective h
  have hsum_le : ∑ n ∈ s, f n ≤ ∑ i ∈ s', g i := by
    have hsplit : ∑ n ∈ s, f n =
        ∑ n ∈ s.filter (fun n ↦ n ∈ Set.range enc.encode), f n := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun n ↦ n ∈ Set.range enc.encode)]
      have h0 : ∑ n ∈ s.filter (fun n ↦ n ∉ Set.range enc.encode), f n = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          have hnot : ¬ ∃ i : ι, enc.encode i = n := (Finset.mem_filter.mp hn).2
          simp [f, t, hnot]
      rw [h0, add_zero]
    rw [hsplit]
    refine le_of_eq ?_
    refine (Finset.sum_bij (fun i _ ↦ enc.encode i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hi, i, rfl⟩)
      (fun _ _ _ _ h ↦ enc.encode_injective h)
      (fun n hn ↦ by
        obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp hn).2
        exact ⟨i, Finset.mem_preimage.mpr (Finset.mem_filter.mp hn).1, rfl⟩)
      (fun i _ ↦ by simp [f, g, ht_eq i])).symm
  exact hsum_le.trans (sum_le_tsum s')

/-- Hausdorff content is always bounded above by Hausdorff measure. -/
theorem hausdorffContent_le_hausdorffMeasure {Y : Type*} [EMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (d : ℝ) (S : Set Y) :
    hausdorffContent d S ≤ μH[d] S := by
  rw [Measure.hausdorffMeasure_apply]
  refine le_trans ?_ (le_iSup₂ (1 : ℝ≥0∞) zero_lt_one)
  exact le_iInf₂ fun t ht ↦ le_iInf fun _ ↦ iInf₂_le t ht

/-- Finite subadditivity of `hausdorffContent`. -/
theorem hausdorffContent_union_le {Y : Type*} [EMetricSpace Y] (d : ℝ) (S T : Set Y) :
    hausdorffContent d (S ∪ T) ≤ hausdorffContent d S + hausdorffContent d T := by
  have hcover (t₁ t₂ : ℕ → Set Y) (ht₁ : S ⊆ ⋃ n, t₁ n)
      (ht₂ : T ⊆ ⋃ n, t₂ n) :
      hausdorffContent d (S ∪ T) ≤ (∑' n, ⨆ _ : (t₁ n).Nonempty, ediam (t₁ n) ^ d) +
        (∑' n, ⨆ _ : (t₂ n).Nonempty, ediam (t₂ n) ^ d) := by
    let t : ℕ → Set Y := fun n ↦ if Even n then t₁ (n / 2) else t₂ (n / 2)
    have hST : S ∪ T ⊆ ⋃ n, t n := union_subset
      (ht₁.trans <| iUnion_subset fun k ↦ subset_iUnion_of_subset (2 * k) <| by simp [t])
      (ht₂.trans <| iUnion_subset fun k ↦ subset_iUnion_of_subset (2 * k + 1) <| by
        have hodd : ¬ Even (2 * k + 1) := by simp
        simp [t, hodd, show (2 * k + 1) / 2 = k by omega])
    refine (iInf₂_le t hST).trans_eq ?_
    let g : ℕ → ℝ≥0∞ := fun n ↦ ⨆ _ : (t n).Nonempty, ediam (t n) ^ d
    rw [← tsum_even_add_odd (f := g) CompleteLattice.summable CompleteLattice.summable]
    congr 1
    · exact tsum_congr fun k ↦ by simp [g, t]
    · exact tsum_congr fun k ↦ by
        have hodd : ¬ Even (2 * k + 1) := by simp
        simp [g, t, hodd, show (2 * k + 1) / 2 = k by omega]
  nth_rw 2 [hausdorffContent_def]
  rw [ENNReal.iInf_add]
  refine le_iInf fun t₁ ↦ ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun ht₁ ↦ ?_
  nth_rw 2 [hausdorffContent_def]
  rw [ENNReal.add_iInf]
  refine le_iInf fun t₂ ↦ ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun ht₂ ↦ hcover t₁ t₂ ht₁ ht₂

/-- Lipschitz scaling of `hausdorffContent`. -/
theorem hausdorffContent_image_le {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} {S : Set X} (hf : LipschitzOnWith K f S) {d : ℝ} (hd : 0 ≤ d) :
    hausdorffContent d (f '' S) ≤ (K : ℝ≥0∞) ^ d * hausdorffContent d S := by
  rcases eq_or_ne K 0 with rfl | hK0
  · rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · have himg : f '' S = {f x₀} := by
        ext y; refine ⟨?_, fun hy ↦ ⟨x₀, hx₀, hy.symm⟩⟩
        rintro ⟨x, hx, rfl⟩
        exact edist_eq_zero.mp (nonpos_iff_eq_zero.mp (by simpa using hf hx hx₀))
      have hle1 : hausdorffContent d (f '' S) ≤ ⨆ _ : ({f x₀} : Set Y).Nonempty,
          ediam ({f x₀} : Set Y) ^ d := by
        rw [himg]; simpa using hausdorffContent_le_sum_finset d (I := ({0} : Finset ℕ))
          (U := fun _ ↦ {f x₀}) (by simp)
      simp only [singleton_nonempty, iSup_pos, ediam_singleton] at hle1
      rcases eq_or_lt_of_le hd with rfl | hd_pos
      · simp only [ENNReal.coe_zero, ENNReal.rpow_zero, one_mul] at hle1 ⊢
        refine hle1.trans (le_iInf₂ fun t ht ↦ ?_)
        obtain ⟨n, hn⟩ := mem_iUnion.mp (ht hx₀)
        exact le_trans (by rw [iSup_pos ⟨x₀, hn⟩, ENNReal.rpow_zero])
          (le_tsum (fun m ↦ ⨆ _ : (t m).Nonempty, ediam (t m) ^ (0 : ℝ)) n)
      · simpa [ENNReal.zero_rpow_of_pos hd_pos] using hle1
  · have hK_top : (K : ℝ≥0∞) ^ d ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hd ENNReal.coe_ne_top
    have hK_zero : (K : ℝ≥0∞) ^ d ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)) ENNReal.coe_ne_top).ne'
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hK_zero) (Or.inl hK_top),
      hausdorffContent_def]
    refine le_iInf₂ fun t ht ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hK_zero) (Or.inl hK_top), mul_comm]
    refine (iInf₂_le (fun n ↦ f '' (t n ∩ S)) ?_).trans ?_
    · rintro y ⟨x, hx, rfl⟩; obtain ⟨n, hn⟩ := mem_iUnion.mp (ht hx)
      exact mem_iUnion.mpr ⟨n, x, ⟨hn, hx⟩, rfl⟩
    · rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n ↦ iSup_le fun ⟨_, x, ⟨hxn, _⟩, _⟩ ↦ ?_
      rw [iSup_pos ⟨x, hxn⟩]
      have hdiam : ediam (f '' (t n ∩ S)) ≤ K * ediam (t n) :=
        ediam_le fun _ ⟨a, ha, hae⟩ _ ⟨b, hb, hbe⟩ ↦ hae ▸ hbe ▸ (hf ha.2 hb.2).trans
          (mul_le_mul_of_nonneg_left (edist_le_ediam_of_mem ha.1 hb.1) bot_le)
      exact (ENNReal.rpow_le_rpow hdiam hd).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hd)

private lemma exists_thickening_rpow_le_add {Y : Type*} [MetricSpace Y]
    {d : ℝ} (hd : 0 ≤ d) {A : Set Y} (hfin : (⨆ _ : A.Nonempty, ediam A ^ d) ≠ ⊤)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      (⨆ _ : (thickening δ A).Nonempty, ediam (thickening δ A) ^ d) ≤
        (⨆ _ : A.Nonempty, ediam A ^ d) + ε := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨1, one_pos, by simp⟩
  · simp only [hAne, iSup_pos] at hfin ⊢
    rcases eq_or_lt_of_le hd with rfl | hd_pos
    · exact ⟨1, one_pos, iSup_le fun _ ↦ by simp⟩
    · have hdiam_ne_top : ediam A ≠ ⊤ := fun htop ↦
        hfin (by rw [htop, ENNReal.top_rpow_of_pos hd_pos])
      obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp
        (Real.continuous_rpow_const hd).continuousAt (ε : ℝ) (NNReal.coe_pos.mpr hε)
      refine ⟨η / 4, by linarith, iSup_le fun _ ↦ ?_⟩
      let δnn : ℝ≥0 := ⟨η / 4, by linarith⟩
      have hle_ediam : ediam (thickening (η / 4) A) ≤
          ENNReal.ofReal ((ediam A).toReal + 2 * (η / 4)) := by
        refine (ediam_thickening_le (ε := δnn) (s := A)).trans_eq ?_
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_toReal hdiam_ne_top, ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat, ← ENNReal.ofReal_coe_nnreal (p := δnn)]
        rfl
      have hrpow_lt : ((ediam A).toReal + 2 * (η / 4)) ^ d ≤ (ediam A).toReal ^ d + ε := by
        have := hη (show dist ((ediam A).toReal + 2 * (η / 4)) (ediam A).toReal < η by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]; linarith)
        rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
      calc ediam (thickening (η / 4) A) ^ d
          ≤ (ENNReal.ofReal ((ediam A).toReal + 2 * (η / 4))) ^ d :=
            ENNReal.rpow_le_rpow hle_ediam hd
        _ = ENNReal.ofReal (((ediam A).toReal + 2 * (η / 4)) ^ d) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hd]
        _ ≤ ENNReal.ofReal ((ediam A).toReal ^ d + ε) := ENNReal.ofReal_le_ofReal hrpow_lt
        _ = ediam A ^ d + ε := by
            rw [ENNReal.ofReal_add (Real.rpow_nonneg ENNReal.toReal_nonneg d)
              (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hd,
              ENNReal.ofReal_toReal hdiam_ne_top]

/-- For a compact set `K` in a metric space and `0 ≤ d`, `hausdorffContent d K < c` if and only if
`K` admits a finite open cover whose `d`-dimensional diameter sum is strictly less than `c`. -/
theorem hausdorffContent_lt_iff_exists_finset_open_cover {Y : Type*} [MetricSpace Y]
    {K : Set Y} (hK : IsCompact K) {d : ℝ} (hd : 0 ≤ d) {c : ℝ≥0∞} :
    hausdorffContent d K < c ↔
      ∃ I : Finset (Set Y), (∀ U ∈ I, IsOpen U) ∧ K ⊆ ⋃ U ∈ I, U ∧
        ∑ U ∈ I, ⨆ _ : U.Nonempty, ediam U ^ d < c := by
  classical
  refine ⟨fun hlt ↦ ?_, fun ⟨I, _, hcov, hsum⟩ ↦
    (hausdorffContent_le_sum_finset d hcov).trans_lt hsum⟩
  rw [hausdorffContent_def] at hlt
  simp only [iInf_lt_iff, exists_prop] at hlt
  obtain ⟨t, hcov, htsum⟩ := hlt
  let S : ℝ≥0∞ := ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d
  obtain ⟨b, hb1, hb2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (htsum : S < c)
  obtain ⟨ε₀, hε₀_pos, hε₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (by simpa using tsub_pos_of_lt hb1 : 0 < (b : ℝ≥0∞) - S)
  obtain ⟨ε', hε'_pos, hε'_sum⟩ := ENNReal.exists_pos_sum_of_countable
    (ENNReal.coe_ne_zero.mpr (ENNReal.coe_pos.mp hε₀_pos).ne') ℕ
  have hterm_fin : ∀ n, (⨆ _ : (t n).Nonempty, ediam (t n) ^ d) ≠ ⊤ := fun n ↦
    ne_top_of_le_ne_top (hb1.trans_le le_top).ne_top
      (le_tsum (fun m ↦ ⨆ _ : (t m).Nonempty, ediam (t m) ^ d) n)
  choose δ hδ_pos hδ_bound using
    fun n ↦ exists_thickening_rpow_le_add hd (hterm_fin n) (hε'_pos n)
  let U : ℕ → Set Y := fun n ↦ thickening (δ n) (t n)
  obtain ⟨J, hJ_cov⟩ := hK.elim_finite_subcover U (fun _ ↦ isOpen_thickening)
    (hcov.trans (iUnion_mono fun n ↦ self_subset_thickening (hδ_pos n) (t n)))
  refine ⟨J.image U,
    fun V hV ↦ by obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hV; exact isOpen_thickening,
    hJ_cov.trans (iUnion₂_subset fun n hn ↦ subset_biUnion_of_mem (u := id)
      (Finset.mem_image_of_mem U hn)), ?_⟩
  have himage_le : ∑ V ∈ J.image U, (⨆ _ : V.Nonempty, ediam V ^ d) ≤
      ∑ n ∈ J, ⨆ _ : (U n).Nonempty, ediam (U n) ^ d := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := J) (t := J.image U) (g := U)
      (fun _ hn ↦ Finset.mem_image_of_mem U hn)
      (fun n ↦ ⨆ _ : (U n).Nonempty, ediam (U n) ^ d)]
    refine Finset.sum_le_sum fun V hV ↦ ?_
    obtain ⟨n₀, hn₀, hn₀_eq⟩ := Finset.mem_image.mp hV
    rw [← hn₀_eq]
    exact Finset.single_le_sum (f := fun n ↦ ⨆ _ : (U n).Nonempty, ediam (U n) ^ d)
      (fun _ _ ↦ bot_le) (Finset.mem_filter.mpr ⟨hn₀, rfl⟩)
  calc ∑ V ∈ J.image U, ⨆ _ : V.Nonempty, ediam V ^ d
      ≤ ∑ n ∈ J, ⨆ _ : (U n).Nonempty, ediam (U n) ^ d := himage_le
    _ ≤ ∑' n, ⨆ _ : (U n).Nonempty, ediam (U n) ^ d := sum_le_tsum J
    _ ≤ ∑' n, ((⨆ _ : (t n).Nonempty, ediam (t n) ^ d) + ε' n) := tsum_le_tsum hδ_bound
    _ = S + ∑' n, (ε' n : ℝ≥0∞) := tsum_add
    _ ≤ S + ε₀ := add_le_add_right hε'_sum.le _
    _ < S + ((b : ℝ≥0∞) - S) := ENNReal.add_lt_add_left (hb1.trans_le le_top).ne_top hε₀_lt
    _ = b := add_tsub_cancel_of_le hb1.le
    _ < c := hb2

/-- For compact `K ⊆ X` and any `c : ℝ≥0∞`, the finite-open-cover condition on `f '' K`
is open in `OneLipschitzMap X V`. -/
theorem isOpen_setOf_finset_open_cover {X V : Type*} [PseudoMetricSpace X] [MetricSpace V]
    {K : Set X} (hK : IsCompact K) (d : ℝ) (c : ℝ≥0∞) :
    IsOpen {f : OneLipschitzMap X V |
      ∃ I : Finset (Set V), (∀ U ∈ I, IsOpen U) ∧ f '' K ⊆ ⋃ U ∈ I, U ∧
        ∑ U ∈ I, ⨆ _ : U.Nonempty, ediam U ^ d < c} := by
  rw [Metric.isOpen_iff]
  rintro f ⟨I, hI_open, hI_cov, hI_sum⟩
  obtain ⟨η, hη_pos, hthick⟩ :=
    (hK.image (map_continuous f)).exists_thickening_subset_open (isOpen_biUnion hI_open) hI_cov
  refine ⟨min 1 η, lt_min zero_lt_one hη_pos, fun g hg ↦ ⟨I, hI_open, ?_, hI_sum⟩⟩
  rintro _ ⟨x, hxK, rfl⟩
  exact hthick (Metric.mem_thickening_iff.mpr ⟨f x, mem_image_of_mem f hxK,
    (OneLipschitzMap.dist_apply_lt_of_dist_lt (min_le_left 1 η) (Metric.mem_ball.mp hg) x).trans_le
      (min_le_right 1 η)⟩)

/-- For compact `K ⊆ X` and `0 ≤ d`,
`{f : OneLipschitzMap X V | hausdorffContent d (f '' K) < c}` is open in
`OneLipschitzMap X V` (in particular for `c = ENNReal.ofReal ε`). -/
theorem isOpen_setOf_hausdorffContent_image_lt {X V : Type*} [PseudoMetricSpace X] [MetricSpace V]
    {K : Set X} (hK : IsCompact K) {d : ℝ} (hd : 0 ≤ d) (c : ℝ≥0∞) :
    IsOpen {f : OneLipschitzMap X V | hausdorffContent d (f '' K) < c} := by
  have heq : {f : OneLipschitzMap X V | hausdorffContent d (f '' K) < c} =
      {f : OneLipschitzMap X V |
        ∃ I : Finset (Set V), (∀ U ∈ I, IsOpen U) ∧ f '' K ⊆ ⋃ U ∈ I, U ∧
          ∑ U ∈ I, ⨆ _ : U.Nonempty, ediam U ^ d < c} := by
    ext f; exact hausdorffContent_lt_iff_exists_finset_open_cover (hK.image (map_continuous f)) hd
  rw [heq]; exact isOpen_setOf_finset_open_cover hK d c

end HausdorffContent

/-! ### Part 3: Baire Reduction from Finite-Hausdorff-Measure Sets to Compacts -/

section BaireReduction

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]

omit [CompleteSpace X] in
/-- If `S : Set X` has finite `μH[d]`-measure, then `closure S` is separable. -/
theorem isSeparable_closure_of_hausdorffMeasure_ne_top {d : ℝ} {S : Set X}
    (hS : μH[d] S ≠ ⊤) : IsSeparable (closure S) :=
  (Measure.isSeparable_of_hausdorffMeasure_ne_top hS).closure

/-- Inner-regularity reduction for arbitrary sets of finite `μH[n]`-measure in a complete metric
Borel space: there exists a compact subset `K ⊆ toMeasurable μH[n] S ∩ closure S` approximating
`toMeasurable μH[n] S` within `ε > 0`. -/
theorem exists_isCompact_subset_toMeasurable_hausdorffMeasure {n : ℕ} {S : Set X}
    (hS : μH[n] S ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ toMeasurable μH[n] S ∩ closure S ∧
      μH[n] (toMeasurable μH[n] S \ K) < ε := by
  let T : Set X := toMeasurable μH[n] S ∩ closure S
  have hT_meas : MeasurableSet T :=
    (measurableSet_toMeasurable μH[n] S).inter isClosed_closure.measurableSet
  have hT_eq : μH[n] T = μH[n] S := le_antisymm
    ((measure_mono inter_subset_left).trans (measure_toMeasurable S).le)
    (measure_mono (subset_inter (subset_toMeasurable μH[n] S) subset_closure))
  have hT_fin : μH[n] T ≠ ⊤ := hT_eq ▸ hS
  have hdiff_zero : μH[n] (toMeasurable μH[n] S \ T) = 0 := by
    have hadd := measure_inter_add_sdiff (μ := μH[n]) (toMeasurable μH[n] S) hT_meas
    rw [inter_eq_right.mpr inter_subset_left, hT_eq, measure_toMeasurable S] at hadd
    by_contra! hne; exact (ENNReal.lt_add_right hS hne).ne hadd.symm
  have : SeparableSpace (closure S) :=
    (isSeparable_closure_of_hausdorffMeasure_ne_top hS).separableSpace
  have : SecondCountableTopology (closure S) :=
    UniformSpace.secondCountable_of_separable (closure S)
  have : CompleteSpace (closure S) := isClosed_closure.completeSpace_coe
  let ν : Measure (closure S) := (μH[n]).comap Subtype.val
  let T₀ : Set (closure S) := Subtype.val ⁻¹' T
  have hT₀_meas : MeasurableSet T₀ := hT_meas.preimage measurable_subtypeVal
  have hme : MeasurableEmbedding (Subtype.val : closure S → X) :=
    MeasurableEmbedding.subtypeVal isClosed_closure.measurableSet
  have hν_eq : ν T₀ = μH[n] T := by
    rw [Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ hs ↦ hme.measurableSet_image' hs) _ hT₀_meas]
    congr 1; ext x; simp [T₀, show T ⊆ closure S from inter_subset_right]
  have hν_fin : ν T₀ ≠ ⊤ := hν_eq ▸ hT_fin
  rcases eq_or_ne (ν T₀) 0 with hν0 | hν_pos
  · refine ⟨∅, isCompact_empty, empty_subset _, ?_⟩
    rw [sdiff_empty, measure_toMeasurable S, ← hT_eq, ← hν_eq, hν0]; exact hε
  · obtain ⟨K₀, hK₀T₀, hK₀_comp, hK₀_lt⟩ :=
      MeasurableSet.exists_lt_isCompact_of_ne_top
        hT₀_meas hν_fin (ENNReal.sub_lt_self hν_fin hν_pos hε.ne')
    let K : Set X := Subtype.val '' K₀
    refine ⟨K, hK₀_comp.image continuous_subtypeVal, image_subset_iff.mpr hK₀T₀, ?_⟩
    have hK_eq : μH[n] K = ν K₀ := by
      rw [Measure.comap_apply Subtype.val Subtype.coe_injective
        (fun _ hs ↦ hme.measurableSet_image' hs) _ hK₀_comp.measurableSet]
    have hTK_lt : μH[n] (T \ K) < ε := by
      have hadd := measure_inter_add_sdiff (μ := μH[n]) T
        (hK₀_comp.image continuous_subtypeVal).measurableSet
      rw [inter_eq_right.mpr (image_subset_iff.mpr hK₀T₀), hK_eq, ← hν_eq] at hadd
      have hK_fin : ν K₀ ≠ ⊤ := ne_top_of_le_ne_top hν_fin (measure_mono hK₀T₀)
      rw [show μH[n] (T \ K) = ν T₀ - ν K₀ by
        rw [← hadd, ENNReal.add_sub_cancel_left hK_fin]]
      exact ENNReal.sub_lt_of_sub_lt (measure_mono hK₀T₀) (Or.inl hν_fin) hK₀_lt
    have hsub : toMeasurable μH[n] S \ K ⊆ (toMeasurable μH[n] S \ T) ∪ (T \ K) :=
      fun x ⟨hx₁, hx₂⟩ ↦ by
        by_cases hxT : x ∈ T <;> [exact Or.inr ⟨hxT, hx₂⟩; exact Or.inl ⟨hx₁, hxT⟩]
    exact (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt
      (by rw [hdiff_zero, zero_add]; exact hTK_lt))

/-- Pure `n`-unrectifiability passes from a finite-`μH[n]` set `S` to `toMeasurable μH[n] S`. -/
theorem purelyUnrectifiable_toMeasurable_of_ne_top {n : ℕ} {S : Set X}
    (hS_fin : μH[n] S ≠ ⊤) (hS : PurelyUnrectifiable n S) :
    PurelyUnrectifiable n (toMeasurable μH[n] S) := by
  intro R hR
  obtain ⟨M, hM_meas, hRM, hM_rect⟩ := exists_measurableSet_countablyRectifiable_superset hR
  have hT_e : μHE[n] (toMeasurable μH[n] S) = μHE[n] S := by
    simp [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure, measure_toMeasurable]
  have hS_e : μHE[n] S ≠ ⊤ := by
    rwa [← lt_top_iff_ne_top, Measure.euclideanHausdorffMeasure_lt_top_iff, lt_top_iff_ne_top]
  have hTM_eq : μHE[n] (toMeasurable μH[n] S ∩ M) = μHE[n] (S ∩ M) := by
    refine le_antisymm ?_ (measure_mono (inter_subset_inter_left M (subset_toMeasurable _ _)))
    have h1 := measure_inter_add_sdiff (toMeasurable μH[n] S) hM_meas (μ := μHE[n])
    have h2 : μHE[n] S ≤ μHE[n] (S ∩ M) + μHE[n] (toMeasurable μH[n] S \ M) :=
      (measure_mono fun x hx ↦ by
        by_cases hxM : x ∈ M
        · exact Or.inl ⟨hx, hxM⟩
        · exact Or.inr ⟨subset_toMeasurable _ _ hx, hxM⟩).trans (measure_union_le _ _)
    rw [hT_e] at h1
    exact (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top (hT_e ▸ hS_e)
      (measure_mono sdiff_subset))).mp (h1.symm ▸ h2)
  exact measure_mono_null (inter_subset_inter_right _ hRM) (hTM_eq ▸ hS hM_rect)

private lemma liminf_le_liminf_add_const_of_tendsto_zero {f g h : ℝ → ℝ≥0∞}
    (hle : ∀ r : ℝ, h r ≤ f r + g r) (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    liminf h (𝓝[>] 0) ≤ liminf f (𝓝[>] 0) := by
  by_contra! hlt
  obtain ⟨a, ha₁, ha₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  obtain ⟨b, hb₁, hb₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ha₂
  have hδ : (0 : ℝ≥0∞) < (b - a : ℝ≥0) := ENNReal.coe_pos.mpr
    (tsub_pos_of_lt (ENNReal.coe_lt_coe.mp hb₁))
  obtain ⟨r, hfr, hhr, hgr⟩ :=
    ((frequently_lt_of_liminf_lt (by isBoundedDefault) ha₁).and_eventually
      ((eventually_lt_of_lt_liminf hb₂).and (hg.eventually (gt_mem_nhds hδ)))).exists
  have hsum : f r + g r < b := by
    rw [show (b : ℝ≥0∞) = a + ((b - a : ℝ≥0) : ℝ≥0∞) by
      rw [← ENNReal.coe_add, add_tsub_cancel_of_le (ENNReal.coe_lt_coe.mp hb₁).le]]
    exact ENNReal.add_lt_add hfr hgr
  exact absurd (hhr.trans_le ((hle r).trans hsum.le)) (lt_irrefl _)

omit [CompleteSpace X] in
/-- Lower ball density positivity `(μH[n].restrict S)`-a.e. passes to any measurable (in particular
compact) subset `K ⊆ toMeasurable μH[n] S` when `μH[n] S ≠ ⊤`. -/
theorem ae_lowerBallDensity_restrict_pos_of_subset_toMeasurable {n : ℕ} {S K : Set X}
    (hS_fin : μH[n] S ≠ ⊤) (hK_meas : MeasurableSet K) (hKT : K ⊆ toMeasurable μH[n] S)
    (hpos : ∀ᵐ x ∂((μH[n]).restrict S), 0 < lowerBallDensity ((μH[n]).restrict S) n x) :
    ∀ᵐ x ∂((μH[n]).restrict K), 0 < lowerBallDensity ((μH[n]).restrict K) n x := by
  let T : Set X := toMeasurable μH[n] S
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable μH[n] S
  have hT_fin : μH[n] T ≠ ⊤ := by simpa [T, measure_toMeasurable] using hS_fin
  have hdiff_fin : μH[n] (T \ K) ≠ ⊤ := ne_top_of_le_ne_top hT_fin (measure_mono sdiff_subset)
  have hzero := TauCeti.ae_tendsto_hausdorffMeasure_inter_closedBall_div
    (hT_meas.diff hK_meas).nullMeasurableSet hdiff_fin
  have hposK : ∀ᵐ x ∂((μH[n]).restrict K), 0 < lowerBallDensity ((μH[n]).restrict T) n x :=
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hKT le_rfl)).ae_le
      (Measure.restrict_toMeasurable hS_fin ▸ hpos)
  have hzeroK : ∀ᵐ x ∂((μH[n]).restrict K),
      Tendsto (fun r ↦ μH[n] ((T \ K) ∩ closedBall x r) / ENNReal.ofReal (2 * r) ^ (n : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
    rw [ae_restrict_iff' hK_meas]; filter_upwards [hzero] with x hx hxK; exact hx fun h ↦ h.2 hxK
  filter_upwards [hposK, hzeroK] with x hx_pos hx_tend
  have h2n_ne : (2 : ℝ≥0∞) ^ (n : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg n) ENNReal.ofNat_ne_top
  have h2n_pos : (2 : ℝ≥0∞) ^ (n : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
  have hlim0 :
      Tendsto (fun r ↦ μH[n] ((T \ K) ∩ closedBall x r) / ENNReal.ofReal r ^ (n : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
    have hscaled : Tendsto (fun r ↦ (2 : ℝ≥0∞) ^ (n : ℝ) *
        (μH[n] ((T \ K) ∩ closedBall x r) / ENNReal.ofReal (2 * r) ^ (n : ℝ)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hx_tend (Or.inr h2n_ne)
    refine hscaled.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg n),
        ENNReal.ofReal_ofNat, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl h2n_pos) (Or.inl h2n_ne), mul_left_comm _ (μH[n] _),
        ← mul_assoc ((2 : ℝ≥0∞) ^ (n : ℝ)), ENNReal.mul_inv_cancel h2n_pos h2n_ne,
        one_mul])
  have hle_ball : ∀ r : ℝ,
      ((μH[n]).restrict T) (Metric.ball x r) / ENNReal.ofReal r ^ (n : ℝ) ≤
        ((μH[n]).restrict K) (Metric.ball x r) / ENNReal.ofReal r ^ (n : ℝ) +
          μH[n] ((T \ K) ∩ Metric.closedBall x r) / ENNReal.ofReal r ^ (n : ℝ) := fun r ↦ by
    rw [← ENNReal.add_div]
    refine ENNReal.div_le_div_right ?_ _
    rw [Measure.restrict_apply measurableSet_ball, Measure.restrict_apply measurableSet_ball]
    refine (measure_mono fun y hy ↦ ?_).trans (measure_union_le _ _)
    by_cases hyK : y ∈ K
    · exact Or.inl ⟨hy.1, hyK⟩
    · exact Or.inr ⟨⟨hy.2, hyK⟩, Metric.ball_subset_closedBall hy.1⟩
  rw [lowerBallDensity_def] at hx_pos ⊢
  exact hx_pos.trans_le (liminf_le_liminf_add_const_of_tendsto_zero hle_ball hlim0)

end BaireReduction

/-! ### Part 4: Global Radial Contraction `Φ_R` and `s₀`-Band Gluing -/

section RadialContraction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Explicit nearest-point projection onto `closedBall c₀ R` in a real inner product space. -/
noncomputable def closedBallProj (c₀ : V) (R : ℝ) (y : V) : V :=
  if ‖y - c₀‖ ≤ R then y else c₀ + (R / ‖y - c₀‖) • (y - c₀)

/-- Definitional formula for `closedBallProj`. -/
theorem closedBallProj_def (c₀ : V) (R : ℝ) (y : V) :
    closedBallProj c₀ R y =
      if ‖y - c₀‖ ≤ R then y else c₀ + (R / ‖y - c₀‖) • (y - c₀) := rfl

/-- `closedBallProj c₀ R` fixes every point inside `closedBall c₀ R`. -/
@[simp, grind =]
theorem closedBallProj_eq_self_of_mem {c₀ : V} {R : ℝ} {y : V} (hy : y ∈ closedBall c₀ R) :
    closedBallProj c₀ R y = y := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  simp [closedBallProj, hy]

/-- `closedBallProj c₀ R` maps every vector into `closedBall c₀ R` when `0 ≤ R`. -/
theorem closedBallProj_mem_closedBall {c₀ : V} {R : ℝ} (hR : 0 ≤ R) (y : V) :
    closedBallProj c₀ R y ∈ closedBall c₀ R := by
  rw [Metric.mem_closedBall, dist_eq_norm, closedBallProj]
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖y - c₀‖ := hR.trans_lt (lt_of_not_ge h)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le),
      div_mul_cancel₀ _ hpos.ne']

/-- Variational inequality for `closedBallProj`: for `0 ≤ R` and `z ∈ closedBall c₀ R`,
`⟪y - P y, z - P y⟫_ℝ ≤ 0`. -/
theorem inner_sub_closedBallProj_nonpos {c₀ : V} {R : ℝ} (hR : 0 ≤ R) {y z : V}
    (hz : z ∈ closedBall c₀ R) :
    ⟪y - closedBallProj c₀ R y, z - closedBallProj c₀ R y⟫_ℝ ≤ 0 := by
  rw [closedBallProj]
  split_ifs with hy
  · simp
  · have hpos : 0 < ‖y - c₀‖ := hR.trans_lt (lt_of_not_ge hy)
    let u := y - c₀; let t := R / ‖u‖
    have h1 : y - (c₀ + t • u) = (1 - t) • u := by rw [sub_add_eq_sub_sub, sub_smul, one_smul]
    have h2 : z - (c₀ + t • u) = (z - c₀) - t • u := by abel
    rw [h1, h2, inner_smul_left, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq,
      show t * ‖u‖ ^ 2 = R * ‖u‖ by dsimp [t]; field_simp [hpos.ne']]
    have hz' : ‖z - c₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hcs : ⟪u, z - c₀⟫_ℝ ≤ R * ‖u‖ := (real_inner_le_norm u (z - c₀)).trans
      ((mul_le_mul_of_nonneg_left hz' (norm_nonneg u)).trans_eq (mul_comm _ _))
    exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ((div_lt_one hpos).mpr (lt_of_not_ge hy)).le) (sub_nonpos.mpr hcs)

/-- Firm nonexpansiveness of `closedBallProj`:
`‖P y - P z‖ ^ 2 ≤ ⟪y - z, P y - P z⟫_ℝ`. -/
theorem norm_sq_closedBallProj_sub_le_inner {c₀ : V} {R : ℝ} (hR : 0 ≤ R) (y z : V) :
    ‖closedBallProj c₀ R y - closedBallProj c₀ R z‖ ^ 2 ≤
      ⟪y - z, closedBallProj c₀ R y - closedBallProj c₀ R z⟫_ℝ := by
  let P := closedBallProj c₀ R
  have hsum := add_nonpos
    (inner_sub_closedBallProj_nonpos (c₀ := c₀) (y := y) hR
      (closedBallProj_mem_closedBall hR z))
    (inner_sub_closedBallProj_nonpos (c₀ := c₀) (y := z) hR
      (closedBallProj_mem_closedBall hR y))
  have hid : ⟪y - P y, P z - P y⟫_ℝ + ⟪z - P z, P y - P z⟫_ℝ =
      ‖P y - P z‖ ^ 2 - ⟪y - z, P y - P z⟫_ℝ := by
    rw [show P z - P y = -(P y - P z) by abel, inner_neg_right, neg_add_eq_sub, ← inner_sub_left,
      show (z - P z) - (y - P y) = (P y - P z) - (y - z) by abel, inner_sub_left,
      real_inner_self_eq_norm_sq]
  linarith

/-- Global radial contraction toward `c₀` relative to `closedBall c₀ R`:
`Φ_R(y) = y - δ • (proj_C y - c₀)`. -/
noncomputable def radialBallContraction (c₀ : V) (R δ : ℝ) (y : V) : V :=
  y - δ • (closedBallProj c₀ R y - c₀)

/-- Definitional formula for `radialBallContraction`. -/
theorem radialBallContraction_def (c₀ : V) (R δ : ℝ) (y : V) :
    radialBallContraction c₀ R δ y = y - δ • (closedBallProj c₀ R y - c₀) := rfl

/-- On `closedBall c₀ R`, `radialBallContraction` differs by `(1 - δ)` scaling. -/
theorem radialBallContraction_sub_eq_of_mem {c₀ : V} {R δ : ℝ} {y z : V}
    (hy : y ∈ closedBall c₀ R) (hz : z ∈ closedBall c₀ R) :
    radialBallContraction c₀ R δ y - radialBallContraction c₀ R δ z =
      (1 - δ) • (y - z) := by
  simp only [radialBallContraction_def, closedBallProj_eq_self_of_mem hy,
    closedBallProj_eq_self_of_mem hz]
  module

/-- Firm-nonexpansiveness squared-norm inequality for `radialBallContraction`:
`‖Φ_R y - Φ_R z‖ ^ 2 ≤ ‖y - z‖ ^ 2 - (2 * δ - δ ^ 2) * ‖P_C y - P_C z‖ ^ 2`. -/
theorem norm_sq_radialBallContraction_sub_le {c₀ : V} {R : ℝ} (hR : 0 ≤ R) {δ : ℝ}
    (hδ : 0 ≤ δ) (y z : V) :
    ‖radialBallContraction c₀ R δ y - radialBallContraction c₀ R δ z‖ ^ 2 ≤
      ‖y - z‖ ^ 2 -
        (2 * δ - δ ^ 2) * ‖closedBallProj c₀ R y - closedBallProj c₀ R z‖ ^ 2 := by
  let P := closedBallProj c₀ R
  have hdiff : radialBallContraction c₀ R δ y - radialBallContraction c₀ R δ z =
      (y - z) - δ • (P y - P z) := by simp only [radialBallContraction_def, P]; module
  rw [hdiff, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hδ, mul_pow]
  have hfirm := norm_sq_closedBallProj_sub_le_inner (c₀ := c₀) hR y z
  nlinarith

/-- `radialBallContraction c₀ R δ` is globally `1`-Lipschitz for `R ≥ 0` and
`δ ∈ [0, 1]`. -/
theorem lipschitzWith_radialBallContraction {c₀ : V} {R : ℝ} (hR : 0 ≤ R) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : LipschitzWith 1 (radialBallContraction c₀ R δ) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq :
      ‖radialBallContraction c₀ R δ y - radialBallContraction c₀ R δ z‖ ^ 2 ≤
        ‖y - z‖ ^ 2 :=
    (norm_sq_radialBallContraction_sub_le hR hδ0 y z).trans
      (sub_le_self _ (mul_nonneg (by nlinarith) (sq_nonneg _)))
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- On `closedBall c₀ R`, `radialBallContraction c₀ R δ` is `(1 - δ)`-Lipschitz. -/
theorem lipschitzOnWith_radialBallContraction {c₀ : V} {R : ℝ} {δ : ℝ} (hδ1 : δ ≤ 1) :
    LipschitzOnWith ⟨1 - δ, sub_nonneg.mpr hδ1⟩ (radialBallContraction c₀ R δ)
      (closedBall c₀ R) := by
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, radialBallContraction_sub_eq_of_mem hy hz, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr hδ1)]
  rfl

/-- Global perturbation bound: `‖radialBallContraction c₀ R δ y - y‖ ≤ δ * R`. -/
theorem norm_radialBallContraction_sub_le {c₀ : V} {R : ℝ} (hR : 0 ≤ R) {δ : ℝ}
    (hδ : 0 ≤ δ) (y : V) : ‖radialBallContraction c₀ R δ y - y‖ ≤ δ * R := by
  rw [radialBallContraction_def, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using closedBallProj_mem_closedBall hR y) hδ

/-- Outside-the-ball contraction gap: if `y ∉ closedBall c₀ R`, `z ∈ closedBall c₀ r`, and
`10 * r ≤ R`, then `‖Φ_R y - Φ_R z‖ ≤ ‖y - z‖ - δ * R / 3`. -/
theorem norm_radialBallContraction_sub_le_of_not_mem_closedBall {c₀ : V} {r R δ : ℝ}
    (hr : 0 ≤ r) (hR : 10 * r ≤ R) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {y z : V} (hy : y ∉ closedBall c₀ R) (hz : z ∈ closedBall c₀ r) :
    ‖radialBallContraction c₀ R δ y - radialBallContraction c₀ R δ z‖ ≤
      ‖y - z‖ - δ * R / 3 := by
  have hR0 : 0 ≤ R := by linarith
  have hy_gt : R < ‖y - c₀‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hz_le : ‖z - c₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hynz : 0 < ‖y - c₀‖ := hR0.trans_lt hy_gt
  let a := y - c₀; let b := z - c₀; let t := R / ‖a‖
  have ht0 : 0 ≤ t := div_nonneg hR0 hynz.le
  have ht1 : t < 1 := (div_lt_one hynz).mpr hy_gt
  have hPy : closedBallProj c₀ R y = c₀ + t • a := by
    simp [closedBallProj, not_le_of_gt hy_gt, a, t]
  have hPz : closedBallProj c₀ R z = z :=
    closedBallProj_eq_self_of_mem (Metric.closedBall_subset_closedBall (by linarith) hz)
  have hdiff : radialBallContraction c₀ R δ y - radialBallContraction c₀ R δ z =
      (1 - δ * t) • (a - b) + (δ * (1 - t)) • b := by
    rw [radialBallContraction_def, radialBallContraction_def, hPy, hPz]
    dsimp [a, b]; rw [add_sub_cancel_left]; module
  have hab_norm : ‖a - b‖ = ‖y - z‖ := by dsimp [a, b]; rw [sub_sub_sub_cancel_right]
  have htri : ‖radialBallContraction c₀ R δ y - radialBallContraction c₀ R δ z‖ ≤
      (1 - δ * t) * ‖y - z‖ + δ * (1 - t) * ‖b‖ := by
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hab_norm, Real.norm_of_nonneg (by nlinarith),
      Real.norm_of_nonneg (mul_nonneg hδ0 (sub_nonneg.mpr ht1.le)), mul_assoc]
  have hab_ge : ‖a‖ - ‖b‖ ≤ ‖y - z‖ :=
    hab_norm ▸ sub_le_iff_le_add.mpr (norm_le_norm_sub_add a b)
  have hta : t * ‖a‖ = R := div_mul_cancel₀ R hynz.ne'
  have hgap : R - ‖b‖ ≤ t * ‖y - z‖ - (1 - t) * ‖b‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hab_ge ht0]
  have hδ_gap : δ * (R / 3) ≤ δ * (t * ‖y - z‖ - (1 - t) * ‖b‖) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ0
  linarith

/-- `s₀`-band gluing lemma (for an arbitrary metric space `X`): gluing a `(1 - δ / 2)`-Lipschitz
map `h` on `K` (within `r₀` of `φ = Φ_R ∘ f₀`) with `φ` on `{x | s₀ ≤ infDist x K}` via
`Set.piecewise` yields a `1`-Lipschitz map on `K ∪ {x | s₀ ≤ infDist x K}`. -/
theorem lipschitzOnWith_piecewise_radialBallContraction {X : Type*} [MetricSpace X]
    {K : Set X} [∀ x, Decidable (x ∈ K)] (hK_bdd : Bornology.IsBounded K) {x₀ : X} (hx₀ : x₀ ∈ K)
    {δ s₀ r₀ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hs₀ : 0 < s₀)
    (hr₀ : r₀ ≤ min (δ * s₀ / 8) (δ * (10 * (Metric.diam K + 1)) / 4))
    (f₀ : OneLipschitzMap X V) {h : X → V}
    (hh_lip : LipschitzOnWith ⟨1 - δ / 2, by linarith⟩ h K)
    (hh_close : ∀ x ∈ K,
      ‖h x - radialBallContraction (f₀ x₀) (10 * (Metric.diam K + 1)) δ (f₀ x)‖
        ≤ r₀) :
    let R := 10 * (Metric.diam K + 1)
    let φ : X → V := fun x ↦ radialBallContraction (f₀ x₀) R δ (f₀ x)
    LipschitzOnWith 1 (K.piecewise h φ) (K ∪ {x : X | s₀ ≤ infDist x K}) := by
  intro R φ
  have hr_nn : 0 ≤ Metric.diam K + 1 := add_nonneg Metric.diam_nonneg zero_le_one
  have hR_nn : 0 ≤ R := by dsimp [R]; linarith
  have hφ_lip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have h1 := (lipschitzWith_radialBallContraction (c₀ := f₀ x₀) hR_nn hδ0.le
      (by linarith)).dist_le_mul (f₀ x) (f₀ y)
    simpa [φ] using h1.trans (mul_le_mul_of_nonneg_left (f₀.dist_le x y) zero_le_one)
  have h_cross : ∀ k ∈ K, ∀ x, s₀ ≤ infDist x K → dist (h k) (φ x) ≤ dist k x := by
    intro k hk x hx_band
    have hkx : s₀ ≤ dist k x :=
      hx_band.trans (by rw [dist_comm]; exact infDist_le_dist_of_mem hk)
    have hk_ball : f₀ k ∈ closedBall (f₀ x₀) (Metric.diam K + 1) := by
      rw [Metric.mem_closedBall]
      exact (f₀.dist_le k x₀).trans
        ((Metric.dist_le_diam_of_mem hK_bdd hk hx₀).trans (by linarith))
    have hk_R : f₀ k ∈ closedBall (f₀ x₀) R :=
      Metric.closedBall_subset_closedBall (by dsimp [R]; linarith) hk_ball
    have hf0 : ‖f₀ k - f₀ x‖ ≤ dist k x := by simpa [dist_eq_norm] using f₀.dist_le k x
    rw [dist_eq_norm]
    calc ‖h k - φ x‖ ≤ ‖h k - φ k‖ + ‖φ k - φ x‖ := by
          simpa only [dist_eq_norm] using dist_triangle (h k) (φ k) (φ x)
      _ ≤ r₀ + (dist k x - δ * min s₀ (R / 3)) := by
          refine add_le_add (hh_close k hk) ?_
          by_cases hx_R : f₀ x ∈ closedBall (f₀ x₀) R
          · have hloc : ‖φ k - φ x‖ ≤ (1 - δ) * ‖f₀ k - f₀ x‖ := by
              have h0 := (lipschitzOnWith_radialBallContraction (c₀ := f₀ x₀)
                (δ := δ) (by linarith)).dist_le_mul (f₀ k) hk_R (f₀ x) hx_R
              rwa [dist_eq_norm, dist_eq_norm] at h0
            have h1 : (1 - δ) * ‖f₀ k - f₀ x‖ ≤ (1 - δ) * dist k x :=
              mul_le_mul_of_nonneg_left hf0 (by linarith)
            have hmin : min s₀ (R / 3) ≤ s₀ := min_le_left _ _
            have hδs : δ * min s₀ (R / 3) ≤ δ * s₀ :=
              mul_le_mul_of_nonneg_left hmin hδ0.le
            nlinarith
          · rw [norm_sub_rev (φ k) (φ x)]
            have hgap := norm_radialBallContraction_sub_le_of_not_mem_closedBall (c₀ := f₀ x₀)
              hr_nn (by dsimp [R]; linarith) hδ0.le (by linarith) hx_R hk_ball
            rw [norm_sub_rev (f₀ x) (f₀ k)] at hgap
            have hmin : min s₀ (R / 3) ≤ R / 3 := min_le_right _ _
            have hδR' : δ * min s₀ (R / 3) ≤ δ * (R / 3) :=
              mul_le_mul_of_nonneg_left hmin hδ0.le
            linarith [hgap, hf0, hδR']
      _ ≤ dist k x := by
          have hr1 := hr₀.trans (min_le_left _ _)
          have hr2 : r₀ ≤ δ * R / 4 := hr₀.trans (min_le_right _ _)
          have hδs : 0 ≤ δ * s₀ := mul_nonneg hδ0.le hs₀.le
          have hδR : 0 ≤ δ * R := mul_nonneg hδ0.le hR_nn
          rcases le_total s₀ (R / 3) with h | h <;>
            (first | rw [min_eq_left h] | rw [min_eq_right h]) <;> linarith
  have hh1 : ∀ a ∈ K, ∀ b ∈ K, dist (h a) (h b) ≤ dist a b := fun a ha b hb ↦
    (hh_lip.dist_le_mul a ha b hb).trans
      (mul_le_of_le_one_left dist_nonneg (show (1 - δ / 2 : ℝ) ≤ 1 by linarith))
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  rw [NNReal.coe_one, one_mul]
  by_cases haK : a ∈ K <;> by_cases hbK : b ∈ K
  · rw [Set.piecewise_eq_of_mem _ _ _ haK, Set.piecewise_eq_of_mem _ _ _ hbK]
    exact hh1 a haK b hbK
  · rw [Set.piecewise_eq_of_mem _ _ _ haK, Set.piecewise_eq_of_notMem _ _ _ hbK]
    exact h_cross a haK b (hb.resolve_left hbK)
  · rw [Set.piecewise_eq_of_notMem _ _ _ haK, Set.piecewise_eq_of_mem _ _ _ hbK,
      dist_comm, dist_comm a b]
    exact h_cross b hbK a (ha.resolve_left haK)
  · rw [Set.piecewise_eq_of_notMem _ _ _ haK, Set.piecewise_eq_of_notMem _ _ _ hbK]
    simpa using hφ_lip.dist_le_mul a b

end RadialContraction

end MeasureTheory
