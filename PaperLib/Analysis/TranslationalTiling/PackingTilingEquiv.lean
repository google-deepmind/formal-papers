module

public import PaperLib.Analysis.TranslationalTiling.UniformDensity

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Functional Packings and Packing–Tiling Equivalence

Functional translational packings in $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) and $\mathbb{R}$,
automatic countability of functional packings by nonnegative integrable profiles of positive
integral, Kolountzakis' packing–tiling equivalence (`[K99]`), set-packing characterization via
almost-everywhere pairwise disjointness, unit-interval tiling rigidity forcing
$\Lambda = \mathbb{Z}$, and positive and sharpness witnesses under standard Lean axioms.

## Main declarations

* `MeasureTheory.IsFunctionalPacking`, `MeasureTheory.isFunctionalPacking_def`,
  `MeasureTheory.isFunctionalPacking_iff`, `MeasureTheory.IsFunctionalPackingAE`,
  `MeasureTheory.isFunctionalPackingAE_def`, `MeasureTheory.isFunctionalPackingAE_iff`,
  `MeasureTheory.IsFunctionalPackingReal`, `MeasureTheory.isFunctionalPackingReal_def`,
  `MeasureTheory.isFunctionalPackingReal_iff`, `MeasureTheory.IsFunctionalPackingAEReal`,
  `MeasureTheory.isFunctionalPackingAEReal_def`, `MeasureTheory.isFunctionalPackingAEReal_iff`.
* `MeasureTheory.IsFunctionalPacking.isFunctionalPackingAE`,
  `MeasureTheory.IsFunctionalPackingReal.isFunctionalPackingAEReal`,
  `MeasureTheory.TilesAtLevel.isFunctionalPacking`,
  `MeasureTheory.TilesAtLevelAE.isFunctionalPackingAE`,
  `MeasureTheory.TilesAtLevelReal.isFunctionalPackingReal`,
  `MeasureTheory.TilesAtLevelAEReal.isFunctionalPackingAEReal`,
  `MeasureTheory.isFunctionalPacking_finOne_iff`,
  `MeasureTheory.isFunctionalPackingAE_finOne_iff`.
* `MeasureTheory.countable_of_isFunctionalPackingAE`,
  `MeasureTheory.countable_of_isFunctionalPackingAEReal`: automatic countability of functional
  packings.
* `MeasureTheory.tilesAtLevelAE_iff_of_isFunctionalPackingAE_of_countable`,
  `MeasureTheory.tilesAtLevelAE_iff_of_isFunctionalPackingAE`,
  `MeasureTheory.tilesAtLevelAEReal_iff_of_isFunctionalPackingAEReal_of_countable`,
  `MeasureTheory.tilesAtLevelAEReal_iff_of_isFunctionalPackingAEReal`: Kolountzakis'
  packing–tiling equivalence.
* `MeasureTheory.isFunctionalPackingAEReal_indicator_iff_pairwise_ae_disjoint`,
  `MeasureTheory.eq_int_of_zero_mem_of_unitInterval_tiles`,
  `MeasureTheory.eq_int_of_zero_mem_of_Icc_unit_tiles`: set packing and unit-interval tiling
  rigidity.
* `MeasureTheory.isFunctionalPackingReal_Ico_zero_one_int`,
  `MeasureTheory.isFunctionalPackingReal_Ico_zero_one_two_int_not_tiles`,
  `MeasureTheory.not_isFunctionalPackingAEReal_Ico_zero_two_int`: positive and sharpness
  witnesses.

## References

* Aditya Ramabadran, Johannes van Vliet, *Spectrality of Product Sets with a Perturbed Interval
  Factor*, arXiv:2508.15159 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Metric Set
open scoped ENNReal Pointwise Topology

namespace MeasureTheory

/-! ### 1. Functional Packings and Dimension-1 Bridges -/

/-- $H : \mathbb{R}^d \to \mathbb{R}$ **functionally packs $\mathbb{R}^d$** along $S$ if the
translates $\sum_{s \in S} H(\xi - s)$ are summable with sum at most $1$ everywhere. -/
def IsFunctionalPacking {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ ξ : EuclideanSpace ℝ (Fin d),
    Summable (fun s : S ↦ H (ξ - s.val)) ∧ (∑' s : S, H (ξ - s.val)) ≤ 1

/-- Definitional equality for `MeasureTheory.IsFunctionalPacking`. -/
theorem isFunctionalPacking_def {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsFunctionalPacking H S =
      (∀ ξ : EuclideanSpace ℝ (Fin d),
        Summable (fun s : S ↦ H (ξ - s.val)) ∧ (∑' s : S, H (ξ - s.val)) ≤ 1) := by rfl

/-- Unfolding equivalence for `MeasureTheory.IsFunctionalPacking`. -/
@[simp, grind =]
theorem isFunctionalPacking_iff {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsFunctionalPacking H S ↔
      ∀ ξ : EuclideanSpace ℝ (Fin d),
        Summable (fun s : S ↦ H (ξ - s.val)) ∧ (∑' s : S, H (ξ - s.val)) ≤ 1 := Iff.rfl

/-- $H : \mathbb{R}^d \to \mathbb{R}$ **functionally packs $\mathbb{R}^d$ a.e.** along $S$ if the
translates $\sum_{s \in S} H(\xi - s)$ are summable with sum at most $1$ almost everywhere. -/
def IsFunctionalPackingAE {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ᵐ ξ ∂volume, Summable (fun s : S ↦ H (ξ - s.val)) ∧ (∑' s : S, H (ξ - s.val)) ≤ 1

/-- Definitional equality for `MeasureTheory.IsFunctionalPackingAE`. -/
theorem isFunctionalPackingAE_def {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsFunctionalPackingAE H S =
      (∀ᵐ ξ ∂volume, Summable (fun s : S ↦ H (ξ - s.val)) ∧ (∑' s : S, H (ξ - s.val)) ≤ 1) := by rfl

/-- Unfolding equivalence for `MeasureTheory.IsFunctionalPackingAE`. -/
@[simp, grind =]
theorem isFunctionalPackingAE_iff {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsFunctionalPackingAE H S ↔
      ∀ᵐ ξ ∂volume, Summable (fun s : S ↦ H (ξ - s.val)) ∧ (∑' s : S, H (ξ - s.val)) ≤ 1 := Iff.rfl

/-- One-dimensional pointwise functional packing on $\mathbb{R}$. -/
def IsFunctionalPackingReal (H : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ξ : ℝ, Summable (fun s : S ↦ H (ξ - s.val)) ∧ (∑' s : S, H (ξ - s.val)) ≤ 1

/-- Definitional equality for `MeasureTheory.IsFunctionalPackingReal`. -/
theorem isFunctionalPackingReal_def (H : ℝ → ℝ) (S : Set ℝ) :
    IsFunctionalPackingReal H S =
      (∀ ξ : ℝ, Summable (fun s : S ↦ H (ξ - s.val)) ∧ (∑' s : S, H (ξ - s.val)) ≤ 1) := by rfl

/-- Unfolding equivalence for `MeasureTheory.IsFunctionalPackingReal`. -/
@[simp, grind =]
theorem isFunctionalPackingReal_iff {H : ℝ → ℝ} {S : Set ℝ} :
    IsFunctionalPackingReal H S ↔
      ∀ ξ : ℝ, Summable (fun s : S ↦ H (ξ - s.val)) ∧ (∑' s : S, H (ξ - s.val)) ≤ 1 := Iff.rfl

/-- One-dimensional almost-everywhere functional packing on $\mathbb{R}$. -/
def IsFunctionalPackingAEReal (H : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ᵐ ξ ∂volume, Summable (fun s : S ↦ H (ξ - s.val)) ∧ (∑' s : S, H (ξ - s.val)) ≤ 1

/-- Definitional equality for `MeasureTheory.IsFunctionalPackingAEReal`. -/
theorem isFunctionalPackingAEReal_def (H : ℝ → ℝ) (S : Set ℝ) :
    IsFunctionalPackingAEReal H S =
      (∀ᵐ ξ ∂volume, Summable (fun s : S ↦ H (ξ - s.val)) ∧ (∑' s : S, H (ξ - s.val)) ≤ 1) := by rfl

/-- Unfolding equivalence for `MeasureTheory.IsFunctionalPackingAEReal`. -/
@[simp, grind =]
theorem isFunctionalPackingAEReal_iff {H : ℝ → ℝ} {S : Set ℝ} :
    IsFunctionalPackingAEReal H S ↔
      ∀ᵐ ξ ∂volume, Summable (fun s : S ↦ H (ξ - s.val)) ∧ (∑' s : S, H (ξ - s.val)) ≤ 1 := Iff.rfl

/-- Pointwise functional packing implies almost-everywhere functional packing. -/
theorem IsFunctionalPacking.isFunctionalPackingAE {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (h : IsFunctionalPacking H S) :
    IsFunctionalPackingAE H S :=
  ae_of_all volume h

/-- Pointwise 1D functional packing implies almost-everywhere 1D functional packing. -/
theorem IsFunctionalPackingReal.isFunctionalPackingAEReal {H : ℝ → ℝ} {S : Set ℝ}
    (h : IsFunctionalPackingReal H S) : IsFunctionalPackingAEReal H S :=
  ae_of_all volume h

/-- Every level-$1$ pointwise tiling is a pointwise functional packing. -/
theorem TilesAtLevel.isFunctionalPacking {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (h : TilesAtLevel H S 1) :
    IsFunctionalPacking H S := fun ξ ↦
  ⟨(h ξ).1, (h ξ).2.le⟩

/-- Every level-$1$ almost-everywhere tiling is an almost-everywhere functional packing. -/
theorem TilesAtLevelAE.isFunctionalPackingAE {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (h : TilesAtLevelAE H S 1) :
    IsFunctionalPackingAE H S :=
  h.mono fun _ hξ ↦ ⟨hξ.1, hξ.2.le⟩

/-- Every 1D level-$1$ pointwise tiling is a 1D pointwise functional packing. -/
theorem TilesAtLevelReal.isFunctionalPackingReal {H : ℝ → ℝ} {S : Set ℝ}
    (h : TilesAtLevelReal H S 1) : IsFunctionalPackingReal H S := fun ξ ↦
  ⟨(h ξ).1, (h ξ).2.le⟩

/-- Every 1D level-$1$ almost-everywhere tiling is a 1D almost-everywhere functional packing. -/
theorem TilesAtLevelAEReal.isFunctionalPackingAEReal {H : ℝ → ℝ} {S : Set ℝ}
    (h : TilesAtLevelAEReal H S 1) : IsFunctionalPackingAEReal H S :=
  h.mono fun _ hξ ↦ ⟨hξ.1, hξ.2.le⟩

private abbrev finOne (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private lemma finOne_ext {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i; fin_cases i; exact h

private lemma finOne_injective : Function.Injective finOne :=
  fun _ _ h ↦ congrArg (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) h

private noncomputable def finOneSetEquiv (S : Set ℝ) : S ≃ (finOne '' S) where
  toFun s := ⟨finOne s.val, ⟨s.val, s.property, rfl⟩⟩
  invFun s := ⟨s.val 0, by
    obtain ⟨t, ht, hteq⟩ := s.property
    exact (congrArg (fun y ↦ y 0) hteq) ▸ ht⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (finOne_ext rfl)

private lemma isFunctionalPacking_pointwise_finOne_iff (H : ℝ → ℝ) (S : Set ℝ)
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    (Summable (fun s : finOne '' S ↦ H ((ξ - s.val) 0)) ∧
      (∑' s : finOne '' S, H ((ξ - s.val) 0)) ≤ 1) ↔
    (Summable (fun s : S ↦ H (ξ 0 - s.val)) ∧ (∑' s : S, H (ξ 0 - s.val)) ≤ 1) := by
  rw [← (finOneSetEquiv S).summable_iff, ← (finOneSetEquiv S).tsum_eq]
  simp only [Function.comp_def, finOneSetEquiv, Equiv.coe_fn_mk, PiLp.sub_apply]

private def finOneMeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma finOneMeasEquiv_apply (ξ : EuclideanSpace ℝ (Fin 1)) : finOneMeasEquiv ξ = ξ 0 := by
  simp [finOneMeasEquiv]

private lemma volume_preserving_finOneMeasEquiv :
    MeasurePreserving finOneMeasEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

/-- Compatibility between 1D `IsFunctionalPackingReal` and dimension-$1$ `IsFunctionalPacking`. -/
theorem isFunctionalPacking_finOne_iff (H : ℝ → ℝ) (S : Set ℝ) :
    IsFunctionalPacking (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ H (ξ 0))
      ((fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' S) ↔ IsFunctionalPackingReal H S := by
  simp only [isFunctionalPacking_iff, isFunctionalPackingReal_iff,
    isFunctionalPacking_pointwise_finOne_iff]
  exact ⟨fun h t ↦ by simpa using h (finOne t), fun h ξ ↦ h (ξ 0)⟩

/-- Compatibility between 1D `IsFunctionalPackingAEReal` and dimension-$1$
`IsFunctionalPackingAE`. -/
theorem isFunctionalPackingAE_finOne_iff (H : ℝ → ℝ) (S : Set ℝ) :
    IsFunctionalPackingAE (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ H (ξ 0))
      ((fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' S) ↔ IsFunctionalPackingAEReal H S := by
  simp only [isFunctionalPackingAE_iff, isFunctionalPackingAEReal_iff,
    isFunctionalPacking_pointwise_finOne_iff]
  have hmp := volume_preserving_finOneMeasEquiv
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [hmp.symm.quasiMeasurePreserving.ae h] with t ht
    simpa [finOneMeasEquiv] using ht
  · filter_upwards [hmp.quasiMeasurePreserving.ae h] with ξ hξ
    simpa [finOneMeasEquiv_apply] using hξ

/-! ### 2. Automatic Countability of Functional Packings -/

/-- Every set along which a nonnegative integrable profile of strictly positive integral
functionally packs $\mathbb{R}^d$ a.e. is countable. -/
theorem countable_of_isFunctionalPackingAE {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hH_nonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ H x)
    (hH_int : Integrable H volume) (hH_pos : 0 < ∫ x, H x ∂volume)
    (hpack : IsFunctionalPackingAE H S) : S.Countable := by
  classical
  have hlim : Tendsto (fun n : ℕ ↦
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ), H x ∂volume)
      atTop (𝓝 (∫ x, H x ∂volume)) := by
    have heq : (fun n : ℕ ↦
        ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ), H x ∂volume) =
        fun n : ℕ ↦ ∫ x, (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator H x
          ∂volume := funext fun n ↦ (integral_indicator measurableSet_closedBall).symm
    rw [heq]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖H x‖)
      (Eventually.of_forall fun n ↦
        hH_int.aestronglyMeasurable.indicator measurableSet_closedBall)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦
        norm_indicator_le_norm_self H x)
      hH_int.norm (Eventually.of_forall fun x ↦ ?_)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨⌈‖x‖⌉₊, fun n hn ↦ ?_⟩)
    have hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) := by
      simpa [mem_closedBall, dist_zero_right] using (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hn)
    exact (Set.indicator_of_mem hx H).symm
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds hH_pos))
  let B_R := closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)
  let c : ℝ := ∫ x in B_R, H x ∂volume
  have hc_pos : 0 < c := hR R le_rfl
  have hfin_ball : ∀ M : ℕ, (S ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (M : ℝ)).Finite := by
    intro M
    let B_MR := closedBall (0 : EuclideanSpace ℝ (Fin d)) ((M : ℝ) + (R : ℝ))
    have hcard_le : ∀ F : Finset (EuclideanSpace ℝ (Fin d)),
        (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∩ closedBall 0 (M : ℝ) →
        (F.card : ℝ) * c ≤ volume.real B_MR := by
      intro F hF
      have hterm : ∀ s ∈ F, c ≤ ∫ x in B_MR, H (x - s) ∂volume := by
        intro s hs
        have hsM : ‖s‖ ≤ (M : ℝ) := by
          simpa [mem_closedBall, dist_zero_right] using (hF hs).2
        have hsub : s +ᵥ B_R ⊆ B_MR := by
          intro x hx
          rcases Set.mem_vadd_set.mp hx with ⟨y, hy, rfl⟩
          have hyR : ‖y‖ ≤ (R : ℝ) := by simpa [B_R, mem_closedBall, dist_zero_right] using hy
          simpa [B_MR, mem_closedBall, dist_zero_right, vadd_eq_add] using
            (norm_add_le s y).trans (add_le_add hsM hyR)
        have heq_s : c = ∫ x in s +ᵥ B_R, H (x - s) ∂volume := by
          dsimp only [c, B_R]
          rw [← integral_indicator measurableSet_closedBall,
            ← integral_indicator (measurableSet_closedBall.const_vadd s),
            ← integral_add_right_eq_self
              (fun x ↦ (s +ᵥ B_R).indicator (fun z ↦ H (z - s)) x) s]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          by_cases hy : y ∈ B_R
          · have hys : y + s ∈ s +ᵥ B_R := by
              rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm y s,
                neg_add_cancel_left]
              exact hy
            rw [Set.indicator_of_mem hy, Set.indicator_of_mem hys, add_sub_cancel_right]
          · have hys : y + s ∉ s +ᵥ B_R := by
              rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm y s,
                neg_add_cancel_left]
              exact hy
            rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hys]
        rw [heq_s]
        exact setIntegral_mono_set (hH_int.comp_sub_right s).integrableOn
          (Eventually.of_forall fun x ↦ hH_nonneg _) (ae_of_all volume hsub)
      have hsum_le : (F.card : ℝ) * c ≤ ∫ x in B_MR, (∑ s ∈ F, H (x - s)) ∂volume := by
        calc (F.card : ℝ) * c = ∑ _ ∈ F, c := by simp
          _ ≤ ∑ s ∈ F, ∫ x in B_MR, H (x - s) ∂volume := Finset.sum_le_sum hterm
          _ = ∫ x in B_MR, (∑ s ∈ F, H (x - s)) ∂volume :=
              (integral_finsetSum F fun s _ ↦ (hH_int.comp_sub_right s).integrableOn).symm
      have hae_le : ∀ᵐ x ∂(volume.restrict B_MR), (∑ s ∈ F, H (x - s)) ≤ (1 : ℝ) := by
        refine ae_restrict_of_ae (hpack.mono fun x ⟨hsumm, hsum⟩ ↦ ?_)
        let F' : Finset S := F.preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h)
        have hF_eq : (∑ s ∈ F, H (x - s)) = ∑ s ∈ F', H (x - s.val) := by
          refine Finset.sum_bij (fun s hs ↦ (⟨s, (hF hs).1⟩ : S))
            (fun _ hs ↦ Finset.mem_preimage.mpr hs) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun s hs ↦ ⟨s.val, Finset.mem_preimage.mp hs, rfl⟩) fun _ _ ↦ rfl
        rw [hF_eq]
        exact (hsumm.sum_le_tsum F' fun s _ ↦ hH_nonneg _).trans hsum
      have hint_sum : IntegrableOn (fun x ↦ ∑ s ∈ F, H (x - s)) B_MR volume :=
        integrable_finsetSum F fun s _ ↦ (hH_int.comp_sub_right s).integrableOn
      have hint_one : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) B_MR volume :=
        integrableOn_const (measure_closedBall_lt_top.ne)
      refine hsum_le.trans ((integral_mono_ae hint_sum hint_one hae_le).trans_eq ?_)
      simp
    by_contra hinf
    let K : ℕ := ⌈volume.real B_MR / c⌉₊
    obtain ⟨F, hFS, hFcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (K + 1)
    have h1 := hcard_le F hFS
    rw [hFcard] at h1
    have h2 : (K + 1 : ℝ) ≤ volume.real B_MR / c := by
      have := (le_div_iff₀ hc_pos).mpr h1
      simpa using this
    have h3 : volume.real B_MR / c ≤ (K : ℝ) := Nat.le_ceil _
    linarith
  have huniv : S = ⋃ M : ℕ, S ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (M : ℝ) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_closedBall, dist_zero_right]
    exact ⟨fun hx ↦ ⟨⌈‖x‖⌉₊, hx, Nat.le_ceil ‖x‖⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [huniv]
  exact Set.countable_iUnion fun M ↦ (hfin_ball M).countable

/-- Every set along which a nonnegative integrable profile of strictly positive integral
functionally packs $\mathbb{R}$ a.e. is countable. -/
theorem countable_of_isFunctionalPackingAEReal {H : ℝ → ℝ} {S : Set ℝ}
    (hH_nonneg : ∀ x : ℝ, 0 ≤ H x) (hH_int : Integrable H volume)
    (hH_pos : 0 < ∫ x : ℝ, H x ∂volume) (hpack : IsFunctionalPackingAEReal H S) :
    S.Countable := by
  have hmp := volume_preserving_finOneMeasEquiv
  have heq : (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ H (ξ 0)) = H ∘ finOneMeasEquiv :=
    funext fun ξ ↦ by simp [finOneMeasEquiv_apply]
  have hcnt : (finOne '' S).Countable := by
    refine countable_of_isFunctionalPackingAE (fun ξ ↦ hH_nonneg (ξ 0)) ?_ ?_
      ((isFunctionalPackingAE_finOne_iff H S).mpr hpack)
    · rw [heq]
      exact (hmp.integrable_comp_emb finOneMeasEquiv.measurableEmbedding).mpr hH_int
    · have hint : ∫ ξ : EuclideanSpace ℝ (Fin 1), H (ξ 0) ∂volume = ∫ x : ℝ, H x ∂volume := by
        simpa [finOneMeasEquiv_apply] using hmp.integral_comp' (g := H)
      rwa [hint]
  have : Countable ↥(finOne '' S) := hcnt.to_subtype
  exact Set.countable_coe_iff.mp (Function.Injective.countable (α := S) (β := ↥(finOne '' S))
    (f := fun x ↦ ⟨_, x.val, x.property, rfl⟩) fun _ _ hxy ↦
      Subtype.ext (finOne_injective (congrArg Subtype.val hxy)))

/-! ### 3. Kolountzakis Packing–Tiling Equivalence -/

private lemma measurePreserving_sub_left_volume {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ x - y) volume volume := by
  have h1 : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) ↦ x + z) volume volume :=
    measurePreserving_add_left volume x
  have h2 : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) volume volume :=
    (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)).measurePreserving
  simpa [Function.comp_def, sub_eq_add_neg] using h1.comp h2

private def ballConv {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (R : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ), F (x - y) ∂volume

private lemma measurable_ballConv {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hF_meas : Measurable F) (R : ℕ) : Measurable (ballConv F R) := by
  let B := closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hK_meas : Measurable (Function.uncurry
      (fun x y : EuclideanSpace ℝ (Fin d) ↦ B.indicator (fun z ↦ F (z - y)) x)) := by
    have heq : Function.uncurry
        (fun x y : EuclideanSpace ℝ (Fin d) ↦ B.indicator (fun z ↦ F (z - y)) x) =
        (B ×ˢ Set.univ).indicator (fun p : EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) ↦ F (p.1 - p.2)) := by
      ext ⟨x, y⟩
      by_cases hx : x ∈ B <;> simp [hx]
    rw [heq]
    exact (hF_meas.comp (measurable_fst.sub measurable_snd)).indicator
      (hB_meas.prod MeasurableSet.univ)
  have heq : ballConv F R = fun y ↦ ∫⁻ x, B.indicator (fun z ↦ F (z - y)) x ∂volume :=
    funext fun y ↦ (lintegral_indicator hB_meas _).symm
  rw [heq]
  exact hK_meas.lintegral_prod_left

private lemma lintegral_ballConv {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hF_meas : Measurable F) (hF_int1 : ∫⁻ x, F x ∂volume = 1) (R : ℕ) :
    ∫⁻ y, ballConv F R y ∂volume =
      volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)) := by
  let B := closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hK_meas : Measurable (Function.uncurry
      (fun y x : EuclideanSpace ℝ (Fin d) ↦ B.indicator (fun z ↦ F (z - y)) x)) := by
    have heq : Function.uncurry
        (fun y x : EuclideanSpace ℝ (Fin d) ↦ B.indicator (fun z ↦ F (z - y)) x) =
        (Set.univ ×ˢ B).indicator (fun p : EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) ↦ F (p.2 - p.1)) := by
      ext ⟨y, x⟩
      by_cases hx : x ∈ B <;> simp [hx]
    rw [heq]
    exact (hF_meas.comp (measurable_snd.sub measurable_fst)).indicator
      (MeasurableSet.univ.prod hB_meas)
  have heq : (fun y ↦ ballConv F R y) =
      fun y ↦ ∫⁻ x, B.indicator (fun z ↦ F (z - y)) x ∂volume :=
    funext fun y ↦ (lintegral_indicator hB_meas _).symm
  rw [heq]
  rw [lintegral_lintegral_swap hK_meas.aemeasurable]
  have hF_sub_int : ∀ x : EuclideanSpace ℝ (Fin d), ∫⁻ y, F (x - y) ∂volume = 1 := fun x ↦ by
    rw [(measurePreserving_sub_left_volume x).lintegral_comp_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding F]
    exact hF_int1
  have hinner : (fun x ↦ ∫⁻ y, B.indicator (fun z ↦ F (z - y)) x ∂volume) = B.indicator 1 := by
    ext x
    by_cases hx : x ∈ B
    · simp [hx, hF_sub_int x]
    · simp [hx]
  rw [hinner, lintegral_indicator_one hB_meas]

private lemma lintegral_ballConv_mul_tsum_shift {d : ℕ}
    {F G : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} {S : Set (EuclideanSpace ℝ (Fin d))}
    [Countable S] (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hG_int1 : ∫⁻ u, G u ∂volume = 1)
    (hHf_ae : (fun z ↦ ∑' s : S, F (z - s.val)) =ᵐ[volume] 1) (R : ℕ) :
    ∫⁻ y, ballConv F R y * (∑' s : S, G (y - s.val)) ∂volume =
      volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)) := by
  let B := closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hα_meas : Measurable (ballConv F R) := measurable_ballConv hF_meas R
  have hsum_α (u : EuclideanSpace ℝ (Fin d)) :
      (∑' s : S, ballConv F R (u + s.val)) = volume B := by
    have hα_shift (s : S) :
        ballConv F R (u + s.val) = ∫⁻ z in (-u) +ᵥ B, F (z - s.val) ∂volume := by
      change (∫⁻ x in B, F (x - (u + s.val)) ∂volume) = _
      rw [← lintegral_indicator hB_meas, ← lintegral_indicator (hB_meas.const_vadd (-u)),
        ← lintegral_add_right_eq_self
          (fun z ↦ B.indicator (fun x ↦ F (x - (u + s.val))) z) u]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ (-u) +ᵥ B
      · have hzu : z + u ∈ B := by
          simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm] using hz
        simp [hz, hzu, show z + u - (u + s.val) = z - s.val by abel]
      · have hzu : z + u ∉ B := fun h ↦ hz <| by
          simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm] using h
        simp [hz, hzu]
    rw [tsum_congr hα_shift]
    have htsum_F :
        ∫⁻ z in (-u) +ᵥ B, (∑' s : S, F (z - s.val)) ∂volume =
          ∑' s : S, ∫⁻ z in (-u) +ᵥ B, F (z - s.val) ∂volume :=
      lintegral_tsum (f := fun (s : S) (z : EuclideanSpace ℝ (Fin d)) ↦ F (z - s.val))
        (μ := volume.restrict ((-u) +ᵥ B)) fun s ↦
          (hF_meas.comp (measurable_sub_const s.val)).aemeasurable.restrict
    rw [← htsum_F]
    calc ∫⁻ z in (-u) +ᵥ B, ∑' s : S, F (z - s.val) ∂volume
        = ∫⁻ z in (-u) +ᵥ B, (1 : ℝ≥0∞) ∂volume :=
            lintegral_congr_ae (ae_restrict_of_ae hHf_ae)
      _ = volume ((-u) +ᵥ B) := setLIntegral_one _
      _ = volume B := measure_vadd volume (-u) B
  calc ∫⁻ y, ballConv F R y * (∑' s : S, G (y - s.val)) ∂volume
      = ∫⁻ y, ∑' s : S, ballConv F R y * G (y - s.val) ∂volume :=
          lintegral_congr fun y ↦ ENNReal.tsum_mul_left.symm
    _ = ∑' s : S, ∫⁻ y, ballConv F R y * G (y - s.val) ∂volume :=
          lintegral_tsum (f := fun (s : S) y ↦ ballConv F R y * G (y - s.val)) fun s ↦
            (hα_meas.fun_mul (hG_meas.comp (measurable_sub_const s.val))).aemeasurable
    _ = ∑' s : S, ∫⁻ u, ballConv F R (u + s.val) * G u ∂volume := by
          refine tsum_congr fun s ↦ ?_
          simpa [add_sub_cancel_right] using
            (lintegral_add_right_eq_self (fun y ↦ ballConv F R y * G (y - s.val)) s.val).symm
    _ = ∫⁻ u, ∑' s : S, ballConv F R (u + s.val) * G u ∂volume :=
          (lintegral_tsum (f := fun (s : S) u ↦ ballConv F R (u + s.val) * G u) fun s ↦
            ((hα_meas.comp (measurable_add_const s.val)).fun_mul hG_meas).aemeasurable).symm
    _ = ∫⁻ u, G u * (∑' s : S, ballConv F R (u + s.val)) ∂volume := by
          refine lintegral_congr fun u ↦ ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun s ↦ mul_comm _ _
    _ = ∫⁻ u, G u * volume B ∂volume := lintegral_congr fun u ↦ by rw [hsum_α u]
    _ = (∫⁻ u, G u ∂volume) * volume B := lintegral_mul_const _ hG_meas
    _ = volume B := by rw [hG_int1, one_mul]

private lemma tilesAtLevelAE_of_tilesAtLevelAE_of_isFunctionalPackingAE_of_countable
    {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S.Countable) (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hf_nn : 0 ≤ᵐ[volume] f) (hg_nn : 0 ≤ᵐ[volume] g)
    (hf_one : ∫ x, f x ∂volume = 1) (hg_one : ∫ x, g x ∂volume = 1)
    (hf_tile : TilesAtLevelAE f S 1) (hg_pack : IsFunctionalPackingAE g S) :
    TilesAtLevelAE g S 1 := by
  have : Countable S := hS.to_subtype
  have hF_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) volume :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable hf_int.aemeasurable
  have hG_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (g x)) volume :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable hg_int.aemeasurable
  let F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := hF_aem.mk (fun x ↦ ENNReal.ofReal (f x))
  let G : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := hG_aem.mk (fun x ↦ ENNReal.ofReal (g x))
  have hF_meas : Measurable F := hF_aem.measurable_mk
  have hG_meas : Measurable G := hG_aem.measurable_mk
  have hF_ae : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[volume] F := hF_aem.ae_eq_mk
  have hG_ae : (fun x ↦ ENNReal.ofReal (g x)) =ᵐ[volume] G := hG_aem.ae_eq_mk
  have hF_int1 : ∫⁻ x, F x ∂volume = 1 := by
    rw [← lintegral_congr_ae hF_ae, ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn,
      hf_one, ENNReal.ofReal_one]
  have hG_int1 : ∫⁻ x, G x ∂volume = 1 := by
    rw [← lintegral_congr_ae hG_ae, ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
      hg_one, ENNReal.ofReal_one]
  let H_f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦ ∑' s : S, F (z - s.val)
  let H_g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ ∑' s : S, G (y - s.val)
  have hHg_meas : Measurable H_g := by
    change Measurable fun y ↦ ∑' s : S, G (y - s.val)
    simp_rw [tsum_eq_iSup_sum]
    exact .iSup fun Ffin ↦ Ffin.measurable_fun_sum fun s _ ↦
      hG_meas.comp (measurable_id.sub measurable_const)
  have hHf_ae : H_f =ᵐ[volume] 1 := by
    have hF_shift : ∀ᵐ z ∂volume, ∀ s : S,
        F (z - s.val) = ENNReal.ofReal (f (z - s.val)) ∧ 0 ≤ f (z - s.val) := by
      refine ae_all_iff.mpr fun s ↦ ?_
      have hmp := (measurePreserving_sub_right
        (volume : Measure (EuclideanSpace ℝ (Fin d))) s.val).quasiMeasurePreserving
      exact ((hmp.ae hF_ae).mono fun _ h ↦ h.symm).and (hmp.ae hf_nn)
    filter_upwards [hf_tile, hF_shift] with z hzt hzs
    have h1 : H_f z = ∑' s : S, ENNReal.ofReal (f (z - s.val)) :=
      tsum_congr fun s ↦ (hzs s).1
    rw [h1, ← ENNReal.ofReal_tsum_of_nonneg (fun s ↦ (hzs s).2) hzt.1, hzt.2, ENNReal.ofReal_one]
    rfl
  have hG_shift : ∀ᵐ y ∂volume, ∀ s : S,
      G (y - s.val) = ENNReal.ofReal (g (y - s.val)) ∧ 0 ≤ g (y - s.val) := by
    refine ae_all_iff.mpr fun s ↦ ?_
    have hmp := (measurePreserving_sub_right
      (volume : Measure (EuclideanSpace ℝ (Fin d))) s.val).quasiMeasurePreserving
    exact ((hmp.ae hG_ae).mono fun _ h ↦ h.symm).and (hmp.ae hg_nn)
  have hHg_ae_le : ∀ᵐ y ∂volume, H_g y ≤ 1 := by
    filter_upwards [hg_pack, hG_shift] with y hyp hys
    have h1 : H_g y = ∑' s : S, ENNReal.ofReal (g (y - s.val)) :=
      tsum_congr fun s ↦ (hys s).1
    rw [h1, ← ENNReal.ofReal_tsum_of_nonneg (fun s ↦ (hys s).2) hyp.1]
    exact ENNReal.ofReal_le_one.mpr hyp.2
  let H'_g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ min 1 (H_g y)
  let W : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ 1 - H'_g y
  have hH'g_meas : Measurable H'_g := measurable_const.min hHg_meas
  have hW_meas : Measurable W := measurable_const.sub hH'g_meas
  have hH'g_le : ∀ y, H'_g y ≤ 1 := fun y ↦ min_le_left 1 (H_g y)
  have hH'g_add_W : ∀ y, H'_g y + W y = 1 := fun y ↦ add_tsub_cancel_of_le (hH'g_le y)
  have hH'g_ae : H'_g =ᵐ[volume] H_g := hHg_ae_le.mono fun y hy ↦ min_eq_right hy
  have hW_ae_mul_zero : ∀ R : ℕ, ∀ᵐ y ∂volume, ballConv F R y * W y = 0 := by
    intro R
    let B := closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    have hB_lt : volume B < ⊤ := measure_closedBall_lt_top
    have hα_meas : Measurable (ballConv F R) := measurable_ballConv hF_meas R
    have hα_int : ∫⁻ y, ballConv F R y ∂volume = volume B :=
      lintegral_ballConv hF_meas hF_int1 R
    have hα_Hg : ∫⁻ y, ballConv F R y * H_g y ∂volume = volume B :=
      lintegral_ballConv_mul_tsum_shift hF_meas hG_meas hG_int1 hHf_ae R
    have hα_H'g : ∫⁻ y, ballConv F R y * H'_g y ∂volume = volume B := by
      have hcongr : (fun y ↦ ballConv F R y * H'_g y) =ᵐ[volume]
          fun y ↦ ballConv F R y * H_g y :=
        hH'g_ae.mono fun y hy ↦ by dsimp only; rw [hy]
      rw [lintegral_congr_ae hcongr, hα_Hg]
    have hadd : volume B + ∫⁻ y, ballConv F R y * W y ∂volume = volume B + 0 := by
      calc volume B + ∫⁻ y, ballConv F R y * W y ∂volume
          = (∫⁻ y, ballConv F R y * H'_g y ∂volume) +
              ∫⁻ y, ballConv F R y * W y ∂volume := by rw [hα_H'g]
        _ = ∫⁻ y, (ballConv F R y * H'_g y + ballConv F R y * W y) ∂volume :=
              (lintegral_add_left (f := fun y ↦ ballConv F R y * H'_g y)
                (hα_meas.fun_mul hH'g_meas) (fun y ↦ ballConv F R y * W y)).symm
        _ = ∫⁻ y, ballConv F R y ∂volume := lintegral_congr fun y ↦ by
              rw [← mul_add, hH'g_add_W y, mul_one]
        _ = volume B + 0 := by rw [hα_int, add_zero]
    have hW_int0 : ∫⁻ y, ballConv F R y * W y ∂volume = 0 :=
      (ENNReal.add_right_inj hB_lt.ne).mp hadd
    exact (lintegral_eq_zero_iff (hα_meas.fun_mul hW_meas)).mp hW_int0
  have hW_ae_zero : ∀ᵐ y ∂volume, W y = 0 := by
    have hall : ∀ᵐ y ∂volume, ∀ R : ℕ, ballConv F R y * W y = 0 :=
      ae_all_iff.mpr hW_ae_mul_zero
    filter_upwards [hall] with y hy
    have htend : Tendsto (fun R : ℕ ↦ ballConv F R y) atTop (𝓝 (∫⁻ x, F (x - y) ∂volume)) := by
      have heq : (fun R : ℕ ↦ ballConv F R y) = fun R : ℕ ↦
          ∫⁻ x, (closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)).indicator
            (fun x ↦ F (x - y)) x ∂volume :=
        funext fun R ↦ (lintegral_indicator measurableSet_closedBall _).symm
      rw [heq]
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun R ↦ (hF_meas.comp (measurable_id.sub measurable_const)).indicator
          measurableSet_closedBall |>.aemeasurable)
        (Eventually.of_forall fun x m n hmn ↦ ?_)
        (Eventually.of_forall fun x ↦ ?_)
      · by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ)
        · have hx' : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) :=
            closedBall_subset_closedBall (Nat.cast_le.mpr hmn) hx
          simp [hx, hx']
        · simp [hx]
      · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨⌈‖x‖⌉₊, fun R hR ↦ ?_⟩)
        have hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ) := by
          simpa [mem_closedBall, dist_zero_right] using
            (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hR)
        exact (Set.indicator_of_mem hx (fun z ↦ F (z - y))).symm
    have hlim1 : ∫⁻ x, F (x - y) ∂volume = 1 := by
      rw [lintegral_sub_right_eq_self F y]
      exact hF_int1
    rw [hlim1] at htend
    obtain ⟨R, hR⟩ := eventually_atTop.mp (htend.eventually (Ioi_mem_nhds zero_lt_one))
    exact (mul_eq_zero.mp (hy R)).resolve_left (hR R le_rfl).ne'
  rw [tilesAtLevelAE_iff]
  filter_upwards [hg_pack, hG_shift, hH'g_ae, hW_ae_zero] with y hyp hys hH'y hWy
  refine ⟨hyp.1, ?_⟩
  have hH'1 : H'_g y = 1 := le_antisymm (hH'g_le y) (tsub_eq_zero_iff_le.mp hWy)
  have hHg1 : H_g y = 1 := hH'y.symm.trans hH'1
  have h1 : H_g y = ∑' s : S, ENNReal.ofReal (g (y - s.val)) :=
    tsum_congr fun s ↦ (hys s).1
  rw [h1, ← ENNReal.ofReal_tsum_of_nonneg (fun s ↦ (hys s).2) hyp.1] at hHg1
  exact ENNReal.ofReal_eq_one.mp hHg1

/-- **Kolountzakis' Packing–Tiling Equivalence (`[K99]`)** for countable translation sets:
if $f, g \in L^1(\mathbb{R}^d)$ are nonnegative a.e. with $\int f = \int g = 1$ and both
functionally pack $\mathbb{R}^d$ a.e. along a countable set $S$, then $f$ tiles $\mathbb{R}^d$
a.e. at level $1$ along $S$ if and only if $g$ does. -/
theorem tilesAtLevelAE_iff_of_isFunctionalPackingAE_of_countable
    {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S.Countable)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hf_nn : 0 ≤ᵐ[volume] f) (hg_nn : 0 ≤ᵐ[volume] g)
    (hf_one : ∫ x, f x ∂volume = 1) (hg_one : ∫ x, g x ∂volume = 1)
    (hf_pack : IsFunctionalPackingAE f S) (hg_pack : IsFunctionalPackingAE g S) :
    TilesAtLevelAE f S 1 ↔ TilesAtLevelAE g S 1 :=
  ⟨fun hf ↦ tilesAtLevelAE_of_tilesAtLevelAE_of_isFunctionalPackingAE_of_countable
      hS hf_int hg_int hf_nn hg_nn hf_one hg_one hf hg_pack,
    fun hg ↦ tilesAtLevelAE_of_tilesAtLevelAE_of_isFunctionalPackingAE_of_countable
      hS hg_int hf_int hg_nn hf_nn hg_one hf_one hg hf_pack⟩

/-- **Kolountzakis' Packing–Tiling Equivalence (`[K99]`)** without an explicit countability
hypothesis: if $f, g \in L^1(\mathbb{R}^d)$ are pointwise nonnegative with $\int f = \int g = 1$
and both functionally pack $\mathbb{R}^d$ a.e. along $S$, then $f$ tiles $\mathbb{R}^d$ a.e. at
level $1$ along $S$ if and only if $g$ does. -/
theorem tilesAtLevelAE_iff_of_isFunctionalPackingAE
    {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_one : ∫ x, f x ∂volume = 1) (hg_one : ∫ x, g x ∂volume = 1)
    (hf_pack : IsFunctionalPackingAE f S) (hg_pack : IsFunctionalPackingAE g S) :
    TilesAtLevelAE f S 1 ↔ TilesAtLevelAE g S 1 :=
  tilesAtLevelAE_iff_of_isFunctionalPackingAE_of_countable
    (countable_of_isFunctionalPackingAE hf_nn hf_int (by linarith) hf_pack)
    hf_int hg_int (Eventually.of_forall hf_nn) (Eventually.of_forall hg_nn)
    hf_one hg_one hf_pack hg_pack

/-- One-dimensional **Kolountzakis' Packing–Tiling Equivalence (`[K99]`)** for countable
translation sets $S \subseteq \mathbb{R}$. -/
theorem tilesAtLevelAEReal_iff_of_isFunctionalPackingAEReal_of_countable
    {f g : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hf_nn : 0 ≤ᵐ[volume] f) (hg_nn : 0 ≤ᵐ[volume] g)
    (hf_one : ∫ x, f x ∂volume = 1) (hg_one : ∫ x, g x ∂volume = 1)
    (hf_pack : IsFunctionalPackingAEReal f S) (hg_pack : IsFunctionalPackingAEReal g S) :
    TilesAtLevelAEReal f S 1 ↔ TilesAtLevelAEReal g S 1 := by
  have hmp := volume_preserving_finOneMeasEquiv
  have heqf : (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ f (ξ 0)) = f ∘ finOneMeasEquiv :=
    funext fun ξ ↦ by simp [finOneMeasEquiv_apply]
  have heqg : (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ g (ξ 0)) = g ∘ finOneMeasEquiv :=
    funext fun ξ ↦ by simp [finOneMeasEquiv_apply]
  rw [← tilesAtLevelAE_finOne_iff f S 1, ← tilesAtLevelAE_finOne_iff g S 1]
  exact tilesAtLevelAE_iff_of_isFunctionalPackingAE_of_countable (hS.image finOne)
    (heqf ▸ (hmp.integrable_comp_emb finOneMeasEquiv.measurableEmbedding).mpr hf_int)
    (heqg ▸ (hmp.integrable_comp_emb finOneMeasEquiv.measurableEmbedding).mpr hg_int)
    (heqf ▸ hmp.quasiMeasurePreserving.ae hf_nn)
    (heqg ▸ hmp.quasiMeasurePreserving.ae hg_nn)
    (by simpa [finOneMeasEquiv_apply] using (hmp.integral_comp' (g := f)).trans hf_one)
    (by simpa [finOneMeasEquiv_apply] using (hmp.integral_comp' (g := g)).trans hg_one)
    ((isFunctionalPackingAE_finOne_iff f S).mpr hf_pack)
    ((isFunctionalPackingAE_finOne_iff g S).mpr hg_pack)

/-- One-dimensional **Kolountzakis' Packing–Tiling Equivalence (`[K99]`)** for pointwise
nonnegative profiles without an explicit countability hypothesis. -/
theorem tilesAtLevelAEReal_iff_of_isFunctionalPackingAEReal
    {f g : ℝ → ℝ} {S : Set ℝ}
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_one : ∫ x, f x ∂volume = 1) (hg_one : ∫ x, g x ∂volume = 1)
    (hf_pack : IsFunctionalPackingAEReal f S) (hg_pack : IsFunctionalPackingAEReal g S) :
    TilesAtLevelAEReal f S 1 ↔ TilesAtLevelAEReal g S 1 :=
  tilesAtLevelAEReal_iff_of_isFunctionalPackingAEReal_of_countable
    (countable_of_isFunctionalPackingAEReal hf_nn hf_int (by linarith) hf_pack)
    hf_int hg_int (Eventually.of_forall hf_nn) (Eventually.of_forall hg_nn)
    hf_one hg_one hf_pack hg_pack

/-! ### 4. Set Packing and Unit-Interval Tiling Rigidity -/

/-- Any subset $E \subseteq \mathbb{R}$ functionally packs $\mathbb{R}$ a.e. along a countable
set $S$ if and only if distinct translates $s_1 + E$ and $s_2 + E$ are pairwise disjoint up to
Lebesgue null sets. -/
theorem isFunctionalPackingAEReal_indicator_iff_pairwise_ae_disjoint
    {E : Set ℝ} {S : Set ℝ} (hS : S.Countable) :
    IsFunctionalPackingAEReal (E.indicator 1) S ↔
      Pairwise (fun s₁ s₂ : S ↦ volume ((s₁.val +ᵥ E) ∩ (s₂.val +ᵥ E)) = 0) := by
  have : Countable S := hS.to_subtype
  have hpt : ∀ ξ : ℝ,
      (Summable (fun s : S ↦ E.indicator (1 : ℝ → ℝ) (ξ - s.val)) ∧
        (∑' s : S, E.indicator (1 : ℝ → ℝ) (ξ - s.val)) ≤ 1) ↔
      (∀ s₁ s₂ : S, s₁ ≠ s₂ → ξ ∉ (s₁.val +ᵥ E) ∩ (s₂.val +ᵥ E)) := by
    intro ξ
    constructor
    · rintro ⟨hsumm, hle⟩ s₁ s₂ hne ⟨h1, h2⟩
      have h1' : ξ - s₁.val ∈ E := by
        simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using h1
      have h2' : ξ - s₂.val ∈ E := by
        simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using h2
      have hpair : ∑ s ∈ ({s₁, s₂} : Finset S), E.indicator (1 : ℝ → ℝ) (ξ - s.val) = 2 := by
        rw [Finset.sum_pair hne]
        simp [h1', h2']
        norm_num
      have hle2 : (2 : ℝ) ≤ ∑' s : S, E.indicator (1 : ℝ → ℝ) (ξ - s.val) := by
        rw [← hpair]
        exact hsumm.sum_le_tsum {s₁, s₂} fun s _ ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      linarith
    · intro hdisj
      by_cases hex : ∃ s₀ : S, ξ - s₀.val ∈ E
      · obtain ⟨s₀, hs₀⟩ := hex
        have hfun : (fun s : S ↦ E.indicator (1 : ℝ → ℝ) (ξ - s.val)) =
            fun s : S ↦ if s = s₀ then (1 : ℝ) else 0 := by
          ext s
          by_cases hs : s = s₀
          · subst hs; simp [hs₀]
          · have hnot : ξ - s.val ∉ E := by
              intro hsE
              apply hdisj s s₀ hs
              refine ⟨?_, ?_⟩
              · simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hsE
              · simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hs₀
            simp [hs, hnot]
        rw [hfun]
        exact ⟨summable_of_ne_finset_zero (s := {s₀}) fun s hs ↦ by
          simp only [Finset.mem_singleton] at hs; simp [hs],
          (tsum_ite_eq s₀ (fun _ ↦ (1 : ℝ))).le⟩
      · push Not at hex
        have hfun : (fun s : S ↦ E.indicator (1 : ℝ → ℝ) (ξ - s.val)) = fun _ ↦ 0 := by
          ext s; simp [Set.indicator_of_notMem (hex s)]
        rw [hfun]
        exact ⟨summable_zero, by simp⟩
  rw [isFunctionalPackingAEReal_iff]
  simp_rw [hpt]
  have heq : (∀ᵐ ξ ∂volume, ∀ s₁ s₂ : S, s₁ ≠ s₂ → ξ ∉ (s₁.val +ᵥ E) ∩ (s₂.val +ᵥ E)) ↔
      ∀ s₁ s₂ : S, s₁ ≠ s₂ → volume ((s₁.val +ᵥ E) ∩ (s₂.val +ᵥ E)) = 0 := by
    rw [ae_all_iff]
    refine forall_congr' fun s₁ ↦ ?_
    rw [ae_all_iff]
    refine forall_congr' fun s₂ ↦ ?_
    by_cases hne : s₁ ≠ s₂
    · simp [hne, ae_iff]
    · simp [hne]
  exact heq

private lemma false_of_ae_notMem_Ioo {a b : ℝ} (hab : a < b)
    (hae : ∀ᵐ ξ ∂volume, ξ ∉ Set.Ioo a b) : False := by
  rw [ae_iff] at hae
  have hvol0 : volume (Set.Ioo a b) = 0 :=
    measure_mono_null (s := Set.Ioo a b) (t := {ξ | ¬ ξ ∉ Set.Ioo a b})
      (fun _ hξ h ↦ h hξ) hae
  have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact hvol_pos.ne' hvol0

private lemma false_of_unitInterval_tiles_forall_notMem {Λ : Set ℝ}
    (htile : TilesAtLevelAEReal ((Set.Ico (0 : ℝ) 1).indicator 1) Λ 1)
    {a b : ℝ} (hab : a < b)
    (hno : ∀ ξ ∈ Set.Ioo a b, ∀ s : Λ, ξ - s.val ∉ Set.Ico (0 : ℝ) 1) : False := by
  refine false_of_ae_notMem_Ioo hab ?_
  filter_upwards [htile] with ξ hξ hmem
  have h0 : (∑' s : Λ, (Set.Ico (0 : ℝ) 1).indicator (1 : ℝ → ℝ) (ξ - s.val)) = 0 := by
    have hfun : (fun s : Λ ↦ (Set.Ico (0 : ℝ) 1).indicator (1 : ℝ → ℝ) (ξ - s.val)) =
        fun _ ↦ 0 := by
      ext s; simp [Set.indicator_of_notMem (hno ξ hmem s)]
    simp [hfun]
  exact zero_ne_one (h0.symm.trans hξ.2)

private lemma add_one_mem_of_unitInterval_tiles {Λ : Set ℝ}
    (hsep : ∀ t₁ ∈ Λ, ∀ t₂ ∈ Λ, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|)
    (htile : TilesAtLevelAEReal ((Set.Ico (0 : ℝ) 1).indicator 1) Λ 1)
    {x : ℝ} (hx : x ∈ Λ) : x + 1 ∈ Λ := by
  have hsub : (Λ ∩ Set.Ico (x + 1) (x + 2)).Subsingleton := by
    intro a ha b hb
    by_contra hne
    have h1 := hsep a ha.1 b hb.1 hne
    have h2 : |a - b| < 1 :=
      abs_lt.mpr ⟨by linarith [ha.2.1, hb.2.2], by linarith [ha.2.2, hb.2.1]⟩
    linarith
  by_cases hne : (Λ ∩ Set.Ico (x + 1) (x + 2)).Nonempty
  · obtain ⟨a, ha⟩ := hne
    suffices h_eq : a = x + 1 by exact h_eq ▸ ha.1
    by_contra hne_a
    have hlt : x + 1 < a := lt_of_le_of_ne ha.2.1 (Ne.symm hne_a)
    refine false_of_unitInterval_tiles_forall_notMem htile hlt fun ξ hξ s hmem ↦ ?_
    have hs_ge : x + 1 ≤ s.val := by
      have hs_gt : x < s.val := by linarith [hξ.1, hmem.2]
      have h1 := hsep s.val s.property x hx hs_gt.ne'
      rw [abs_of_pos (sub_pos.mpr hs_gt)] at h1
      linarith
    have hs_mem : s.val ∈ Λ ∩ Set.Ico (x + 1) (x + 2) :=
      ⟨s.property, hs_ge, by linarith [hmem.1, hξ.2, ha.2.2]⟩
    have h_eq : s.val = a := hsub hs_mem ha
    linarith [hmem.1, hξ.2, h_eq]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine False.elim (false_of_unitInterval_tiles_forall_notMem htile
      (by linarith : x + 1 < x + 2) fun ξ hξ s hmem ↦ ?_)
    have hs_ge : x + 1 ≤ s.val := by
      have hs_gt : x < s.val := by linarith [hξ.1, hmem.2]
      have h1 := hsep s.val s.property x hx hs_gt.ne'
      rw [abs_of_pos (sub_pos.mpr hs_gt)] at h1
      linarith
    have hs_mem : s.val ∈ Λ ∩ Set.Ico (x + 1) (x + 2) :=
      ⟨s.property, hs_ge, by linarith [hmem.1, hξ.2]⟩
    rw [hne] at hs_mem
    exact hs_mem

private lemma sub_one_mem_of_unitInterval_tiles {Λ : Set ℝ}
    (hsep : ∀ t₁ ∈ Λ, ∀ t₂ ∈ Λ, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|)
    (htile : TilesAtLevelAEReal ((Set.Ico (0 : ℝ) 1).indicator 1) Λ 1)
    {x : ℝ} (hx : x ∈ Λ) : x - 1 ∈ Λ := by
  have hsub : (Λ ∩ Set.Ioc (x - 2) (x - 1)).Subsingleton := by
    intro a ha b hb
    by_contra hne
    have h1 := hsep a ha.1 b hb.1 hne
    have h2 : |a - b| < 1 :=
      abs_lt.mpr ⟨by linarith [ha.2.1, hb.2.2], by linarith [ha.2.2, hb.2.1]⟩
    linarith
  by_cases hne : (Λ ∩ Set.Ioc (x - 2) (x - 1)).Nonempty
  · obtain ⟨b, hb⟩ := hne
    suffices h_eq : b = x - 1 by exact h_eq ▸ hb.1
    by_contra hne_b
    have hlt : b < x - 1 := lt_of_le_of_ne hb.2.2 hne_b
    refine false_of_unitInterval_tiles_forall_notMem htile (by linarith : b + 1 < x)
      fun ξ hξ s hmem ↦ ?_
    have hs_le : s.val ≤ x - 1 := by
      have hs_lt : s.val < x := by linarith [hξ.2, hmem.1]
      have h1 := hsep x hx s.val s.property hs_lt.ne'
      rw [abs_of_pos (sub_pos.mpr hs_lt)] at h1
      linarith
    have hs_mem : s.val ∈ Λ ∩ Set.Ioc (x - 2) (x - 1) :=
      ⟨s.property, by linarith [hb.2.1, hξ.1, hmem.2], hs_le⟩
    have h_eq : s.val = b := hsub hs_mem hb
    linarith [hmem.2, hξ.1, h_eq]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine False.elim (false_of_unitInterval_tiles_forall_notMem htile (by linarith : x - 1 < x)
      fun ξ hξ s hmem ↦ ?_)
    have hs_le : s.val ≤ x - 1 := by
      have hs_lt : s.val < x := by linarith [hξ.2, hmem.1]
      have h1 := hsep x hx s.val s.property hs_lt.ne'
      rw [abs_of_pos (sub_pos.mpr hs_lt)] at h1
      linarith
    have hs_mem : s.val ∈ Λ ∩ Set.Ioc (x - 2) (x - 1) :=
      ⟨s.property, by linarith [hξ.1, hmem.2], hs_le⟩
    rw [hne] at hs_mem
    exact hs_mem

/-- Any $1$-separated set $\Lambda \subseteq \mathbb{R}$ containing $0$ along which
$\mathbf{1}_{[0, 1)}$ tiles $\mathbb{R}$ a.e. at level $1$ equals $\mathbb{Z}$. -/
theorem eq_int_of_zero_mem_of_unitInterval_tiles {Λ : Set ℝ}
    (h0 : (0 : ℝ) ∈ Λ) (hsep : ∀ t₁ ∈ Λ, ∀ t₂ ∈ Λ, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|)
    (htile : TilesAtLevelAEReal ((Set.Ico (0 : ℝ) 1).indicator 1) Λ 1) :
    Λ = Set.range (Int.cast : ℤ → ℝ) := by
  have hint_mem : ∀ k : ℤ, (k : ℝ) ∈ Λ := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using h0
    | succ n ih =>
      simpa [Int.cast_add, Int.cast_one] using add_one_mem_of_unitInterval_tiles hsep htile ih
    | pred n ih =>
      simpa [Int.cast_sub, Int.cast_one] using sub_one_mem_of_unitInterval_tiles hsep htile ih
  ext x
  refine ⟨fun hx ↦ ⟨⌊x⌋, ?_⟩, fun ⟨k, hk⟩ ↦ hk ▸ hint_mem k⟩
  by_contra hne
  have h1 := hsep x hx (⌊x⌋ : ℝ) (hint_mem ⌊x⌋) (Ne.symm hne)
  have h2 : |x - (⌊x⌋ : ℝ)| < 1 := abs_lt.mpr
    ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  linarith

/-- Any $1$-separated set $\Lambda \subseteq \mathbb{R}$ containing $0$ along which
$\mathbf{1}_{[0, 1]}$ tiles $\mathbb{R}$ a.e. at level $1$ equals $\mathbb{Z}$. -/
theorem eq_int_of_zero_mem_of_Icc_unit_tiles {Λ : Set ℝ}
    (h0 : (0 : ℝ) ∈ Λ) (hsep : ∀ t₁ ∈ Λ, ∀ t₂ ∈ Λ, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|)
    (htile : TilesAtLevelAEReal ((Set.Icc (0 : ℝ) 1).indicator 1) Λ 1) :
    Λ = Set.range (Int.cast : ℤ → ℝ) := by
  have hcnt : Λ.Countable := by
    have huniv : Λ = ⋃ k : ℤ, Λ ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ico]
      exact ⟨fun hx ↦ ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    rw [huniv]
    refine Set.countable_iUnion fun k ↦ Set.Subsingleton.countable fun a ha b hb ↦ ?_
    by_contra hne
    have h1 := hsep a ha.1 b hb.1 hne
    have h2 : |a - b| < 1 :=
      abs_lt.mpr ⟨by linarith [ha.2.1, hb.2.2], by linarith [ha.2.2, hb.2.1]⟩
    linarith
  have : Countable Λ := hcnt.to_subtype
  have hcongr : ∀ᵐ ξ ∂volume, ∀ s : Λ,
      (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) (ξ - s.val) =
        (Set.Ico (0 : ℝ) 1).indicator (1 : ℝ → ℝ) (ξ - s.val) := by
    refine ae_all_iff.mpr fun s ↦ ?_
    have hnull : volume ({s.val + 1} : Set ℝ) = 0 := Real.volume_singleton
    have hae : ∀ᵐ ξ ∂volume, ξ ∉ ({s.val + 1} : Set ℝ) := ae_iff.mpr (by simp [hnull])
    filter_upwards [hae] with ξ hξ
    have hne1 : ξ - s.val ≠ 1 := fun h ↦ hξ (by simp only [Set.mem_singleton_iff]; linarith)
    by_cases h0 : 0 ≤ ξ - s.val
    · by_cases h1 : ξ - s.val < 1
      · simp [h0, h1, h1.le]
      · have hgt : ¬ ξ - s.val ≤ 1 := fun hle ↦ hne1 (le_antisymm hle (not_lt.mp h1))
        simp [h1, hgt]
    · simp [h0]
  have htile_ico : TilesAtLevelAEReal ((Set.Ico (0 : ℝ) 1).indicator 1) Λ 1 := by
    rw [tilesAtLevelAEReal_iff]
    filter_upwards [htile, hcongr] with ξ hξ hceq
    have hfun : (fun s : Λ ↦ (Set.Ico (0 : ℝ) 1).indicator (1 : ℝ → ℝ) (ξ - s.val)) =
        fun s : Λ ↦ (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) (ξ - s.val) :=
      funext fun s ↦ (hceq s).symm
    rwa [hfun]
  exact eq_int_of_zero_mem_of_unitInterval_tiles h0 hsep htile_ico

/-! ### 5. Positive and Sharpness Witnesses -/

/-- Positive witness: $\mathbf{1}_{[0, 1)}$ functionally packs and tiles $\mathbb{R}$ pointwise
at level $1$ along $\mathbb{Z}$. -/
theorem isFunctionalPackingReal_Ico_zero_one_int :
    IsFunctionalPackingReal ((Set.Ico (0 : ℝ) 1).indicator 1) (Set.range (Int.cast : ℤ → ℝ)) ∧
    TilesAtLevelReal ((Set.Ico (0 : ℝ) 1).indicator 1) (Set.range (Int.cast : ℤ → ℝ)) 1 := by
  have htile : TilesAtLevelReal ((Set.Ico (0 : ℝ) 1).indicator 1)
      (Set.range (Int.cast : ℤ → ℝ)) 1 := by
    intro ξ
    let t₀ : (Set.range (Int.cast : ℤ → ℝ)) := ⟨(⌊ξ⌋ : ℝ), ⌊ξ⌋, rfl⟩
    have hfun : (fun s : (Set.range (Int.cast : ℤ → ℝ)) ↦
          (Set.Ico (0 : ℝ) 1).indicator (1 : ℝ → ℝ) (ξ - s.val)) =
        fun s ↦ if s = t₀ then (1 : ℝ) else 0 := by
      ext s
      obtain ⟨k, hk⟩ := s.property
      by_cases hs : s = t₀
      · have hmem : ξ - t₀.val ∈ Set.Ico (0 : ℝ) 1 := by
          rw [Set.mem_Ico]
          exact ⟨sub_nonneg.mpr (Int.floor_le ξ), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one ξ)⟩
        subst hs
        simp [hmem]
      · have hk_ne : k ≠ ⌊ξ⌋ := fun heq ↦ hs (Subtype.ext (by simp [t₀, ← hk, heq]))
        have hnotmem : ξ - s.val ∉ Set.Ico (0 : ℝ) 1 := by
          rw [← hk, Set.mem_Ico]
          intro ⟨hlo, hhi⟩
          exact hk_ne (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm
        simp [hs, hnotmem]
    rw [hfun]
    exact ⟨summable_of_ne_finset_zero (s := {t₀}) fun s hs ↦ by
      simp only [Finset.mem_singleton] at hs; simp [hs], tsum_ite_eq t₀ (fun _ ↦ (1 : ℝ))⟩
  exact ⟨htile.isFunctionalPackingReal, htile⟩

/-- Sharpness witness: $\mathbf{1}_{[0, 1)}$ has integral $1$ and functionally packs $\mathbb{R}$
along $2\mathbb{Z}$, yet fails to tile $\mathbb{R}$ a.e. at level $1$ along $2\mathbb{Z}$. -/
theorem isFunctionalPackingReal_Ico_zero_one_two_int_not_tiles :
    let H : ℝ → ℝ := (Set.Ico (0 : ℝ) 1).indicator 1
    let S : Set ℝ := Set.range (fun k : ℤ ↦ (2 : ℝ) * k)
    IsFunctionalPackingReal H S ∧ (∫ x : ℝ, H x ∂volume = 1) ∧ ¬ TilesAtLevelAEReal H S 1 := by
  intro H S
  have hpack : IsFunctionalPackingReal H S := by
    intro ξ
    by_cases hex : ∃ k : ℤ, ξ - (2 : ℝ) * k ∈ Set.Ico (0 : ℝ) 1
    · obtain ⟨k₀, hk₀⟩ := hex
      let s₀ : S := ⟨(2 : ℝ) * k₀, k₀, rfl⟩
      have hfun : (fun s : S ↦ H (ξ - s.val)) = fun s : S ↦ if s = s₀ then (1 : ℝ) else 0 := by
        ext s
        obtain ⟨k, hk⟩ := s.property
        by_cases hs : s = s₀
        · subst hs; simp [H, s₀, hk₀]
        · have hkne : k ≠ k₀ := fun heq ↦ hs (Subtype.ext (by simp [s₀, ← hk, heq]))
          have hnotmem : ξ - s.val ∉ Set.Ico (0 : ℝ) 1 := by
            rw [← hk, Set.mem_Ico]
            intro ⟨hlo, hhi⟩
            have hf1 : (⌊ξ⌋ : ℤ) = 2 * k := by
              rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
            have hf2 : (⌊ξ⌋ : ℤ) = 2 * k₀ := by
              rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith [hk₀.1], by linarith [hk₀.2]⟩
            exact hkne (mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) (hf1.symm.trans hf2))
          simp [H, hs, hnotmem]
      rw [hfun]
      exact ⟨summable_of_ne_finset_zero (s := {s₀}) fun s hs ↦ by
        simp only [Finset.mem_singleton] at hs; simp [hs], (tsum_ite_eq s₀ (fun _ ↦ (1 : ℝ))).le⟩
    · push Not at hex
      have hfun : (fun s : S ↦ H (ξ - s.val)) = fun _ ↦ 0 := by
        ext s; obtain ⟨k, hk⟩ := s.property; simp [H, ← hk, Set.indicator_of_notMem (hex k)]
      rw [hfun]
      exact ⟨summable_zero, by simp⟩
  have hint : ∫ x : ℝ, H x ∂volume = 1 := by
    simp [H, integral_indicator measurableSet_Ico]
  have hntile : ¬ TilesAtLevelAEReal H S 1 := by
    intro htile
    refine false_of_unitInterval_tiles_forall_notMem htile (by norm_num : (1 : ℝ) < 2)
      fun ξ hξ s hmem ↦ ?_
    obtain ⟨k, hk⟩ := s.property
    rw [← hk, Set.mem_Ico] at hmem
    have hk_le : 2 * k ≤ 1 := by
      by_contra hk_gt
      have : (2 : ℤ) * k ≥ 2 := by omega
      have : (2 : ℝ) * (k : ℝ) ≥ 2 := by exact_mod_cast this
      linarith [hξ.2]
    have : (2 : ℤ) * k ≤ 0 := by omega
    have : (2 : ℝ) * (k : ℝ) ≤ 0 := by exact_mod_cast this
    linarith [hξ.1]
  exact ⟨hpack, hint, hntile⟩

/-- Sharpness witness: $\mathbf{1}_{[0, 2)}$ fails to functionally pack $\mathbb{R}$ a.e. along
$\mathbb{Z}$. -/
theorem not_isFunctionalPackingAEReal_Ico_zero_two_int :
    ¬ IsFunctionalPackingAEReal ((Set.Ico (0 : ℝ) 2).indicator 1)
      (Set.range (Int.cast : ℤ → ℝ)) := by
  intro hpack
  let S : Set ℝ := Set.range (Int.cast : ℤ → ℝ)
  let s₀ : S := ⟨(0 : ℝ), 0, Int.cast_zero⟩
  let s₁ : S := ⟨(1 : ℝ), 1, Int.cast_one⟩
  have hne : s₀ ≠ s₁ := fun h ↦ zero_ne_one (congrArg Subtype.val h)
  have hae : ∀ᵐ ξ ∂volume, ξ ∉ Set.Ioo (1 : ℝ) 2 := by
    filter_upwards [hpack] with ξ ⟨hsumm, hle⟩ hmem
    have h0mem : ξ - s₀.val ∈ Set.Ico (0 : ℝ) 2 := by
      simpa [s₀] using ⟨by linarith [hmem.1], hmem.2⟩
    have h1mem : ξ - s₁.val ∈ Set.Ico (0 : ℝ) 2 := by
      simpa [s₁] using ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hpair : ∑ s ∈ ({s₀, s₁} : Finset S),
        (Set.Ico (0 : ℝ) 2).indicator (1 : ℝ → ℝ) (ξ - s.val) = 2 := by
      rw [Finset.sum_pair hne]
      simp [h0mem, h1mem]
      norm_num
    have hge : (2 : ℝ) ≤ ∑' s : S, (Set.Ico (0 : ℝ) 2).indicator (1 : ℝ → ℝ) (ξ - s.val) := by
      calc (2 : ℝ) = ∑ s ∈ ({s₀, s₁} : Finset S),
            (Set.Ico (0 : ℝ) 2).indicator (1 : ℝ → ℝ) (ξ - s.val) := hpair.symm
        _ ≤ ∑' s : S, (Set.Ico (0 : ℝ) 2).indicator (1 : ℝ → ℝ) (ξ - s.val) :=
            hsumm.sum_le_tsum {s₀, s₁} fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    linarith
  exact false_of_ae_notMem_Ioo (by norm_num : (1 : ℝ) < 2) hae

end MeasureTheory
