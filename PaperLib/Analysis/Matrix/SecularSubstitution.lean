module

public import PaperLib.Analysis.Matrix.MeasurableEigenvector
public import PaperLib.Analysis.Matrix.SecularStieltjes
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Monotone Secular Branches, Hellmann–Feynman Derivative, and Stieltjes Change of Variables

For symmetric `B : Matrix n n ℝ` on `[Fintype n] [DecidableEq n]` and site `x : n`, this module
partitions `Matrix.secularRegSet B x` into finitely many open monotone branches of
`Matrix.secularCoupling B x`, proves the active-eigenmode fiber bijection and the single-site
Hellmann–Feynman eigenvalue derivative, and establishes the one-dimensional Stieltjes secular
Lebesgue and Bochner change-of-variables theorems under standard Lean axioms.

## Main declarations

- `Matrix.IsSymm.secularBranch`, `Matrix.IsSymm.secularBranchInv`,
  `Matrix.IsSymm.strictMonoOn_secularCoupling_secularBranch`,
  `Matrix.IsSymm.quasiMeasurePreserving_secularCoupling`,
  `Matrix.IsSymm.activeModeEquivSecularFiber`,
  `Matrix.IsSymm.sum_secularBranch_indicator_eq_sum_modes`,
  `Matrix.IsSymm.hasDerivAt_symmEigenvalueInc_add_single`,
  `Matrix.IsSymm.lintegral_secular_change_of_variables`,
  `Matrix.IsSymm.integrable_secular_change_of_variables_iff`,
  `Matrix.IsSymm.integral_secular_change_of_variables`,
  `Matrix.IsSymm.lintegral_secular_change_of_variables_volume`,
  `Matrix.IsSymm.integrable_secular_change_of_variables_volume_iff`,
  `Matrix.IsSymm.integral_secular_change_of_variables_volume`.

## References

* Raphael Ducatez, *Random centers of localization for random operators*, arXiv:2406.07035
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Matrix Topology

namespace Matrix

private lemma measurable_sphere_coord_sq {n : Type*} [Fintype n] (x : n) :
    Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ n) 1 ↦
      ((u : EuclideanSpace ℝ n) x) ^ 2 :=
  ((EuclideanSpace.proj x).continuous.measurable.comp measurable_subtypeVal).pow_const 2

/-! ### 1. Monotone Secular Branch Partition -/

section SecularBranches

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma measurable_secularCoupling_at (B : Matrix n n ℝ) (x : n) :
    Measurable (secularCoupling B x) :=
  (measurable_secularCoupling x).comp (measurable_const.prodMk measurable_id)

private lemma measurable_resolventUnitVec_at (B : Matrix n n ℝ) (x : n) :
    Measurable (resolventUnitVec B x) :=
  (measurable_resolventUnitVec x).comp (measurable_const.prodMk measurable_id)

private lemma notMem_activeEigenvalueFinset_of_mem_secularRegSet {B : Matrix n n ℝ} (hB : B.IsSymm)
    {x : n} {z : ℝ} (hz : z ∈ secularRegSet B x) : z ∉ hB.activeEigenvalueFinset x := fun hmem ↦ by
  obtain ⟨j, _, heq⟩ := hB.mem_activeEigenvalueFinset_iff.mp hmem
  exact hB.isUnit_sub_smul_iff.mp (mem_secularRegSet_iff.mp hz).1 j heq

/-- Monotone secular branch `U_{k, σ}` of symmetric `B` at coordinate `x : n`, consisting of all
`z ∈ secularRegSet B x` with `k` strictly smaller active eigenvalues and prescribed strict sign of
`diagResolventEntry B x z`. -/
def IsSymm.secularBranch {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    (p : Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool) : Set ℝ :=
  {z : ℝ | z ∈ secularRegSet B x ∧ ((hB.activeEigenvalueFinset x).filter (· < z)).card = p.1.val ∧
    (if p.2 then 0 < diagResolventEntry B x z else diagResolventEntry B x z < 0)}

theorem IsSymm.secularBranch_def {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    (p : Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool) :
    hB.secularBranch x p = {z : ℝ | z ∈ secularRegSet B x ∧
      ((hB.activeEigenvalueFinset x).filter (· < z)).card = p.1.val ∧
      (if p.2 then 0 < diagResolventEntry B x z else diagResolventEntry B x z < 0)} := by rfl

@[simp, grind =]
theorem IsSymm.mem_secularBranch_iff {B : Matrix n n ℝ} (hB : B.IsSymm) {x : n}
    {p : Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool} {z : ℝ} :
    z ∈ hB.secularBranch x p ↔ z ∈ secularRegSet B x ∧
      ((hB.activeEigenvalueFinset x).filter (· < z)).card = p.1.val ∧
      (if p.2 then 0 < diagResolventEntry B x z else diagResolventEntry B x z < 0) := Iff.rfl

/-- Every secular branch is contained in `secularRegSet B x`. -/
theorem IsSymm.secularBranch_subset_secularRegSet {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    (p : Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool) :
    hB.secularBranch x p ⊆ secularRegSet B x := fun _ hz ↦ hz.1

/-- Every secular branch `hB.secularBranch x p` is open in `ℝ`. -/
theorem IsSymm.isOpen_secularBranch {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    (p : Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool) : IsOpen (hB.secularBranch x p) := by
  rw [isOpen_iff_mem_nhds]; rintro z ⟨hreg, hk, hsign⟩
  have hcont := (hB.hasDerivAt_diagResolventEntry x (mem_secularRegSet_iff.mp hreg).1).continuousAt
  have hs_ev : ∀ᶠ w in 𝓝 z,
      if p.2 then 0 < diagResolventEntry B x w else diagResolventEntry B x w < 0 := by
    rcases p with ⟨_, _ | _⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsign ⊢
    · exact hcont.eventually (gt_mem_nhds hsign)
    · exact hcont.eventually (lt_mem_nhds hsign)
  have hf_ev : ∀ᶠ w in 𝓝 z, ∀ μ ∈ hB.activeEigenvalueFinset x, (μ < w ↔ μ < z) :=
    (Filter.eventually_all_finset _).mpr fun μ hμ ↦
      (lt_or_gt_of_ne fun heq : μ = z ↦
        notMem_activeEigenvalueFinset_of_mem_secularRegSet hB hreg (heq ▸ hμ)).elim
      (fun hlt ↦ (lt_mem_nhds hlt).mono fun _ hw ↦ iff_of_true hw hlt)
      (fun hgt ↦ (gt_mem_nhds hgt).mono fun _ hw ↦ iff_of_false hw.not_gt hgt.not_gt)
  filter_upwards [(isOpen_secularRegSet B x).mem_nhds hreg, hf_ev, hs_ev] with w hw_reg hw_f hw_s
  refine ⟨hw_reg, ?_, hw_s⟩
  rw [show (hB.activeEigenvalueFinset x).filter (· < w) =
      (hB.activeEigenvalueFinset x).filter (· < z) from Finset.filter_congr hw_f, hk]

/-- Every secular branch `hB.secularBranch x p` is Borel-measurable. -/
theorem IsSymm.measurableSet_secularBranch {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    (p : Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool) :
    MeasurableSet (hB.secularBranch x p) := (hB.isOpen_secularBranch x p).measurableSet

/-- The secular branches `hB.secularBranch x p` are pairwise disjoint across `p`. -/
theorem IsSymm.pairwise_disjoint_secularBranch {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) :
    Pairwise fun p q ↦ Disjoint (hB.secularBranch x p) (hB.secularBranch x q) := by
  rintro ⟨kp, bp⟩ ⟨kq, bq⟩ hpq; rw [Set.disjoint_left]; intro z hzp hzq
  have hk : kp = kq := Fin.ext (hzp.2.1.symm.trans hzq.2.1)
  rcases bp with _ | _ <;> rcases bq with _ | _ <;>
    simp only [mem_secularBranch_iff, Bool.false_eq_true, ↓reduceIte] at hzp hzq
  exacts [hpq (Prod.ext hk rfl), lt_asymm hzp.2.2 hzq.2.2, lt_asymm hzp.2.2 hzq.2.2,
    hpq (Prod.ext hk rfl)]

private noncomputable def branchIdxOf {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) (z : ℝ) :
    Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool := by
  classical
  exact (⟨((hB.activeEigenvalueFinset x).filter (· < z)).card,
    Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩, decide (0 < diagResolventEntry B x z))

private lemma mem_secularBranch_branchIdxOf {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) {z : ℝ}
    (hz : z ∈ secularRegSet B x) : z ∈ hB.secularBranch x (branchIdxOf hB x z) := by
  unfold branchIdxOf; refine ⟨hz, rfl, ?_⟩
  rcases lt_or_gt_of_ne (mem_secularRegSet_iff.mp hz).2 with hneg | hpos
  · rw [decide_eq_false hneg.not_gt]; exact hneg
  · rw [decide_eq_true hpos]; exact hpos

private lemma branchIdxOf_eq_of_mem {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) {z : ℝ}
    {p : Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool}
    (hzp : z ∈ hB.secularBranch x p) : branchIdxOf hB x z = p := by
  by_contra hne
  exact Set.disjoint_left.mp (hB.pairwise_disjoint_secularBranch x hne)
    (mem_secularBranch_branchIdxOf hB x hzp.1) hzp

/-- The union of all `2(m + 1)` secular branches equals `secularRegSet B x`. -/
theorem IsSymm.iUnion_secularBranch {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) :
    (⋃ p, hB.secularBranch x p) = secularRegSet B x :=
  Set.Subset.antisymm (Set.iUnion_subset (hB.secularBranch_subset_secularRegSet x)) fun _ hz ↦
    Set.mem_iUnion.mpr ⟨branchIdxOf hB x _, mem_secularBranch_branchIdxOf hB x hz⟩

/-- On each secular branch `hB.secularBranch x p`, `secularCoupling B x` is strictly increasing. -/
theorem IsSymm.strictMonoOn_secularCoupling_secularBranch {B : Matrix n n ℝ} (hB : B.IsSymm)
    (x : n) (p : Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool) :
    StrictMonoOn (secularCoupling B x) (hB.secularBranch x p) := by
  intro z₁ ⟨hreg₁, hk₁, hsign₁⟩ z₂ ⟨hreg₂, hk₂, hsign₂⟩ hz
  have hdisj : ∀ μ ∈ hB.activeEigenvalueFinset x, μ < z₁ ∨ z₂ < μ := fun μ hμ ↦ by
    have hsub : (hB.activeEigenvalueFinset x).filter (· < z₁) ⊆
        (hB.activeEigenvalueFinset x).filter (· < z₂) := fun w hw ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans hz⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hk₁, hk₂])
    refine if hlt : μ < z₁ then Or.inl hlt else Or.inr ?_
    have hnot : μ ∉ (hB.activeEigenvalueFinset x).filter (· < z₂) := by
      rw [← heq, Finset.mem_filter]; exact fun h ↦ hlt h.2
    exact (not_lt.mp fun h ↦ hnot (Finset.mem_filter.mpr ⟨hμ, h⟩)).lt_of_ne fun h ↦
      notMem_activeEigenvalueFinset_of_mem_secularRegSet hB hreg₂ (h ▸ hμ)
  have hlt := hB.diagResolventEntry_lt_of_lt x (mem_secularRegSet_iff.mp hreg₁).1
    (mem_secularRegSet_iff.mp hreg₂).1 hz hdisj
  rw [secularCoupling_def, secularCoupling_def, neg_lt_neg_iff]
  rcases p with ⟨k, (_ | _)⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsign₁ hsign₂
  · have h1 := neg_pos.mpr hsign₂; have h2 := neg_lt_neg hlt
    simpa only [inv_neg, neg_lt_neg_iff] using (inv_lt_inv₀ (h1.trans h2) h1).mpr h2
  · exact (inv_lt_inv₀ hsign₂ hsign₁).mpr hlt

/-- `secularCoupling B x` is injective on each secular branch `hB.secularBranch x p`. -/
theorem IsSymm.injOn_secularCoupling_secularBranch {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    (p : Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool) :
    Set.InjOn (secularCoupling B x) (hB.secularBranch x p) :=
  (hB.strictMonoOn_secularCoupling_secularBranch x p).injOn

/-- The image `secularCoupling B x '' hB.secularBranch x p` of every secular branch is open. -/
theorem IsSymm.isOpen_image_secularBranch {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    (p : Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool) :
    IsOpen (secularCoupling B x '' hB.secularBranch x p) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨z, hzU, rfl⟩
  have hne := inv_ne_zero (resolventUnitVec_coord_sq_pos_of_mem_secularRegSet hzU.1).ne'
  rw [← (hB.hasStrictDerivAt_secularCoupling x hzU.1).map_nhds_eq hne]
  exact Filter.image_mem_map ((hB.isOpen_secularBranch x p).mem_nhds hzU)

/-- Partial inverse `η_{k, σ} : ℝ → ℝ` of `secularCoupling B x` on `hB.secularBranch x p`,
extended by `0` outside `secularCoupling B x '' hB.secularBranch x p`. -/
noncomputable def IsSymm.secularBranchInv {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    (p : Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool) : ℝ → ℝ :=
  (secularCoupling B x '' hB.secularBranch x p).indicator
    (Function.invFunOn (secularCoupling B x) (hB.secularBranch x p))

theorem IsSymm.secularBranchInv_def {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    (p : Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool) :
    hB.secularBranchInv x p = (secularCoupling B x '' hB.secularBranch x p).indicator
      (Function.invFunOn (secularCoupling B x) (hB.secularBranch x p)) := by rfl

/-- Left-inverse identity `hB.secularBranchInv x p (secularCoupling B x z) = z` on branch `p`. -/
@[simp]
theorem IsSymm.secularBranchInv_secularCoupling {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    (p : Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool) {z : ℝ}
    (hz : z ∈ hB.secularBranch x p) :
    hB.secularBranchInv x p (secularCoupling B x z) = z := by
  rw [secularBranchInv_def, Set.indicator_of_mem (Set.mem_image_of_mem _ hz)]
  exact (hB.injOn_secularCoupling_secularBranch x p).leftInvOn_invFunOn hz

/-- On `secularCoupling B x '' hB.secularBranch x p`, `hB.secularBranchInv x p` has strict
derivative `((resolventUnitVec B x z : EuclideanSpace ℝ n) x) ^ 2` at `secularCoupling B x z`. -/
theorem IsSymm.hasStrictDerivAt_secularBranchInv {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    (p : Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool) {z : ℝ}
    (hz : z ∈ hB.secularBranch x p) :
    HasStrictDerivAt (hB.secularBranchInv x p)
      (((resolventUnitVec B x z : EuclideanSpace ℝ n) x) ^ 2) (secularCoupling B x z) := by
  have hne := inv_ne_zero (resolventUnitVec_coord_sq_pos_of_mem_secularRegSet hz.1).ne'
  have hleft : ∀ᶠ w in 𝓝 z, hB.secularBranchInv x p (secularCoupling B x w) = w := by
    filter_upwards [(hB.isOpen_secularBranch x p).mem_nhds hz] with w hw
    exact hB.secularBranchInv_secularCoupling x p hw
  simpa only [inv_inv] using
    (hB.hasStrictDerivAt_secularCoupling x hz.1).to_local_left_inverse hne hleft

/-- The partial inverse `hB.secularBranchInv x p` is Borel-measurable on `ℝ`. -/
@[fun_prop]
theorem IsSymm.measurable_secularBranchInv {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    (p : Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool) :
    Measurable (hB.secularBranchInv x p) := by
  classical
  refine measurable_of_isOpen fun W hW ↦ ?_
  let V := secularCoupling B x '' hB.secularBranch x p
  have hV := hB.isOpen_image_secularBranch x p
  have hcont : ContinuousOn (hB.secularBranchInv x p) V := fun _ ⟨_, hz, hzt⟩ ↦
    hzt ▸ (hB.hasStrictDerivAt_secularBranchInv x p hz).hasDerivAt.continuousAt.continuousWithinAt
  have heq : hB.secularBranchInv x p ⁻¹' W =
      (V ∩ hB.secularBranchInv x p ⁻¹' W) ∪ (if (0 : ℝ) ∈ W then Vᶜ else ∅) := by
    ext t; by_cases ht : t ∈ V <;> simp [V, ht, secularBranchInv_def, Set.indicator_of_notMem]
  rw [heq]; exact (hcont.isOpen_inter_preimage hV hW).measurableSet.union
    (by split_ifs; exacts [hV.measurableSet.compl, MeasurableSet.empty])

/-- Preimages of Lebesgue-null sets under `secularCoupling B x` have Lebesgue measure zero. -/
theorem IsSymm.volume_preimage_secularCoupling_eq_zero {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    {N : Set ℝ} (hN : volume N = 0) : volume (secularCoupling B x ⁻¹' N) = 0 := by
  obtain ⟨M, hNM, hM_meas, hM0⟩ := exists_measurable_superset_of_null hN
  have hbranch : ∀ p, volume (secularCoupling B x ⁻¹' M ∩ hB.secularBranch x p) = 0 := fun p ↦ by
    let S := M ∩ (secularCoupling B x '' hB.secularBranch x p)
    have hS_meas := hM_meas.inter (hB.isOpen_image_secularBranch x p).measurableSet
    have hder : ∀ t ∈ S, HasDerivWithinAt (hB.secularBranchInv x p)
        (deriv (hB.secularBranchInv x p) t) S t := by
      rintro _ ⟨_, z, hz, rfl⟩
      exact (hB.hasStrictDerivAt_secularBranchInv x p hz).hasDerivAt.differentiableAt.hasDerivAt
        |>.hasDerivWithinAt
    have hinj : Set.InjOn (hB.secularBranchInv x p) S := by
      rintro _ ⟨_, z₁, hz₁, rfl⟩ _ ⟨_, z₂, hz₂, rfl⟩ heq
      rw [hB.secularBranchInv_secularCoupling x p hz₁,
        hB.secularBranchInv_secularCoupling x p hz₂] at heq; exact congrArg _ heq
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul hS_meas hder hinj (fun _ ↦ 1)
    have himg0 : volume (hB.secularBranchInv x p '' S) = 0 := by
      simpa only [mul_one, lintegral_one, Measure.restrict_apply_univ,
        setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_left hM0)] using hcov
    refine measure_mono_null (fun z hz ↦ ?_) himg0
    exact ⟨secularCoupling B x z, ⟨hz.1, z, hz.2, rfl⟩,
      hB.secularBranchInv_secularCoupling x p hz.2⟩
  have hsub : secularCoupling B x ⁻¹' N ⊆
      (⋃ p, secularCoupling B x ⁻¹' M ∩ hB.secularBranch x p) ∪ (secularRegSet B x)ᶜ := by
    rw [← Set.inter_iUnion, hB.iUnion_secularBranch x]; intro z hz
    by_cases h : z ∈ secularRegSet B x
    · exact Or.inl ⟨hNM hz, h⟩
    · exact Or.inr h
  exact measure_mono_null hsub <| measure_union_null (measure_iUnion_null hbranch)
    (hB.volume_compl_secularRegSet x)

/-- `secularCoupling B x` is quasi-measure-preserving with respect to Lebesgue measure `volume`. -/
theorem IsSymm.quasiMeasurePreserving_secularCoupling {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) :
    QuasiMeasurePreserving (secularCoupling B x) volume volume :=
  ⟨(measurable_secularCoupling_at B x).aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs hNs ↦ by
      rw [Measure.map_apply (measurable_secularCoupling_at B x) hs]
      exact hB.volume_preimage_secularCoupling_eq_zero x hNs⟩

end SecularBranches

/-! ### 2. Active-Eigenmode Fiber Bijection -/

section FiberBijection

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Every active eigenmode `i` of `B + single x x t` (`t ≠ 0`, simple spectrum) has its eigenvalue
in `secularRegSet B x` with `secularCoupling = t` and unit eigenvector `±resolventUnitVec`. -/
theorem IsSymm.mem_secularRegSet_and_secularCoupling_eq_of_active_mode {B : Matrix n n ℝ}
    (hB : B.IsSymm) {x : n} {t : ℝ} (ht : t ≠ 0)
    (hsimple : StrictMono (symmEigenvalueInc (B + single x x t))) {i : Fin (Fintype.card n)}
    (hi : (symmUnitEigenvector (B + single x x t) i : EuclideanSpace ℝ n) x ≠ 0) :
    symmEigenvalueInc (B + single x x t) i ∈ secularRegSet B x ∧
      secularCoupling B x (symmEigenvalueInc (B + single x x t) i) = t ∧
      (symmUnitEigenvector (B + single x x t) i =
          resolventUnitVec B x (symmEigenvalueInc (B + single x x t) i) ∨
        symmUnitEigenvector (B + single x x t) i =
          -resolventUnitVec B x (symmEigenvalueInc (B + single x x t) i)) ∧
      ((symmUnitEigenvector (B + single x x t) i : EuclideanSpace ℝ n) x) ^ 2 =
        ((resolventUnitVec B x (symmEigenvalueInc (B + single x x t) i) :
          EuclideanSpace ℝ n) x) ^ 2 := by
  let A := B + single x x t; have hA : A.IsSymm := hB.add_single_same x t
  have hinj := hA.injective_eigenvalues_iff_strictMono_symmEigenvalueInc.mpr hsimple
  have hφ : A *ᵥ (symmUnitEigenvector A i : EuclideanSpace ℝ n).ofLp =
      symmEigenvalueInc A i • (symmUnitEigenvector A i : EuclideanSpace ℝ n).ofLp := by
    simpa only [hA.symmEigenvalueInc_eq i] using hA.mulVec_symmUnitEigenvector hinj i
  have hu := hB.isUnit_sub_smul_of_simple_and_ne_zero ht hinj hφ hi
  refine ⟨mem_secularRegSet_of_add_single_mulVec_eq_smul hu hφ,
    (eq_secularCoupling_of_add_single_mulVec_eq_smul hu hφ).symm,
    eq_or_eq_neg_resolventUnitVec_of_add_single_mulVec_eq_smul hu hφ, ?_⟩
  rw [← sq_abs, abs_apply_eq_abs_resolventUnitVec_of_add_single_mulVec_eq_smul hu hφ x, sq_abs]

/-- Conversely, when `B + single x x t` has simple spectrum, every `z ∈ secularRegSet B x` with
`secularCoupling B x z = t` equals `symmEigenvalueInc (B + single x x t) i` for a unique active
mode `i`. -/
theorem IsSymm.exists_unique_active_mode_of_secularCoupling_eq {B : Matrix n n ℝ} (hB : B.IsSymm)
    {x : n} {t z : ℝ} (hsimple : StrictMono (symmEigenvalueInc (B + single x x t)))
    (hz : z ∈ secularRegSet B x) (ht : secularCoupling B x z = t) :
    ∃! i : Fin (Fintype.card n),
      (symmUnitEigenvector (B + single x x t) i : EuclideanSpace ℝ n) x ≠ 0 ∧
        symmEigenvalueInc (B + single x x t) i = z := by
  let A := B + single x x t; have hA : A.IsSymm := hB.add_single_same x t
  let hH := isHermitian_iff_isSymm.mpr hA
  have hinj := hA.injective_eigenvalues_iff_strictMono_symmEigenvalueInc.mpr hsimple
  let ψ := resolventUnitVec B x z
  have hψ_eig : A *ᵥ (ψ : EuclideanSpace ℝ n).ofLp = z • (ψ : EuclideanSpace ℝ n).ofLp := by
    simpa only [A, ht] using add_single_secularCoupling_mulVec_resolventUnitVec hz
  have hex_j : ∃ j : n, hH.eigenvalues j = z := by
    by_contra! hall; have huA := hA.isUnit_sub_smul_iff.mpr hall
    have hsub0 : (A - z • 1) *ᵥ (ψ : EuclideanSpace ℝ n).ofLp = 0 := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, hψ_eig, sub_self]
    have hψ0 := congrArg ((A - z • 1)⁻¹ *ᵥ ·) hsub0
    rw [mulVec_mulVec, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huA),
      one_mulVec, mulVec_zero] at hψ0
    exact resolventUnitVec_coord_ne_zero_of_mem_secularRegSet hz (congrFun hψ0 x)
  obtain ⟨j, hj⟩ := hex_j
  let e : Fin (Fintype.card n) ≃ n := (Fin.revPerm : Equiv.Perm _).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
  let i₀ : Fin (Fintype.card n) := e.symm j
  have hi₀_eq : symmEigenvalueInc A i₀ = z := by
    rw [hA.symmEigenvalueInc_eq i₀, IsHermitian.eigenvaluesInc_def,
      ← hH.eigenvalues_apply_equivOfCardEq,
      show Fintype.equivOfCardEq _ i₀.rev = j from e.apply_symm_apply j, hj]
  have hψ_pm : ψ = symmUnitEigenvector A i₀ ∨ ψ = -symmUnitEigenvector A i₀ :=
    (hA.mulVec_unitSphere_eq_smul_iff hinj i₀ ψ).mp (by rwa [← hA.symmEigenvalueInc_eq i₀, hi₀_eq])
  have hi₀_act : (symmUnitEigenvector A i₀ : EuclideanSpace ℝ n) x ≠ 0 := by
    have hψx := resolventUnitVec_coord_ne_zero_of_mem_secularRegSet hz
    rcases hψ_pm with h | h
    · rwa [← h]
    · intro h0; apply hψx
      simpa [coe_neg_sphere, h0] using
        congrArg (fun v : EuclideanSpace ℝ n ↦ v x) (congrArg Subtype.val h)
  exact ⟨i₀, ⟨hi₀_act, hi₀_eq⟩, fun i hi ↦ hsimple.injective (hi.2.trans hi₀_eq.symm)⟩

/-- Explicit bijection between the active eigenmodes of `B + single x x t` (`t ≠ 0`, simple
spectrum) and `{z ∈ secularRegSet B x | secularCoupling B x z = t}`. -/
noncomputable def IsSymm.activeModeEquivSecularFiber {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    {t : ℝ} (ht : t ≠ 0) (hsimple : StrictMono (symmEigenvalueInc (B + single x x t))) :
    {i : Fin (Fintype.card n) //
        (symmUnitEigenvector (B + single x x t) i : EuclideanSpace ℝ n) x ≠ 0} ≃
      {z : ℝ // z ∈ secularRegSet B x ∧ secularCoupling B x z = t} :=
  Equiv.ofBijective
    (fun i ↦ ⟨symmEigenvalueInc (B + single x x t) i.val,
      (hB.mem_secularRegSet_and_secularCoupling_eq_of_active_mode ht hsimple i.property).1,
      (hB.mem_secularRegSet_and_secularCoupling_eq_of_active_mode ht hsimple i.property).2.1⟩)
    ⟨fun _ _ heq ↦ Subtype.ext (hsimple.injective (congrArg Subtype.val heq)),
      fun ⟨z, hz, htz⟩ ↦ by
        obtain ⟨i, ⟨hi_act, hi_eq⟩, _⟩ :=
          hB.exists_unique_active_mode_of_secularCoupling_eq hsimple hz htz
        exact ⟨⟨i, hi_act⟩, Subtype.ext hi_eq⟩⟩

@[simp]
theorem IsSymm.activeModeEquivSecularFiber_coe {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    {t : ℝ} (ht : t ≠ 0) (hsimple : StrictMono (symmEigenvalueInc (B + single x x t)))
    (i : {i : Fin (Fintype.card n) //
      (symmUnitEigenvector (B + single x x t) i : EuclideanSpace ℝ n) x ≠ 0}) :
    (hB.activeModeEquivSecularFiber x ht hsimple i : ℝ) =
      symmEigenvalueInc (B + single x x t) i.val := by unfold activeModeEquivSecularFiber; rfl

/-- **Polymorphic branch-sum fiber identity**: for any `AddCommMonoid M` and sign-invariant `G`
vanishing when `u x = 0`, summing across branch images containing `t ≠ 0` equals the mode sum. -/
theorem IsSymm.sum_secularBranch_indicator_eq_sum_modes {M : Type*} [AddCommMonoid M]
    {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) {t : ℝ} (ht : t ≠ 0)
    (hsimple : StrictMono (symmEigenvalueInc (B + single x x t)))
    (G : ℝ → Metric.sphere (0 : EuclideanSpace ℝ n) 1 → M) (hsign : ∀ z u, G z (-u) = G z u)
    (hzero : ∀ z (u : Metric.sphere (0 : EuclideanSpace ℝ n) 1),
      (u : EuclideanSpace ℝ n) x = 0 → G z u = 0) :
    ∑ p : Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool,
        (secularCoupling B x '' hB.secularBranch x p).indicator
          (fun s ↦ G (hB.secularBranchInv x p s)
            (resolventUnitVec B x (hB.secularBranchInv x p s))) t =
      ∑ i : Fin (Fintype.card n),
        G (symmEigenvalueInc (B + single x x t) i) (symmUnitEigenvector (B + single x x t) i) := by
  classical
  let A := B + single x x t
  have hrhs := (Finset.sum_filter_of_ne (s := Finset.univ)
    (f := fun i : Fin (Fintype.card n) ↦ G (symmEigenvalueInc A i) (symmUnitEigenvector A i))
    (p := fun i ↦ (symmUnitEigenvector A i : EuclideanSpace ℝ n) x ≠ 0)
    fun _ _ hne h0 ↦ hne (hzero _ _ h0)).symm
  have hlhs : (∑ p, (secularCoupling B x '' hB.secularBranch x p).indicator
        (fun s ↦ G (hB.secularBranchInv x p s)
          (resolventUnitVec B x (hB.secularBranchInv x p s))) t) =
      ∑ p ∈ Finset.univ.filter (fun p ↦ t ∈ secularCoupling B x '' hB.secularBranch x p),
        G (hB.secularBranchInv x p t) (resolventUnitVec B x (hB.secularBranchInv x p t)) := by
    rw [← Finset.sum_filter_of_ne fun p _ hne ↦ Set.mem_of_indicator_ne_zero hne]
    exact Finset.sum_congr rfl fun p hp ↦ Set.indicator_of_mem (Finset.mem_filter.mp hp).2 _
  rw [hlhs, hrhs]
  refine (Finset.sum_bij (fun i _ ↦ branchIdxOf hB x (symmEigenvalueInc A i))
    (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun p hp ↦ ?_) (fun i hi ↦ ?_)).symm
  · have hprop := hB.mem_secularRegSet_and_secularCoupling_eq_of_active_mode ht hsimple
      (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨_, mem_secularBranch_branchIdxOf hB x hprop.1, hprop.2.1⟩⟩
  · have hp₁ := hB.mem_secularRegSet_and_secularCoupling_eq_of_active_mode ht hsimple
      (Finset.mem_filter.mp hi₁).2
    have hp₂ := hB.mem_secularRegSet_and_secularCoupling_eq_of_active_mode ht hsimple
      (Finset.mem_filter.mp hi₂).2
    have hm₁ := mem_secularBranch_branchIdxOf hB x hp₁.1; rw [heq] at hm₁
    exact hsimple.injective <| hB.injOn_secularCoupling_secularBranch x _
      hm₁ (mem_secularBranch_branchIdxOf hB x hp₂.1) (hp₁.2.1.trans hp₂.2.1.symm)
  · rcases (Finset.mem_filter.mp hp).2 with ⟨z, hz_br, hzt⟩
    obtain ⟨i, ⟨hi_act, hi_eq⟩, _⟩ :=
      hB.exists_unique_active_mode_of_secularCoupling_eq hsimple hz_br.1 hzt
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_act⟩,
      hi_eq.symm ▸ branchIdxOf_eq_of_mem hB x hz_br⟩
  · have hprop := hB.mem_secularRegSet_and_secularCoupling_eq_of_active_mode ht hsimple
      (Finset.mem_filter.mp hi).2
    have hinv : hB.secularBranchInv x (branchIdxOf hB x (symmEigenvalueInc A i)) t =
        symmEigenvalueInc A i := by
      conv_lhs => rw [← hprop.2.1]
      exact hB.secularBranchInv_secularCoupling x _ (mem_secularBranch_branchIdxOf hB x hprop.1)
    rw [hinv]; rcases hprop.2.2.1 with hpos | hneg
    · rw [hpos]
    · rw [hneg, hsign]

end FiberBijection

/-! ### 3. Hellmann–Feynman Single-Site Eigenvalue Derivative -/

section HellmannFeynman

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Hellmann–Feynman single-site eigenvalue derivative**: if `B` is symmetric and
`B + single x x t₀` has simple spectrum, then `t ↦ symmEigenvalueInc (B + single x x t) i` has
derivative `((symmUnitEigenvector (B + single x x t₀) i : EuclideanSpace ℝ n) x) ^ 2` at `t₀`. -/
theorem IsSymm.hasDerivAt_symmEigenvalueInc_add_single {B : Matrix n n ℝ} (hB : B.IsSymm)
    (x : n) (t₀ : ℝ) (hsimple : StrictMono (symmEigenvalueInc (B + single x x t₀)))
    (i : Fin (Fintype.card n)) :
    HasDerivAt (fun t ↦ symmEigenvalueInc (B + single x x t) i)
      (((symmUnitEigenvector (B + single x x t₀) i : EuclideanSpace ℝ n) x) ^ 2) t₀ := by
  let A : ℝ → Matrix n n ℝ := fun t ↦ B + single x x t
  have hAsymm : ∀ t, (A t).IsSymm := fun t ↦ hB.add_single_same x t
  have hA_cont : Continuous A :=
    (continuous_add_single_same x).comp (continuous_const.prodMk continuous_id)
  let lam : ℝ → ℝ := fun t ↦ symmEigenvalueInc (A t) i
  let u₀ : EuclideanSpace ℝ n := (symmUnitEigenvector (A t₀) i : EuclideanSpace ℝ n)
  let u : n → ℝ := u₀.ofLp
  have hinj₀ := (hAsymm t₀).injective_eigenvalues_iff_strictMono_symmEigenvalueInc.mpr hsimple
  have hu_eig : A t₀ *ᵥ u = lam t₀ • u := by
    simpa only [lam, (hAsymm t₀).symmEigenvalueInc_eq i] using
      (hAsymm t₀).mulVec_symmUnitEigenvector hinj₀ i
  obtain ⟨y₀, hy₀⟩ := (hAsymm t₀).exists_symmAdjugateProjector_col_ne_zero hinj₀ i
  let v : ℝ → n → ℝ := fun t y ↦ symmAdjugateProjector (A t) i y y₀
  have hv_cont : Continuous v := continuous_pi fun y ↦
    ((continuous_symmAdjugateProjector i).comp hA_cont).matrix_elem y y₀
  have hv_eig : ∀ t, A t *ᵥ v t = lam t • v t := fun t ↦ by
    simpa only [v, lam, (hAsymm t).symmEigenvalueInc_eq i] using
      (hAsymm t).mulVec_symmAdjugateProjector_col i y₀
  obtain ⟨c₀, hv₀_lp⟩ := (hAsymm t₀).exists_eq_smul_symmUnitEigenvector hinj₀
    ((hAsymm t₀).mulVec_symmAdjugateProjector_col i y₀)
  have hv₀ : v t₀ = c₀ • u := congrArg WithLp.ofLp hv₀_lp
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hy₀ (by change v t₀ = 0; rw [hv₀, h0, zero_smul])
  have hdot_cont : Continuous fun t ↦ u ⬝ᵥ v t := continuous_const.dotProduct hv_cont
  have hdot₀ : u ⬝ᵥ v t₀ = c₀ := by
    have hu_sq : u ⬝ᵥ u = 1 := by
      simpa only [dotProduct, sq] using sum_sq_symmUnitEigenvector (A t₀) i
    rw [hv₀, dotProduct_smul, smul_eq_mul, hu_sq, mul_one]
  have hrel : ∀ t, (lam t - lam t₀) * (u ⬝ᵥ v t) = (t - t₀) * (u x * v t x) := fun t ↦ by
    have hAt : A t = A t₀ + single x x (t - t₀) := by
      dsimp only [A]; rw [add_assoc, ← single_add, add_sub_cancel]
    have h1 : u ⬝ᵥ (A t *ᵥ v t) = lam t * (u ⬝ᵥ v t) := by
      rw [hv_eig t, dotProduct_smul, smul_eq_mul]
    have h2 : u ⬝ᵥ (A t₀ *ᵥ v t) = lam t₀ * (u ⬝ᵥ v t) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, (hAsymm t₀).eq, hu_eig, smul_dotProduct,
        smul_eq_mul]
    have h3 : u ⬝ᵥ (single x x (t - t₀) *ᵥ v t) = (t - t₀) * (u x * v t x) := by
      simp only [dotProduct, mulVec]
      rw [Finset.sum_eq_single x (fun y _ hy ↦ by
          rw [Finset.sum_eq_zero fun z _ ↦ by simp [hy.symm], mul_zero])
          (fun hx ↦ (hx (Finset.mem_univ x)).elim),
        Finset.sum_eq_single x (fun z _ hz ↦ by simp [hz.symm])
          (fun hx ↦ (hx (Finset.mem_univ x)).elim), single_apply_same]; ring
    have hsplit : u ⬝ᵥ (A t *ᵥ v t) = u ⬝ᵥ (A t₀ *ᵥ v t) + u ⬝ᵥ (single x x (t - t₀) *ᵥ v t) := by
      rw [hAt, add_mulVec, dotProduct_add]
    linarith
  rw [hasDerivAt_iff_tendsto_slope]
  let q : ℝ → ℝ := fun t ↦ (u x * v t x) / (u ⬝ᵥ v t)
  have hq_cont : ContinuousAt q t₀ :=
    (continuousAt_const.mul (((continuous_apply x).comp hv_cont).continuousAt)).div
      hdot_cont.continuousAt (hdot₀ ▸ hc₀_ne)
  have hq₀ : q t₀ = (u₀ x) ^ 2 := by
    change (u x * v t₀ x) / (u ⬝ᵥ v t₀) = (u x) ^ 2
    rw [hdot₀, hv₀, Pi.smul_apply, smul_eq_mul]; field_simp [hc₀_ne]
  have heq : slope lam t₀ =ᶠ[𝓝[≠] t₀] q := by
    filter_upwards [nhdsWithin_le_nhds (hdot_cont.continuousAt.eventually_ne (hdot₀ ▸ hc₀_ne)),
      self_mem_nhdsWithin] with t hdot_ne ht_ne
    rw [slope_def_field]; have hsub_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht_ne
    have hr := hrel t; simp only [q]; field_simp [hsub_ne, hdot_ne]; linarith
  exact hq₀ ▸ (tendsto_nhdsWithin_of_tendsto_nhds hq_cont.tendsto).congr' heq.symm

end HellmannFeynman

/-! ### 4. One-Dimensional Stieltjes Secular Lebesgue and Bochner Change of Variables -/

section ChangeOfVariables

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma measurable_resolvent_tuple (B : Matrix n n ℝ) (x : n) :
    Measurable fun z : ℝ ↦ (secularCoupling B x z, z, resolventUnitVec B x z) :=
  (measurable_secularCoupling_at B x).prodMk
    (measurable_id.prodMk (measurable_resolventUnitVec_at B x))

variable [Nonempty n]

private lemma measurable_mode_tuple (B : Matrix n n ℝ) (x : n) (i : Fin (Fintype.card n)) :
    Measurable fun t : ℝ ↦
      (t, symmEigenvalueInc (B + single x x t) i, symmUnitEigenvector (B + single x x t) i) := by
  have hA : Measurable fun t : ℝ ↦ B + single x x t :=
    ((continuous_add_single_same x).comp (continuous_const.prodMk continuous_id)).measurable
  exact measurable_id.prodMk
    (((measurable_symmEigenvalueInc i).comp hA).prodMk ((measurable_symmUnitEigenvector i).comp hA))

private lemma measurable_mode_coord_sq (B : Matrix n n ℝ) (x : n) (i : Fin (Fintype.card n)) :
    Measurable fun t : ℝ ↦
      ((symmUnitEigenvector (B + single x x t) i : EuclideanSpace ℝ n) x) ^ 2 := by
  have hA : Measurable fun t : ℝ ↦ B + single x x t :=
    ((continuous_add_single_same x).comp (continuous_const.prodMk continuous_id)).measurable
  exact (measurable_sphere_coord_sq x).comp ((measurable_symmUnitEigenvector i).comp hA)

/-- **One-dimensional Stieltjes secular `lintegral` change of variables**. -/
theorem IsSymm.lintegral_secular_change_of_variables {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    {μ : Measure ℝ} [SigmaFinite μ] (hμ : μ ≪ volume)
    (hsimple : ∀ᵐ t ∂μ, StrictMono (symmEigenvalueInc (B + single x x t)))
    {F : ℝ → ℝ → Metric.sphere (0 : EuclideanSpace ℝ n) 1 → ℝ≥0∞}
    (hF : Measurable fun p : ℝ × ℝ × Metric.sphere (0 : EuclideanSpace ℝ n) 1 ↦ F p.1 p.2.1 p.2.2)
    (hsign : ∀ t z u, F t z (-u) = F t z u) :
    ∫⁻ t, ∑ i : Fin (Fintype.card n),
        F t (symmEigenvalueInc (B + single x x t) i) (symmUnitEigenvector (B + single x x t) i) *
          ENNReal.ofReal (((symmUnitEigenvector (B + single x x t) i : EuclideanSpace ℝ n) x) ^ 2)
      ∂μ =
    ∫⁻ z, F (secularCoupling B x z) z (resolventUnitVec B x z) *
        μ.rnDeriv volume (secularCoupling B x z) ∂volume := by
  let ρ := μ.rnDeriv volume; have hρ_meas := Measure.measurable_rnDeriv μ volume
  let Φ : ℝ → ℝ≥0∞ := fun z ↦
    F (secularCoupling B x z) z (resolventUnitVec B x z) * ρ (secularCoupling B x z)
  let branchTerm : Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool → ℝ → ℝ≥0∞ := fun p t ↦
    (secularCoupling B x '' hB.secularBranch x p).indicator
      (fun s ↦ F s (hB.secularBranchInv x p s) (resolventUnitVec B x (hB.secularBranchInv x p s)) *
        ENNReal.ofReal
          (((resolventUnitVec B x (hB.secularBranchInv x p s) : EuclideanSpace ℝ n) x) ^ 2)) t
  have hbt_meas : ∀ p, Measurable (branchTerm p) := fun p ↦ by
    have hη := hB.measurable_secularBranchInv x p
    have hu := (measurable_resolventUnitVec_at B x).comp hη
    exact ((hF.comp (measurable_id.prodMk (hη.prodMk hu))).mul
      (ENNReal.measurable_ofReal.comp ((measurable_sphere_coord_sq x).comp hu))).indicator
      (hB.isOpen_image_secularBranch x p).measurableSet
  have hbranch_eq : ∀ p, ∫⁻ z in hB.secularBranch x p, Φ z ∂volume =
      ∫⁻ t, ρ t * branchTerm p t ∂volume := fun p ↦ by
    let f' : ℝ → ℝ := fun z ↦ (((resolventUnitVec B x z : EuclideanSpace ℝ n) x) ^ 2)⁻¹
    let g : ℝ → ℝ≥0∞ := fun t ↦
      F t (hB.secularBranchInv x p t) (resolventUnitVec B x (hB.secularBranchInv x p t)) *
        ENNReal.ofReal
          (((resolventUnitVec B x (hB.secularBranchInv x p t) : EuclideanSpace ℝ n) x) ^ 2) * ρ t
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (hB.measurableSet_secularBranch x p)
      (f := secularCoupling B x) (f' := f')
      (fun _ hz ↦ (hB.hasDerivAt_secularCoupling x hz.1).hasDerivWithinAt)
      (hB.injOn_secularCoupling_secularBranch x p) g
    have hcongr : ∫⁻ z in hB.secularBranch x p, ENNReal.ofReal |f' z| * g (secularCoupling B x z)
        ∂volume = ∫⁻ z in hB.secularBranch x p, Φ z ∂volume := by
      refine setLIntegral_congr_fun (hB.measurableSet_secularBranch x p) fun z hz ↦ ?_
      have hw := resolventUnitVec_coord_sq_pos_of_mem_secularRegSet hz.1
      simp only [f', g, Φ, hB.secularBranchInv_secularCoupling x p hz, abs_of_pos (inv_pos.mpr hw)]
      have hc : ENNReal.ofReal (((resolventUnitVec B x z : EuclideanSpace ℝ n) x) ^ 2)⁻¹ *
          ENNReal.ofReal (((resolventUnitVec B x z : EuclideanSpace ℝ n) x) ^ 2) = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hw.le), inv_mul_cancel₀ hw.ne', ENNReal.ofReal_one]
      calc _ = (ENNReal.ofReal (((resolventUnitVec B x z : EuclideanSpace ℝ n) x) ^ 2)⁻¹ *
          ENNReal.ofReal (((resolventUnitVec B x z : EuclideanSpace ℝ n) x) ^ 2)) * Φ z := by
            simp only [Φ]; ring
        _ = _ := by rw [hc, one_mul]
    rw [← hcongr, ← hcov, ← lintegral_indicator (hB.isOpen_image_secularBranch x p).measurableSet]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ secularCoupling B x '' hB.secularBranch x p
    · simp only [branchTerm, g, Set.indicator_of_mem ht]; ring
    · simp only [branchTerm, Set.indicator_of_notMem ht, mul_zero]
  have hreg_ae : ∀ᵐ z ∂volume, z ∈ secularRegSet B x :=
    compl_compl (secularRegSet B x) ▸ compl_mem_ae_iff.mpr (hB.volume_compl_secularRegSet x)
  have hunion : secularRegSet B x = ⋃ p ∈ (Finset.univ : Finset _), hB.secularBranch x p := by
    simpa using (hB.iUnion_secularBranch x).symm
  have hrhs_mu : ∫⁻ z, Φ z ∂volume = ∫⁻ t, (∑ p, branchTerm p t) ∂μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hreg_ae, hunion, lintegral_biUnion_finset
      (fun p _ q _ hpq ↦ hB.pairwise_disjoint_secularBranch x hpq)
      (fun p _ ↦ hB.measurableSet_secularBranch x p) Φ]
    simp_rw [hbranch_eq]
    rw [← lintegral_finsetSum Finset.univ (f := fun p t ↦ ρ t * branchTerm p t)
      fun p _ ↦ hρ_meas.mul (hbt_meas p), show (fun t ↦ ∑ p, ρ t * branchTerm p t) =
        (ρ * fun t ↦ ∑ p, branchTerm p t) from
        funext fun t ↦ by simp [Pi.mul_apply, Finset.mul_sum],
      ← lintegral_withDensity_eq_lintegral_mul volume hρ_meas
        (Finset.measurable_sum _ fun p _ ↦ hbt_meas p), Measure.withDensity_rnDeriv_eq μ volume hμ]
  rw [hrhs_mu]; refine lintegral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (hμ (measure_singleton (0 : ℝ))), hsimple] with t ht hmono
  exact (hB.sum_secularBranch_indicator_eq_sum_modes x ht hmono
    (fun z u ↦ F t z u * ENNReal.ofReal (((u : EuclideanSpace ℝ n) x) ^ 2))
    (fun z u ↦ by rw [hsign, show ((-u : Metric.sphere (0 : EuclideanSpace ℝ n) 1) :
      EuclideanSpace ℝ n) x = -(u : EuclideanSpace ℝ n) x from rfl, neg_sq])
    (fun z u hu0 ↦ by rw [hu0]; simp)).symm

/-- **Bochner integrability equivalence under the secular change of variables**. -/
theorem IsSymm.integrable_secular_change_of_variables_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    {μ : Measure ℝ} [SigmaFinite μ] (hμ : μ ≪ volume)
    (hsimple : ∀ᵐ t ∂μ, StrictMono (symmEigenvalueInc (B + single x x t)))
    {F : ℝ → ℝ → Metric.sphere (0 : EuclideanSpace ℝ n) 1 → E}
    (hF : StronglyMeasurable fun p : ℝ × ℝ × Metric.sphere (0 : EuclideanSpace ℝ n) 1 ↦
      F p.1 p.2.1 p.2.2) (hsign : ∀ t z u, F t z (-u) = F t z u) :
    Integrable (fun z ↦ (μ.rnDeriv volume (secularCoupling B x z)).toReal •
        F (secularCoupling B x z) z (resolventUnitVec B x z)) volume ↔
      ∀ i : Fin (Fintype.card n), Integrable (fun t ↦
        (((symmUnitEigenvector (B + single x x t) i : EuclideanSpace ℝ n) x) ^ 2) •
          F t (symmEigenvalueInc (B + single x x t) i)
            (symmUnitEigenvector (B + single x x t) i)) μ := by
  let ρ := μ.rnDeriv volume
  have hΨ_sm : StronglyMeasurable fun z ↦ (ρ (secularCoupling B x z)).toReal •
      F (secularCoupling B x z) z (resolventUnitVec B x z) :=
    ((ENNReal.measurable_toReal.comp ((Measure.measurable_rnDeriv μ volume).comp
      (measurable_secularCoupling_at B x))).stronglyMeasurable).smul
      (hF.comp_measurable (measurable_resolvent_tuple B x))
  have hmode_sm : ∀ i, StronglyMeasurable fun t ↦
      (((symmUnitEigenvector (B + single x x t) i : EuclideanSpace ℝ n) x) ^ 2) •
        F t (symmEigenvalueInc (B + single x x t) i)
          (symmUnitEigenvector (B + single x x t) i) := fun i ↦
    (measurable_mode_coord_sq B x i).stronglyMeasurable.smul
      (hF.comp_measurable (measurable_mode_tuple B x i))
  have hcov := hB.lintegral_secular_change_of_variables x hμ hsimple
    (F := fun t z u ↦ ‖F t z u‖ₑ) hF.eNorm fun t z u ↦ by rw [hsign]
  have hlt_top_z : ∀ᵐ z ∂volume, ρ (secularCoupling B x z) < ⊤ := ae_iff.mpr <|
    hB.volume_preimage_secularCoupling_eq_zero x (ae_iff.mp (Measure.rnDeriv_lt_top μ volume))
  have hz_enorm : (∫⁻ z, ‖(ρ (secularCoupling B x z)).toReal •
        F (secularCoupling B x z) z (resolventUnitVec B x z)‖ₑ ∂volume) =
      ∫⁻ z, ‖F (secularCoupling B x z) z (resolventUnitVec B x z)‖ₑ *
        ρ (secularCoupling B x z) ∂volume := by
    refine lintegral_congr_ae ?_; filter_upwards [hlt_top_z] with z hz
    rw [eNorm_smul, Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz.ne,
      mul_comm]
  have ht_enorm : (∫⁻ t, ∑ i : Fin (Fintype.card n),
        ‖F t (symmEigenvalueInc (B + single x x t) i)
            (symmUnitEigenvector (B + single x x t) i)‖ₑ *
          ENNReal.ofReal
            (((symmUnitEigenvector (B + single x x t) i : EuclideanSpace ℝ n) x) ^ 2) ∂μ) =
      ∑ i : Fin (Fintype.card n), ∫⁻ t,
        ‖(((symmUnitEigenvector (B + single x x t) i : EuclideanSpace ℝ n) x) ^ 2) •
          F t (symmEigenvalueInc (B + single x x t) i)
            (symmUnitEigenvector (B + single x x t) i)‖ₑ ∂μ := by
    rw [lintegral_finsetSum Finset.univ
      (f := fun i t ↦ ‖F t (symmEigenvalueInc (B + single x x t) i)
        (symmUnitEigenvector (B + single x x t) i)‖ₑ *
        ENNReal.ofReal (((symmUnitEigenvector (B + single x x t) i : EuclideanSpace ℝ n) x) ^ 2))
      fun i _ ↦ (hF.eNorm.comp (measurable_mode_tuple B x i)).mul
        (ENNReal.measurable_ofReal.comp (measurable_mode_coord_sq B x i))]
    refine Finset.sum_congr rfl fun i _ ↦ lintegral_congr fun t ↦ ?_
    rw [eNorm_smul, Real.eNorm_of_nonneg (sq_nonneg _), mul_comm]
  rw [Integrable, and_iff_right hΨ_sm.aestronglyMeasurable, HasFiniteIntegral, hz_enorm, ← hcov,
    ht_enorm, ENNReal.sum_lt_top]
  simp only [Finset.mem_univ, forall_true_left, Integrable, HasFiniteIntegral]
  exact forall_congr' fun i ↦ (and_iff_right (hmode_sm i).aestronglyMeasurable).symm

/-- **One-dimensional Stieltjes secular Bochner `integral` change of variables**. -/
theorem IsSymm.integral_secular_change_of_variables {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    {μ : Measure ℝ} [SigmaFinite μ] (hμ : μ ≪ volume)
    (hsimple : ∀ᵐ t ∂μ, StrictMono (symmEigenvalueInc (B + single x x t)))
    {F : ℝ → ℝ → Metric.sphere (0 : EuclideanSpace ℝ n) 1 → E}
    (hF : StronglyMeasurable fun p : ℝ × ℝ × Metric.sphere (0 : EuclideanSpace ℝ n) 1 ↦
      F p.1 p.2.1 p.2.2) (hsign : ∀ t z u, F t z (-u) = F t z u)
    (hint : ∀ i : Fin (Fintype.card n), Integrable (fun t ↦
      (((symmUnitEigenvector (B + single x x t) i : EuclideanSpace ℝ n) x) ^ 2) •
        F t (symmEigenvalueInc (B + single x x t) i)
          (symmUnitEigenvector (B + single x x t) i)) μ) :
    ∫ t, ∑ i : Fin (Fintype.card n),
        (((symmUnitEigenvector (B + single x x t) i : EuclideanSpace ℝ n) x) ^ 2) •
          F t (symmEigenvalueInc (B + single x x t) i)
            (symmUnitEigenvector (B + single x x t) i) ∂μ =
      ∫ z, (μ.rnDeriv volume (secularCoupling B x z)).toReal •
        F (secularCoupling B x z) z (resolventUnitVec B x z) ∂volume := by
  let ρ := μ.rnDeriv volume; have hρ_meas := Measure.measurable_rnDeriv μ volume
  let Ψ : ℝ → E := fun z ↦
    (ρ (secularCoupling B x z)).toReal • F (secularCoupling B x z) z (resolventUnitVec B x z)
  have hΨ_int := (hB.integrable_secular_change_of_variables_iff x hμ hsimple hF hsign).mpr hint
  let branchVec : Fin ((hB.activeEigenvalueFinset x).card + 1) × Bool → ℝ → E := fun p t ↦
    (secularCoupling B x '' hB.secularBranch x p).indicator
      (fun s ↦ (((resolventUnitVec B x (hB.secularBranchInv x p s) : EuclideanSpace ℝ n) x) ^ 2) •
        F s (hB.secularBranchInv x p s) (resolventUnitVec B x (hB.secularBranchInv x p s))) t
  have hbranch : ∀ p, Integrable (fun t ↦ (ρ t).toReal • branchVec p t) volume ∧
      ∫ z in hB.secularBranch x p, Ψ z ∂volume = ∫ t, (ρ t).toReal • branchVec p t ∂volume :=
    fun p ↦ by
      let f' : ℝ → ℝ := fun z ↦ (((resolventUnitVec B x z : EuclideanSpace ℝ n) x) ^ 2)⁻¹
      let g : ℝ → E := fun t ↦ (ρ t).toReal •
        ((((resolventUnitVec B x (hB.secularBranchInv x p t) : EuclideanSpace ℝ n) x) ^ 2) •
          F t (hB.secularBranchInv x p t) (resolventUnitVec B x (hB.secularBranchInv x p t)))
      have hpt : Set.EqOn (fun z ↦ |f' z| • g (secularCoupling B x z)) Ψ
          (hB.secularBranch x p) := fun z hz ↦ by
        have hw := resolventUnitVec_coord_sq_pos_of_mem_secularRegSet hz.1
        have hux := resolventUnitVec_coord_ne_zero_of_mem_secularRegSet hz.1
        simp only [f', g, Ψ, hB.secularBranchInv_secularCoupling x p hz,
          abs_of_pos (inv_pos.mpr hw), smul_smul]; congr 1; field_simp [hux]
      have hder : ∀ z ∈ hB.secularBranch x p,
          HasDerivWithinAt (secularCoupling B x) (f' z) (hB.secularBranch x p) z := fun _ hz ↦
        (hB.hasDerivAt_secularCoupling x hz.1).hasDerivWithinAt
      have hg_intOn : IntegrableOn g (secularCoupling B x '' hB.secularBranch x p) volume :=
        (integrableOn_image_iff_integrableOn_abs_deriv_smul (hB.measurableSet_secularBranch x p)
          hder (hB.injOn_secularCoupling_secularBranch x p) g).mpr
          (hΨ_int.integrableOn.congr_fun hpt.symm (hB.measurableSet_secularBranch x p))
      have hcov := integral_image_eq_integral_abs_deriv_smul (hB.measurableSet_secularBranch x p)
        (f := secularCoupling B x) (f' := f') hder (hB.injOn_secularCoupling_secularBranch x p) g
      have hind_eq : (fun t ↦ (ρ t).toReal • branchVec p t) =
          (secularCoupling B x '' hB.secularBranch x p).indicator g := funext fun t ↦ by
        by_cases ht : t ∈ secularCoupling B x '' hB.secularBranch x p <;>
          simp [branchVec, g, Set.indicator_of_mem, Set.indicator_of_notMem, ht]
      exact ⟨hind_eq ▸ (integrable_indicator_iff
          (hB.isOpen_image_secularBranch x p).measurableSet).mpr hg_intOn,
        by rw [← setIntegral_congr_fun (hB.measurableSet_secularBranch x p) hpt, ← hcov,
            ← integral_indicator (hB.isOpen_image_secularBranch x p).measurableSet, hind_eq]⟩
  have hreg_ae : ∀ᵐ z ∂volume, z ∈ secularRegSet B x :=
    compl_compl (secularRegSet B x) ▸ compl_mem_ae_iff.mpr (hB.volume_compl_secularRegSet x)
  have hunion : secularRegSet B x = ⋃ p ∈ (Finset.univ : Finset _), hB.secularBranch x p := by
    simpa using (hB.iUnion_secularBranch x).symm
  have hrhs_mu : ∫ z, Ψ z ∂volume = ∫ t, (∑ p, branchVec p t) ∂μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hreg_ae, hunion, integral_biUnion_finset Finset.univ
      (fun p _ ↦ hB.measurableSet_secularBranch x p)
      (fun p _ q _ hpq ↦ hB.pairwise_disjoint_secularBranch x hpq)
      (fun p _ ↦ hΨ_int.integrableOn), Finset.sum_congr rfl fun p _ ↦ (hbranch p).2,
      ← integral_finsetSum Finset.univ (f := fun p t ↦ (ρ t).toReal • branchVec p t)
        fun p _ ↦ (hbranch p).1]
    simp_rw [← Finset.smul_sum]
    rw [← integral_withDensity_eq_integral_toReal_smul hρ_meas (Measure.rnDeriv_lt_top μ volume),
      Measure.withDensity_rnDeriv_eq μ volume hμ]
  rw [hrhs_mu]; refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (hμ (measure_singleton (0 : ℝ))), hsimple] with t ht hmono
  exact (hB.sum_secularBranch_indicator_eq_sum_modes x ht hmono
    (fun z u ↦ (((u : EuclideanSpace ℝ n) x) ^ 2) • F t z u)
    (fun z u ↦ by rw [hsign, show ((-u : Metric.sphere (0 : EuclideanSpace ℝ n) 1) :
      EuclideanSpace ℝ n) x = -(u : EuclideanSpace ℝ n) x from rfl, neg_sq])
    (fun z u hu0 ↦ by rw [hu0]; simp)).symm

/-- Pure Lebesgue specialization (`μ = volume`) of the Stieltjes secular `lintegral` change of
variables. -/
theorem IsSymm.lintegral_secular_change_of_variables_volume {B : Matrix n n ℝ} (hB : B.IsSymm)
    (x : n) (hsimple : ∀ᵐ t ∂volume, StrictMono (symmEigenvalueInc (B + single x x t)))
    {F : ℝ → ℝ → Metric.sphere (0 : EuclideanSpace ℝ n) 1 → ℝ≥0∞}
    (hF : Measurable fun p : ℝ × ℝ × Metric.sphere (0 : EuclideanSpace ℝ n) 1 ↦
      F p.1 p.2.1 p.2.2)
    (hsign : ∀ t z u, F t z (-u) = F t z u) :
    ∫⁻ t, ∑ i : Fin (Fintype.card n),
        F t (symmEigenvalueInc (B + single x x t) i)
          (symmUnitEigenvector (B + single x x t) i) *
          ENNReal.ofReal
            (((symmUnitEigenvector (B + single x x t) i : EuclideanSpace ℝ n) x) ^ 2)
      ∂volume =
    ∫⁻ z, F (secularCoupling B x z) z (resolventUnitVec B x z) ∂volume := by
  have hcov := hB.lintegral_secular_change_of_variables x Measure.AbsolutelyContinuous.rfl
    hsimple hF hsign
  have hrn : ∀ᵐ z ∂volume,
      (volume : Measure ℝ).rnDeriv volume (secularCoupling B x z) = 1 :=
    (hB.quasiMeasurePreserving_secularCoupling x).ae (Measure.rnDeriv_self volume)
  refine hcov.trans (lintegral_congr_ae ?_)
  filter_upwards [hrn] with z hz
  rw [hz, mul_one]

/-- Pure Lebesgue specialization (`μ = volume`) of the Bochner integrability equivalence under
the secular change of variables. -/
theorem IsSymm.integrable_secular_change_of_variables_volume_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    (hsimple : ∀ᵐ t ∂volume, StrictMono (symmEigenvalueInc (B + single x x t)))
    {F : ℝ → ℝ → Metric.sphere (0 : EuclideanSpace ℝ n) 1 → E}
    (hF : StronglyMeasurable fun p : ℝ × ℝ × Metric.sphere (0 : EuclideanSpace ℝ n) 1 ↦
      F p.1 p.2.1 p.2.2)
    (hsign : ∀ t z u, F t z (-u) = F t z u) :
    Integrable (fun z ↦ F (secularCoupling B x z) z (resolventUnitVec B x z)) volume ↔
      ∀ i : Fin (Fintype.card n), Integrable (fun t ↦
        (((symmUnitEigenvector (B + single x x t) i : EuclideanSpace ℝ n) x) ^ 2) •
          F t (symmEigenvalueInc (B + single x x t) i)
            (symmUnitEigenvector (B + single x x t) i)) volume := by
  have hiff := hB.integrable_secular_change_of_variables_iff x
    Measure.AbsolutelyContinuous.rfl hsimple hF hsign
  have hrn : ∀ᵐ z ∂volume,
      ((volume : Measure ℝ).rnDeriv volume (secularCoupling B x z)).toReal •
        F (secularCoupling B x z) z (resolventUnitVec B x z) =
      F (secularCoupling B x z) z (resolventUnitVec B x z) := by
    filter_upwards [(hB.quasiMeasurePreserving_secularCoupling x).ae
      (Measure.rnDeriv_self volume)] with z hz
    rw [hz, ENNReal.toReal_one, one_smul]
  rwa [← integrable_congr hrn]

/-- Pure Lebesgue specialization (`μ = volume`) of the Stieltjes secular Bochner `integral`
change of variables. -/
theorem IsSymm.integral_secular_change_of_variables_volume {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    (hsimple : ∀ᵐ t ∂volume, StrictMono (symmEigenvalueInc (B + single x x t)))
    {F : ℝ → ℝ → Metric.sphere (0 : EuclideanSpace ℝ n) 1 → E}
    (hF : StronglyMeasurable fun p : ℝ × ℝ × Metric.sphere (0 : EuclideanSpace ℝ n) 1 ↦
      F p.1 p.2.1 p.2.2)
    (hsign : ∀ t z u, F t z (-u) = F t z u)
    (hint : ∀ i : Fin (Fintype.card n), Integrable (fun t ↦
      (((symmUnitEigenvector (B + single x x t) i : EuclideanSpace ℝ n) x) ^ 2) •
        F t (symmEigenvalueInc (B + single x x t) i)
          (symmUnitEigenvector (B + single x x t) i)) volume) :
    ∫ t, ∑ i : Fin (Fintype.card n),
        (((symmUnitEigenvector (B + single x x t) i : EuclideanSpace ℝ n) x) ^ 2) •
          F t (symmEigenvalueInc (B + single x x t) i)
            (symmUnitEigenvector (B + single x x t) i) ∂volume =
      ∫ z, F (secularCoupling B x z) z (resolventUnitVec B x z) ∂volume := by
  have hcov := hB.integral_secular_change_of_variables x Measure.AbsolutelyContinuous.rfl
    hsimple hF hsign hint
  have hrn : ∀ᵐ z ∂volume,
      ((volume : Measure ℝ).rnDeriv volume (secularCoupling B x z)).toReal •
        F (secularCoupling B x z) z (resolventUnitVec B x z) =
      F (secularCoupling B x z) z (resolventUnitVec B x z) := by
    filter_upwards [(hB.quasiMeasurePreserving_secularCoupling x).ae
      (Measure.rnDeriv_self volume)] with z hz
    rw [hz, ENNReal.toReal_one, one_smul]
  exact hcov.trans (integral_congr_ae hrn)

end ChangeOfVariables

end Matrix
