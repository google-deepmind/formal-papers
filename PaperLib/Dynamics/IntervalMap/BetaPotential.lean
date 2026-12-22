module

public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import PaperLib.Dynamics.IntervalMap.CylinderVariation
public import PaperLib.Dynamics.IntervalMap.PiecewiseMonotone
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Transfer Operator Sums, Hyperbolic Potential Gap, and Continuity Locus for $\beta$-Transformations

Potential-theoretic and transfer-operator foundations for Rényi–Parry $\beta$-transformations on
$[0, 1)$, built over `BetaTransformation`, `CylinderVariation`, and `PiecewiseMonotone`.

## Main declarations
- `Dynamics.betaTransferSum`, `Dynamics.integrableOn_betaTransferSum`, `Dynamics.betaStep`,
  `Dynamics.betaWordState`, `Dynamics.image_iterate_betaMap_betaCylinder`,
  `Dynamics.betaWordState_mono`
- `Dynamics.betaTransferSum_hyperbolic_gap`,
  `Dynamics.betaTransferSum_hyperbolic_gap_of_holderOnWith`,
  `Dynamics.limsup_sSup_exp_birkhoffSum_lt_limsup_integral_betaTransferSum`
- `Dynamics.setIntegral_betaTransferSum_one_weight`, `Dynamics.setIntegral_betaTransferSum_zero`,
  `Dynamics.exists_bounds_betaTransferSum_zero`, `Dynamics.limsup_integral_betaTransferSum_zero`
- `Dynamics.continuousWithinAt_betaTransferSum_Ico`, `Dynamics.continuousAt_betaTransferSum`,
  `Dynamics.continuousWithinAt_of_tendstoUniformlyOn_betaTransferSum`,
  `Dynamics.continuousAt_of_tendstoUniformlyOn_betaTransferSum`,
  `Dynamics.not_continuousAt_betaTransferSum_zero`, `Dynamics.betaTransferSum_two_witness`,
  `Dynamics.betaTransferSum_goldenRatio_witness`
-/

@[expose] public section

namespace Dynamics

section BetaTransferSumAndCylinders

open Filter Function MeasureTheory Set

/-- The $n$-th Ruelle transfer-operator sum $\mathcal{L}_\varphi^n 1(x) = \sum_{T_\beta^n y = x}
\exp(\sum_{k=0}^{n-1} \varphi(T_\beta^k y))$ for `betaMap β` on $[0, 1)$. -/
noncomputable def betaTransferSum (β : ℝ) (φ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ᶠ y ∈ {y ∈ Set.Ico (0 : ℝ) 1 | (betaMap β)^[n] y = x},
    Real.exp (∑ k ∈ Finset.range n, φ (((betaMap β)^[k]) y))

lemma betaTransferSum_def (β : ℝ) (φ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    betaTransferSum β φ n x = ∑ᶠ y ∈ {y ∈ Set.Ico (0 : ℝ) 1 | (betaMap β)^[n] y = x},
      Real.exp (∑ k ∈ Finset.range n, φ (((betaMap β)^[k]) y)) := rfl
lemma betaTransferSum_nonneg (β : ℝ) (φ : ℝ → ℝ) (n : ℕ) (x : ℝ) : 0 ≤ betaTransferSum β φ n x :=
  finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ (Real.exp_pos _).le
/-- `betaTransferSum β φ n x = 0` for $x \notin [0, 1)$. -/
lemma betaTransferSum_eq_zero_of_notMem_Ico {β : ℝ} (φ : ℝ → ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∉ Ico (0 : ℝ) 1) : betaTransferSum β φ n x = 0 := by
  rw [betaTransferSum_def, show {y ∈ Ico (0 : ℝ) 1 | (betaMap β)^[n] y = x} = ∅ by
    ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun hy heq ↦ hx (heq ▸ ((mapsTo_betaMap_Ico β).iterate n) hy), finsum_mem_empty]
@[simp, grind =]
lemma betaTransferSum_zero_of_mem_Ico (β : ℝ) (φ : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    betaTransferSum β φ 0 x = 1 := by
  rw [betaTransferSum_def, show {y ∈ Ico (0 : ℝ) 1 | (betaMap β)^[0] y = x} = {x} by
    ext y; simp only [iterate_zero, id_eq, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hx, h⟩⟩, finsum_mem_singleton]; simp

/-- Every $y \in [0, 1)$ lies in `betaCylinder β n (fun i ↦ (w i).1)` for some `w : Fin n →
Fin ⌈β⌉₊`. -/
lemma exists_fin_word_mem_betaCylinder {β : ℝ} (hβ : 0 < β) (n : ℕ) {y : ℝ}
    (hy : y ∈ Ico (0 : ℝ) 1) :
    ∃ w : Fin n → Fin (Nat.ceil β), y ∈ betaCylinder β n (fun i ↦ (w i).val) := by
  obtain ⟨w, hw⟩ := mem_iUnion.mp ((iUnion_betaCylinder hβ n) ▸ hy)
  exact ⟨fun i ↦ ⟨w i, by_contra fun hge ↦ by
    have hmem := (mem_betaCylinder_iff.mp hw).2 i
    rwa [betaBranch_eq_empty_of_ceil_le (not_lt.mp hge)] at hmem⟩, hw⟩

/-- For $\beta > 0$, the rank-$n$ preimage set $\{y \in [0, 1) : T_\beta^n y = x\}$ is finite. -/
lemma finite_preimage_iterate_betaMap {β : ℝ} (hβ : 0 < β) (n : ℕ) (x : ℝ) :
    Set.Finite {y ∈ Ico (0 : ℝ) 1 | (betaMap β)^[n] y = x} := by
  let S (w : Fin n → Fin (Nat.ceil β)) : Set ℝ :=
    {y ∈ betaCylinder β n (fun i ↦ (w i).val) | (betaMap β)^[n] y = x}
  exact (finite_iUnion (f := S) fun w ↦
    (betaCylinder β n (fun i ↦ (w i).val)).eq_empty_or_nonempty.elim
      (fun h ↦ by dsimp [S]; rw [h]; simp)
      fun hne ↦ let ⟨_, _, _, _, _, _, hbij⟩ := exists_Ico_eq_betaCylinder_of_nonempty hβ n _ hne
        Set.Subsingleton.finite fun _ h₁ _ h₂ ↦ hbij.injOn h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)).subset
    fun _ hy ↦
      let ⟨w, hw⟩ := exists_fin_word_mem_betaCylinder hβ n hy.1; mem_iUnion.mpr ⟨w, hw, hy.2⟩

private lemma sum_le_betaTransferSum_of_lists {α : Type*} {β : ℝ} (hβ : 0 < β) (φ : ℝ → ℝ)
    (n : ℕ) (x : ℝ) {S : Finset α} {toList : α → List ℕ} {y : α → ℝ}
    (hinj_l : Set.InjOn toList (S : Set α)) (hlen : ∀ a ∈ S, (toList a).length = n)
    (hyC : ∀ a ∈ S, y a ∈ betaCylinder β n (fun i : Fin n ↦ (toList a)[i.val]?.getD 0))
    (hyx : ∀ a ∈ S, (betaMap β)^[n] (y a) = x) :
    ∑ a ∈ S, Real.exp (∑ k ∈ Finset.range n, φ (((betaMap β)^[k]) (y a))) ≤
      betaTransferSum β φ n x := by
  classical
  have hfin := finite_preimage_iterate_betaMap hβ n x
  rw [betaTransferSum_def, finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hinj : Set.InjOn y (S : Set α) := fun a₁ ha₁ a₂ ha₂ heq ↦
    hinj_l ha₁ ha₂ <| by_contra fun hne ↦
      disjoint_left.mp (pairwise_disjoint_betaCylinder β n fun h ↦
        hne (List.ext_getElem ((hlen a₁ ha₁).trans (hlen a₂ ha₂).symm) fun i hi₁ hi₂ ↦ by
          simpa [hi₁, hi₂] using congr_fun h ⟨i, (hlen a₁ ha₁) ▸ hi₁⟩))
        (hyC a₁ ha₁) (heq ▸ hyC a₂ ha₂)
  rw [← Finset.sum_image (f := fun z ↦ Real.exp (∑ k ∈ Finset.range n, φ (((betaMap β)^[k]) z)))
    hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) (fun _ _ _ ↦ (Real.exp_pos _).le)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
  exact hfin.mem_toFinset.mpr ⟨betaCylinder_subset_Ico β n _ (hyC a ha), hyx a ha⟩

private lemma exists_betaTransferSum_cylinder_decomp {β : ℝ} (hβ : 0 < β) (φ : ℝ → ℝ) (n : ℕ) :
    ∃ (mOf : (Fin n → Fin (Nat.ceil β)) → ℕ) (gOf : (Fin n → Fin (Nat.ceil β)) → ℝ → ℝ),
      (∀ w, mOf w ≤ n) ∧
      (ContinuousOn φ (Ico 0 1) → ∀ w, ContinuousOn (gOf w) (Ico 0 (upperBetaOrbit β (mOf w)))) ∧
      (∀ {M : ℝ}, (∀ z ∈ Ico (0 : ℝ) 1, |φ z| ≤ M) →
        ∀ w, ∀ t ∈ Ico 0 (upperBetaOrbit β (mOf w)),
          0 ≤ gOf w t ∧ gOf w t ≤ Real.exp ((n : ℝ) * M)) ∧
      (∀ x ∈ Ico (0 : ℝ) 1, betaTransferSum β φ n x =
        ∑ w : Fin n → Fin (Nat.ceil β), if x < upperBetaOrbit β (mOf w) then gOf w x else 0) := by
  classical
  have hspec (w : Fin n → Fin (Nat.ceil β)) : ∃ (m : ℕ) (g : ℝ → ℝ), m ≤ n ∧
      (ContinuousOn φ (Ico 0 1) → ContinuousOn g (Ico 0 (upperBetaOrbit β m))) ∧
      (∀ {M : ℝ}, (∀ z ∈ Ico (0 : ℝ) 1, |φ z| ≤ M) →
        ∀ t ∈ Ico 0 (upperBetaOrbit β m), 0 ≤ g t ∧ g t ≤ Real.exp ((n : ℝ) * M)) ∧
      (∀ x ∈ Ico (0 : ℝ) 1,
        (∑ᶠ y ∈ {y ∈ betaCylinder β n (fun i ↦ (w i).val) | (betaMap β)^[n] y = x},
          Real.exp (∑ k ∈ Finset.range n, φ (((betaMap β)^[k]) y))) =
        if x < upperBetaOrbit β m then g x else 0) := by
    rcases (betaCylinder β n (fun i ↦ (w i).val)).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, fun _ ↦ 0, Nat.zero_le n, fun _ ↦ continuousOn_const,
        fun _ _ _ ↦ ⟨le_rfl, (Real.exp_pos _).le⟩, fun _ _ ↦ by split_ifs <;> simp [hemp]⟩
    · obtain ⟨a, _, m, hmn, hC, haff, hbij⟩ := exists_Ico_eq_betaCylinder_of_nonempty hβ n _ hne
      have hbn : 0 < β ^ n := pow_pos hβ n; let inv : ℝ → ℝ := fun t ↦ a + t / β ^ n
      have hinv_mem : ∀ t ∈ Ico 0 (upperBetaOrbit β m),
          inv t ∈ betaCylinder β n (fun i ↦ (w i).val) := fun t ht ↦ hC.symm ▸
        ⟨by linarith [div_nonneg ht.1 hbn.le], by linarith [div_lt_div_of_pos_right ht.2 hbn]⟩
      have hinv_map : ∀ t ∈ Ico 0 (upperBetaOrbit β m), (betaMap β)^[n] (inv t) = t := fun t ht ↦ by
        rw [haff _ (hinv_mem t ht)]; dsimp [inv]
        rw [add_sub_cancel_left, mul_div_cancel₀ _ hbn.ne']
      refine ⟨m, fun t ↦ Real.exp (∑ k ∈ Finset.range n, φ (((betaMap β)^[k]) (inv t))), hmn,
        fun hφc ↦ Real.continuous_exp.comp_continuousOn (continuousOn_finsetSum _ fun k hk ↦ ?_),
        fun hM t ht ↦ ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr <| (Finset.sum_le_sum fun k _ ↦
          (le_abs_self _).trans (hM _ (((mapsTo_betaMap_Ico β).iterate k)
            (betaCylinder_subset_Ico β n _ (hinv_mem t ht))))).trans (by simp)⟩, fun x hx ↦ ?_⟩
      · have hkn : k < n := Finset.mem_range.mp hk; obtain ⟨y₀, hy₀⟩ := hne
        obtain ⟨_, _, _, _, _, haffk, _⟩ := exists_Ico_eq_betaCylinder_of_nonempty hβ k
          (fun j : Fin k ↦ (w ⟨j.val, lt_trans j.isLt hkn⟩).val)
          ⟨y₀, hy₀.1, fun j ↦ hy₀.2 ⟨j.val, lt_trans j.isLt hkn⟩⟩
        exact hφc.comp ((Continuous.continuousOn (by fun_prop)).congr fun t ht ↦
            haffk (inv t) ⟨(hinv_mem t ht).1, fun j ↦
                (hinv_mem t ht).2 ⟨j.val, lt_trans j.isLt hkn⟩⟩)
          fun t ht ↦ ((mapsTo_betaMap_Ico β).iterate k)
            (betaCylinder_subset_Ico β n _ (hinv_mem t ht))
      · split_ifs with hlt
        · rw [show {y ∈ betaCylinder β n (fun i ↦ (w i).val) | (betaMap β)^[n] y = x} = {inv x} by
            ext y; simp only [mem_ofPred_eq, mem_singleton_iff]
            exact ⟨fun hy ↦ hbij.injOn hy.1 (hinv_mem x ⟨hx.1, hlt⟩)
              (hy.2.trans (hinv_map x ⟨hx.1, hlt⟩).symm),
              fun hy ↦ hy ▸ ⟨hinv_mem x ⟨hx.1, hlt⟩, hinv_map x ⟨hx.1, hlt⟩⟩⟩, finsum_mem_singleton]
        · rw [show {y ∈ betaCylinder β n (fun i ↦ (w i).val) | (betaMap β)^[n] y = x} = ∅ by
            ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
            exact fun hy heq ↦ hlt (heq ▸ (hbij.mapsTo hy).2), finsum_mem_empty]
  choose mOf gOf hm hg_cont hg_bd hg_sum using hspec
  refine ⟨mOf, gOf, hm, fun hφc w ↦ hg_cont w hφc, fun hM w ↦ hg_bd w hM, fun x hx ↦ ?_⟩
  let piece (w : Fin n → Fin (Nat.ceil β)) : Set ℝ :=
    {y ∈ betaCylinder β n (fun i ↦ (w i).val) | (betaMap β)^[n] y = x}
  rw [betaTransferSum_def, show {y ∈ Ico (0 : ℝ) 1 | (betaMap β)^[n] y = x} = ⋃ w, piece w by
      ext y; simp only [piece, mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨hI, hx⟩ ↦ let ⟨w, hw⟩ := exists_fin_word_mem_betaCylinder hβ n hI; ⟨w, hw, hx⟩,
        fun ⟨w, hw, hx⟩ ↦ ⟨betaCylinder_subset_Ico β n _ hw, hx⟩⟩,
    finsum_mem_iUnion (t := piece) (fun _ _ hne ↦ (pairwise_disjoint_betaCylinder β n (fun h ↦
        hne (funext fun i ↦ Fin.ext (congr_fun h i)))).mono (fun _ hy ↦ hy.1) (fun _ hy ↦ hy.1))
      (fun _ ↦ (finite_preimage_iterate_betaMap hβ n x).subset
        fun _ hy ↦ ⟨betaCylinder_subset_Ico β n _ hy.1, hy.2⟩), finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun w _ ↦ hg_sum w x hx

/-- For $\beta > 0$ and a continuous bounded observable $\varphi$ on $[0, 1)$, `betaTransferSum β
φ n` is Lebesgue integrable on $[0, 1)$. -/
theorem integrableOn_betaTransferSum {β : ℝ} (hβ : 0 < β) {φ : ℝ → ℝ}
    (hbdd : BddAbove ((fun x ↦ |φ x|) '' Ico (0 : ℝ) 1))
    (hcont : ContinuousOn φ (Ico 0 1)) (n : ℕ) :
    IntegrableOn (betaTransferSum β φ n) (Ico (0 : ℝ) 1) volume := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  have hM : ∀ z ∈ Ico (0 : ℝ) 1, |φ z| ≤ max M₀ 0 :=
    fun z hz ↦ (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left ..)
  obtain ⟨mOf, gOf, _, hg_cont, hg_bd, hsum⟩ := exists_betaTransferSum_cylinder_decomp hβ φ n
  refine IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun w _ ↦ ?_)
    (fun x hx ↦ (hsum x hx).symm) measurableSet_Ico
  have hint : IntegrableOn (gOf w) (Ico 0 (upperBetaOrbit β (mOf w))) volume :=
    (integrableOn_const (C := Real.exp ((n : ℝ) * max M₀ 0)) (hs := by simp) (hC := by simp)).mono'
      ((hg_cont hcont w).aestronglyMeasurable measurableSet_Ico)
      ((ae_restrict_mem measurableSet_Ico).mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (hg_bd hM w t ht).1]; exact (hg_bd hM w t ht).2)
  exact IntegrableOn.congr_fun (hint.integrable_indicator measurableSet_Ico).integrableOn
    (fun x hx ↦ by by_cases hlt : x < upperBetaOrbit β (mOf w) <;>
      simp [hlt, show x ∈ Ico 0 (upperBetaOrbit β (mOf w)) ↔ x < upperBetaOrbit β (mOf w) from
        ⟨fun h ↦ h.2, fun h ↦ ⟨hx.1, h⟩⟩]) measurableSet_Ico

/-- For $\beta > 0$ and any nonempty `betaCylinder β n (fun i ↦ (w i).1) = Ico a b`, its open
interior `Ioo a b` is contained in `openCylinder (betaMap β) (betaBreakpoint β) n w`. -/
lemma Ioo_subset_openCylinder_betaMap {β : ℝ} (hβ : 0 < β) {n : ℕ} (w : Fin n → Fin (Nat.ceil β))
    {a b : ℝ} (hC : betaCylinder β n (fun i ↦ (w i).val) = Ico a b) :
    Ioo a b ⊆ openCylinder (betaMap β) (betaBreakpoint β) n w := fun y hy ↦ by
  have haC : a ∈ betaCylinder β n (fun i ↦ (w i).val) := hC ▸ ⟨le_rfl, hy.1.trans hy.2⟩
  have hyC : y ∈ betaCylinder β n (fun i ↦ (w i).val) := hC ▸ ⟨hy.1.le, hy.2⟩
  refine mem_openCylinder_iff.mpr ⟨betaCylinder_subset_Ico β n _ hyC, fun k ↦ ?_⟩
  let wk : Fin k.val → ℕ := fun j ↦ (w ⟨j.val, lt_trans j.isLt k.isLt⟩).val
  have haCk : a ∈ betaCylinder β k.val wk := ⟨haC.1, fun j ↦ haC.2 ⟨j.val, lt_trans j.isLt k.isLt⟩⟩
  have hyCk : y ∈ betaCylinder β k.val wk := ⟨hyC.1, fun j ↦ hyC.2 ⟨j.val, lt_trans j.isLt k.isLt⟩⟩
  obtain ⟨ak, _, _, _, _, haff, _⟩ := exists_Ico_eq_betaCylinder_of_nonempty hβ k.val wk ⟨a, haCk⟩
  exact mem_openBranch_iff.mpr
    ⟨((branchAtom_betaBreakpoint hβ (w k)).symm ▸ haC.2 k).1.trans_lt (by
        rw [haff a haCk, haff y hyCk]
        exact mul_lt_mul_of_pos_left (sub_lt_sub_right hy.1 ak) (pow_pos hβ k.val)),
      ((branchAtom_betaBreakpoint hβ (w k)).symm ▸ hyC.2 k).2⟩

/-- For a right-continuous bounded observable $\varphi$ on $[0, 1)$, its oscillation on any
half-open cylinder `betaCylinder β n (fun i ↦ (w i).1)` is bounded by `cylinderVariation`. -/
lemma abs_sub_le_cylinderVariation_of_mem_betaCylinder {β : ℝ} (hβ : 0 < β) {φ : ℝ → ℝ}
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Ico (0 : ℝ) 1))
    (hrc : ∀ z ∈ Ico (0 : ℝ) 1, ContinuousWithinAt φ (Ici z) z)
    {n : ℕ} (w : Fin n → Fin (Nat.ceil β)) {x y : ℝ}
    (hx : x ∈ betaCylinder β n (fun i ↦ (w i).val))
    (hy : y ∈ betaCylinder β n (fun i ↦ (w i).val)) :
    |φ x - φ y| ≤ cylinderVariation (betaMap β) (betaBreakpoint β) φ n := by
  obtain ⟨a, _, m, _, hC, _, _⟩ := exists_Ico_eq_betaCylinder_of_nonempty hβ n _ ⟨x, hx⟩
  have hxI : x ∈ Ico a (a + upperBetaOrbit β m / β ^ n) := hC ▸ hx
  have hyI : y ∈ Ico a (a + upperBetaOrbit β m / β ^ n) := hC ▸ hy
  have hsub := Ioo_subset_openCylinder_betaMap hβ w hC
  have htend (z : ℝ) : Tendsto (fun t : ℝ ↦ z + t) (nhdsWithin 0 (Ioi 0)) (nhdsWithin z (Ici z)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [add_zero] using
            ((continuous_const_add z).continuousAt (x := (0 : ℝ))).tendsto.mono_left
              nhdsWithin_le_nhds,
       Filter.eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ by simp [le_of_lt (mem_Ioi.mp ht)]⟩
  exact le_of_tendsto ((((hrc x hx.1).tendsto.comp (htend x)).sub
    ((hrc y hy.1).tendsto.comp (htend y))).abs) <| Filter.eventually_of_mem
    (inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds (lt_min (sub_pos.mpr hxI.2) (sub_pos.mpr hyI.2))))
    fun _ ht ↦ abs_sub_le_cylinderVariation hbdd
      (hsub ⟨by linarith [hxI.1, mem_Ioi.mp ht.1],
        by linarith [(mem_Iio.mp ht.2).trans_le (min_le_left _ _)]⟩)
      (hsub ⟨by linarith [hyI.1, mem_Ioi.mp ht.1],
        by linarith [(mem_Iio.mp ht.2).trans_le (min_le_right _ _)]⟩)

end BetaTransferSumAndCylinders

section BetaWordState

open Function Set

/-- Single-digit upper-endpoint transition $y \mapsto \max(0, \min(1, \beta y - d))$ for the image
intervals $[0, y)$ under `betaMap β`. -/
def betaStep (β y : ℝ) (d : ℕ) : ℝ := max 0 (min 1 (β * y - (d : ℝ)))

lemma betaStep_def (β y : ℝ) (d : ℕ) : betaStep β y d = max 0 (min 1 (β * y - (d : ℝ))) := rfl
lemma betaStep_nonneg (β y : ℝ) (d : ℕ) : 0 ≤ betaStep β y d := le_max_left _ _
lemma betaStep_le_one (β y : ℝ) (d : ℕ) : betaStep β y d ≤ 1 := max_le zero_le_one (min_le_left _ _)
/-- `betaStep β y d` is monotone in the state `y` for $\beta \ge 0$. -/
lemma betaStep_mono_state {β : ℝ} (hβ : 0 ≤ β) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) (d : ℕ) :
    betaStep β y₁ d ≤ betaStep β y₂ d :=
  max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_right (mul_le_mul_of_nonneg_left hy hβ) _))
/-- `betaStep β y d` is antitone in the digit `d`. -/
lemma betaStep_anti_digit (β y : ℝ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    betaStep β y d₂ ≤ betaStep β y d₁ :=
  max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_left (Nat.cast_le.mpr hd) _))
/-- If `betaStep β y d > 0` for some $d \ge 1$, then `betaStep β y 0 = 1`. -/
lemma betaStep_zero_eq_one_of_pos_step {β y : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hpos : 0 < betaStep β y d) : betaStep β y 0 = 1 := by
  have h1 : 1 ≤ β * y := le_trans (by exact_mod_cast hd)
    (sub_pos.mp (lt_min_iff.mp ((lt_max_iff.mp hpos).resolve_left (lt_irrefl 0))).2).le
  simp [betaStep_def, min_eq_left h1]

/-- Exact one-step forward image of `[0, y) ∩ betaBranch β d` under `betaMap β`. -/
lemma image_betaMap_Ico_inter_betaBranch {β y : ℝ} (hβ : 0 < β) (hy1 : y ≤ 1) (d : ℕ) :
    betaMap β '' (Ico 0 y ∩ betaBranch β d) = Ico 0 (betaStep β y d) := by
  by_cases hdy : (d : ℝ) < β * y
  · rw [show betaStep β y d = min 1 (β * y - (d : ℝ)) from
      max_eq_right (lt_min zero_lt_one (sub_pos.mpr hdy)).le]
    refine Subset.antisymm (fun _ ⟨z, ⟨hzI, hzBr⟩, e⟩ ↦ ?_) (fun z hz ↦ ?_)
    · rw [← e, betaMap_eq_on_betaBranch β d hzBr]; rw [betaBranch_of_pos hβ] at hzBr
      exact ⟨by linarith [(div_le_iff₀' hβ).mp hzBr.1],
        lt_min (by linarith [(lt_div_iff₀' hβ).mp (hzBr.2.trans_le (min_le_left _ _))])
          (by linarith [mul_lt_mul_of_pos_left hzI.2 hβ])⟩
    · have hzmBr : (z + (d : ℝ)) / β ∈ betaBranch β d := (betaBranch_of_pos hβ d).symm ▸
        ⟨div_le_div_of_nonneg_right (by linarith [hz.1]) hβ.le,
          lt_min (div_lt_div_of_pos_right (by linarith [hz.2.trans_le (min_le_left _ _)]) hβ)
            (((div_lt_iff₀' hβ).mpr (by linarith [hz.2.trans_le (min_le_right _ _)])).trans_le hy1)⟩
      exact ⟨_, ⟨⟨div_nonneg (add_nonneg hz.1 (Nat.cast_nonneg d)) hβ.le,
          (div_lt_iff₀' hβ).mpr (by linarith [hz.2.trans_le (min_le_right _ _)])⟩,
        hzmBr⟩, by rw [betaMap_eq_on_betaBranch β d hzmBr, mul_div_cancel₀ _ hβ.ne']; ring⟩
  · rw [show betaStep β y d = 0 from
      max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr (not_lt.mp hdy))),
      Ico_self, image_eq_empty]
    ext z; simp only [mem_inter_iff, betaBranch_of_pos hβ, mem_Ico, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hzy⟩, hdz, _⟩; linarith [(div_le_iff₀' hβ).mp hdz, mul_lt_mul_of_pos_left hzy hβ]

/-- Iterated upper-endpoint state along a finite digit word `l : List ℕ` starting from `y`. -/
def betaWordState (β y : ℝ) (l : List ℕ) : ℝ := l.foldl (betaStep β) y

lemma betaWordState_def (β y : ℝ) (l : List ℕ) : betaWordState β y l = l.foldl (betaStep β) y := rfl
@[simp, grind =] lemma betaWordState_nil (β y : ℝ) : betaWordState β y [] = y := rfl
@[simp, grind =] lemma betaWordState_cons (β y : ℝ) (d : ℕ) (l : List ℕ) :
    betaWordState β y (d :: l) = betaWordState β (betaStep β y d) l := rfl
/-- `betaWordState` composes sequentially along list concatenation `l₁ ++ l₂`. -/
lemma betaWordState_append (β y : ℝ) (l₁ l₂ : List ℕ) :
    betaWordState β y (l₁ ++ l₂) = betaWordState β (betaWordState β y l₁) l₂ := List.foldl_append
lemma betaWordState_zero (β : ℝ) (l : List ℕ) : betaWordState β 0 l = 0 := by
  induction l with | nil => rfl | cons d _ ih =>
    rw [betaWordState_cons, betaStep_def, mul_zero, zero_sub,
      max_eq_left ((min_le_right _ _).trans (neg_nonpos.mpr (Nat.cast_nonneg d))), ih]
lemma betaWordState_nonneg {β y : ℝ} (hy0 : 0 ≤ y) (l : List ℕ) : 0 ≤ betaWordState β y l := by
  induction l generalizing y with | nil => exact hy0 | cons _ _ ih => exact ih (betaStep_nonneg ..)
lemma betaWordState_le_one {β y : ℝ} (hy1 : y ≤ 1) (l : List ℕ) : betaWordState β y l ≤ 1 := by
  induction l generalizing y with | nil => exact hy1 | cons _ _ ih => exact ih (betaStep_le_one ..)

/-- State monotonicity: a larger initial upper bound yields a larger final upper bound along any
digit word. -/
theorem betaWordState_mono {β : ℝ} (hβ : 0 ≤ β) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) (l : List ℕ) :
    betaWordState β y₁ l ≤ betaWordState β y₂ l := by
  induction l generalizing y₁ y₂ with
  | nil => exact hy | cons d _ ih => exact ih (betaStep_mono_state hβ hy d)

/-- Digit-decrease monotonicity: reducing digits pointwise cannot decrease the word state. -/
lemma betaWordState_anti_list {β : ℝ} (hβ : 0 ≤ β) {y : ℝ} {l₁ l₂ : List ℕ}
    (hlen : l₁.length = l₂.length) (hle : ∀ i (hi : i < l₁.length), l₁[i] ≤ l₂[i]'(hlen ▸ hi)) :
    betaWordState β y l₂ ≤ betaWordState β y l₁ := by
  induction l₁ generalizing l₂ y with
  | nil => cases l₂ with | nil => exact le_rfl | cons _ _ => simp at hlen
  | cons _ t₁ ih =>
    cases l₂ with | nil => simp at hlen | cons _ t₂ =>
      exact (ih (by simpa using hlen) fun i hi ↦ hle (i + 1) (Nat.succ_lt_succ hi)).trans
        (betaWordState_mono hβ (betaStep_anti_digit β y (hle 0 (Nat.zero_lt_succ _))) t₁)

lemma betaWordState_replicate_zero_of_one {β : ℝ} (hβ : 1 ≤ β) (k : ℕ) :
    betaWordState β 1 (List.replicate k 0) = 1 := by
  induction k with | zero => rfl | succ _ ih =>
    rw [List.replicate_succ, betaWordState_cons,
      show betaStep β 1 0 = 1 by simp [betaStep_def, min_eq_left hβ], ih]

lemma betaWordState_replicate_zero_eq_one {β y : ℝ} (hβ : 1 < β) (hy1 : y ≤ 1) (k : ℕ)
    (hge : 1 ≤ β ^ k * y) : betaWordState β y (List.replicate k 0) = 1 := by
  induction k generalizing y with
  | zero => simp only [pow_zero, one_mul] at hge; exact le_antisymm hy1 hge
  | succ k ih =>
    have hy0 : 0 ≤ y := by_contra fun hlt ↦ by
      linarith [mul_neg_of_pos_of_neg (pow_pos (zero_lt_one.trans hβ) (k + 1)) (not_le.mp hlt)]
    rw [List.replicate_succ, betaWordState_cons, show betaStep β y 0 = min 1 (β * y) by
      rw [betaStep_def, Nat.cast_zero, sub_zero, max_eq_right (le_min zero_le_one (by positivity))]]
    refine ih (min_le_left _ _) ?_
    rcases le_total 1 (β * y) with h1 | h1
    · rw [min_eq_left h1, mul_one]; exact one_le_pow₀ hβ.le
    · rw [min_eq_right h1]; linarith [show β ^ k * (β * y) = β ^ (k + 1) * y by rw [pow_succ]; ring]

/-- Exact forward image of any rank-$n$ cylinder `betaCylinder β n w` under `(betaMap β)^[n]`. -/
theorem image_iterate_betaMap_betaCylinder {β : ℝ} (hβ : 0 < β) (n : ℕ) (w : Fin n → ℕ) :
    (betaMap β)^[n] '' betaCylinder β n w = Ico 0 (betaWordState β 1 (List.ofFn w)) := by
  induction n with
  | zero => simp [betaCylinder_zero, betaWordState_nil]
  | succ n ih =>
    let w' : Fin n → ℕ := fun i ↦ w i.castSucc; let d : ℕ := w (Fin.last n)
    have hsplit : betaCylinder β (n + 1) w =
        betaCylinder β n w' ∩ (betaMap β)^[n] ⁻¹' betaBranch β d := by
      ext x; simp only [mem_betaCylinder_iff, Fin.forall_fin_succ', Fin.val_castSucc, Fin.val_last,
        mem_inter_iff, mem_preimage, and_assoc, w', d]
    rw [hsplit, iterate_succ', image_comp, image_inter_preimage, ih w',
      image_betaMap_Ico_inter_betaBranch hβ (betaWordState_le_one le_rfl _),
      show List.ofFn w = List.ofFn w' ++ [d] by rw [List.ofFn_succ', List.concat_eq_append],
      betaWordState_append, betaWordState_cons, betaWordState_nil]

end BetaWordState

section BetaHyperbolicGap

open Filter Function MeasureTheory Set
open scoped NNReal

private lemma betaWordState_pos_left {β y : ℝ} (hy0 : 0 ≤ y) {l₁ l₂ : List ℕ}
    (hpos : 0 < betaWordState β y (l₁ ++ l₂)) : 0 < betaWordState β y l₁ :=
  by_contra fun hle ↦ lt_irrefl (0 : ℝ) <| by
    rwa [betaWordState_append, le_antisymm (not_lt.mp hle) (betaWordState_nonneg hy0 _),
      betaWordState_zero] at hpos
private lemma betaStep_pos_of_cons {β y : ℝ} {d : ℕ} {t : List ℕ}
    (hpos : 0 < betaWordState β y (d :: t)) : 0 < betaStep β y d :=
  by_contra fun hle ↦ lt_irrefl (0 : ℝ) <| by
    rwa [betaWordState_cons, le_antisymm (not_lt.mp hle) (betaStep_nonneg β y d),
      betaWordState_zero] at hpos
private lemma betaWordState_zeroBlock_eq_one_of_nonzero {β : ℝ} (hβ : 1 < β) {y₁ y₂ : ℝ}
    (hy : y₁ ≤ y₂) (hy₂ : y₂ ≤ 1) {l : List ℕ} (hne : l ≠ List.replicate l.length 0)
    (hpos : 0 < betaWordState β y₁ l) : betaWordState β y₂ (List.replicate l.length 0) = 1 := by
  induction l generalizing y₁ y₂ with
  | nil => exact (hne rfl).elim
  | cons d t ih =>
    have hβ0 : 0 ≤ β := (zero_lt_one.trans hβ).le
    rw [List.length_cons, List.replicate_succ, betaWordState_cons]
    by_cases hd : d = 0
    · subst hd; exact ih (betaStep_mono_state hβ0 hy 0) (betaStep_le_one β y₂ 0)
        (fun h ↦ hne (by rw [List.length_cons, List.replicate_succ, ← h])) hpos
    · have h1 :=
        betaStep_zero_eq_one_of_pos_step (Nat.pos_of_ne_zero hd) (betaStep_pos_of_cons hpos)
      rw [le_antisymm (betaStep_le_one β y₂ 0) (h1 ▸ betaStep_mono_state hβ0 hy 0),
        betaWordState_replicate_zero_of_one hβ.le]
private lemma mem_lt_ceil_of_betaWordState_pos {β y : ℝ} (hβ : 0 < β) (hy1 : y ≤ 1)
    {l : List ℕ} (hpos : 0 < betaWordState β y l) : ∀ d ∈ l, d < Nat.ceil β := by
  induction l generalizing y with | nil => simp | cons a _ ih =>
    have ha_lt : a < Nat.ceil β := Nat.lt_ceil.mpr <| by
      nlinarith [(lt_min_iff.mp ((lt_max_iff.mp (betaStep_pos_of_cons hpos)).resolve_left
        (lt_irrefl 0))).2]
    exact fun d hd ↦ (List.mem_cons.mp hd).elim (· ▸ ha_lt) (ih (betaStep_le_one β y a) hpos d)
private def resetLastBlock (B₀ : List ℕ) : List (List ℕ) → List (List ℕ)
  | [] => []
  | B :: t => if t.all (· == B₀) then B₀ :: t else B :: resetLastBlock B₀ t
private lemma resetLastBlock_eq_or_set (B₀ : List ℕ) (V : List (List ℕ)) :
    resetLastBlock B₀ V = V ∨ ∃ k < V.length, resetLastBlock B₀ V = V.set k B₀ := by
  induction V with | nil => exact Or.inl rfl | cons B t ih =>
    simp only [resetLastBlock]; split_ifs
    · exact Or.inr ⟨0, Nat.zero_lt_succ _, rfl⟩
    · exact ih.elim (fun h ↦ Or.inl (by rw [h]))
        fun ⟨k, hk, h⟩ ↦ Or.inr ⟨k + 1, Nat.succ_lt_succ hk, by rw [h]; rfl⟩
private lemma resetLastBlock_spec {β : ℝ} (hβ : 1 < β) {r₀ : ℕ} {V : List (List ℕ)}
    (hV : ∀ B ∈ V, B.length = r₀) (hpos : 0 < betaWordState β 1 V.flatten) :
    let B₀ := List.replicate r₀ 0
    (resetLastBlock B₀ V).length = V.length ∧ (∀ B ∈ resetLastBlock B₀ V, B.length = r₀) ∧
      betaWordState β 1 (resetLastBlock B₀ V).flatten = 1 := by
  set B₀ : List ℕ := List.replicate r₀ 0
  have hall_st : ∀ t : List (List ℕ), t.all (· == B₀) = true →
      betaWordState β 1 t.flatten = 1 := fun t ht ↦ by
    induction t with
    | nil => rfl
    | cons X rest ih =>
      have ⟨hX, hrest⟩ : X = B₀ ∧ rest.all (· == B₀) = true := by simpa using ht
      rw [List.flatten_cons, betaWordState_append, hX,
        betaWordState_replicate_zero_of_one hβ.le r₀, ih hrest]
  suffices h : ∀ (V : List (List ℕ)) (y : ℝ), y ≤ 1 → (∀ B ∈ V, B.length = r₀) →
      0 < betaWordState β y V.flatten → (V.all (· == B₀) = true → y = 1) →
      (resetLastBlock B₀ V).length = V.length ∧ (∀ B ∈ resetLastBlock B₀ V, B.length = r₀) ∧
        betaWordState β y (resetLastBlock B₀ V).flatten = 1 from h V 1 le_rfl hV hpos fun _ ↦ rfl
  clear hV hpos; intro V; induction V with
  | nil => intro y _ _ _ hy; exact ⟨rfl, by simp [resetLastBlock], hy rfl⟩
  | cons B t ih =>
    intro y hy1 hVt hpos hall; simp only [resetLastBlock]; split_ifs with ht
    · have hBl : B.length = r₀ := hVt B (List.mem_cons_self ..)
      refine ⟨rfl, fun X hX ↦ (List.mem_cons.mp hX).elim (fun h ↦ by simp [h, B₀])
        (fun h ↦ hVt X (List.mem_cons_of_mem B h)), ?_⟩
      rw [List.flatten_cons, betaWordState_append, show betaWordState β y B₀ = 1 by
        by_cases hB : B = B₀
        · rw [hall (by simp [hB, ht]), betaWordState_replicate_zero_of_one hβ.le r₀]
        · have hy0 : 0 ≤ y := by_contra fun hlt ↦ by
            linarith [(betaWordState_mono (zero_lt_one.trans hβ).le (not_le.mp hlt).le _).trans_eq
              (betaWordState_zero β (B :: t).flatten)]
          rw [show B₀ = List.replicate B.length 0 by rw [hBl]]
          exact betaWordState_zeroBlock_eq_one_of_nonzero hβ le_rfl hy1 (by rwa [hBl])
            (betaWordState_pos_left hy0 (List.flatten_cons ▸ hpos)), hall_st t ht]
    · rw [List.flatten_cons, betaWordState_append] at hpos ⊢
      obtain ⟨hl, hBl, hst⟩ := ih (betaWordState β y B) (betaWordState_le_one hy1 B)
        (fun X hX ↦ hVt X (List.mem_cons_of_mem B hX)) hpos (fun ht' ↦ (ht ht').elim)
      exact ⟨by simp [hl], fun X hX ↦ (List.mem_cons.mp hX).elim
        (· ▸ hVt B (List.mem_cons_self ..)) (hBl X), hst⟩
private lemma card_fiber_resetLastBlock_le {r₀ q N : ℕ} (B₀ : List ℕ) (ℱ : Finset (List (List ℕ)))
    (hlen : ∀ V ∈ ℱ, V.length = q) (hBlen : ∀ V ∈ ℱ, ∀ B ∈ V, B.length = r₀)
    (hlt : ∀ V ∈ ℱ, ∀ B ∈ V, ∀ d ∈ B, d < N) (U : List (List ℕ)) :
    (ℱ.filter (fun V ↦ resetLastBlock B₀ V = U)).card ≤ q * N ^ r₀ + 1 := by
  classical
  let img := (Finset.univ : Finset (Fin q × (Fin r₀ → Fin N))).image
    (fun p ↦ U.set p.1.val (List.ofFn fun j : Fin r₀ ↦ (p.2 j).val))
  have hsub : ℱ.filter (fun V ↦ resetLastBlock B₀ V = U) ⊆ insert U img := fun V hV ↦ by
    have ⟨hVℱ, hEq⟩ := Finset.mem_filter.mp hV
    rcases resetLastBlock_eq_or_set B₀ V with h | ⟨k, hk, h⟩
    · rw [← hEq, h]; exact Finset.mem_insert_self _ _
    · have hBk : V[k].length = r₀ := hBlen V hVℱ _ (List.getElem_mem hk)
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(⟨k, (hlen V hVℱ) ▸ hk⟩, fun j : Fin r₀ ↦ ⟨V[k][j.val]'(by rw [hBk]; exact j.isLt),
          hlt V hVℱ _ (List.getElem_mem hk) _ (List.getElem_mem _)⟩), Finset.mem_univ _, ?_⟩)
      rw [← hEq, h, show (List.ofFn fun j : Fin r₀ ↦ V[k][j.val]'(by rw [hBk]; exact j.isLt)) =
          V[k] from
        List.ext_getElem (by simp [hBk]) fun _ _ _ ↦ by simp, List.set_set, List.set_getElem_self]
  exact ((Finset.card_le_card hsub).trans (Finset.card_insert_le U img)).trans <|
    (Nat.add_le_add_right Finset.card_image_le 1).trans_eq (by simp [Fintype.card_prod])
private def blockDiff : List (List ℕ) → List (List ℕ) → ℕ
  | [], [] => 0
  | a :: as, b :: bs => (if a = b then 0 else 1) + blockDiff as bs
  | _, _ => 0
private lemma blockDiff_append {V₁ V₂ W₁ W₂ : List (List ℕ)} (h : V₁.length = W₁.length) :
    blockDiff (V₁ ++ V₂) (W₁ ++ W₂) = blockDiff V₁ W₁ + blockDiff V₂ W₂ := by
  induction V₁ generalizing W₁ with
  | nil => cases W₁ <;> simp_all [blockDiff]
  | cons a _ ih => cases W₁ with | nil => simp at h | cons b bs =>
      simp only [List.cons_append, blockDiff, ih (by simpa using h), Nat.add_assoc]
private lemma blockDiff_self (W : List (List ℕ)) : blockDiff W W = 0 := by
  induction W with | nil => rfl | cons _ _ ih => simp [blockDiff, ih]
private lemma one_add_sq_pow_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (s : ℕ) :
    (1 + u ^ 2) ^ s ≤ 1 + u * ((1 + u) ^ s - 1) := by
  induction s with | zero => simp | succ s ih =>
    have hge1 : 1 ≤ (1 + u) ^ s := one_le_pow₀ (by linarith)
    have h1 := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1 + u ^ 2)
    have h2 : u * u ^ 2 * ((1 + u) ^ s - 1) ≤ u * u * ((1 + u) ^ s - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) hu0)
        (sub_nonneg.mpr hge1)
    rw [pow_succ' (1 + u ^ 2), pow_succ' (1 + u)]; linarith
private lemma betaWordState_B1 {β : ℝ} (hβ : 1 < β) {r₀ : ℕ}
    (hstep1 : 1 ≤ β ^ (r₀ - 1) * (β - 1)) :
    betaWordState β 1 (1 :: List.replicate (r₀ - 1) 0) = 1 := by
  rw [betaWordState_cons, show betaStep β 1 1 = min 1 (β - 1) by
    rw [betaStep_def, mul_one, Nat.cast_one,
      max_eq_right (le_min zero_le_one (sub_nonneg.mpr hβ.le))]]
  refine betaWordState_replicate_zero_eq_one hβ (min_le_left _ _) (r₀ - 1) ?_
  rcases le_total 1 (β - 1) with hle | hle
  · rw [min_eq_left hle, mul_one]; exact one_le_pow₀ hβ.le
  · rw [min_eq_right hle]; exact hstep1
private lemma exists_choice_list_family (P : List ℕ → Prop) [DecidablePred P]
    (alt : List ℕ → List ℕ) (halt : ∀ B, P B → alt B ≠ B) (u : ℝ) (L : List (List ℕ)) :
    ∃ ℱ : Finset (List (List ℕ)), L ∈ ℱ ∧
      (∀ V ∈ ℱ, List.Forall₂ (fun b a ↦ b = a ∨ P a ∧ b = alt a) V L) ∧
      ∑ V ∈ ℱ, u ^ blockDiff V L = (1 + u) ^ (L.countP (fun B ↦ decide (P B))) := by
  classical
  induction L with | nil => exact ⟨{[]}, by simp, by simp, by simp [blockDiff]⟩ | cons B _ ih =>
    obtain ⟨ℱ', hmem, hrel, hsum⟩ := ih
    by_cases hP : P B
    · have hdisj : Disjoint (ℱ'.image (B :: ·)) (ℱ'.image (alt B :: ·)) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
          exact halt B hP (List.cons.inj hEq).1
      refine ⟨ℱ'.image (B :: ·) ∪ ℱ'.image (alt B :: ·),
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hmem, rfl⟩), fun V hV ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp hV with h | h <;>
        · obtain ⟨V', hV', rfl⟩ := Finset.mem_image.mp h
          exact List.Forall₂.cons (by simp [hP]) (hrel V' hV')
      · rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2),
          Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
        simp only [blockDiff, ↓reduceIte, zero_add, halt B hP, pow_add, pow_one,
          List.countP_cons, decide_eq_true_eq.mpr hP]
        rw [← Finset.mul_sum, hsum]; ring
    · refine ⟨ℱ'.image (B :: ·), Finset.mem_image.mpr ⟨_, hmem, rfl⟩, fun V hV ↦ by
        obtain ⟨V', hV', rfl⟩ := Finset.mem_image.mp hV
        exact List.Forall₂.cons (Or.inl rfl) (hrel V' hV'), by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
        simpa [blockDiff, hP] using hsum⟩
private lemma exists_typeB_list_family {β : ℝ} (hβ : 1 < β) {r₀ : ℕ} (hr₀ : 2 ≤ r₀)
    (hstep1 : 1 ≤ β ^ (r₀ - 1) * (β - 1)) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (W : List (List ℕ)) (hW_len : ∀ B ∈ W, B.length = r₀)
    (hW_pos : 0 < betaWordState β 1 W.flatten) :
    let B₀ : List ℕ := List.replicate r₀ 0
    ∃ ℱ : Finset (List (List ℕ)),
      (∀ V ∈ ℱ, V.length = W.length ∧ (∀ B ∈ V, B.length = r₀)) ∧
      (∀ V ∈ ℱ, betaWordState β 1 W.flatten ≤ betaWordState β 1 V.flatten) ∧
      (1 + u ^ 2) ^ (W.count B₀) ≤ ∑ V ∈ ℱ, u ^ blockDiff V W := by
  classical
  set B₀ : List ℕ := List.replicate r₀ 0; set B₁ : List ℕ := 1 :: List.replicate (r₀ - 1) 0
  have hB₀_len : B₀.length = r₀ := by simp [B₀]
  have hB₁_len : B₁.length = r₀ := by simp [B₁]; omega
  have hB₀_ne_B₁ : B₀ ≠ B₁ := by
    cases r₀ with | zero => omega | succ _ => simp [B₀, B₁, List.replicate_succ]
  have hB01_st : ∀ U : List (List ℕ), (∀ B ∈ U, B = B₀ ∨ B = B₁) →
      betaWordState β 1 U.flatten = 1 := fun U hU ↦ by
    induction U with | nil => rfl | cons B _ ih =>
      rw [List.flatten_cons, betaWordState_append, show betaWordState β 1 B = 1 from
        (hU B (List.mem_cons_self ..)).elim
          (fun h ↦ by rw [h]; exact betaWordState_replicate_zero_of_one hβ.le r₀)
          (fun h ↦ by rw [h]; exact betaWordState_B1 hβ hstep1)]
      exact ih fun B' hB' ↦ hU B' (List.mem_cons_of_mem B hB')
  have hrun_pow (s : ℕ) : ∃ 𝒢 : Finset (List (List ℕ)), List.replicate s B₀ ∈ 𝒢 ∧
      (∀ U ∈ 𝒢, U.length = s ∧ ∀ B ∈ U, B = B₀ ∨ B = B₁) ∧
      ∑ U ∈ 𝒢, u ^ blockDiff U (List.replicate s B₀) = (1 + u) ^ s := by
    obtain ⟨𝒢, h0, hrel, hsum⟩ := exists_choice_list_family (fun B ↦ B = B₀) (fun _ ↦ B₁)
      (fun _ h ↦ h ▸ hB₀_ne_B₁.symm) u (List.replicate s B₀)
    have hmem_rel : ∀ {U L}, List.Forall₂ (fun b a ↦ b = a ∨ a = B₀ ∧ b = B₁) U L →
        (∀ A ∈ L, A = B₀) → ∀ B ∈ U, B = B₀ ∨ B = B₁ := fun hF ↦ by
      induction hF with | nil => simp | cons hba _ ih =>
        intro hL B hB; exact (List.mem_cons.mp hB).elim
          (fun h ↦ by simpa [h, hL _ (List.mem_cons_self ..)] using hba)
          (ih (fun A hA ↦ hL A (List.mem_cons_of_mem _ hA)) B)
    exact ⟨𝒢, h0, fun U hU ↦ ⟨(hrel U hU).length_eq.trans (List.length_replicate ..),
      hmem_rel (hrel U hU) fun _ h ↦ (List.mem_replicate.mp h).2⟩,
      by simpa [List.countP_replicate] using hsum⟩
  have hsplit (L : List (List ℕ)) : (∀ B ∈ L, B = B₀) ∨ ∃ P A_blk s,
      A_blk ≠ B₀ ∧ L = P ++ A_blk :: List.replicate s B₀ := by
    induction L using List.reverseRecOn with
    | nil => exact Or.inl (by simp)
    | append_singleton L' B ihL =>
      by_cases hB : B = B₀
      · subst hB; exact ihL.elim (fun h ↦ Or.inl fun X hX ↦ (List.mem_append.mp hX).elim
          (h X) (fun h' ↦ List.mem_singleton.mp h')) fun ⟨P, A_blk, s, hA, hEq⟩ ↦
          Or.inr ⟨P, A_blk, s + 1, hA, by simp [hEq, List.replicate_succ']⟩
      · exact Or.inr ⟨L', B, 0, hB, by simp⟩
  generalize hq : W.length = q; induction q using Nat.strong_induction_on generalizing W with
  | ind q ih =>
    rcases hsplit W with hall | ⟨P, A_blk, s, hA_ne, rfl⟩
    · have hrep : W = List.replicate q B₀ :=
        List.ext_getElem (by simp [hq]) fun _ hi _ ↦ by simp [hall _ (List.getElem_mem hi)]
      obtain ⟨𝒢, _, h𝒢_meta, h𝒢_sum⟩ := hrun_pow q
      exact ⟨𝒢, fun V hV ↦ ⟨(h𝒢_meta V hV).1,
          fun B hB ↦ ((h𝒢_meta V hV).2 B hB).elim (· ▸ hB₀_len) (· ▸ hB₁_len)⟩,
        fun V hV ↦ by rw [hB01_st V (h𝒢_meta V hV).2]; exact betaWordState_le_one le_rfl _,
        by rw [hrep, h𝒢_sum, List.count_replicate_self]
           exact pow_le_pow_left₀ (by positivity) (by nlinarith) q⟩
    · have hPA_pos : 0 < betaWordState β 1 (P.flatten ++ A_blk) := betaWordState_pos_left
        zero_le_one (by simpa [List.flatten_append, List.append_assoc] using hW_pos)
      obtain ⟨ℱ', hℱ'_meta, hℱ'_st, hℱ'_sum⟩ := ih P.length (by simp at hq; omega) P
        (fun B hB ↦ hW_len B (by simp [hB])) (betaWordState_pos_left zero_le_one hPA_pos) rfl
      obtain ⟨𝒢, hrep_mem, h𝒢_meta, h𝒢_sum⟩ := hrun_pow s
      let 𝒢_ne := 𝒢.erase (List.replicate s B₀)
      let ext0 : List (List ℕ) → List (List ℕ) := (· ++ A_blk :: List.replicate s B₀)
      let ext1 : List (List ℕ) × List (List ℕ) → List (List ℕ) := fun p ↦ p.1 ++ B₀ :: p.2
      have hdisj : Disjoint (ℱ'.image ext0) ((ℱ' ×ˢ 𝒢_ne).image ext1) :=
        Finset.disjoint_left.mpr fun _ h0 h1 ↦ by
          obtain ⟨V₁, hV₁, rfl⟩ := Finset.mem_image.mp h0
          obtain ⟨⟨V₂, _⟩, hp, hEq⟩ := Finset.mem_image.mp h1
          exact hA_ne (List.cons.inj (List.append_inj hEq
            ((hℱ'_meta V₂ (Finset.mem_product.mp hp).1).1.trans (hℱ'_meta V₁ hV₁).1.symm)).2).1.symm
      have hext1_inj : Set.InjOn ext1 ((ℱ' ×ˢ 𝒢_ne : Finset _) : Set _) :=
        fun ⟨V₁, _⟩ hp₁ ⟨V₂, _⟩ hp₂ h ↦ by
          obtain ⟨hV, hr⟩ := List.append_inj h ((hℱ'_meta V₁ (Finset.mem_product.mp hp₁).1).1
            |>.trans (hℱ'_meta V₂ (Finset.mem_product.mp hp₂).1).1.symm)
          exact Prod.ext hV (List.cons.inj hr).2
      refine ⟨ℱ'.image ext0 ∪ (ℱ' ×ˢ 𝒢_ne).image ext1, fun V hV ↦ ?_, fun V hV ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp hV with h0 | h1
        · obtain ⟨V', hV', rfl⟩ := Finset.mem_image.mp h0
          refine ⟨by simp [ext0, (hℱ'_meta V' hV').1, ← hq], fun B hB ↦ ?_⟩
          simp only [ext0, List.mem_append, List.mem_cons, List.mem_replicate] at hB
          rcases hB with h | rfl | ⟨_, rfl⟩
          exacts [(hℱ'_meta V' hV').2 B h, hW_len B (by simp), hB₀_len]
        · obtain ⟨⟨V', U⟩, hp, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨hUl, hU01⟩ := h𝒢_meta U (Finset.mem_of_mem_erase (Finset.mem_product.mp hp).2)
          refine ⟨by simp [ext1, (hℱ'_meta V' (Finset.mem_product.mp hp).1).1, hUl, ← hq],
            fun B hB ↦ ?_⟩
          simp only [ext1, List.mem_append, List.mem_cons] at hB; rcases hB with h | rfl | h
          exacts [(hℱ'_meta V' (Finset.mem_product.mp hp).1).2 B h, hB₀_len,
            (hU01 B h).elim (· ▸ hB₀_len) (· ▸ hB₁_len)]
      · rcases Finset.mem_union.mp hV with h0 | h1
        · obtain ⟨V', hV', rfl⟩ := Finset.mem_image.mp h0
          simp only [ext0, List.flatten_append, betaWordState_append]
          exact betaWordState_mono (zero_lt_one.trans hβ).le (hℱ'_st V' hV') _
        · obtain ⟨⟨V', U⟩, hp, rfl⟩ := Finset.mem_image.mp h1
          have hA_len : A_blk.length = r₀ := hW_len A_blk (by simp)
          have hst_B0 : betaWordState β (betaWordState β 1 V'.flatten) B₀ = 1 := by
            rw [show B₀ = List.replicate A_blk.length 0 by rw [hA_len]]
            exact betaWordState_zeroBlock_eq_one_of_nonzero hβ
              (hℱ'_st V' (Finset.mem_product.mp hp).1) (betaWordState_le_one le_rfl _)
              (by rwa [hA_len]) (betaWordState_append .. ▸ hPA_pos)
          rw [show betaWordState β 1 (ext1 (V', U)).flatten = 1 by
            simp only [ext1, List.flatten_append, List.flatten_cons, betaWordState_append, hst_B0,
              hB01_st U (h𝒢_meta U (Finset.mem_of_mem_erase (Finset.mem_product.mp hp).2)).2]]
          exact betaWordState_le_one le_rfl _
      · rw [Finset.sum_union hdisj,
          Finset.sum_image (fun _ _ _ _ h ↦ (List.append_left_inj _).mp h),
          Finset.sum_image hext1_inj, Finset.sum_product]
        have hGne : ∑ U ∈ 𝒢_ne, u ^ blockDiff U (List.replicate s B₀) = (1 + u) ^ s - 1 := by
          have hadd := Finset.add_sum_erase 𝒢 (fun U ↦ u ^ blockDiff U (List.replicate s B₀))
            hrep_mem
          rw [blockDiff_self, pow_zero, h𝒢_sum] at hadd; dsimp [𝒢_ne]; linarith
        rw [show ∑ V' ∈ ℱ', u ^ blockDiff (ext0 V') (P ++ A_blk :: List.replicate s B₀) =
              ∑ V' ∈ ℱ', u ^ blockDiff V' P from Finset.sum_congr rfl fun V' hV' ↦ by
                simp [ext0, blockDiff_append (hℱ'_meta V' hV').1, blockDiff_self],
          show ∑ V' ∈ ℱ', ∑ U ∈ 𝒢_ne,
                u ^ blockDiff (ext1 (V', U)) (P ++ A_blk :: List.replicate s B₀) =
              (∑ V' ∈ ℱ', u ^ blockDiff V' P) * (u * ((1 + u) ^ s - 1)) by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun V' hV' ↦ ?_
            rw [show ∑ U ∈ 𝒢_ne,
                u ^ blockDiff (ext1 (V', U)) (P ++ A_blk :: List.replicate s B₀) =
                ∑ U ∈ 𝒢_ne, u ^ blockDiff V' P * (u * u ^ blockDiff U (List.replicate s B₀)) from
              Finset.sum_congr rfl fun _ _ ↦ by
                simp [ext1, blockDiff_append (hℱ'_meta V' hV').1, blockDiff, hA_ne.symm, pow_add],
              ← Finset.mul_sum, ← Finset.mul_sum, hGne],
          show (P ++ A_blk :: List.replicate s B₀).count B₀ = P.count B₀ + s by simp [hA_ne],
          pow_add, show (∑ V' ∈ ℱ', u ^ blockDiff V' P) +
            (∑ V' ∈ ℱ', u ^ blockDiff V' P) * (u * ((1 + u) ^ s - 1)) =
            (∑ V' ∈ ℱ', u ^ blockDiff V' P) * (1 + u * ((1 + u) ^ s - 1)) by ring]
        exact mul_le_mul hℱ'_sum (one_add_sq_pow_le hu0.le hu1 s)
          (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
private lemma exists_block_list_family {β : ℝ} (hβ : 1 < β) {r₀ : ℕ} (hr₀ : 2 ≤ r₀)
    (hstep1 : 1 ≤ β ^ (r₀ - 1) * (β - 1)) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (W : List (List ℕ)) (hW_len : ∀ B ∈ W, B.length = r₀)
    (hW_pos : 0 < betaWordState β 1 W.flatten) :
    ∃ ℱ : Finset (List (List ℕ)),
      (∀ V ∈ ℱ, V.length = W.length ∧ ∀ B ∈ V, B.length = r₀) ∧
      (∀ V ∈ ℱ, betaWordState β 1 W.flatten ≤ betaWordState β 1 V.flatten) ∧
      (1 + u ^ 2) ^ ((W.length : ℝ) / 2) ≤ ∑ V ∈ ℱ, u ^ blockDiff V W := by
  classical
  set B₀ : List ℕ := List.replicate r₀ 0
  have hpow_half (k : ℕ) (hk : W.length ≤ 2 * k) :
      (1 + u ^ 2) ^ ((W.length : ℝ) / 2) ≤ (1 + u ^ 2) ^ k := by
    rw [← Real.rpow_natCast (1 + u ^ 2) k]
    have hk' : (W.length : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hk
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
  by_cases hB_ge : W.length ≤ 2 * W.count B₀
  · obtain ⟨ℱ, hm, hs, hsum⟩ := exists_typeB_list_family hβ hr₀ hstep1 hu0 hu1 W hW_len hW_pos
    exact ⟨ℱ, hm, hs, (hpow_half (W.count B₀) hB_ge).trans hsum⟩
  · obtain ⟨ℱ, _, hrel, hsum⟩ := exists_choice_list_family (fun B ↦ B ≠ B₀) (fun _ ↦ B₀)
      (fun _ h ↦ h.symm) u W
    have hprop : ∀ {V L : List (List ℕ)},
        List.Forall₂ (fun b a ↦ b = a ∨ a ≠ B₀ ∧ b = B₀) V L → (∀ B ∈ L, B.length = r₀) →
        (∀ B ∈ V, B.length = r₀) ∧
          ∀ y, betaWordState β y L.flatten ≤ betaWordState β y V.flatten := by
      intro V L hF; induction hF with
      | nil => intro _; exact ⟨by simp, fun _ ↦ le_rfl⟩
      | cons hba _ ih =>
        intro hL; obtain ⟨hBl, hst⟩ := ih fun X hX ↦ hL X (List.mem_cons_of_mem _ hX)
        refine ⟨fun X hX ↦ (List.mem_cons.mp hX).elim (fun h ↦ hba.elim (fun h' ↦ h ▸ h' ▸
            hL _ (List.mem_cons_self ..)) (fun h' ↦ by simp [h, h'.2, B₀])) (hBl X), fun y ↦ ?_⟩
        simp only [List.flatten_cons, betaWordState_append]
        rcases hba with rfl | ⟨_, rfl⟩
        · exact hst _
        · exact (betaWordState_mono (zero_lt_one.trans hβ).le (betaWordState_anti_list
            (zero_lt_one.trans hβ).le (by simp [B₀, hL _ (List.mem_cons_self ..)])
            fun _ _ ↦ by simp [B₀]) _).trans (hst _)
    have hcnt (L : List (List ℕ)) : L.countP (fun B ↦ decide (B ≠ B₀)) + L.count B₀ = L.length := by
      induction L with | nil => simp | cons B t ih =>
        by_cases h : B = B₀ <;> simp [h] at ih ⊢ <;> omega
    exact ⟨ℱ, fun V hV ↦ ⟨(hrel V hV).length_eq, (hprop (hrel V hV) hW_len).1⟩,
      fun V hV ↦ (hprop (hrel V hV) hW_len).2 1,
      (hpow_half (W.length - W.count B₀) (by omega)).trans
        ((pow_le_pow_left₀ (by positivity) (show 1 + u ^ 2 ≤ 1 + u by nlinarith) _).trans_eq
          (by rw [show W.length - W.count B₀ = W.countP (fun B ↦ decide (B ≠ B₀)) by
                have := hcnt W; omega, hsum]))⟩
private lemma abs_sum_sub_le_of_agree_list {β : ℝ} (hβ : 0 < β) {φ : ℝ → ℝ}
    (hφ : HasSummableCylinderVariation (betaMap β) (betaBreakpoint β) φ)
    (hrc : ∀ z ∈ Ico (0 : ℝ) 1, ContinuousWithinAt φ (Ici z) z)
    {l : List ℕ} (hlt : ∀ d ∈ l, d < Nat.ceil β) {x y : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1)
    (hxl : ∀ i (hi : i < l.length), (betaMap β)^[i] x ∈ betaBranch β l[i])
    (hyl : ∀ i (hi : i < l.length), (betaMap β)^[i] y ∈ betaBranch β l[i]) :
    |∑ k ∈ Finset.range l.length, (φ (((betaMap β)^[k]) x) - φ (((betaMap β)^[k]) y))| ≤
      ∑' k : ℕ, cylinderVariation (betaMap β) (betaBreakpoint β) φ (k + 1) := by
  have hmem (z : ℝ) (hz : z ∈ Ico (0 : ℝ) 1)
      (hzl : ∀ i (hi : i < l.length), (betaMap β)^[i] z ∈ betaBranch β l[i])
      (k : ℕ) (hkm : k < l.length) :
      (betaMap β)^[k] z ∈ betaCylinder β ((l.length - 1 - k) + 1)
        (fun j ↦ l[k + j.val]'(by omega)) :=
    ⟨((mapsTo_betaMap_Ico β).iterate k) hz, fun j ↦ by
      rw [← iterate_add_apply, Nat.add_comm j.val k]; exact hzl (k + j.val) (by omega)⟩
  calc _ ≤ ∑ k ∈ Finset.range l.length, |φ (((betaMap β)^[k]) x) - φ (((betaMap β)^[k]) y)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range l.length,
          cylinderVariation (betaMap β) (betaBreakpoint β) φ ((l.length - 1 - k) + 1) :=
        Finset.sum_le_sum fun k hk ↦
          let hkm := Finset.mem_range.mp hk
          abs_sub_le_cylinderVariation_of_mem_betaCylinder hβ hφ.bddAbove hrc
            (fun j : Fin ((l.length - 1 - k) + 1) ↦
              ⟨l[k + j.val]'(by omega), hlt _ (List.getElem_mem (by omega))⟩)
            (hmem x hx hxl k hkm) (hmem y hy hyl k hkm)
    _ = ∑ k ∈ Finset.range l.length,
          cylinderVariation (betaMap β) (betaBreakpoint β) φ (k + 1) := by
        simpa using Finset.sum_range_reflect
          (fun j ↦ cylinderVariation (betaMap β) (betaBreakpoint β) φ (j + 1)) l.length
    _ ≤ ∑' k : ℕ, cylinderVariation (betaMap β) (betaBreakpoint β) φ (k + 1) :=
        hφ.summable.sum_le_tsum (Finset.range l.length) fun _ _ ↦ cylinderVariation_nonneg ..
private lemma flatten_length_eq {r₀ : ℕ} (L : List (List ℕ)) (hL : ∀ B ∈ L, B.length = r₀) :
    L.flatten.length = L.length * r₀ := by
  induction L with | nil => simp | cons B _ ih =>
    simp [hL B (List.mem_cons_self ..), ih fun X hX ↦ hL X (List.mem_cons_of_mem B hX)]; ring
private lemma flatten_inj_of_block_len {r₀ : ℕ} {A B : List (List ℕ)} (hl : A.length = B.length)
    (hA : ∀ X ∈ A, X.length = r₀) (hB : ∀ X ∈ B, X.length = r₀) (hf : A.flatten = B.flatten) :
    A = B := by
  induction A generalizing B with | nil => cases B <;> simp_all | cons X _ ih =>
    cases B with | nil => simp at hl | cons Y Bs =>
      obtain ⟨hXY, hrest⟩ := List.append_inj (by simpa using hf)
        ((hA X (List.mem_cons_self ..)).trans (hB Y (List.mem_cons_self ..)).symm)
      rw [hXY, ih (by simpa using hl) (fun Z hZ ↦ hA Z (List.mem_cons_of_mem X hZ))
        (fun Z hZ ↦ hB Z (List.mem_cons_of_mem Y hZ)) hrest]
private lemma abs_sum_sub_le_two_mul (β : ℝ) {M : ℝ} {φ : ℝ → ℝ}
    (hM : ∀ z ∈ Ico (0 : ℝ) 1, |φ z| ≤ M) {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hy : y ∈ Ico (0 : ℝ) 1) (a m : ℕ) :
    |∑ j ∈ Finset.range m, (φ (((betaMap β)^[a + j]) x) - φ (((betaMap β)^[a + j]) y))| ≤
      2 * (m : ℝ) * M :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ 2 * M) fun _ _ ↦
    ((abs_sub _ _).trans (add_le_add (hM _ (((mapsTo_betaMap_Ico β).iterate _) hx))
      (hM _ (((mapsTo_betaMap_Ico β).iterate _) hy)))).trans_eq (by ring)).trans <| by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linarith
private lemma abs_sum_sub_le_of_blocks {β : ℝ} (hβ : 0 < β) {φ : ℝ → ℝ}
    (hφ : HasSummableCylinderVariation (betaMap β) (betaBreakpoint β) φ)
    (hrc : ∀ z ∈ Ico (0 : ℝ) 1, ContinuousWithinAt φ (Ici z) z)
    {M : ℝ} (hM : ∀ z ∈ Ico (0 : ℝ) 1, |φ z| ≤ M) {r₀ : ℕ}
    (V W : List (List ℕ)) (hlen : V.length = W.length)
    (hV_len : ∀ B ∈ V, B.length = r₀) (hW_len : ∀ B ∈ W, B.length = r₀)
    (hW_lt : ∀ B ∈ W, ∀ d ∈ B, d < Nat.ceil β)
    {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1)
    (hxW : ∀ i (hi : i < W.flatten.length), (betaMap β)^[i] x ∈ betaBranch β W.flatten[i])
    (hyV : ∀ i (hi : i < V.flatten.length), (betaMap β)^[i] y ∈ betaBranch β V.flatten[i]) :
    |∑ k ∈ Finset.range W.flatten.length, (φ (((betaMap β)^[k]) x) - φ (((betaMap β)^[k]) y))| ≤
      (∑' k : ℕ, cylinderVariation (betaMap β) (betaBreakpoint β) φ (k + 1)) +
        (blockDiff V W : ℝ) * (2 * (r₀ : ℝ) * M +
          ∑' k : ℕ, cylinderVariation (betaMap β) (betaBreakpoint β) φ (k + 1)) := by
  generalize hq : W.length = q
  induction q using Nat.strong_induction_on generalizing V W x y with
  | ind q ih =>
    set Var := ∑' k : ℕ, cylinderVariation (betaMap β) (betaBreakpoint β) φ (k + 1)
    by_cases hVW : V = W
    · subst hVW; rw [blockDiff_self, Nat.cast_zero, zero_mul, add_zero]
      exact abs_sum_sub_le_of_agree_list hβ hφ hrc
        (fun d hd ↦ let ⟨B, hB, hdB⟩ := List.mem_flatten.mp hd; hW_lt B hB d hdB) hx hy hxW hyV
    · have hrec : ∀ A B : List (List ℕ), A.length = B.length → A ≠ B →
          ∃ P A₂ B₂ a b, a ≠ b ∧ A = P ++ a :: A₂ ∧ B = P ++ b :: B₂ := fun A ↦ by
        induction A with
        | nil => intro B hl hne; cases B <;> simp_all
        | cons a as ihA =>
          intro B hl hne; cases B with | nil => simp at hl | cons b bs =>
            by_cases hab : a = b
            · subst hab
              obtain ⟨P, A₂, B₂, a', b', hne', rfl, rfl⟩ :=
                ihA bs (by simpa using hl) (by simpa using hne)
              exact ⟨a :: P, A₂, B₂, a', b', hne', rfl, rfl⟩
            · exact ⟨[], as, bs, a, b, hab, rfl, rfl⟩
      obtain ⟨P, V₂, W₂, BV, BW, hneB, rfl, rfl⟩ := hrec V W hlen hVW
      have hBV : BV.length = r₀ := hV_len BV (by simp)
      have hBW : BW.length = r₀ := hW_len BW (by simp)
      have hrew (z : ℝ) (j : ℕ) : (betaMap β)^[P.flatten.length + r₀ + j] z =
          (betaMap β)^[j] ((betaMap β)^[P.flatten.length + r₀] z) := by
        rw [← iterate_add_apply, Nat.add_comm]
      have hpref {A : List ℕ} {T : List (List ℕ)} {z : ℝ} (hA : A.length = r₀)
          (hz : ∀ i (hi : i < (P ++ A :: T).flatten.length),
            (betaMap β)^[i] z ∈ betaBranch β (P ++ A :: T).flatten[i]) :
          (∀ i (hi : i < P.flatten.length), (betaMap β)^[i] z ∈ betaBranch β P.flatten[i]) ∧
          (∀ i (hi : i < T.flatten.length),
            (betaMap β)^[i] ((betaMap β)^[P.flatten.length + r₀] z) ∈
              betaBranch β T.flatten[i]) := by
        have hl : (P ++ A :: T).flatten.length = P.flatten.length + r₀ + T.flatten.length := by
          simp [List.flatten_append, hA, add_assoc]
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · simpa [List.flatten_append, List.getElem_append_left hi] using hz i (by rw [hl]; omega)
        · rw [← hrew]; have := hz (P.flatten.length + r₀ + i) (by rw [hl]; omega)
          rwa [show (P ++ A :: T).flatten[P.flatten.length + r₀ + i]'(by rw [hl]; omega) =
              T.flatten[i]'hi by
            simp only [List.flatten_append, List.flatten_cons, ← List.append_assoc,
              List.getElem_append, List.length_append, hA, show ¬ P.flatten.length + r₀ + i <
                P.flatten.length + r₀ by omega, ↓reduceDIte, Nat.add_sub_cancel_left]] at this
      have h1 := abs_sum_sub_le_of_agree_list hβ hφ hrc
        (fun d hd ↦ let ⟨B, hB, hdB⟩ := List.mem_flatten.mp hd; hW_lt B (by simp [hB]) d hdB)
        hx hy (hpref hBW hxW).1 (hpref hBV hyV).1
      have h2 := abs_sum_sub_le_two_mul β hM hx hy P.flatten.length r₀
      have h3 : |∑ j ∈ Finset.range W₂.flatten.length,
          (φ (((betaMap β)^[P.flatten.length + r₀ + j]) x) -
            φ (((betaMap β)^[P.flatten.length + r₀ + j]) y))| ≤
          Var + (blockDiff V₂ W₂ : ℝ) * (2 * (r₀ : ℝ) * M + Var) := by
        simp_rw [hrew]
        exact ih W₂.length (by simp at hq; omega) V₂ W₂ (by simp at hlen; omega)
          (fun B hB ↦ hV_len B (by simp [hB])) (fun B hB ↦ hW_len B (by simp [hB]))
          (fun B hB ↦ hW_lt B (by simp [hB])) (((mapsTo_betaMap_Ico β).iterate _) hx)
          (((mapsTo_betaMap_Ico β).iterate _) hy) (hpref hBW hxW).2 (hpref hBV hyV).2 rfl
      rw [show (P ++ BW :: W₂).flatten.length = P.flatten.length + r₀ + W₂.flatten.length by
          simp [List.flatten_append, hBW, add_assoc], Finset.sum_range_add, Finset.sum_range_add,
        show blockDiff (P ++ BV :: V₂) (P ++ BW :: W₂) = 1 + blockDiff V₂ W₂ by
          rw [blockDiff_append rfl, blockDiff_self, zero_add]; simp [blockDiff, hneB],
        Nat.cast_add, Nat.cast_one]
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
private lemma split_list_blocks (r₀ : ℕ) (hr₀ : 0 < r₀) (l : List ℕ) :
    ∃ (W : List (List ℕ)) (tail : List ℕ), l = W.flatten ++ tail ∧ W.length = l.length / r₀ ∧
      tail.length < r₀ ∧ ∀ B ∈ W, B.length = r₀ := by
  generalize hn : l.length = n; induction n using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    by_cases hlt : n < r₀
    · exact ⟨[], l, by simp, by simp [Nat.div_eq_of_lt hlt], by omega, by simp⟩
    · obtain ⟨W', tail, hEq, hWlen, htl, hBlen⟩ :=
        ih (l.drop r₀).length (by simp [hn]; omega) (l.drop r₀) rfl
      refine ⟨l.take r₀ :: W', tail, ?_, ?_, htl, fun B hB ↦ (List.mem_cons.mp hB).elim (fun h ↦ by
        simp [h, List.length_take, Nat.min_eq_left (by omega : r₀ ≤ l.length)]) (hBlen B)⟩
      · rw [List.flatten_cons, List.append_assoc, ← hEq, List.take_append_drop]
      · simp only [List.length_cons, hWlen, List.length_drop, hn]
        exact (Nat.div_eq_sub_div hr₀ (by omega : r₀ ≤ n)).symm
private lemma blockDiff_set_le (A B : List (List ℕ)) (idx : ℕ) (X : List ℕ)
    (hl : A.length = B.length) : blockDiff (A.set idx X) B ≤ blockDiff A B + 1 := by
  induction A generalizing B idx with
  | nil => cases B <;> simp [blockDiff]
  | cons a as ih =>
    cases B with | nil => simp at hl | cons b bs =>
      cases idx with
      | zero => simp only [List.set_cons_zero, blockDiff]; split_ifs <;> omega
      | succ idx' =>
        have := ih bs idx' (by simpa using hl); simp only [List.set_cons_succ, blockDiff]
        split_ifs <;> omega
private lemma betaTransferSum_hyperbolic_gap_pointwise {β : ℝ} (hβ : 1 < β) {φ : ℝ → ℝ}
    (hφ : HasSummableCylinderVariation (betaMap β) (betaBreakpoint β) φ)
    (hrc : ∀ z ∈ Ico (0 : ℝ) 1, ContinuousWithinAt φ (Ici z) z)
    {M : ℝ} (hM : ∀ z ∈ Ico (0 : ℝ) 1, |φ z| ≤ M) {r₀ : ℕ} (hr₀_ge : 2 ≤ r₀)
    (hstep1 : 1 ≤ β ^ (r₀ - 1) * (β - 1)) (n : ℕ) {x xstar : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (hxstar : xstar ∈ Ico (0 : ℝ) 1) :
    let V_var := ∑' k : ℕ, cylinderVariation (betaMap β) (betaBreakpoint β) φ (k + 1)
    let D := 2 * (r₀ : ℝ) * M + V_var
    let u := Real.exp (-D)
    Real.exp (-(V_var + 2 * D)) * (1 + u ^ 2) ^ (((n / r₀ : ℕ) : ℝ) / 2) *
      Real.exp (∑ k ∈ Finset.range n, φ (((betaMap β)^[k]) xstar)) ≤
    ((n : ℝ) * (Nat.ceil β : ℝ) ^ r₀ + 1) * betaTransferSum β φ n x := by
  classical
  dsimp only
  have hβ0 : 0 < β := zero_lt_one.trans hβ; have hr₀_pos : 0 < r₀ := by omega
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_lt_one⟩)
  set V_var : ℝ := ∑' k : ℕ, cylinderVariation (betaMap β) (betaBreakpoint β) φ (k + 1)
  have hV_nn : 0 ≤ V_var := tsum_nonneg fun _ ↦ cylinderVariation_nonneg ..
  set B₀ : List ℕ := List.replicate r₀ 0; set D : ℝ := 2 * (r₀ : ℝ) * M + V_var
  have hD_nn : 0 ≤ D := by positivity
  set u : ℝ := Real.exp (-D); have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set Sstar : ℝ := ∑ k ∈ Finset.range n, φ (((betaMap β)^[k]) xstar)
  obtain ⟨wstar, hxstar_cyl⟩ := exists_fin_word_mem_betaCylinder hβ0 n hxstar
  let lstar : List ℕ := List.ofFn fun i : Fin n ↦ (wstar i).val
  have hlstar_len : lstar.length = n := by simp [lstar]
  have hlstar_pos : 0 < betaWordState β 1 lstar :=
    have himg : (betaMap β)^[n] xstar ∈ Ico 0 (betaWordState β 1 lstar) :=
      (image_iterate_betaMap_betaCylinder hβ0 n (fun i ↦ (wstar i).val)) ▸ ⟨xstar, hxstar_cyl, rfl⟩
    himg.1.trans_lt himg.2
  obtain ⟨W, tail, hlstar_eq, hW_len_q, htail_lt, hW_Blen⟩ := split_list_blocks r₀ hr₀_pos lstar
  have hW_lt : ∀ B ∈ W, ∀ d ∈ B, d < Nat.ceil β := fun B hB d hd ↦
    let ⟨i, hi⟩ := List.mem_ofFn.mp (hlstar_eq ▸ List.mem_append_left tail
      (List.mem_flatten.mpr ⟨B, hB, hd⟩)); hi ▸ (wstar i).isLt
  have hW_pos : 0 < betaWordState β 1 W.flatten :=
    betaWordState_pos_left zero_le_one (hlstar_eq ▸ hlstar_pos)
  obtain ⟨ℱ, hℱ_meta, hℱ_st, hℱ_sum⟩ :=
    exists_block_list_family hβ hr₀_ge hstep1 hu0 hu1 W hW_Blen hW_pos
  have hWlen_eq : n = W.flatten.length + tail.length := by
    simpa [hlstar_len] using congr_arg List.length hlstar_eq
  let g : List (List ℕ) → List (List ℕ) := resetLastBlock B₀; let im := ℱ.image g
  have him_meta : ∀ U ∈ im, U.length = W.length ∧ (∀ B ∈ U, B.length = r₀) ∧
      betaWordState β 1 U.flatten = 1 := fun U hU ↦ by
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
    have hs := resetLastBlock_spec hβ (hℱ_meta V hV).2 (hW_pos.trans_le (hℱ_st V hV))
    exact ⟨hs.1.trans (hℱ_meta V hV).1, hs.2.1, hs.2.2⟩
  let toFull : List (List ℕ) → List ℕ := fun U ↦ U.flatten ++ List.replicate tail.length 0
  have htoFull_len : ∀ U ∈ im, (toFull U).length = n := fun U hU ↦ by
    simp only [toFull, List.length_append, List.length_replicate,
      flatten_length_eq U (him_meta U hU).2.1, (him_meta U hU).1, ← flatten_length_eq W hW_Blen,
      hWlen_eq]
  have htoFull_inj : Set.InjOn toFull (im : Set (List (List ℕ))) := fun U₁ hU₁ U₂ hU₂ hEq ↦
    flatten_inj_of_block_len ((him_meta U₁ hU₁).1.trans (him_meta U₂ hU₂).1.symm)
      (him_meta U₁ hU₁).2.1 (him_meta U₂ hU₂).2.1 ((List.append_left_inj _).mp hEq)
  have hfull (U : List (List ℕ)) : ∃ z, U ∈ im →
      z ∈ betaCylinder β n (fun i : Fin n ↦ (toFull U)[i.val]?.getD 0) ∧ (betaMap β)^[n] z = x := by
    by_cases hU : U ∈ im
    · have himg : (betaMap β)^[n] '' betaCylinder β n (fun i : Fin n ↦ (toFull U)[i.val]?.getD 0) =
          Ico 0 1 := by
        rw [image_iterate_betaMap_betaCylinder hβ0,
          show List.ofFn (fun i : Fin n ↦ (toFull U)[i.val]?.getD 0) = toFull U from
            List.ext_getElem (by simp [htoFull_len U hU]) fun _ _ hi₂ ↦ by simp [hi₂],
          betaWordState_append, (him_meta U hU).2.2, betaWordState_replicate_zero_of_one hβ.le]
      obtain ⟨z, hzC, hzx⟩ := himg.symm.subset hx; exact ⟨z, fun _ ↦ ⟨hzC, hzx⟩⟩
    · exact ⟨0, fun h ↦ (hU h).elim⟩
  choose zOf hzOf using hfull
  let f (U : List (List ℕ)) : ℝ := Real.exp (∑ k ∈ Finset.range n, φ (((betaMap β)^[k]) (zOf U)))
  have hterm_ge : ∀ V ∈ ℱ, Real.exp (-(V_var + 2 * D)) * u ^ blockDiff V W * Real.exp Sstar ≤
      f (g V) := fun V hV ↦ by
    set U := g V; have hU : U ∈ im := Finset.mem_image_of_mem g hV; have hzCyl := (hzOf U hU).1
    have hU_diff : blockDiff U W ≤ blockDiff V W + 1 :=
      (resetLastBlock_eq_or_set B₀ V).elim (fun h ↦ by rw [show U = V from h]; exact Nat.le_succ _)
        fun ⟨k, _, h⟩ ↦ by
          rw [show U = V.set k B₀ from h]; exact blockDiff_set_le V W k B₀ (hℱ_meta V hV).1
    have hUfl_eq : U.flatten.length = W.flatten.length := by
      rw [flatten_length_eq U (him_meta U hU).2.1, flatten_length_eq W hW_Blen, (him_meta U hU).1]
    have hblk := abs_sum_sub_le_of_blocks hβ0 hφ hrc hM U W (him_meta U hU).1
      (him_meta U hU).2.1 hW_Blen hW_lt hxstar (betaCylinder_subset_Ico β n _ hzCyl)
      (fun i hi ↦ by
        have hin : i < n := by omega
        have hmem := hxstar_cyl.2 ⟨i, hin⟩; dsimp only at hmem
        rwa [show (wstar ⟨i, hin⟩).val = W.flatten[i] by
          rw [show (wstar ⟨i, hin⟩).val = lstar[i]'(hlstar_len ▸ hin) by simp [lstar]]
          simp only [hlstar_eq, List.getElem_append_left hi]] at hmem)
      (fun i hi ↦ by
        have hin : i < n := by omega
        have hmem := hzCyl.2 ⟨i, hin⟩; dsimp only at hmem
        rwa [show (toFull U)[i]?.getD 0 = U.flatten[i] by
          simp only [toFull, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
            Option.getD_some]] at hmem)
    have htail_bd := abs_sum_sub_le_two_mul β hM hxstar (betaCylinder_subset_Ico β n _ hzCyl)
      W.flatten.length (n - W.flatten.length)
    have hdiff_all : Sstar - ∑ k ∈ Finset.range n, φ (((betaMap β)^[k]) (zOf U)) ≤
        (V_var + 2 * D) + (blockDiff V W : ℝ) * D := by
      rw [show Sstar - ∑ k ∈ Finset.range n, φ (((betaMap β)^[k]) (zOf U)) = _ from
        (Finset.sum_sub_distrib ..).symm, ← Nat.add_sub_of_le (show W.flatten.length ≤ n by omega),
        Finset.sum_range_add]
      have h1 := (le_abs_self _).trans hblk; have h2 := (le_abs_self _).trans htail_bd
      have hr : ((n - W.flatten.length : ℕ) : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast (by omega)
      have hm := mul_le_mul_of_nonneg_right
        (show (blockDiff U W : ℝ) ≤ (blockDiff V W : ℝ) + 1 by exact_mod_cast hU_diff) hD_nn
      dsimp [D, V_var] at h1 h2 hm ⊢; nlinarith
    rw [show u ^ blockDiff V W = Real.exp (-(blockDiff V W : ℝ) * D) by
          rw [show u = Real.exp (-D) from rfl, ← Real.exp_natCast_mul]; congr 1; ring,
      ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hsum_lower : Real.exp (-(V_var + 2 * D)) * (1 + u ^ 2) ^ ((W.length : ℝ) / 2) *
      Real.exp Sstar ≤ ∑ V ∈ ℱ, f (g V) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℱ_sum (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans <| by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_le_sum hterm_ge
  have hsum_upper : ∑ V ∈ ℱ, f (g V) ≤
      ((n : ℝ) * (Nat.ceil β : ℝ) ^ r₀ + 1) * betaTransferSum β φ n x := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun V hV ↦ Finset.mem_image_of_mem g hV)]
    have hfib_le (U : List (List ℕ)) : ((ℱ.filter (fun V ↦ g V = U)).card : ℝ) ≤
        (n : ℝ) * (Nat.ceil β : ℝ) ^ r₀ + 1 := by
      exact_mod_cast (card_fiber_resetLastBlock_le B₀ ℱ (fun V hV ↦ (hℱ_meta V hV).1)
        (fun V hV ↦ (hℱ_meta V hV).2) (fun V hV B hB d hd ↦ mem_lt_ceil_of_betaWordState_pos hβ0
          le_rfl (hW_pos.trans_le (hℱ_st V hV)) d (List.mem_flatten.mpr ⟨B, hB, hd⟩)) U).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _
          (by rw [hW_len_q, hlstar_len]; exact Nat.div_le_self n r₀)) 1)
    exact ((Finset.sum_le_sum fun U _ ↦ by
        rw [Finset.sum_congr rfl fun V hV ↦ by rw [(Finset.mem_filter.mp hV).2],
          Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hfib_le U) (Real.exp_pos _).le).trans_eq
      (Finset.mul_sum ..).symm).trans <| mul_le_mul_of_nonneg_left
      (sum_le_betaTransferSum_of_lists hβ0 φ n x htoFull_inj htoFull_len
        (fun U hU ↦ (hzOf U hU).1) (fun U hU ↦ (hzOf U hU).2)) (by positivity)
  rw [hW_len_q, hlstar_len] at hsum_lower
  exact hsum_lower.trans hsum_upper
/-- **Unconditional Block-Flip Hyperbolic Gap Theorem**: for $\beta > 1$ and any right-continuous
observable $\varphi$ on $[0, 1)$ with summable cylinder variation under `(betaMap β, betaBreakpoint
β)`, there exist $\delta > 0$, $c > 0$, and $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$ and
every $x \in [0, 1)$,
$$c e^{n \delta} \sup_{y \in [0, 1)} \exp\!\left(\sum_{k=0}^{n-1} \varphi(T_\beta^k y)\right)
  \le \mathcal{L}_\varphi^n 1(x).$$ -/
theorem betaTransferSum_hyperbolic_gap {β : ℝ} (hβ : 1 < β) {φ : ℝ → ℝ}
    (hφ : HasSummableCylinderVariation (betaMap β) (betaBreakpoint β) φ)
    (hrc : ∀ z ∈ Ico (0 : ℝ) 1, ContinuousWithinAt φ (Ici z) z) :
    ∃ δ > 0, ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x ∈ Ico (0 : ℝ) 1,
      c * Real.exp ((n : ℝ) * δ) *
        sSup ((fun y ↦ Real.exp (∑ k ∈ Finset.range n, φ (((betaMap β)^[k]) y))) '' Ico 0 1) ≤
      betaTransferSum β φ n x := by
  obtain ⟨M₀, hM₀⟩ := hφ.bddAbove; set M : ℝ := max M₀ 0; have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ z ∈ Ico (0 : ℝ) 1, |φ z| ≤ M := fun z hz ↦ (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  set V_var : ℝ := ∑' k : ℕ, cylinderVariation (betaMap β) (betaBreakpoint β) φ (k + 1)
  have hV_nn : 0 ≤ V_var := tsum_nonneg fun _ ↦ cylinderVariation_nonneg ..
  obtain ⟨k₀, hk₀⟩ :=
    (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hβ) (1 / (β - 1))).exists
  set r₀ : ℕ := max k₀ 1 + 1
  have hr₀_ge : 2 ≤ r₀ := by omega
  have hr₀_pos : 0 < r₀ := by omega
  have hstep1 : 1 ≤ β ^ (r₀ - 1) * (β - 1) :=
    (div_le_iff₀ (sub_pos.mpr hβ)).mp (hk₀.trans (pow_le_pow_right₀ hβ.le (by omega)))
  set D : ℝ := 2 * (r₀ : ℝ) * M + V_var; set u : ℝ := Real.exp (-D)
  have hu0 : 0 < u := Real.exp_pos _
  set δ₀ : ℝ := Real.log (1 + u ^ 2) / (2 * (r₀ : ℝ))
  have hδ₀_pos : 0 < δ₀ := div_pos (Real.log_pos (by nlinarith)) (by positivity)
  set δ : ℝ := δ₀ / 2; have hδ_pos : 0 < δ := half_pos hδ₀_pos
  set C_poly : ℝ := (Nat.ceil β : ℝ) ^ r₀ * δ⁻¹ + 1; have hC_poly_pos : 0 < C_poly := by positivity
  set c : ℝ := Real.exp (-(V_var + 2 * D)) * (1 + u ^ 2) ^ (-(1 / 2 : ℝ)) / C_poly
  have hc_pos : 0 < c := by positivity
  refine ⟨δ, hδ_pos, c, hc_pos, 0, fun n _ x hx ↦ ?_⟩
  have hpoly : ((n : ℝ) * (Nat.ceil β : ℝ) ^ r₀ + 1) ≤ C_poly * Real.exp ((n : ℝ) * δ) := by
    have h1 : (n : ℝ) ≤ δ⁻¹ * Real.exp ((n : ℝ) * δ) :=
      (le_inv_mul_iff₀ hδ_pos).mpr (by linarith [Real.add_one_le_exp ((n : ℝ) * δ)])
    exact (add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
      (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hδ_pos.le))).trans_eq
      (by dsimp [C_poly]; ring)
  have hpow_ge : (1 + u ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp ((n : ℝ) * δ₀) ≤
      (1 + u ^ 2) ^ (((n / r₀ : ℕ) : ℝ) / 2) := by
    have hdiv_lt : (n : ℝ) < (((n / r₀ : ℕ) : ℝ) + 1) * (r₀ : ℝ) := by
      exact_mod_cast (by have := Nat.div_add_mod' n r₀; have := Nat.mod_lt n hr₀_pos; nlinarith)
    have h1u : 0 < 1 + u ^ 2 := by positivity
    rw [show Real.exp ((n : ℝ) * δ₀) = (1 + u ^ 2) ^ ((n : ℝ) / (2 * (r₀ : ℝ))) by
          rw [Real.rpow_def_of_pos h1u]; congr 1; dsimp [δ₀]; ring, ← Real.rpow_add h1u]
    refine Real.rpow_le_rpow_of_exponent_le (by nlinarith) ?_
    have := (div_lt_iff₀ (by positivity)).mpr hdiv_lt
    have : (n : ℝ) / (2 * (r₀ : ℝ)) - 1 / 2 = ((n : ℝ) / (r₀ : ℝ) - 1) / 2 := by ring
    linarith
  refine (le_inv_mul_iff₀ (mul_pos hc_pos (Real.exp_pos _))).mp <|
    csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨xstar, hxstar, rfl⟩; dsimp only; rw [le_inv_mul_iff₀ (mul_pos hc_pos (Real.exp_pos _))]
  have hpt := betaTransferSum_hyperbolic_gap_pointwise hβ hφ hrc hM hr₀_ge hstep1 n hx hxstar
  refine le_of_mul_le_mul_right ?_ (mul_pos hC_poly_pos (Real.exp_pos ((n : ℝ) * δ)))
  rw [show c * Real.exp ((n : ℝ) * δ) *
      Real.exp (∑ k ∈ Finset.range n, φ (((betaMap β)^[k]) xstar)) *
      (C_poly * Real.exp ((n : ℝ) * δ)) =
      Real.exp (-(V_var + 2 * D)) * ((1 + u ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp ((n : ℝ) * δ₀)) *
        Real.exp (∑ k ∈ Finset.range n, φ (((betaMap β)^[k]) xstar)) by
        rw [show Real.exp ((n : ℝ) * δ₀) = Real.exp ((n : ℝ) * δ) * Real.exp ((n : ℝ) * δ) by
          rw [← Real.exp_add]; congr 1; dsimp [δ]; ring]
        dsimp [c]; field_simp [hC_poly_pos.ne']]
  exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ge (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans <| hpt.trans <|
    mul_le_mul_of_nonneg_right hpoly (betaTransferSum_nonneg β φ n x)).trans_eq (by ring)

/-- Specialization of `betaTransferSum_hyperbolic_gap` to any $\alpha$-Hölder potential ($\alpha >
0$) on $[0, 1)$. -/
theorem betaTransferSum_hyperbolic_gap_of_holderOnWith {β : ℝ} (hβ : 1 < β) {C α : ℝ≥0}
    {φ : ℝ → ℝ} (hφ : HolderOnWith C α φ (Ico 0 1)) (hα : 0 < α) :
    ∃ δ > 0, ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x ∈ Ico (0 : ℝ) 1,
      c * Real.exp ((n : ℝ) * δ) *
        sSup ((fun y ↦ Real.exp (∑ k ∈ Finset.range n, φ (((betaMap β)^[k]) y))) '' Ico 0 1) ≤
      betaTransferSum β φ n x :=
  betaTransferSum_hyperbolic_gap hβ
    (hasSummableCylinderVariation_betaMap_of_holderOnWith hβ hφ hα)
    fun z hz ↦ (hφ.continuousOn hα z hz).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici z) (Iio_mem_nhds hz.2))
        fun _ ht ↦ ⟨hz.1.trans ht.1, ht.2⟩)

/-- Strict `limsup` hyperbolic potential gap $\theta_\varphi < e^{P_{\mathrm{vol}}}$ for any
continuous potential $\varphi$ on $[0, 1)$ with summable cylinder variation under `betaMap β`. -/
theorem limsup_sSup_exp_birkhoffSum_lt_limsup_integral_betaTransferSum
    {β : ℝ} (hβ : 1 < β) {φ : ℝ → ℝ}
    (hφ : HasSummableCylinderVariation (betaMap β) (betaBreakpoint β) φ)
    (hcont : ContinuousOn φ (Ico 0 1)) :
    Filter.limsup (fun n : ℕ ↦ (sSup ((fun y ↦ Real.exp (∑ k ∈ Finset.range n,
      φ (((betaMap β)^[k]) y))) '' Ico 0 1)) ^ ((n : ℝ)⁻¹)) Filter.atTop <
    Filter.limsup (fun n : ℕ ↦ (∫ x in Ico (0 : ℝ) 1,
      betaTransferSum β φ n x) ^ ((n : ℝ)⁻¹)) Filter.atTop := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  obtain ⟨δ, hδ, c, hc, N₀, hgap⟩ := betaTransferSum_hyperbolic_gap hβ hφ fun z hz ↦
    (hcont z hz).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ici z) (Iio_mem_nhds hz.2)) fun _ ht ↦ ⟨hz.1.trans ht.1, ht.2⟩)
  obtain ⟨M₀, hM₀⟩ := hφ.bddAbove; set M : ℝ := max M₀ 0
  have hM : ∀ z ∈ Ico (0 : ℝ) 1, |φ z| ≤ M := fun z hz ↦ (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  let a : ℕ → ℝ := fun n ↦
    sSup ((fun y ↦ Real.exp (∑ k ∈ Finset.range n, φ (((betaMap β)^[k]) y))) '' Ico 0 1)
  let b : ℕ → ℝ := fun n ↦ ∫ x in Ico (0 : ℝ) 1, betaTransferSum β φ n x
  have ha_bounds (n : ℕ) : Real.exp (-((n : ℝ) * M)) ≤ a n ∧ a n ≤ Real.exp ((n : ℝ) * M) := by
    have hM_up : ∀ t ∈ (fun y ↦ Real.exp (∑ k ∈ Finset.range n,
        φ (((betaMap β)^[k]) y))) '' Ico 0 1, t ≤ Real.exp ((n : ℝ) * M) := by
      rintro _ ⟨y, hy, rfl⟩; exact Real.exp_le_exp.mpr <| (Finset.sum_le_sum fun k _ ↦
        (le_abs_self _).trans (hM _ (((mapsTo_betaMap_Ico β).iterate k) hy))).trans (by simp)
    exact ⟨(Real.exp_le_exp.mpr <| (le_of_eq (by simp)).trans <| Finset.sum_le_sum fun k _ ↦
        neg_le_of_abs_le (hM _ (((mapsTo_betaMap_Ico β).iterate k) ⟨le_rfl, zero_lt_one⟩))).trans
        (le_csSup ⟨_, hM_up⟩ ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩),
      csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩⟩ hM_up⟩
  have ha_rpow (n : ℕ) (hn : 1 ≤ n) :
      Real.exp (-M) ≤ (a n) ^ ((n : ℝ)⁻¹) ∧ (a n) ^ ((n : ℝ)⁻¹) ≤ Real.exp M := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by simpa [← Real.exp_mul, show -((n : ℝ) * M) * (n : ℝ)⁻¹ = -M by field_simp [hn'.ne']]
        using Real.rpow_le_rpow (Real.exp_pos _).le (ha_bounds n).1 (inv_nonneg.mpr hn'.le),
      by simpa [← Real.exp_mul, show (n : ℝ) * M * (n : ℝ)⁻¹ = M by field_simp [hn'.ne']] using
        Real.rpow_le_rpow ((Real.exp_pos _).le.trans (ha_bounds n).1) (ha_bounds n).2
          (inv_nonneg.mpr hn'.le)⟩
  have hb_rpow_upper (n : ℕ) (hn : 1 ≤ n) :
      (b n) ^ ((n : ℝ)⁻¹) ≤ (Nat.ceil β : ℝ) * Real.exp M := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨mOf, gOf, _, _, hg_bd, hsum⟩ := exists_betaTransferSum_cylinder_decomp hβ0 φ n
    have hb_up : b n ≤ (Nat.ceil β : ℝ) ^ n * Real.exp ((n : ℝ) * M) := by
      simpa [b, Real.volume_real_Ico] using setIntegral_mono_on
        (integrableOn_betaTransferSum hβ0 hφ.bddAbove hcont n) (integrableOn_const (by simp))
        measurableSet_Ico fun x hx ↦ by
          rw [hsum x hx]; exact (Finset.sum_le_sum fun w _ ↦ by
            split_ifs with hlt
            · exact (hg_bd hM w x ⟨hx.1, hlt⟩).2
            · exact (Real.exp_pos _).le).trans (by simp [Finset.sum_const, Fintype.card_pi])
    have hle := Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ico fun _ _ ↦
      betaTransferSum_nonneg ..) hb_up (inv_nonneg.mpr hn'.le)
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hn'.ne', Real.rpow_one,
      ← Real.exp_mul, show (n : ℝ) * M * (n : ℝ)⁻¹ = M by field_simp [hn'.ne']] at hle
    exact hle
  obtain ⟨N₁, hN₁⟩ := ((show Tendsto (fun n : ℕ ↦ c ^ ((n : ℝ)⁻¹)) atTop (nhds 1) by
      simpa [Function.comp_def, Real.rpow_zero] using (Real.continuousAt_const_rpow hc.ne').tendsto
        |>.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).eventually
    (Ioi_mem_nhds (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hδ))))).exists_forall_of_atTop
  have hev_le : ∀ᶠ n : ℕ in atTop, Real.exp (δ / 2) * (a n) ^ ((n : ℝ)⁻¹) ≤ (b n) ^ ((n : ℝ)⁻¹) :=
    Filter.eventually_atTop.mpr ⟨max (max N₀ N₁) 1, fun n hn ↦ by
      have hn' : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ 1).trans hn
      have hint : c * Real.exp ((n : ℝ) * δ) * a n ≤ b n := by
        simpa [b, Real.volume_real_Ico] using setIntegral_mono_on (integrableOn_const (by simp))
          (integrableOn_betaTransferSum hβ0 hφ.bddAbove hcont n) measurableSet_Ico
          (hgap n ((le_max_left N₀ N₁).trans ((le_max_left _ 1).trans hn)))
      have ha_pos : 0 < a n := (Real.exp_pos _).trans_le (ha_bounds n).1
      have hrpow := Real.rpow_le_rpow (by positivity) hint (inv_nonneg.mpr hn'.le)
      rw [Real.mul_rpow (by positivity) ha_pos.le, Real.mul_rpow hc.le (Real.exp_pos _).le,
        ← Real.exp_mul, show (n : ℝ) * δ * (n : ℝ)⁻¹ = δ by field_simp [hn'.ne']] at hrpow
      exact (mul_le_mul_of_nonneg_right ((le_of_eq (by rw [← Real.exp_add]; congr 1; ring)).trans
        (mul_le_mul_of_nonneg_right (hN₁ n ((le_max_right N₀ N₁).trans
          ((le_max_left _ 1).trans hn))).le (Real.exp_pos _).le))
        (Real.rpow_nonneg ha_pos.le _)).trans hrpow⟩
  have hlim_pos : 0 < Filter.limsup (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop :=
    (Real.exp_pos _).trans_le (Filter.le_limsup_of_frequently_le
      ((Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (ha_rpow n hn).1⟩).frequently)
      ⟨Real.exp M, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (ha_rpow n hn).2⟩⟩)
  have hmul_le : Real.exp (δ / 2) * Filter.limsup (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop ≤
      Filter.limsup (fun n : ℕ ↦ (b n) ^ ((n : ℝ)⁻¹)) atTop :=
    le_of_forall_lt_imp_le_of_dense fun d hd ↦ Filter.le_limsup_of_frequently_le
      (((Filter.frequently_lt_of_lt_limsup
        (Filter.isCoboundedUnder_le_of_eventually_le atTop
          (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (ha_rpow n hn).1⟩))
        ((inv_mul_lt_iff₀ (Real.exp_pos _)).mpr hd)).and_eventually hev_le).mono
        fun _ ⟨h1, h2⟩ ↦ ((inv_mul_lt_iff₀ (Real.exp_pos _)).mp h1).le.trans h2)
      ⟨(Nat.ceil β : ℝ) * Real.exp M, Filter.eventually_atTop.mpr ⟨1, hb_rpow_upper⟩⟩
  nlinarith [Real.one_lt_exp_iff.mpr (half_pos hδ)]

end BetaHyperbolicGap

section ZeroPotentialAndParry

open Filter Function MeasureTheory Set

private lemma mem_betaBranch_div_iff {β x : ℝ} (hβ : 0 < β) (hx : x ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    (x + (k : ℝ)) / β ∈ betaBranch β k ↔ (x + (k : ℝ)) / β < 1 :=
  ⟨fun h ↦ (betaBranch_subset_Ico β k h).2, fun hlt ↦ (betaBranch_of_pos hβ k).symm ▸
    ⟨div_le_div_of_nonneg_right (by linarith [hx.1]) hβ.le,
      lt_min (div_lt_div_of_pos_right (by linarith [hx.2]) hβ) hlt⟩⟩
private lemma finsum_betaMap_preimage_eq_sum {β : ℝ} (hβ : 0 < β) (w : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) :
    ∑ᶠ y ∈ {y ∈ Ico (0 : ℝ) 1 | betaMap β y = x}, w y =
      ∑ k : Fin (Nat.ceil β), if (x + (k : ℝ)) / β < 1 then w ((x + (k : ℝ)) / β) else 0 := by
  let P : Fin (Nat.ceil β) → Set ℝ := fun k ↦ {y ∈ betaBranch β k.val | betaMap β y = x}
  have hunion : {y ∈ Ico (0 : ℝ) 1 | betaMap β y = x} = ⋃ k, P k := by
    ext y; simp only [P, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨hyI, hyx⟩ ↦ let ⟨k, hk⟩ := mem_iUnion.mp ((iUnion_fin_betaBranch hβ) ▸ hyI)
        ⟨k, hk, hyx⟩, fun ⟨k, hk, hyx⟩ ↦ ⟨betaBranch_subset_Ico β k.val hk, hyx⟩⟩
  rw [hunion, finsum_mem_iUnion (t := P) (fun _ _ hne ↦
      (pairwise_disjoint_betaBranch β (Fin.val_ne_of_ne hne)).mono (fun _ h ↦ h.1) (fun _ h ↦ h.1))
    (fun k ↦ (finite_preimage_iterate_betaMap hβ 1 x).subset
      fun _ hy ↦ ⟨betaBranch_subset_Ico β k.val hy.1, hy.2⟩), finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hlt
  · have hy0Br := (mem_betaBranch_div_iff hβ hx k.val).mpr hlt
    have hy0map : betaMap β ((x + (k : ℝ)) / β) = x := by
      rw [betaMap_eq_on_betaBranch β k.val hy0Br, mul_div_cancel₀ _ hβ.ne']; ring
    rw [show P k = {(x + (k : ℝ)) / β} by
      ext y; simp only [P, mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun hy ↦ (bijOn_betaMap_betaBranch hβ k.val).injOn hy.1 hy0Br (hy.2.trans hy0map.symm),
        fun hy ↦ hy ▸ ⟨hy0Br, hy0map⟩⟩, finsum_mem_singleton]
  · rw [show P k = ∅ by
      ext y; simp only [P, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hyBr hyx
      have hy_eq : (x + (k : ℝ)) / β = y := by
        rw [← hyx, betaMap_eq_on_betaBranch β k.val hyBr]; field_simp [hβ.ne']; ring
      exact hlt (hy_eq.symm ▸ (betaBranch_subset_Ico β k.val hyBr).2), finsum_mem_empty]
private lemma finsum_preimage_iterate_succ {β : ℝ} (hβ : 0 < β) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    ∑ᶠ y ∈ {y ∈ Ico (0 : ℝ) 1 | (betaMap β)^[n + 1] y = x}, f y =
      ∑ᶠ z ∈ {z ∈ Ico (0 : ℝ) 1 | betaMap β z = x},
        ∑ᶠ y ∈ {y ∈ Ico (0 : ℝ) 1 | (betaMap β)^[n] y = z}, f y := by
  let I := {z ∈ Ico (0 : ℝ) 1 | betaMap β z = x}
  let t : ℝ → Set ℝ := fun z ↦ {y ∈ Ico (0 : ℝ) 1 | (betaMap β)^[n] y = z}
  have hunion : {y ∈ Ico (0 : ℝ) 1 | (betaMap β)^[n + 1] y = x} = ⋃ z ∈ I, t z := by
    ext y; simp only [I, t, mem_ofPred_eq, mem_iUnion, exists_prop, iterate_succ_apply']
    exact ⟨fun ⟨hyI, hyx⟩ ↦ ⟨(betaMap β)^[n] y, ⟨((mapsTo_betaMap_Ico β).iterate n) hyI, hyx⟩,
        hyI, rfl⟩, fun ⟨_, ⟨_, hzx⟩, hyI, hyz⟩ ↦ ⟨hyI, hyz.symm ▸ hzx⟩⟩
  rw [hunion, finsum_mem_biUnion (I := I) (t := t)
    (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2))
    (by simpa [I] using finite_preimage_iterate_betaMap hβ 1 x)
    (fun z _ ↦ finite_preimage_iterate_betaMap hβ n z)]

/-- **Conformal Lebesgue integral identity**: integrating the one-step transfer sum over $[0, 1)$
multiplies the Lebesgue integral by $\beta$. -/
theorem setIntegral_betaTransferSum_one_weight {β : ℝ} (hβ : 0 < β) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Ico (0 : ℝ) 1) volume) :
    ∫ x in Ico (0 : ℝ) 1, (∑ᶠ y ∈ {y ∈ Ico (0 : ℝ) 1 | betaMap β y = x}, w y) =
      β * ∫ x in Ico (0 : ℝ) 1, w x := by
  have hcongr : EqOn (fun x ↦ ∑ᶠ y ∈ {y ∈ Ico (0 : ℝ) 1 | betaMap β y = x}, w y)
      (fun x ↦ ∑ k : Fin (Nat.ceil β),
        (betaBranch β k.val).indicator w ((x + (k : ℝ)) / β)) (Ico (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only; rw [finsum_betaMap_preimage_eq_sum hβ w hx]
    exact Finset.sum_congr rfl fun k _ ↦ by
      by_cases hlt : (x + (k : ℝ)) / β < 1 <;> simp [hlt, mem_betaBranch_div_iff hβ hx k.val]
  have hpiece (k : Fin (Nat.ceil β)) :
      ∫ x in Ico (0 : ℝ) 1, (betaBranch β k.val).indicator w ((x + (k : ℝ)) / β) =
        β * ∫ y in betaBranch β k.val, w y := by
    have hzero : ∀ x ∉ Ico (0 : ℝ) 1, (betaBranch β k.val).indicator w ((x + (k : ℝ)) / β) = 0 :=
      fun x hx ↦ indicator_of_notMem (fun hmem ↦ hx <| by
        rw [betaBranch_of_pos hβ] at hmem
        exact ⟨by linarith [(div_le_div_iff_of_pos_right hβ).mp hmem.1],
          by linarith [(div_lt_div_iff_of_pos_right hβ).mp (hmem.2.trans_le (min_le_left _ _))]⟩) w
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      integral_add_right_eq_self (fun u ↦ (betaBranch β k.val).indicator w (u / β)) (k : ℝ),
      Measure.integral_comp_div ((betaBranch β k.val).indicator w) β, abs_of_pos hβ,
      smul_eq_mul, integral_indicator ((betaBranch_of_pos hβ k.val).symm ▸ measurableSet_Ico)]
  rw [setIntegral_congr_fun measurableSet_Ico hcongr,
    integral_finsetSum (Finset.univ : Finset (Fin (Nat.ceil β))) fun k _ ↦
      ((((hw.mono_set (betaBranch_subset_Ico β k.val)).integrable_indicator
        ((betaBranch_of_pos hβ k.val).symm ▸ measurableSet_Ico)).comp_div hβ.ne').comp_add_right
        (k : ℝ)).integrableOn]
  simp_rw [hpiece, ← Finset.mul_sum]; congr 1
  rw [← integral_biUnion_finset (Finset.univ : Finset (Fin (Nat.ceil β)))
      (fun k _ ↦ (betaBranch_of_pos hβ k.val).symm ▸ measurableSet_Ico)
      (fun _ _ _ _ hne ↦ pairwise_disjoint_betaBranch β (Fin.val_ne_of_ne hne))
      (fun k _ ↦ hw.mono_set (betaBranch_subset_Ico β k.val))]
  congr 2; simpa [Set.iUnion_coe_set] using iUnion_fin_betaBranch hβ

/-- Exact Lebesgue integral of the zero-potential transfer sum: $\int_0^1 \mathcal{L}_0^n 1 =
\beta^n$. -/
theorem setIntegral_betaTransferSum_zero {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    ∫ x in Ico (0 : ℝ) 1, betaTransferSum β 0 n x = β ^ n := by
  induction n with
  | zero =>
    rw [setIntegral_congr_fun measurableSet_Ico fun _ hx ↦ betaTransferSum_zero_of_mem_Ico β 0 hx]
    simp [Real.volume_real_Ico]
  | succ n ih =>
    have hstep (x : ℝ) : betaTransferSum β 0 (n + 1) x =
        ∑ᶠ z ∈ {z ∈ Ico (0 : ℝ) 1 | betaMap β z = x}, betaTransferSum β 0 n z := by
      simp only [betaTransferSum_def, Pi.zero_apply, Finset.sum_const_zero, Real.exp_zero]
      exact finsum_preimage_iterate_succ hβ (fun _ ↦ 1) n x
    simp_rw [hstep]
    rw [setIntegral_betaTransferSum_one_weight hβ (integrableOn_betaTransferSum hβ (φ := 0)
      ⟨(0 : ℝ), by rintro _ ⟨_, _, rfl⟩; change |(0 : ℝ)| ≤ 0; simp⟩ continuousOn_const n),
      ih, pow_succ']

/-- **Two-sided Parry bounds for zero potential**: for $\beta > 1$, $\mathcal{L}_0^n 1(x)$ is
uniformly comparable to $\beta^n$ across all $x \in [0, 1)$ and $n \in \mathbb{N}$. -/
theorem exists_bounds_betaTransferSum_zero {β : ℝ} (hβ : 1 < β) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, ∀ x ∈ Ico (0 : ℝ) 1,
      c₁ * β ^ n ≤ betaTransferSum β 0 n x ∧ betaTransferSum β 0 n x ≤ c₂ * β ^ n := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ; have hsub : 0 < β - 1 := sub_pos.mpr hβ
  have hparry (n : ℕ) : ∀ x ∈ Ico (0 : ℝ) 1,
      ∑ᶠ y ∈ {y ∈ Ico (0 : ℝ) 1 | (betaMap β)^[n] y = x}, parryDensity β y =
        β ^ n * parryDensity β x := by
    induction n with
    | zero =>
      intro x hx; rw [show {y ∈ Ico (0 : ℝ) 1 | (betaMap β)^[0] y = x} = {x} by
        ext y; simp only [iterate_zero, id_eq, mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hx, h⟩⟩, finsum_mem_singleton, pow_zero, one_mul]
    | succ n ih =>
      intro x hx
      rw [finsum_preimage_iterate_succ hβ0 (parryDensity β) n x,
        finsum_mem_congr rfl (fun z (hz : z ∈ {z ∈ Ico (0 : ℝ) 1 | betaMap β z = x}) ↦ ih z hz.1),
        finsum_betaMap_preimage_eq_sum hβ0 _ hx, show ∑ k : Fin (Nat.ceil β),
          (if (x + (k : ℝ)) / β < 1 then β ^ n * parryDensity β ((x + (k : ℝ)) / β) else 0) =
          β ^ (n + 1) * ∑ k : Fin (Nat.ceil β),
            (if (x + (k : ℝ)) / β < 1 then (1 / β) * parryDensity β ((x + (k : ℝ)) / β) else 0) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs
          · rw [pow_succ]; field_simp [hβ0.ne']
          · simp,
        perronFrobenius_parryDensity hβ hx]
  set m : ℝ := (β - 1) / β; set M : ℝ := β / (β - 1)
  have hm : 0 < m := div_pos hsub hβ0; have hM : 0 < M := div_pos hβ0 hsub
  refine ⟨m / M, M / m, div_pos hm hM, fun n x hx ↦ ?_⟩
  have hfin := finite_preimage_iterate_betaMap hβ0 n x
  have hcmp : m * betaTransferSum β 0 n x ≤ β ^ n * parryDensity β x ∧
      β ^ n * parryDensity β x ≤ M * betaTransferSum β 0 n x := by
    rw [← hparry n x hx, betaTransferSum_def, finsum_mem_eq_finite_toFinset_sum _ hfin,
      finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun _ hy ↦ by
        simpa using le_parryDensity_of_mem_Ico hβ (hfin.mem_toFinset.mp hy).1,
      Finset.sum_le_sum fun _ hy ↦ by simpa using parryDensity_le hβ (hfin.mem_toFinset.mp hy).1.1⟩
  exact ⟨by rw [div_mul_eq_mul_div, div_le_iff₀ hM]
            nlinarith [mul_le_mul_of_nonneg_left (le_parryDensity_of_mem_Ico hβ hx)
              (pow_nonneg hβ0.le n)],
         by rw [div_mul_eq_mul_div, le_div_iff₀ hm]
            nlinarith [mul_le_mul_of_nonneg_left (parryDensity_le hβ hx.1)
              (pow_nonneg hβ0.le n)]⟩

/-- Exact `limsup` volume pressure for zero potential:
$\limsup_{n \to \infty} (\int_0^1 \mathcal{L}_0^n 1)^{1/n} = \beta$. -/
theorem limsup_integral_betaTransferSum_zero {β : ℝ} (hβ : 1 < β) :
    Filter.limsup (fun n : ℕ ↦ (∫ x in Ico (0 : ℝ) 1,
      betaTransferSum β 0 n x) ^ ((n : ℝ)⁻¹)) Filter.atTop = β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hev : (fun _ : ℕ ↦ β) =ᶠ[atTop] fun n : ℕ ↦
      (∫ x in Ico (0 : ℝ) 1, betaTransferSum β 0 n x) ^ ((n : ℝ)⁻¹) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      dsimp only; rw [setIntegral_betaTransferSum_zero hβ0 n, ← Real.rpow_natCast,
        ← Real.rpow_mul hβ0.le, mul_inv_cancel₀ hn'.ne', Real.rpow_one]⟩
  exact (tendsto_const_nhds.congr' hev).limsup_eq

end ZeroPotentialAndParry

section DiscontinuityLocusAndWitnesses

open Filter Function MeasureTheory Set

/-- **Discontinuity locus of finite transfer sums**: if $\varphi$ is continuous on $[0, 1)$, then
`betaTransferSum β φ n` is continuous within $[0, 1)$ at every $x \in [0, 1)$ outside
$\{b_k : 1 \le k \le n\}$. -/
theorem continuousWithinAt_betaTransferSum_Ico {β : ℝ} (hβ : 0 < β) {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Ico 0 1)) (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (havoid : ∀ k, 1 ≤ k → k ≤ n → x ≠ upperBetaOrbit β k) :
    ContinuousWithinAt (betaTransferSum β φ n) (Ico (0 : ℝ) 1) x := by
  obtain ⟨mOf, gOf, hm, hg_cont, _, hsum⟩ := exists_betaTransferSum_cylinder_decomp hβ φ n
  refine ContinuousWithinAt.congr (f := fun t ↦ ∑ w : Fin n → Fin (Nat.ceil β),
      if t < upperBetaOrbit β (mOf w) then gOf w t else 0)
    (tendsto_finsetSum Finset.univ fun w _ ↦ ?_) (fun t ht ↦ hsum t ht) (hsum x hx)
  have hne : x ≠ upperBetaOrbit β (mOf w) := (Nat.eq_zero_or_pos (mOf w)).elim
    (fun h0 ↦ by rw [h0, upperBetaOrbit_zero]; exact hx.2.ne) (fun hp ↦ havoid _ hp (hm w))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ((hg_cont hcont w x ⟨hx.1, hlt⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ico (0 : ℝ) 1) (Iio_mem_nhds hlt)) fun _ ht ↦ ⟨ht.1.1, ht.2⟩)
      ).congr_of_eventuallyEq (Filter.eventually_of_mem
      (inter_mem_nhdsWithin (Ico (0 : ℝ) 1) (Iio_mem_nhds hlt))
      fun _ ht ↦ by simp [mem_Iio.mp ht.2]) (by simp [hlt])
  · exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (inter_mem_nhdsWithin (Ico (0 : ℝ) 1) (Ioi_mem_nhds hgt))
        fun _ ht ↦ by simp [not_lt.mpr (mem_Ioi.mp ht.2).le]) (by simp [not_lt.mpr hgt.le])

/-- Interior `ContinuousAt` version of `continuousWithinAt_betaTransferSum_Ico` on $(0, 1)$. -/
theorem continuousAt_betaTransferSum {β : ℝ} (hβ : 0 < β) {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Ico 0 1)) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (havoid : ∀ k, 1 ≤ k → k ≤ n → x ≠ upperBetaOrbit β k) :
    ContinuousAt (betaTransferSum β φ n) x :=
  (continuousWithinAt_betaTransferSum_Ico hβ hcont n ⟨hx.1.le, hx.2⟩ havoid).continuousAt
    (Ico_mem_nhds hx.1 hx.2)

/-- **Discontinuity locus of uniform eigenfunction limits**: any uniform limit on $[0, 1)$ of
$\lambda^{-n} \mathcal{L}_\varphi^n 1$ is continuous within $[0, 1)$ at every $x \in [0, 1)$
outside $\{b_k : k \ge 1\}$. -/
theorem continuousWithinAt_of_tendstoUniformlyOn_betaTransferSum {β : ℝ} (hβ : 0 < β)
    {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Ico 0 1)) {lam : ℝ} {h : ℝ → ℝ}
    (hunif : TendstoUniformlyOn (fun n x ↦ lam⁻¹ ^ n * betaTransferSum β φ n x) h atTop (Ico 0 1))
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (havoid : ∀ k ≥ 1, x ≠ upperBetaOrbit β k) :
    ContinuousWithinAt h (Ico (0 : ℝ) 1) x := by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 3) (by positivity)).exists
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
    ((continuousWithinAt_const (b := lam⁻¹ ^ N)).mul (continuousWithinAt_betaTransferSum_Ico hβ
      hcont N hx fun k hk _ ↦ havoid k hk)) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun y hy hd ↦ ?_⟩
  have h1 := hN y hy; have h2 := hball hy hd; dsimp only [Pi.mul_apply] at h2
  have h3 : dist (lam⁻¹ ^ N * betaTransferSum β φ N x) (h x) < ε / 3 :=
    dist_comm (h x) _ ▸ hN x hx
  linarith [dist_triangle (h y) (lam⁻¹ ^ N * betaTransferSum β φ N y) (h x),
    dist_triangle (lam⁻¹ ^ N * betaTransferSum β φ N y)
      (lam⁻¹ ^ N * betaTransferSum β φ N x) (h x)]

/-- Interior `ContinuousAt` version of `continuousWithinAt_of_tendstoUniformlyOn_betaTransferSum`
on $(0, 1)$. -/
theorem continuousAt_of_tendstoUniformlyOn_betaTransferSum {β : ℝ} (hβ : 0 < β)
    {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Ico 0 1)) {lam : ℝ} {h : ℝ → ℝ}
    (hunif : TendstoUniformlyOn (fun n x ↦ lam⁻¹ ^ n * betaTransferSum β φ n x) h atTop (Ico 0 1))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (havoid : ∀ k ≥ 1, x ≠ upperBetaOrbit β k) :
    ContinuousAt h x :=
  (continuousWithinAt_of_tendstoUniformlyOn_betaTransferSum hβ hcont hunif
    ⟨hx.1.le, hx.2⟩ havoid).continuousAt (Ico_mem_nhds hx.1 hx.2)

/-- Sharpness witness: `betaTransferSum β φ n` is discontinuous from the left at $0$. -/
theorem not_continuousAt_betaTransferSum_zero {β : ℝ} (hβ : 0 < β) (φ : ℝ → ℝ) (n : ℕ) :
    ¬ ContinuousAt (betaTransferSum β φ n) 0 := by
  have hiter0 : (betaMap β)^[n] 0 = 0 := by
    induction n with | zero => rfl | succ _ ih => rw [iterate_succ_apply', ih, betaMap_zero]
  intro hc
  have h0_pos : 0 < betaTransferSum β φ n 0 := by
    have hfin := finite_preimage_iterate_betaMap hβ n 0
    rw [betaTransferSum_def, finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact (Real.exp_pos _).trans_le (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le)
      (hfin.mem_toFinset.mpr ⟨⟨le_rfl, zero_lt_one⟩, hiter0⟩))
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (betaTransferSum β φ n 0) h0_pos
  have hneg := hball (x := -(δ / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; linarith)
  rw [betaTransferSum_eq_zero_of_notMem_Ico φ n (fun h ↦ by linarith [h.1]),
    Real.dist_eq, zero_sub, abs_neg, abs_of_pos h0_pos] at hneg
  exact lt_irrefl _ hneg

/-- Explicit non-vacuity witness at $\beta = 2$ with potential $\varphi = \mathrm{id}$. -/
theorem betaTransferSum_two_witness (n : ℕ) :
    (∃ δ > 0, ∃ c > 0, ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ x ∈ Ico (0 : ℝ) 1,
      c * Real.exp ((m : ℝ) * δ) *
        sSup ((fun y ↦ Real.exp (∑ k ∈ Finset.range m, ((betaMap 2)^[k]) y)) '' Ico 0 1) ≤
      betaTransferSum 2 id m x) ∧
    (Filter.limsup (fun m : ℕ ↦ (sSup ((fun y ↦ Real.exp (∑ k ∈ Finset.range m,
      ((betaMap 2)^[k]) y)) '' Ico 0 1)) ^ ((m : ℝ)⁻¹)) Filter.atTop <
      Filter.limsup (fun m : ℕ ↦ (∫ x in Ico (0 : ℝ) 1,
        betaTransferSum 2 id m x) ^ ((m : ℝ)⁻¹)) Filter.atTop) ∧
    (Filter.limsup (fun m : ℕ ↦ (∫ x in Ico (0 : ℝ) 1,
      betaTransferSum 2 0 m x) ^ ((m : ℝ)⁻¹)) Filter.atTop = 2) ∧
    ContinuousAt (betaTransferSum 2 id n) (1 / 2) := by
  have hβ : (1 : ℝ) < 2 := by norm_num
  have hhold : HolderOnWith 1 1 (id : ℝ → ℝ) (Ico 0 1) := fun _ _ _ _ ↦ by simp
  refine ⟨?_, ?_, limsup_integral_betaTransferSum_zero hβ,
    continuousAt_betaTransferSum (by norm_num) continuousOn_id n (by norm_num) fun k _ _ ↦ by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, upperBetaOrbit_natCast (by norm_num)]; norm_num⟩
  · simpa only [id_eq] using betaTransferSum_hyperbolic_gap_of_holderOnWith hβ hhold zero_lt_one
  · simpa only [id_eq] using limsup_sSup_exp_birkhoffSum_lt_limsup_integral_betaTransferSum hβ
      (hasSummableCylinderVariation_betaMap_of_holderOnWith hβ hhold zero_lt_one) continuousOn_id

/-- Explicit non-vacuity witness at the golden ratio $\beta = (1 + \sqrt{5}) / 2$ with potential
$\varphi = \mathrm{id}$. -/
theorem betaTransferSum_goldenRatio_witness (n : ℕ) :
    let β : ℝ := (1 + Real.sqrt 5) / 2
    1 < β ∧
    (∃ δ > 0, ∃ c > 0, ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ x ∈ Ico (0 : ℝ) 1,
      c * Real.exp ((m : ℝ) * δ) *
        sSup ((fun y ↦ Real.exp (∑ k ∈ Finset.range m, ((betaMap β)^[k]) y)) '' Ico 0 1) ≤
      betaTransferSum β id m x) ∧
    (Filter.limsup (fun m : ℕ ↦ (sSup ((fun y ↦ Real.exp (∑ k ∈ Finset.range m,
      ((betaMap β)^[k]) y)) '' Ico 0 1)) ^ ((m : ℝ)⁻¹)) Filter.atTop <
      Filter.limsup (fun m : ℕ ↦ (∫ x in Ico (0 : ℝ) 1,
        betaTransferSum β id m x) ^ ((m : ℝ)⁻¹)) Filter.atTop) ∧
    (Filter.limsup (fun m : ℕ ↦ (∫ x in Ico (0 : ℝ) 1,
      betaTransferSum β 0 m x) ^ ((m : ℝ)⁻¹)) Filter.atTop = β) ∧
    ContinuousAt (betaTransferSum β id n) (1 / 2) := by
  dsimp only; set β : ℝ := (1 + Real.sqrt 5) / 2; have hβ : 1 < β := isBetaNumber_goldenRatio.1
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt2 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hsqrt_lt3 : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have horb (k : ℕ) : upperBetaOrbit β k = 1 ∨ upperBetaOrbit β k = β - 1 := by
    have hceil1 : Nat.ceil β = 2 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num; exact ⟨hβ, by dsimp [β]; linarith⟩
    induction k with
    | zero => exact Or.inl rfl
    | succ _ ih =>
      rw [upperBetaOrbit_succ]; rcases ih with h | h <;> rw [h]
      · exact Or.inr (by simp [upperBetaMap_apply, hceil1])
      · exact Or.inl (by
          rw [upperBetaMap_apply, show β * (β - 1) = 1 by dsimp [β]; nlinarith]; norm_num)
  have hhold : HolderOnWith 1 1 (id : ℝ → ℝ) (Ico 0 1) := fun _ _ _ _ ↦ by simp
  refine ⟨hβ, ?_, ?_, limsup_integral_betaTransferSum_zero hβ,
    continuousAt_betaTransferSum (zero_lt_one.trans hβ) continuousOn_id n (by norm_num)
      fun k _ _ hEq ↦ by
        rcases horb k with h | h <;> (rw [h] at hEq; try dsimp [β] at hEq) <;> linarith⟩
  · simpa only [id_eq] using betaTransferSum_hyperbolic_gap_of_holderOnWith hβ hhold zero_lt_one
  · simpa only [id_eq] using limsup_sSup_exp_birkhoffSum_lt_limsup_integral_betaTransferSum hβ
      (hasSummableCylinderVariation_betaMap_of_holderOnWith hβ hhold zero_lt_one) continuousOn_id

end DiscontinuityLocusAndWitnesses

end Dynamics
