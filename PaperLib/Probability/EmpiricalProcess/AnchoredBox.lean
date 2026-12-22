module

public import PaperLib.NumberTheory.BracketingCover.Basic
public import PaperLib.Probability.EmpiricalProcess.Shattering
public import PaperLib.Probability.EmpiricalProcess.UniformCubeDiscrepancy
public import Mathlib.Combinatorics.SetFamily.Shatter

import PaperLib.Combinatorics.SetFamily.HausslerPacking
import PaperLib.Probability.EmpiricalProcess.Chaining
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# VC Dimension of Anchored Boxes and Dimension-Optimal Star Discrepancy

Exact Vapnik–Chervonenkis dimension $d$ for the family $\mathcal{C}_d = \{[0, x) : x \in
[0, 1]^d\}$ of anchored boxes in $[0, 1]^d$, symmetric-difference stability and coordinatewise
volume lower bounds for anchored boxes, and the dimension-optimal $O(\sqrt{d N})$ expected
$L_\infty$ star discrepancy bound eliminating the $\sqrt{\log d}$ factor via Haussler's packing
lemma and Dudley's dyadic chaining.

## Main declarations

- `ProbabilityTheory.hasVCDimLe_anchoredBoxes`,
  `ProbabilityTheory.vcDim_tupleTrace_anchoredBoxes_le`,
  `ProbabilityTheory.shattersSet_anchoredBoxes_basis`,
  `ProbabilityTheory.not_hasVCDimLe_anchoredBoxes_pred`: exact VC dimension $d$ of anchored boxes
  $\mathcal{C}_d$ across all $d \in \mathbb{N}$ and finite-trace VC bound.
- `ProbabilityTheory.anchoredBox_inter`,
  `ProbabilityTheory.min_mem_closedUnitCube`,
  `ProbabilityTheory.mul_volume_real_symmDiff_anchoredBox_le_of_trace_eq`,
  `ProbabilityTheory.sum_abs_sub_mul_pow_le_volume_real_symmDiff_anchoredBox`: intersection
  closure, trace-agreement symmetric-difference stability
  $N \lambda([0, x) \triangle [0, y)) \le 4 D_N^*(P)$, and coordinatewise lower bound
  $r^{d-1} \sum_i |x_i - y_i| \le \lambda([0, x) \triangle [0, y))$.
- `ProbabilityTheory.exists_integral_pi_linfStarDiscrepancy_le_sqrt_mul_dim`,
  `ProbabilityTheory.exists_integral_linfStarDiscrepancy_le_sqrt_mul_dim`: universal constant
  $C > 0$ such that $\mathbb{E}[D_N^*] \le C\sqrt{d N}$ for all $d, N \in \mathbb{N}$ under
  both finite product and infinite sequence uniform cube measures.
- `ProbabilityTheory.shattersSet_anchoredBoxes_basis_two`,
  `ProbabilityTheory.not_shattersSet_anchoredBoxes_two_three_pts`,
  `ProbabilityTheory.exists_anchoredBox_symmDiff_equality_witness`,
  `ProbabilityTheory.exists_anchoredBox_symmDiff_fail_without_trace_eq`,
  `ProbabilityTheory.exists_anchoredBox_symmDiff_coord_fail_without_lower`: concrete positive,
  sharpness, and hypothesis-necessity witnesses.

## References

* Josef Dick, *Optimal Polynomial Tractability Exponents for the Inverse Star Discrepancy*,
  arXiv:2607.23571 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory NumberTheory.Discrepancy Set
open NumberTheory.BracketingCover hiding IsBracketingCover bracketingNumber
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. VC Dimension of Anchored Boxes -/

section VCDimension

/-- Anchored boxes $\mathcal{C}_d = \{[0, x) : x \in [0, 1]^d\}$ have Vapnik–Chervonenkis
dimension at most $d$ for every $d \in \mathbb{N}$ (including $d = 0$). -/
theorem hasVCDimLe_anchoredBoxes (d : ℕ) : HasVCDimLe (anchoredBoxes d) d := by
  classical
  intro S hS hshat
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hnonneg : ∀ p ∈ S, ∀ i : Fin d, 0 ≤ p i := by
    intro p hp i
    obtain ⟨B, hB, hSB⟩ := (shattersSet_iff.mp hshat)
      (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hp))
    obtain ⟨y, _, rfl⟩ := mem_anchoredBoxes_iff.mp hB
    have hpB : p ∈ anchoredBox y := (hSB.symm ▸ Set.mem_singleton p).2
    exact (mem_anchoredBox_iff.mp hpB i).1
  have hmax : ∀ i : Fin d, ∃ q ∈ S, ∀ z ∈ S, z i ≤ q i := fun i ↦
    Finset.exists_max_image S (fun z : Fin d → ℝ ↦ z i) hSne
  choose q hqS hqmax using hmax
  let M : Finset (Fin d → ℝ) := Finset.univ.image q
  have hMS : M ⊆ S := Finset.image_subset_iff.mpr fun i _ ↦ hqS i
  have hMcard : M.card ≤ d :=
    Finset.card_image_le.trans (by simp)
  have hdiff : (S \ M).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hSM : S ⊆ M := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := (Finset.card_le_card hSM).trans hMcard
    omega
  obtain ⟨p, hp⟩ := hdiff
  rw [Finset.mem_sdiff] at hp
  obtain ⟨hpS, hpM⟩ := hp
  obtain ⟨B, hB, hMB⟩ := (shattersSet_iff.mp hshat) (Finset.coe_subset.mpr hMS)
  obtain ⟨x, _, rfl⟩ := mem_anchoredBoxes_iff.mp hB
  have hp_in_B : p ∈ anchoredBox x := by
    rw [mem_anchoredBox_iff]
    intro i
    have hqiM : q i ∈ (M : Set (Fin d → ℝ)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem q (Finset.mem_univ i))
    have hqiB : q i ∈ anchoredBox x := (hMB.symm ▸ hqiM).2
    exact ⟨hnonneg p hpS i, (hqmax i p hpS).trans_lt (mem_anchoredBox_iff.mp hqiB i).2⟩
  have hpM' : p ∈ (M : Set (Fin d → ℝ)) := hMB ▸ ⟨Finset.mem_coe.mpr hpS, hp_in_B⟩
  exact hpM (Finset.mem_coe.mp hpM')

private lemma shatters_tupleTrace_imp {α κ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq α]
    {𝒞 : Set (Set α)} {x : κ → α} {I : Finset κ} (hshat : (tupleTrace 𝒞 x).Shatters I) :
    Set.InjOn x (I : Set κ) ∧ ShattersSet 𝒞 ((I.image x : Finset α) : Set α) := by
  have hinj : Set.InjOn x (I : Set κ) := fun i hi j hj hxeq ↦ by
    by_contra hij
    obtain ⟨A, hA, hIA⟩ := hshat (Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hi))
    obtain ⟨C, _, hC⟩ := mem_tupleTrace_iff.mp hA
    have hiA : i ∈ A := (Finset.mem_inter.mp (hIA.symm ▸ Finset.mem_singleton_self i)).2
    have hjI : j ∈ I ∩ A := Finset.mem_inter.mpr
      ⟨Finset.mem_coe.mp hj, (hC j).mpr (hxeq ▸ (hC i).mp hiA)⟩
    rw [hIA, Finset.mem_singleton] at hjI
    exact hij hjI.symm
  refine ⟨hinj, fun T hT ↦ ?_⟩
  let S : Finset α := I.image x
  let J : Finset κ := let _ := Classical.propDecidable; I.filter fun k ↦ x k ∈ T
  obtain ⟨A, hA, hIA⟩ := hshat (by
    let _ := Classical.propDecidable; exact Finset.filter_subset (fun k ↦ x k ∈ T) I : J ⊆ I)
  obtain ⟨C, hC, hCiff⟩ := mem_tupleTrace_iff.mp hA
  refine ⟨C, hC, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hyS, hyC⟩
    obtain ⟨k, hkI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hyS)
    have hkIA : k ∈ I ∩ A := Finset.mem_inter.mpr ⟨hkI, (hCiff k).mpr hyC⟩
    rw [hIA] at hkIA
    let _ := Classical.propDecidable
    exact (@Finset.mem_filter _ (fun k ↦ x k ∈ T) _ I k).mp hkIA |>.2
  · intro y hyT
    obtain ⟨k, hkI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hT hyT))
    have hkJ : k ∈ J := by
      let _ := Classical.propDecidable
      exact (@Finset.mem_filter _ (fun k ↦ x k ∈ T) _ I k).mpr ⟨hkI, hyT⟩
    rw [← hIA] at hkJ
    exact ⟨hT hyT, (hCiff k).mp (Finset.mem_inter.mp hkJ).2⟩

/-- Every finite sample trace of `anchoredBoxes d` has combinatorial VC dimension at most `d`. -/
theorem vcDim_tupleTrace_anchoredBoxes_le (d : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x : κ → Fin d → ℝ) : (tupleTrace (anchoredBoxes d) x).vcDim ≤ d := by
  classical
  rw [Finset.vcDim]
  refine Finset.sup_le fun I hI ↦ ?_
  by_contra! hgt
  obtain ⟨hinj, hshat⟩ := shatters_tupleTrace_imp (Finset.mem_shatterer.mp hI)
  have hcard : (I.image x).card = I.card := Finset.card_image_of_injOn hinj
  exact hasVCDimLe_iff_forall_card_gt.mp (hasVCDimLe_anchoredBoxes d)
    (I.image x) (hcard.symm ▸ hgt) hshat

/-- Anchored boxes $\mathcal{C}_d$ shatter the $d$-element coordinate basis subset
$\{\frac{1}{2} e_k : k \in \mathrm{Fin}\,d\}$. -/
theorem shattersSet_anchoredBoxes_basis (d : ℕ) :
    ShattersSet (anchoredBoxes d)
      ((Finset.univ.image (fun k : Fin d ↦ Pi.single k (1 / 2 : ℝ)) :
        Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
  classical
  let S : Finset (Fin d → ℝ) := Finset.univ.image fun k : Fin d ↦ Pi.single k (1 / 2 : ℝ)
  intro T hT
  let x : Fin d → ℝ := fun i ↦ if Pi.single i (1 / 2 : ℝ) ∈ T then 1 else 1 / 4
  have hx : x ∈ closedUnitCube d := mem_closedUnitCube_iff.mpr fun i ↦ by
    dsimp only [x]; split_ifs <;> norm_num
  refine ⟨anchoredBox x, ⟨x, hx, rfl⟩, Subset.antisymm ?_ ?_⟩
  · rintro z ⟨hzS, hzB⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hzS)
    have hzk : (Pi.single k (1 / 2 : ℝ) : Fin d → ℝ) k < x k := (mem_anchoredBox_iff.mp hzB k).2
    rw [Pi.single_eq_same] at hzk
    dsimp only [x] at hzk
    split_ifs at hzk with hkT
    · exact hkT
    · linarith
  · intro z hzT
    refine ⟨hT hzT, ?_⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hT hzT))
    rw [mem_anchoredBox_iff]
    intro i
    by_cases hik : i = k
    · subst hik
      rw [Pi.single_eq_same]
      have hx_eq : x i = 1 := by simp only [x, hzT, ↓reduceIte]
      rw [hx_eq]
      norm_num
    · rw [Pi.single_eq_of_ne hik]
      dsimp only [x]
      split_ifs <;> norm_num

/-- For $d \ge 1$, anchored boxes $\mathcal{C}_d$ shatter a $d$-element set and therefore do not
have VC dimension at most $d - 1$. -/
theorem not_hasVCDimLe_anchoredBoxes_pred {d : ℕ} (hd : 1 ≤ d) :
    ¬ HasVCDimLe (anchoredBoxes d) (d - 1) := by
  classical
  let f : Fin d → Fin d → ℝ := fun k ↦ Pi.single k (1 / 2 : ℝ)
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by
    by_contra hne
    have hk := congrFun h k₁
    simp only [f, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hk
    norm_num at hk
  let S : Finset (Fin d → ℝ) := Finset.univ.image f
  have hScard : S.card = d - 1 + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    omega
  intro hvc
  exact hvc S hScard (shattersSet_anchoredBoxes_basis d)

end VCDimension

/-! ### 2. Symmetric-Difference Stability and Coordinate Lower Bounds -/

section SymmDiffStability

/-- Intersection of two anchored boxes is the anchored box of the coordinatewise minimum. -/
theorem anchoredBox_inter {d : ℕ} (x y : Fin d → ℝ) :
    anchoredBox x ∩ anchoredBox y = anchoredBox (fun i ↦ min (x i) (y i)) := by
  ext z
  simp only [Set.mem_inter_iff, mem_anchoredBox_iff, lt_min_iff]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨(h1 i).1, (h1 i).2, (h2 i).2⟩,
    fun h ↦ ⟨fun i ↦ ⟨(h i).1, (h i).2.1⟩, fun i ↦ ⟨(h i).1, (h i).2.2⟩⟩⟩

/-- Coordinatewise minimum preserves membership in the closed unit cube $[0, 1]^d$. -/
theorem min_mem_closedUnitCube {d : ℕ} {x y : Fin d → ℝ}
    (hx : x ∈ closedUnitCube d) (hy : y ∈ closedUnitCube d) :
    (fun i ↦ min (x i) (y i)) ∈ closedUnitCube d := by
  rw [mem_closedUnitCube_iff] at hx hy ⊢
  exact fun i ↦ ⟨le_min (hx i).1 (hy i).1, (min_le_left _ _).trans (hx i).2⟩

/-- If two anchored boxes $[0, x)$ and $[0, y)$ in $[0, 1]^d$ agree on all sample points of $P$,
then $N \lambda([0, x) \triangle [0, y)) \le 4 D_N^*(P)$. -/
theorem mul_volume_real_symmDiff_anchoredBox_le_of_trace_eq {d N : ℕ}
    {P : Fin N → Fin d → ℝ} {x y : Fin d → ℝ}
    (hx : x ∈ closedUnitCube d) (hy : y ∈ closedUnitCube d)
    (htr : ∀ k : Fin N, P k ∈ anchoredBox x ↔ P k ∈ anchoredBox y) :
    (N : ℝ) * volume.real (symmDiff (anchoredBox x) (anchoredBox y)) ≤
      4 * linfStarDiscrepancy P := by
  let A : Set (Fin d → ℝ) := anchoredBox x
  let B : Set (Fin d → ℝ) := anchoredBox y
  let m : Fin d → ℝ := fun i ↦ min (x i) (y i)
  have hm : m ∈ closedUnitCube d := min_mem_closedUnitCube hx hy
  have hAB : A ∩ B = anchoredBox m := anchoredBox_inter x y
  have hA_fin : volume A ≠ ⊤ :=
    volume_ne_top_of_subset_closedUnitCube (anchoredBox_subset_closedUnitCube hx)
  have hB_fin : volume B ≠ ⊤ :=
    volume_ne_top_of_subset_closedUnitCube (anchoredBox_subset_closedUnitCube hy)
  have hAB_meas : MeasurableSet (A ∩ B) :=
    (measurableSet_anchoredBox x).inter (measurableSet_anchoredBox y)
  have hvol_symm : volume.real (symmDiff A B) =
      (volume.real A - volume.real (A ∩ B)) + (volume.real B - volume.real (A ∩ B)) := by
    rw [symmDiff_def]
    have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
    have h_diff1 : volume.real (A \ B) = volume.real A - volume.real (A ∩ B) := by
      rw [← Set.sdiff_inter_self_eq_sdiff, Set.inter_comm B A,
        measureReal_sdiff Set.inter_subset_left hAB_meas hA_fin]
    have h_diff2 : volume.real (B \ A) = volume.real B - volume.real (A ∩ B) := by
      rw [← Set.sdiff_inter_self_eq_sdiff,
        measureReal_sdiff Set.inter_subset_right hAB_meas hB_fin]
    rw [measureReal_union hdisj ((measurableSet_anchoredBox y).diff (measurableSet_anchoredBox x))
      (ne_top_of_le_ne_top hA_fin (measure_mono Set.sdiff_subset))
      (ne_top_of_le_ne_top hB_fin (measure_mono Set.sdiff_subset)),
      h_diff1, h_diff2]
  have hcntA : pointCount P A = pointCount P (A ∩ B) := by
    classical
    rw [pointCount_eq_card_filter, pointCount_eq_card_filter]
    congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff]
    exact ⟨fun hk ↦ ⟨hk, (htr k).mp hk⟩, fun hk ↦ hk.1⟩
  have hcntB : pointCount P B = pointCount P (A ∩ B) := by
    classical
    rw [pointCount_eq_card_filter, pointCount_eq_card_filter]
    congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff]
    exact ⟨fun hk ↦ ⟨(htr k).mpr hk, hk⟩, fun hk ↦ hk.2⟩
  have hdiffA : (N : ℝ) * (volume.real A - volume.real (A ∩ B)) =
      localDiscrepancy P (A ∩ B) - localDiscrepancy P A := by
    rw [localDiscrepancy_def, localDiscrepancy_def, hcntA]; ring
  have hdiffB : (N : ℝ) * (volume.real B - volume.real (A ∩ B)) =
      localDiscrepancy P (A ∩ B) - localDiscrepancy P B := by
    rw [localDiscrepancy_def, localDiscrepancy_def, hcntB]; ring
  have hdiscA : |localDiscrepancy P A| ≤ linfStarDiscrepancy P := by
    rw [show A = axisBox 0 x from anchoredBox_def x]
    exact abs_localDiscrepancy_le_linfStarDiscrepancy P (mem_closedUnitCube_iff_le.mp hx)
  have hdiscB : |localDiscrepancy P B| ≤ linfStarDiscrepancy P := by
    rw [show B = axisBox 0 y from anchoredBox_def y]
    exact abs_localDiscrepancy_le_linfStarDiscrepancy P (mem_closedUnitCube_iff_le.mp hy)
  have hdiscM : |localDiscrepancy P (A ∩ B)| ≤ linfStarDiscrepancy P := by
    rw [hAB, anchoredBox_def]
    exact abs_localDiscrepancy_le_linfStarDiscrepancy P (mem_closedUnitCube_iff_le.mp hm)
  have hA_le : localDiscrepancy P (A ∩ B) - localDiscrepancy P A ≤ 2 * linfStarDiscrepancy P :=
    (le_abs_self _).trans ((abs_sub _ _).trans (by linarith))
  have hB_le : localDiscrepancy P (A ∩ B) - localDiscrepancy P B ≤ 2 * linfStarDiscrepancy P :=
    (le_abs_self _).trans ((abs_sub _ _).trans (by linarith))
  calc (N : ℝ) * volume.real (symmDiff A B)
      = (N : ℝ) * (volume.real A - volume.real (A ∩ B)) +
          (N : ℝ) * (volume.real B - volume.real (A ∩ B)) := by rw [hvol_symm, mul_add]
    _ = (localDiscrepancy P (A ∩ B) - localDiscrepancy P A) +
          (localDiscrepancy P (A ∩ B) - localDiscrepancy P B) := by rw [hdiffA, hdiffB]
    _ ≤ 4 * linfStarDiscrepancy P := by linarith

private lemma volume_anchoredBox_ne_top {d : ℕ} (x : Fin d → ℝ) :
    volume (anchoredBox x) ≠ ⊤ := by
  rw [anchoredBox_def, axisBox_def, Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top

/-- If $x_i, y_i \ge r \ge 0$ for every coordinate $i \in \mathrm{Fin}\,d$, then the symmetric
difference of anchored boxes bounds the $\ell^1$ separation of corners:
$r^{d - 1} \sum_{i = 1}^d |x_i - y_i| \le \lambda([0, x) \triangle [0, y))$. -/
theorem sum_abs_sub_mul_pow_le_volume_real_symmDiff_anchoredBox {d : ℕ} {r : ℝ}
    (hr : 0 ≤ r) {x y : Fin d → ℝ} (hx : ∀ i, r ≤ x i) (hy : ∀ i, r ≤ y i) :
    r ^ (d - 1) * ∑ i : Fin d, |x i - y i| ≤
      volume.real (symmDiff (anchoredBox x) (anchoredBox y)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp [measureReal_nonneg]
  let R : Fin d → Set (Fin d → ℝ) := fun i ↦
    axisBox (Function.update 0 i (min (x i) (y i)))
      (Function.update (fun _ ↦ r) i (max (x i) (y i)))
  have hR_sub : ∀ i : Fin d, R i ⊆ symmDiff (anchoredBox x) (anchoredBox y) := fun i z hz ↦ by
    rw [mem_axisBox] at hz
    have hzi := hz i
    simp only [Function.update_self, Set.mem_Ico] at hzi
    have hother : ∀ j : Fin d, j ≠ i → 0 ≤ z j ∧ z j < x j ∧ z j < y j := fun j hji ↦ by
      have hzj := hz j
      simp only [Function.update_of_ne hji, Pi.zero_apply, Set.mem_Ico] at hzj
      exact ⟨hzj.1, hzj.2.trans_le (hx j), hzj.2.trans_le (hy j)⟩
    rcases le_total (x i) (y i) with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy] at hzi
      right
      refine ⟨?_, ?_⟩
      · rw [mem_anchoredBox_iff]; intro j
        by_cases hji : j = i
        · subst hji; exact ⟨hr.trans ((hx j).trans hzi.1), hzi.2⟩
        · exact ⟨(hother j hji).1, (hother j hji).2.2⟩
      · rw [mem_anchoredBox_iff]; push Not
        exact ⟨i, fun _ ↦ hzi.1⟩
    · rw [min_eq_right hyx, max_eq_left hyx] at hzi
      left
      refine ⟨?_, ?_⟩
      · rw [mem_anchoredBox_iff]; intro j
        by_cases hji : j = i
        · subst hji; exact ⟨hr.trans ((hy j).trans hzi.1), hzi.2⟩
        · exact ⟨(hother j hji).1, (hother j hji).2.1⟩
      · rw [mem_anchoredBox_iff]; push Not
        exact ⟨i, fun _ ↦ hzi.1⟩
  have hR_disj : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint R :=
    fun i _ j _ hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ by
      rw [mem_axisBox] at hzi hzj
      have h1 := hzi j
      have h2 := hzj j
      simp only [Function.update_of_ne hij.symm, Function.update_self, Set.mem_Ico] at h1 h2
      have hj_le : r ≤ min (x j) (y j) := le_min (hx j) (hy j)
      linarith [h1.2, h2.1]
  have hR_vol : ∀ i : Fin d, volume.real (R i) = r ^ (d - 1) * |x i - y i| := fun i ↦ by
    let a : Fin d → ℝ := Function.update 0 i (min (x i) (y i))
    let b : Fin d → ℝ := Function.update (fun _ ↦ r) i (max (x i) (y i))
    have hab : ∀ j, a j ≤ b j := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [a, b]
      · simp [a, b, hji, hr]
    rw [show R i = axisBox a b from rfl, volume_real_axisBox hab,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : b i - a i = |x i - y i| := by
      simp only [a, b, Function.update_self]
      rcases le_total (x i) (y i) with hxy | hyx
      · rw [max_eq_right hxy, min_eq_left hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
      · rw [max_eq_left hyx, min_eq_right hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]
    have hoff : ∏ j ∈ Finset.univ.erase i, (b j - a j) = r ^ (d - 1) := by
      have hcongr : ∏ j ∈ Finset.univ.erase i, (b j - a j) =
          ∏ _ ∈ Finset.univ.erase i, r :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [a, b, hji]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    rw [hdiag, hoff, mul_comm]
  have hsymm_fin : volume (symmDiff (anchoredBox x) (anchoredBox y)) ≠ ⊤ := by
    have hsub : symmDiff (anchoredBox x) (anchoredBox y) ⊆ anchoredBox x ∪ anchoredBox y :=
      fun z hz ↦ hz.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨volume_anchoredBox_ne_top x, volume_anchoredBox_ne_top y⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))
  calc r ^ (d - 1) * ∑ i : Fin d, |x i - y i|
      = ∑ i : Fin d, r ^ (d - 1) * |x i - y i| := Finset.mul_sum _ _ _
    _ = ∑ i : Fin d, volume.real (R i) := Finset.sum_congr rfl fun i _ ↦ (hR_vol i).symm
    _ = volume.real (⋃ i ∈ (Finset.univ : Finset (Fin d)), R i) := by
        rw [measureReal_biUnion_finset hR_disj (fun i _ ↦ measurableSet_axisBox _ _)
          fun i _ ↦ ne_top_of_le_ne_top hsymm_fin (measure_mono (hR_sub i))]
    _ ≤ volume.real (symmDiff (anchoredBox x) (anchoredBox y)) :=
        measureReal_mono (Set.iUnion₂_subset fun i _ ↦ hR_sub i) hsymm_fin

end SymmDiffStability

/-! ### 3. Dimension-Optimal $O(\sqrt{d N})$ Expected Star Discrepancy -/

section DimensionOptimalDiscrepancy

private noncomputable def anchoredBoxRatClass (d : ℕ) : Set ((Fin d → ℝ) → ℝ) :=
  range fun q : RatUnitBoxPt d ↦ (anchoredBox (ratVecCast q.val)).indicator (1 : (Fin d → ℝ) → ℝ)

private lemma countable_anchoredBoxRatClass (d : ℕ) : (anchoredBoxRatClass d).Countable :=
  countable_range _

private lemma measurable_of_mem_anchoredBoxRatClass {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : f ∈ anchoredBoxRatClass d) : Measurable f := by
  obtain ⟨q, rfl⟩ := hf
  exact measurable_const.indicator (measurableSet_anchoredBox (ratVecCast q.val))

private lemma abs_le_one_of_mem_anchoredBoxRatClass {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : f ∈ anchoredBoxRatClass d) (z : Fin d → ℝ) : |f z| ≤ 1 := by
  obtain ⟨q, rfl⟩ := hf
  by_cases hz : z ∈ anchoredBox (ratVecCast q.val) <;> simp [hz]

private lemma card_mul_empiricalSupDiscrepancy_anchoredBoxRatClass {d N : ℕ}
    (P : Fin N → Fin d → ℝ) :
    (N : ℝ) * empiricalSupDiscrepancy (uniformCubeMeasure d) (anchoredBoxRatClass d) P =
      linfStarDiscrepancy P := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [linfStarDiscrepancy_eq_iSup_rat, localDiscrepancy_def, pointCount_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hterm : ∀ q : RatUnitBoxPt d,
      let f := (anchoredBox (ratVecCast q.val)).indicator (1 : (Fin d → ℝ) → ℝ)
      (N : ℝ) * |empiricalExpectation P f - ∫ z, f z ∂uniformCubeMeasure d| =
        |localDiscrepancy P (axisBox 0 (ratVecCast q.val))| := fun q ↦ by
    intro f
    have hint : ∫ z, f z ∂uniformCubeMeasure d = volume.real (axisBox 0 (ratVecCast q.val)) := by
      dsimp only [f]
      rw [anchoredBox_def, integral_indicator_one (measurableSet_axisBox 0 (ratVecCast q.val)),
        uniformCubeMeasure_real_axisBox_zero (ratVecCast_mem_Icc q),
        volume_real_axisBox_zero fun i ↦ (ratVecCast_mem_Icc q).1 i]
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), ← abs_mul]
    congr 1
    dsimp only [f]
    rw [empiricalExpectation_def, Fintype.card_fin, hint, mul_sub,
      mul_inv_cancel_left₀ hN_ne, localDiscrepancy_def, cast_pointCount_eq_sum_indicator,
      anchoredBox_def]
  rw [empiricalSupDiscrepancy_def, sSup_image', linfStarDiscrepancy_eq_iSup_rat]
  have hb : BddAbove (range fun q : RatUnitBoxPt d ↦
      |localDiscrepancy P (axisBox 0 (ratVecCast q.val))|) := ⟨linfStarDiscrepancy P, by
    rintro _ ⟨q, rfl⟩; exact abs_localDiscrepancy_le_linfStarDiscrepancy P (ratVecCast_mem_Icc q)⟩
  have hb_emp : BddAbove (range fun f : anchoredBoxRatClass d ↦
      |empiricalExpectation P f.val - ∫ z, f.val z ∂uniformCubeMeasure d|) := ⟨2, by
    rintro _ ⟨⟨f, hf⟩, rfl⟩
    have hf_int : Integrable f (uniformCubeMeasure d) := Integrable.of_bound
      (measurable_of_mem_anchoredBoxRatClass hf).aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
        simpa [Real.norm_eq_abs] using abs_le_one_of_mem_anchoredBoxRatClass hf z)
    have h1 : |empiricalExpectation P f| ≤ 1 := by
      rw [empiricalExpectation_def, Fintype.card_fin, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
      exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ abs_le_one_of_mem_anchoredBoxRatClass hf (P j)).trans_eq
          (by simp))) (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq (inv_mul_cancel₀ hN_ne)
    have h2 : |∫ z, f z ∂uniformCubeMeasure d| ≤ 1 := abs_integral_le_integral_abs.trans
      ((integral_mono hf_int.abs (integrable_const 1)
        (fun z ↦ abs_le_one_of_mem_anchoredBoxRatClass hf z)).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]))
    linarith [abs_sub (empiricalExpectation P f) (∫ z, f z ∂uniformCubeMeasure d)]⟩
  have : Nonempty (anchoredBoxRatClass d) := ⟨⟨_, default, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · rw [mul_comm, ← le_div_iff₀ (Nat.cast_pos.mpr hN_pos)]
    refine ciSup_le fun ⟨_, q, rfl⟩ ↦ (le_div_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr ?_
    rw [mul_comm, hterm q]; exact le_ciSup hb q
  · exact ciSup_le fun q ↦ (hterm q).symm.trans_le
      (mul_le_mul_of_nonneg_left (le_ciSup hb_emp ⟨_, q, rfl⟩) (Nat.cast_nonneg N))

private lemma sum_dyadic_Icc_le_two (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k ≤ 1 ∧
      ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ k = 1 - (1 / 2 : ℝ) ^ m ∧
      ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * (1 / 2 : ℝ) ^ k = 2 - ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih.1, ih.2, pow_succ]
      push_cast; constructor <;> ring
  exact ⟨by linarith [(h K).1, (by positivity : 0 ≤ (1 / 2 : ℝ) ^ K)],
    by linarith [(h K).2, (by positivity : 0 ≤ ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K)]⟩

private lemma empiricalL2_coveringNumber_anchoredBox_le {d N : ℕ} (hN : 1 ≤ N)
    (P : Fin N → Fin d → ℝ) (F : Finset (RatUnitBoxPt d)) {S : Set (EmpiricalL2 P)}
    (h0S : (0 : EmpiricalL2 P) ∈ S)
    (hS_sub : S ⊆ insert (0 : EmpiricalL2 P) ((fun q : RatUnitBoxPt d ↦
      toEmpiricalL2 P ((anchoredBox (ratVecCast q.val)).indicator 1)) '' (F : Set _)))
    (hF_sub : ∀ q ∈ F, toEmpiricalL2 P ((anchoredBox (ratVecCast q.val)).indicator 1) ∈ S)
    (k : ℕ) :
    0 < ((Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k)) S).toNat : ℝ) ∧
      ((Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k)) S).toNat : ℝ) ≤
        2 * (Real.exp 1 * ((d : ℝ) + 1) * (4 * Real.exp 1 * (4 : ℝ) ^ k) ^ d) := by
  classical
  let s : ℝ := (N : ℝ) / (2 * (4 : ℝ) ^ k)
  have hs_pos : 0 < s := by positivity
  let N_set : F → Finset (Fin N) := fun q ↦
    Finset.univ.filter fun j : Fin N ↦ P j ∈ anchoredBox (ratVecCast q.val.val)
  have hN_sub : ∀ q : F, N_set q ⊆ (Finset.univ : Finset (Fin N)) := fun _ ↦ Finset.subset_univ _
  have h_trace_sub : Finset.univ.image N_set ⊆ tupleTrace (anchoredBoxes d) P := by
    intro A hA
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hA
    refine mem_tupleTrace_iff.mpr ⟨anchoredBox (ratVecCast q.val.val),
      ⟨ratVecCast q.val.val, mem_closedUnitCube_iff_le.mpr (ratVecCast_mem_Icc q.val), rfl⟩,
      fun j ↦ by simp [N_set]⟩
  have hN_vc : (Finset.univ.image N_set).vcDim ≤ d :=
    (Finset.vcDim_mono h_trace_sub).trans (vcDim_tupleTrace_anchoredBoxes_le d P)
  obtain ⟨m, part, hm_le, hpart_diam⟩ :=
    Finset.exists_partition_card_symmDiff_le_max_one_of_vcDim_le hN_sub hN_vc hs_pos
  have h_scale : 2 * Real.exp 1 * ((Finset.univ : Finset (Fin N)).card : ℝ) / s =
      4 * Real.exp 1 * (4 : ℝ) ^ k := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Finset.card_univ, Fintype.card_fin, s]
    field_simp [hN_ne]
    ring
  let M_bd : ℝ := Real.exp 1 * ((d : ℝ) + 1) * (4 * Real.exp 1 * (4 : ℝ) ^ k) ^ d
  have hM_ge_one : 1 ≤ M_bd := by
    have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hbase : 1 ≤ 4 * Real.exp 1 * (4 : ℝ) ^ k := by nlinarith
    have hpow : 1 ≤ (4 * Real.exp 1 * (4 : ℝ) ^ k) ^ d := one_le_pow₀ hbase
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Real.exp 1 * ((d : ℝ) + 1) * (4 * Real.exp 1 * (4 : ℝ) ^ k) ^ d := by gcongr
  have hm_bd : (m : ℝ) ≤ M_bd := by
    rw [h_scale] at hm_le
    exact hm_le.trans (max_le hM_ge_one le_rfl)
  have hdist_same_part : ∀ u v : F, part u = part v →
      empiricalL2Dist P ((anchoredBox (ratVecCast u.val.val)).indicator 1)
        ((anchoredBox (ratVecCast v.val.val)).indicator 1) ≤ (1 : ℝ) / 2 ^ k := fun u v huv ↦ by
    let fu : (Fin d → ℝ) → ℝ := (anchoredBox (ratVecCast u.val.val)).indicator 1
    let fv : (Fin d → ℝ) → ℝ := (anchoredBox (ratVecCast v.val.val)).indicator 1
    let sd : Finset (Fin N) := symmDiff (N_set u) (N_set v)
    have hsum_le : ∑ j : Fin N, (fu (P j) - fv (P j)) ^ 2 ≤ (sd.card : ℝ) := by
      rw [← (by simp : ∑ j : Fin N, (if j ∈ sd then (1 : ℝ) else 0) = (sd.card : ℝ))]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hjsd : j ∈ sd
      · have h01 : ∀ B : Set (Fin d → ℝ),
            0 ≤ B.indicator (1 : (Fin d → ℝ) → ℝ) (P j) ∧
              B.indicator (1 : (Fin d → ℝ) → ℝ) (P j) ≤ 1 := fun B ↦ by
          by_cases hB : P j ∈ B <;> simp [hB]
        simp only [hjsd, ↓reduceIte]
        nlinarith [h01 (anchoredBox (ratVecCast u.val.val)), h01 (anchoredBox
            (ratVecCast v.val.val))]
      · have heq_mem : P j ∈ anchoredBox (ratVecCast u.val.val) ↔
            P j ∈ anchoredBox (ratVecCast v.val.val) := by
          have hjnot := hjsd
          simp only [sd, Finset.mem_symmDiff, N_set, Finset.mem_filter, Finset.mem_univ,
            true_and] at hjnot
          tauto
        simp only [hjsd, ↓reduceIte, fu, fv]
        by_cases hju : P j ∈ anchoredBox (ratVecCast u.val.val)
        · have hjv := heq_mem.mp hju; simp [hju, hjv]
        · have hjv := mt heq_mem.mpr hju; simp [hju, hjv]
    have hsd_le : (sd.card : ℝ) ≤ (N : ℝ) / (4 : ℝ) ^ k :=
      calc (sd.card : ℝ) ≤ 2 * s := hpart_diam u v huv
        _ = (N : ℝ) / (4 : ℝ) ^ k := by dsimp only [s]; ring
    rw [← sq_le_sq₀ (empiricalL2Dist_nonneg _ _ _) (by positivity), empiricalL2Dist_sq,
      empiricalExpectation_def, Fintype.card_fin]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine (mul_le_mul_of_nonneg_left (hsum_le.trans hsd_le) (by positivity)).trans_eq ?_
    field_simp [hN_ne]
    rw [show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  let active : Finset (Fin m) := Finset.univ.image part
  let partRep : Fin m → (Fin d → ℝ) → ℝ := fun c ↦
    if h : ∃ q : F, part q = c then
      (anchoredBox (ratVecCast (Classical.choose h).val.val)).indicator 1
    else 0
  let C : Finset (EmpiricalL2 P) :=
    insert 0 (active.image fun c ↦ toEmpiricalL2 P (partRep c))
  have hCS : (C : Set (EmpiricalL2 P)) ⊆ S := by
    rintro u hu
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu'
    · exact h0S
    · obtain ⟨c, hc_act, rfl⟩ := Finset.mem_image.mp hu'
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hc_act
      have hex : ∃ q' : F, part q' = part q := ⟨q, rfl⟩
      dsimp only [partRep]
      rw [dite_eq_left hex]
      exact hF_sub (Classical.choose hex).val (Classical.choose hex).property
  have hCcov : Metric.IsCover (Real.toNNReal ((1 : ℝ) / 2 ^ k)) S (C : Set (EmpiricalL2 P)) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro u hu
    rcases hS_sub hu with rfl | ⟨q, hqF, rfl⟩
    · exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr
        ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), by simp [Metric.mem_closedBall]⟩⟩
    · let q' : F := ⟨q, hqF⟩
      have hex : ∃ q'' : F, part q'' = part q' := ⟨q', rfl⟩
      refine mem_iUnion.mpr ⟨toEmpiricalL2 P (partRep (part q')), mem_iUnion.mpr
        ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨part q', Finset.mem_image_of_mem part (Finset.mem_univ q'), rfl⟩)),
          ?_⟩⟩
      rw [Metric.mem_closedBall, dist_toEmpiricalL2, Real.coe_toNNReal _ (by positivity)]
      dsimp only [partRep]
      rw [dite_eq_left hex]
      exact hdist_same_part q' (Classical.choose hex) (Classical.choose_spec hex).symm
  have hcov_le : Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k)) S ≤ (C.card : ℕ∞) := by
    simpa only [Set.encard_coe_eq_coe_finsetCard] using hCcov.coveringNumber_le_encard hCS
  have hC_card_le : (C.card : ℝ) ≤ 2 * M_bd := by
    have hnat : C.card ≤ m + 1 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans ((Finset.card_le_univ active).trans_eq (by simp))) 1)
    have h1 : (C.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  refine ⟨?_, ?_⟩
  · have hpos' : 0 < Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k)) S :=
      Metric.coveringNumber_pos_iff.mpr ⟨0, h0S⟩
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ hpos'.ne' ((ENat.natCast_toNat
      (ne_top_of_le_ne_top (ENat.natCast_ne_top C.card) hcov_le)).symm.trans (by rw [h0]; rfl)))
  · have hle_c : (Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k)) S).toNat ≤ C.card := by
      simpa using ENat.toNat_le_toNat hcov_le (ENat.natCast_ne_top C.card)
    exact (Nat.cast_le.mpr hle_c).trans hC_card_le

private lemma empiricalL2_covering_anchoredBox_finset_le {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (P : Fin N → Fin d → ℝ) (F : Finset (RatUnitBoxPt d)) {S : Set (EmpiricalL2 P)}
    (h0S : (0 : EmpiricalL2 P) ∈ S)
    (hS_sub : S ⊆ insert (0 : EmpiricalL2 P) ((fun q : RatUnitBoxPt d ↦
      toEmpiricalL2 P ((anchoredBox (ratVecCast q.val)).indicator 1)) '' (F : Set _)))
    (hF_sub : ∀ q ∈ F, toEmpiricalL2 P ((anchoredBox (ratVecCast q.val)).indicator 1) ∈ S)
    (k : ℕ) (hk : 1 ≤ k) :
    √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k)) S).toNat : ℝ))) ≤
      √(2 * Real.log (4 * Real.exp 1) + 1) * √(d : ℝ) +
        √(2 * Real.log 2) * √(d : ℝ) * (k : ℝ) := by
  obtain ⟨hpos, htoNat_le⟩ :=
    empiricalL2_coveringNumber_anchoredBox_le hN P F h0S hS_sub hF_sub k
  let M_bd : ℝ := Real.exp 1 * ((d : ℝ) + 1) * (4 * Real.exp 1 * (4 : ℝ) ^ k) ^ d
  let a₁ : ℝ := 2 * Real.log (4 * Real.exp 1) + 1
  let b₁ : ℝ := 2 * Real.log 2
  have ha₁_nn : 0 ≤ a₁ := by
    have h1 : 1 ≤ 4 * Real.exp 1 := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
    have hlog : 0 ≤ Real.log (4 * Real.exp 1) := Real.log_nonneg h1
    dsimp only [a₁]; linarith
  have hb₁_nn : 0 ≤ b₁ := by dsimp only [b₁]; positivity
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_4M : Real.log (4 * M_bd) ≤ a₁ * (d : ℝ) + b₁ * (d : ℝ) * (k : ℝ) := by
    have h4e_pos : 0 < 4 * Real.exp 1 := by positivity
    have h4e_ge : 1 ≤ 4 * Real.exp 1 := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
    have h4e_log_nn : 0 ≤ Real.log (4 * Real.exp 1) := Real.log_nonneg h4e_ge
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have hpow_pos : (0 : ℝ) < (4 * Real.exp 1 * (4 : ℝ) ^ k) ^ d := by positivity
    have h4M_eq : 4 * M_bd = (4 * Real.exp 1 * ((d : ℝ) + 1)) *
        (4 * Real.exp 1 * (4 : ℝ) ^ k) ^ d := by
      dsimp only [M_bd]; ring
    rw [h4M_eq, Real.log_mul (by positivity) hpow_pos.ne',
      Real.log_mul h4e_pos.ne' hd1_pos.ne', Real.log_pow,
      Real.log_mul h4e_pos.ne' h4k_pos.ne', Real.log_pow]
    have hlog_d1 : Real.log ((d : ℝ) + 1) ≤ (d : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hd1_pos]
    have hlog_4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    have hlog_4e_d : Real.log (4 * Real.exp 1) ≤ (d : ℝ) * Real.log (4 * Real.exp 1) :=
      le_mul_of_one_le_left h4e_log_nn hd_real
    rw [hlog_4]
    dsimp only [a₁, b₁]
    linarith
  have hlog_le : Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k))
      S).toNat : ℝ)) ≤ a₁ * (d : ℝ) + b₁ * (d : ℝ) * (k : ℝ) :=
    (Real.log_le_log (by positivity) (by linarith)).trans hlog_4M
  have hk_le : √(b₁ * (d : ℝ) * (k : ℝ)) ≤ √(b₁ * (d : ℝ)) * (k : ℝ) := by
    rw [Real.sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)]
  have hsqrt_add : √(a₁ * (d : ℝ) + b₁ * (d : ℝ) * (k : ℝ)) ≤
      √(a₁ * (d : ℝ)) + √(b₁ * (d : ℝ) * (k : ℝ)) := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity),
      Real.sq_sqrt (add_nonneg (mul_nonneg ha₁_nn (Nat.cast_nonneg d))
        (mul_nonneg (mul_nonneg hb₁_nn (Nat.cast_nonneg d)) (Nat.cast_nonneg k)))]
    nlinarith [Real.sq_sqrt (mul_nonneg ha₁_nn (Nat.cast_nonneg d)),
      Real.sq_sqrt (mul_nonneg (mul_nonneg hb₁_nn (Nat.cast_nonneg d)) (Nat.cast_nonneg k)),
      Real.sqrt_nonneg (a₁ * (d : ℝ)), Real.sqrt_nonneg (b₁ * (d : ℝ) * (k : ℝ))]
  calc √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k))
        S).toNat : ℝ)))
      ≤ √(a₁ * (d : ℝ) + b₁ * (d : ℝ) * (k : ℝ)) := Real.sqrt_le_sqrt hlog_le
    _ ≤ √(a₁ * (d : ℝ)) + √(b₁ * (d : ℝ) * (k : ℝ)) := hsqrt_add
    _ ≤ √(a₁ * (d : ℝ)) + √(b₁ * (d : ℝ)) * (k : ℝ) := by linarith
    _ = √a₁ * √(d : ℝ) + √b₁ * √(d : ℝ) * (k : ℝ) := by
        rw [Real.sqrt_mul ha₁_nn, Real.sqrt_mul hb₁_nn]

private lemma absEmpiricalRademacherComplexity_anchoredBoxRatClass_le {d N : ℕ}
    (hd : 1 ≤ d) (hN : 1 ≤ N) (P : Fin N → Fin d → ℝ) :
    absEmpiricalRademacherComplexity (anchoredBoxRatClass d) P ≤ (12 / √(N : ℝ)) *
      ((√(2 * Real.log (4 * Real.exp 1) + 1) + 2 * √(2 * Real.log 2)) * √(d : ℝ)) := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let B₀ : ℝ := √(2 * Real.log (4 * Real.exp 1) + 1) + 2 * √(2 * Real.log 2)
  let B : ℝ := B₀ * √(d : ℝ)
  let indQ : RatUnitBoxPt d → Fin N → ℝ := fun q j ↦
    (anchoredBox (ratVecCast q.val)).indicator (1 : (Fin d → ℝ) → ℝ) (P j)
  let pickQ : (Fin N → ℝ) → RatUnitBoxPt d := fun v ↦
    if h : ∃ q : RatUnitBoxPt d, indQ q = v then Classical.choose h else default
  let FP : Finset (RatUnitBoxPt d) := ((Fintype.piFinset fun _ : Fin N ↦
    ({0, 1} : Finset ℝ)).filter fun v ↦ ∃ q : RatUnitBoxPt d, indQ q = v).image pickQ
  let ℱP : Finset ((Fin d → ℝ) → ℝ) :=
    insert 0 (FP.image fun q ↦ (anchoredBox (ratVecCast q.val)).indicator (1 : (Fin d → ℝ) → ℝ))
  have h0 : (0 : (Fin d → ℝ) → ℝ) ∈ ℱP := Finset.mem_insert_self 0 _
  have hle_FP : absEmpiricalRademacherComplexity (anchoredBoxRatClass d) P ≤
      absEmpiricalRademacherComplexity (ℱP : Set ((Fin d → ℝ) → ℝ)) P := by
    rw [absEmpiricalRademacherComplexity_def, absEmpiricalRademacherComplexity_def]
    refine Finset.expect_le_expect fun ε _ ↦ ?_
    rw [← Finset.sup'_eq_csSup_image ℱP ⟨0, h0⟩]
    refine csSup_le ⟨_, ⟨(anchoredBox (ratVecCast (default : RatUnitBoxPt d).val)).indicator 1,
      ⟨default, rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    have hv_bin : indQ q ∈ Fintype.piFinset fun _ : Fin N ↦ ({0, 1} : Finset ℝ) :=
      Fintype.mem_piFinset.mpr fun j ↦ by
        dsimp only [indQ]; by_cases hj : P j ∈ anchoredBox (ratVecCast q.val) <;> simp [hj]
    have hex : ∃ q' : RatUnitBoxPt d, indQ q' = indQ q := ⟨q, rfl⟩
    have hf'_ℱP : (anchoredBox (ratVecCast (pickQ (indQ q)).val)).indicator 1 ∈ ℱP :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨pickQ (indQ q),
        Finset.mem_image_of_mem pickQ (Finset.mem_filter.mpr ⟨hv_bin, hex⟩), rfl⟩)
    have hv_eq : ∀ j : Fin N, indQ (pickQ (indQ q)) j = indQ q j := fun j ↦ by
      dsimp only [pickQ]; rw [dite_eq_left hex]; exact congrFun (Classical.choose_spec hex) j
    simpa only [indQ, hv_eq] using Finset.le_sup' (s := ℱP) (fun g : (Fin d → ℝ) → ℝ ↦
      |((Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g (P i))|) hf'_ℱP
  refine hle_FP.trans ?_
  have hdiam : ∀ f ∈ ℱP, ∀ g ∈ ℱP, empiricalL2Dist P f g ≤ 1 := fun f hf g hg ↦ by
    have h01 : ∀ h ∈ ℱP, ∀ z, 0 ≤ h z ∧ h z ≤ 1 := fun h hh z ↦ by
      rcases Finset.mem_insert.mp hh with rfl | hh'
      · exact ⟨le_rfl, zero_le_one⟩
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hh'
        by_cases hz : z ∈ anchoredBox (ratVecCast q.val) <;> simp [hz]
    rw [← sq_le_sq₀ (empiricalL2Dist_nonneg _ _ _) zero_le_one, empiricalL2Dist_sq, one_pow]
    exact (empiricalExpectation_mono (g := fun _ ↦ (1 : ℝ)) fun j ↦
      by nlinarith [h01 f hf (P j), h01 g hg (P j)]).trans_eq (empiricalExpectation_const P 1)
  let Z : EmpiricalL2 P → (Fin N → ℝ) → ℝ :=
    fun u ↦ normalizedRademacherProcess P ((toEmpiricalL2 P).symm u)
  let S : Finset (EmpiricalL2 P) := ℱP.map (toEmpiricalL2 P).toEmbedding
  have h0S : (0 : EmpiricalL2 P) ∈ S := Finset.mem_map.mpr ⟨0, h0, rfl⟩
  have hS : S.Nonempty := ⟨0, h0S⟩
  have hS_sub : (S : Set (EmpiricalL2 P)) ⊆ insert (0 : EmpiricalL2 P) ((fun q : RatUnitBoxPt d ↦
      toEmpiricalL2 P ((anchoredBox (ratVecCast q.val)).indicator 1)) '' (FP : Set _)) := by
    rintro _ hu
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · exact mem_insert 0 _
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf'; exact mem_insert_of_mem _ ⟨q, hq, rfl⟩
  have hFP_sub : ∀ q ∈ FP,
      toEmpiricalL2 P ((anchoredBox (ratVecCast q.val)).indicator 1) ∈ (S : Set (EmpiricalL2 P)) :=
    fun q hq ↦ Finset.mem_coe.mpr (Finset.mem_map.mpr
      ⟨_, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, hq, rfl⟩), rfl⟩)
  have hstep : ∀ K : ℕ, ∫ ω, S.sup' hS (fun u ↦ |Z u ω - Z 0 ω|)
      ∂(Measure.pi fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure) ≤
      6 * B + √(2 * Real.log (2 * S.card)) * (1 / 2 : ℝ) ^ K := fun K ↦ by
    have hdy := (isSubgaussianIncrementProcess_normalizedRademacherProcess
      P).integral_sup'_abs_sub_le_dyadicSum hS h0S zero_lt_one (fun u hu v hv ↦ by
        obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hu; obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hv
        exact hdiam f hf g hg) K
    rw [NNReal.coe_one, mul_one, one_mul] at hdy
    have hsum_le : ∑ k ∈ Finset.Icc 1 K, ((1 : ℝ) / 2 ^ k) * √(Real.log (2 *
        ((Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k))
          (S : Set (EmpiricalL2 P))).toNat : ℝ))) ≤ B := calc
      _ ≤ ∑ k ∈ Finset.Icc 1 K, ((1 : ℝ) / 2 ^ k) *
            (√(2 * Real.log (4 * Real.exp 1) + 1) * √(d : ℝ) +
              √(2 * Real.log 2) * √(d : ℝ) * (k : ℝ)) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (empiricalL2_covering_anchoredBox_finset_le hd hN P FP h0S hS_sub hFP_sub k
              (Finset.mem_Icc.mp hk).1) (by positivity)
      _ = (√(2 * Real.log (4 * Real.exp 1) + 1) * √(d : ℝ)) *
            (∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k) +
          (√(2 * Real.log 2) * √(d : ℝ)) *
            (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [one_div_pow]; ring
      _ ≤ (√(2 * Real.log (4 * Real.exp 1) + 1) * √(d : ℝ)) * 1 +
            (√(2 * Real.log 2) * √(d : ℝ)) * 2 := by
          gcongr; exacts [(sum_dyadic_Icc_le_two K).1, (sum_dyadic_Icc_le_two K).2]
      _ = B := by dsimp only [B, B₀]; ring
    refine hdy.trans (le_of_le_of_eq
      (add_le_add (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) le_rfl) ?_)
    rw [one_div_pow]; ring
  have hlim : ∫ ω, S.sup' hS (fun u ↦ |Z u ω - Z 0 ω|)
      ∂(Measure.pi fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure) ≤ 6 * B :=
    ge_of_tendsto (f := fun K : ℕ ↦ 6 * B + √(2 * Real.log (2 * S.card)) * (1 / 2 : ℝ) ^ K)
      (by simpa using tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul _)) (Eventually.of_forall hstep)
  have hbr := integral_pi_rademacherMeasure_eq_expect (κ := Fin N)
    (fun ω ↦ S.sup' hS (fun u ↦ |Z u ω - Z 0 ω|))
  dsimp only at hbr; rw [hbr] at hlim
  have hc : 0 ≤ (√(N : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hinv_eq : ((N : ℕ) : ℝ)⁻¹ = (√(N : ℝ))⁻¹ * (√(N : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  rw [absEmpiricalRademacherComplexity_def, Fintype.card_fin]
  have h1 : ∀ ε : Fin N → ℤˣ, sSup ((fun f : (Fin d → ℝ) → ℝ ↦ |((N : ℕ) : ℝ)⁻¹ *
      ∑ i, ((ε i : ℤ) : ℝ) * f (P i)|) '' (ℱP : Set _)) ≤ (√(N : ℝ))⁻¹ * S.sup' hS
        (fun u ↦ |Z u (fun i ↦ ((ε i : ℤ) : ℝ)) - Z 0 (fun i ↦ ((ε i : ℤ) : ℝ))|) := fun ε ↦ by
    rw [← Finset.sup'_eq_csSup_image ℱP ⟨0, h0⟩]
    refine Finset.sup'_le ⟨0, h0⟩ _ fun f hf ↦ ?_
    have heq_f : |((N : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (P i)| = (√(N : ℝ))⁻¹ *
        |Z (toEmpiricalL2 P f) (fun i ↦ ((ε i : ℤ) : ℝ)) -
          Z 0 (fun i ↦ ((ε i : ℤ) : ℝ))| := by
      have hZ0 : Z 0 (fun i ↦ ((ε i : ℤ) : ℝ)) = 0 := by simp [Z, normalizedRademacherProcess_def]
      rw [hZ0, sub_zero]
      simp only [Z, Equiv.symm_apply_apply, normalizedRademacherProcess_def, Fintype.card_fin]
      rw [hinv_eq, mul_assoc, abs_mul, abs_of_nonneg hc]
    rw [heq_f]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (s := S) (fun u ↦
      |Z u (fun i ↦ ((ε i : ℤ) : ℝ)) - Z 0 (fun i ↦ ((ε i : ℤ) : ℝ))|)
      (Finset.mem_map.mpr ⟨f, hf, rfl⟩)) hc
  have hB_nn : 0 ≤ B := by dsimp only [B, B₀]; positivity
  exact ((Finset.expect_le_expect fun ε _ ↦ h1 ε).trans_eq (Finset.mul_expect _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left hlim hc).trans (by rw [div_eq_mul_inv]; dsimp only [B]; nlinarith))

private lemma linfStarDiscrepancy_dim_zero {N : ℕ} (P : Fin N → Fin 0 → ℝ) :
    linfStarDiscrepancy P = 0 := by
  rw [linfStarDiscrepancy_eq_iSup_rat]
  have hzero : ∀ q : RatUnitBoxPt 0, |localDiscrepancy P (axisBox 0 (ratVecCast q.val))| = 0 := by
    intro q
    have huniv : axisBox (0 : Fin 0 → ℝ) (ratVecCast q.val) = Set.univ := by
      ext z; simp [mem_axisBox]
    have hvol : volume.real (axisBox (0 : Fin 0 → ℝ) (ratVecCast q.val)) = 1 := by
      rw [volume_real_axisBox_zero fun i ↦ Fin.elim0 i, Fintype.prod_empty]
    rw [localDiscrepancy_def, hvol, huniv, pointCount_univ, mul_one, sub_self, abs_zero]
  simp_rw [hzero]
  simp

/-- **Dimension-optimal $O(\sqrt{d N})$ expected star discrepancy** on the finite product space
`Measure.pi (fun _ : Fin N ↦ uniformCubeMeasure d)` for all $d, N \in \mathbb{N}$ (without any
$\sqrt{\log d}$ factor). -/
theorem exists_integral_pi_linfStarDiscrepancy_le_sqrt_mul_dim :
    ∃ C > 0, ∀ d N : ℕ,
      ∫ P : Fin N → Fin d → ℝ, linfStarDiscrepancy P
        ∂(Measure.pi fun _ : Fin N ↦ uniformCubeMeasure d) ≤
        C * Real.sqrt ((d : ℝ) * (N : ℝ)) := by
  let B₀ : ℝ := √(2 * Real.log (4 * Real.exp 1) + 1) + 2 * √(2 * Real.log 2)
  have hB₀_pos : 0 < B₀ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 1 ≤ 4 * Real.exp 1 := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
    have hsq1 : 0 ≤ √(2 * Real.log (4 * Real.exp 1) + 1) := Real.sqrt_nonneg _
    have hsq2 : 0 < √(2 * Real.log 2) := Real.sqrt_pos.mpr (by linarith)
    dsimp only [B₀]; linarith
  refine ⟨24 * B₀, by positivity, fun d N ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp [linfStarDiscrepancy_dim_zero]
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [linfStarDiscrepancy_eq_iSup_rat, localDiscrepancy_def, pointCount_def]
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  simp_rw [← card_mul_empiricalSupDiscrepancy_anchoredBoxRatClass, integral_const_mul]
  have hsym := integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin N)
    (uniformCubeMeasure d) (countable_anchoredBoxRatClass d)
    (fun _ hf ↦ measurable_of_mem_anchoredBoxRatClass hf) zero_le_one
    (fun _ hf z ↦ abs_le_one_of_mem_anchoredBoxRatClass hf z)
  have hrad : absPopulationRademacherComplexity (Fin N) (uniformCubeMeasure d)
      (anchoredBoxRatClass d) ≤ (12 / √(N : ℝ)) * (B₀ * √(d : ℝ)) := by
    rw [absPopulationRademacherComplexity_def]
    refine (integral_mono (integrable_absEmpiricalRademacherComplexity_of_bdd
      (uniformCubeMeasure d) (countable_anchoredBoxRatClass d)
      (fun _ hf ↦ measurable_of_mem_anchoredBoxRatClass hf) zero_le_one
      (fun _ hf z ↦ abs_le_one_of_mem_anchoredBoxRatClass hf z)) (integrable_const _)
      (fun P ↦ absEmpiricalRademacherComplexity_anchoredBoxRatClass_le hd_pos hN_pos
        P)).trans_eq (by rw [integral_const, probReal_univ, one_smul])
  have hN_pos_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hdiv : (N : ℝ) / √(N : ℝ) = √(N : ℝ) := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hN_pos_r).ne', Real.mul_self_sqrt hN_pos_r.le]
  have hmul_eq : (N : ℝ) * (2 * ((12 / √(N : ℝ)) * (B₀ * √(d : ℝ)))) =
      24 * B₀ * Real.sqrt ((d : ℝ) * (N : ℝ)) := by
    calc (N : ℝ) * (2 * ((12 / √(N : ℝ)) * (B₀ * √(d : ℝ))))
        = 24 * B₀ * (√(d : ℝ) * ((N : ℝ) / √(N : ℝ))) := by ring
      _ = 24 * B₀ * (√(d : ℝ) * √(N : ℝ)) := by rw [hdiv]
      _ = 24 * B₀ * Real.sqrt ((d : ℝ) * (N : ℝ)) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
  exact (mul_le_mul_of_nonneg_left (hsym.trans (mul_le_mul_of_nonneg_left hrad zero_le_two))
    hN_pos_r.le).trans_eq hmul_eq

/-- **Dimension-optimal $O(\sqrt{d N})$ expected star discrepancy** for any shifted window of
length $N$ under `uniformCubeSeqMeasure d` for all $d, a, N \in \mathbb{N}$. -/
theorem exists_integral_linfStarDiscrepancy_le_sqrt_mul_dim :
    ∃ C > 0, ∀ d a N : ℕ,
      ∫ ω, linfStarDiscrepancy (fun k : Fin N ↦ ω (a + k.val + 1))
        ∂(uniformCubeSeqMeasure d) ≤ C * Real.sqrt ((d : ℝ) * (N : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_integral_pi_linfStarDiscrepancy_le_sqrt_mul_dim
  refine ⟨C, hC_pos, fun d a N ↦ ?_⟩
  have hmp := measurePreserving_comp_uniformCubeSeqMeasure d
    (fun k₁ k₂ (h : a + k₁.val + 1 = a + k₂.val + 1) ↦ Fin.ext (by omega) :
      Function.Injective fun k : Fin N ↦ a + k.val + 1)
  have heq : ∫ ω, linfStarDiscrepancy (fun k : Fin N ↦ ω (a + k.val + 1))
        ∂(uniformCubeSeqMeasure d) =
      ∫ P : Fin N → Fin d → ℝ, linfStarDiscrepancy P
        ∂(Measure.pi fun _ : Fin N ↦ uniformCubeMeasure d) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (measurable_linfStarDiscrepancy d N).aestronglyMeasurable]
  rw [heq]
  exact hC d N

end DimensionOptimalDiscrepancy

/-! ### 4. Concrete Shattering, Non-Shattering, and Symmetric-Difference Witnesses -/

section Witnesses

/-- Concrete positive shattering witness in dimension $2$: anchored boxes shatter the $2$-point
basis $\{(\frac{1}{2}, 0), (0, \frac{1}{2})\}$. -/
theorem shattersSet_anchoredBoxes_basis_two :
    ShattersSet (anchoredBoxes 2)
      ({(![1 / 2, 0] : Fin 2 → ℝ), ![0, 1 / 2]} : Set (Fin 2 → ℝ)) := by
  have heq : ({(![1 / 2, 0] : Fin 2 → ℝ), ![0, 1 / 2]} : Set (Fin 2 → ℝ)) =
      ((Finset.univ.image (fun k : Fin 2 ↦ Pi.single k (1 / 2 : ℝ)) :
        Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and, Fin.exists_fin_two]
    constructor
    · rintro (rfl | rfl)
      · left; ext i; fin_cases i <;> simp
      · right; ext i; fin_cases i <;> simp
    · rintro (h0 | h1)
      · left; rw [← h0]; ext i; fin_cases i <;> simp
      · right; rw [← h1]; ext i; fin_cases i <;> simp
  rw [heq]
  exact shattersSet_anchoredBoxes_basis 2

/-- Concrete negative shattering witness in dimension $2$: anchored boxes cannot shatter the
$3$-point set $\{(\frac{1}{2}, 0), (0, \frac{1}{2}), (\frac{1}{4}, \frac{1}{4})\}$. -/
theorem not_shattersSet_anchoredBoxes_two_three_pts :
    ¬ ShattersSet (anchoredBoxes 2)
      ({(![1 / 2, 0] : Fin 2 → ℝ), ![0, 1 / 2], ![1 / 4, 1 / 4]} : Set (Fin 2 → ℝ)) := by
  classical
  let p₁ : Fin 2 → ℝ := ![1 / 2, 0]
  let p₂ : Fin 2 → ℝ := ![0, 1 / 2]
  let p₃ : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  have h12 : p₁ ≠ p₂ := fun h ↦ by have h0 := congrFun h 0; norm_num [p₁, p₂] at h0
  have h13 : p₁ ≠ p₃ := fun h ↦ by have h0 := congrFun h 0; norm_num [p₁, p₃] at h0
  have h23 : p₂ ≠ p₃ := fun h ↦ by have h0 := congrFun h 0; norm_num [p₂, p₃] at h0
  let S : Finset (Fin 2 → ℝ) := {p₁, p₂, p₃}
  have hScard : S.card = 2 + 1 := by simp [S, h12, h13, h23]
  simpa [S, p₁, p₂, p₃] using hasVCDimLe_anchoredBoxes 2 S hScard

/-- Tightness witness for the coordinatewise symmetric-difference lower bound in $d = 2$:
for $r = \frac{1}{2}$, $x = (\frac{1}{2}, \frac{1}{2})$, $y = (1, \frac{1}{2})$, equality holds
with $r^{d - 1} \sum_i |x_i - y_i| = \lambda([0, x) \triangle [0, y)) = \frac{1}{4}$. -/
theorem exists_anchoredBox_symmDiff_equality_witness :
    ∃ (r : ℝ) (x y : Fin 2 → ℝ), 0 ≤ r ∧ (∀ i, r ≤ x i) ∧ (∀ i, r ≤ y i) ∧
      r ^ (2 - 1) * ∑ i : Fin 2, |x i - y i| =
        volume.real (symmDiff (anchoredBox x) (anchoredBox y)) ∧
      volume.real (symmDiff (anchoredBox x) (anchoredBox y)) = 1 / 4 := by
  let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let y : Fin 2 → ℝ := ![1, 1 / 2]
  have hx : ∀ i : Fin 2, (1 / 2 : ℝ) ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hy : ∀ i : Fin 2, (1 / 2 : ℝ) ≤ y i := fun i ↦ by fin_cases i <;> norm_num [y]
  have hxy : x ≤ y := fun i ↦ by fin_cases i <;> norm_num [x, y]
  have hsub : anchoredBox x ⊆ anchoredBox y := anchoredBox_mono hxy
  have hsymm_eq : symmDiff (anchoredBox x) (anchoredBox y) = anchoredBox y \ anchoredBox x := by
    rw [symmDiff_def, Set.sdiff_eq_empty.mpr hsub, Set.empty_union]
  have hvol_symm : volume.real (symmDiff (anchoredBox x) (anchoredBox y)) = 1 / 4 := by
    rw [hsymm_eq,
      measureReal_sdiff hsub (measurableSet_anchoredBox x) (volume_anchoredBox_ne_top y),
      volume_real_anchoredBox (fun i ↦ (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hy i)),
      volume_real_anchoredBox (fun i ↦ (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hx i)),
      cornerVolume_two, cornerVolume_two]
    norm_num [x, y]
  refine ⟨1 / 2, x, y, by norm_num, hx, hy, ?_, hvol_symm⟩
  rw [hvol_symm, Fin.sum_univ_two]
  norm_num [x, y]

/-- Deterministic negative witness showing that the trace-agreement hypothesis is essential for
$N \lambda([0, x) \triangle [0, y)) \le 4 D_N^*(P)$: for $d = 1$, $N = 4$, and the midpoint grid
$P_k = \frac{2k + 1}{8}$, $x = (0)$, $y = (1)$ satisfy $D_4^*(P) \le \frac{1}{2}$ so
$4 D_4^*(P) \le 2 < 4 = 4 \lambda([0, x) \triangle [0, y))$. -/
theorem exists_anchoredBox_symmDiff_fail_without_trace_eq :
    ∃ (P : Fin 4 → Fin 1 → ℝ) (x y : Fin 1 → ℝ),
      x ∈ closedUnitCube 1 ∧ y ∈ closedUnitCube 1 ∧
      4 * linfStarDiscrepancy P <
        (4 : ℝ) * volume.real (symmDiff (anchoredBox x) (anchoredBox y)) := by
  let P : Fin 4 → Fin 1 → ℝ := fun k _ ↦ (2 * (k.val : ℝ) + 1) / 8
  let x : Fin 1 → ℝ := 0
  let y : Fin 1 → ℝ := 1
  have hdisc : linfStarDiscrepancy P ≤ 1 / 2 := by
    rw [linfStarDiscrepancy_def]
    refine csSup_le ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t 0 := ht.1 0
    have ht1 : t 0 ≤ 1 := ht.2 0
    have hvol : volume.real (axisBox 0 t) = t 0 := by
      rw [volume_real_axisBox_zero fun i ↦ ht.1 i, Fin.prod_univ_one]
    have hcnt : (pointCount P (axisBox 0 t) : ℝ) =
        ∑ k : Fin 4, if (2 * (k.val : ℝ) + 1) / 8 < t 0 then (1 : ℝ) else 0 := by
      rw [cast_pointCount_eq_sum_indicator]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_nn : 0 ≤ P k 0 := by dsimp only [P]; positivity
      by_cases hkt : (2 * (k.val : ℝ) + 1) / 8 < t 0
      · have hk_mem : P k ∈ axisBox 0 t := mem_axisBox.mpr fun i ↦ by
          fin_cases i; exact ⟨hk_nn, hkt⟩
        simp [hk_mem, hkt]
      · have hk_not : P k ∉ axisBox 0 t := fun h ↦ hkt ((mem_axisBox.mp h) 0).2
        simp [hk_not, hkt]
    dsimp only
    rw [localDiscrepancy_def, hvol, hcnt, Fin.sum_univ_four]
    norm_num
    by_cases h0 : (1 / 8 : ℝ) < t 0 <;> by_cases h1 : (3 / 8 : ℝ) < t 0 <;>
      by_cases h2 : (5 / 8 : ℝ) < t 0 <;> by_cases h3 : (7 / 8 : ℝ) < t 0 <;>
      simp only [h0, h1, h2, h3, ↓reduceIte] <;> rw [abs_le] <;> constructor <;> linarith
  have hvol_symm : volume.real (symmDiff (anchoredBox x) (anchoredBox y)) = 1 := by
    have hx0 : anchoredBox x = ∅ := anchoredBox_zero Nat.zero_lt_one
    have hxy : symmDiff (anchoredBox x) (anchoredBox y) = anchoredBox y := by
      rw [hx0, ← bot_eq_empty, bot_symmDiff]
    rw [hxy]
    rw [volume_real_anchoredBox (x := y) (fun _ ↦ zero_le_one), cornerVolume_def,
      Fin.prod_univ_one]
    simp [y]
  refine ⟨P, x, y, zero_mem_closedUnitCube 1, one_mem_closedUnitCube 1, ?_⟩
  rw [hvol_symm]
  linarith

/-- Deterministic negative witness showing that the uniform coordinate lower bound $x_i, y_i \ge r$
is essential in `sum_abs_sub_mul_pow_le_volume_real_symmDiff_anchoredBox`: for $d = 2$, $r = 1$,
$x = (0, 0)$, and $y = (0, 1)$, both anchored boxes are empty so
$\lambda([0, x) \triangle [0, y)) = 0 < 1 = r^{2 - 1} \sum_i |x_i - y_i|$. -/
theorem exists_anchoredBox_symmDiff_coord_fail_without_lower :
    ∃ (r : ℝ) (x y : Fin 2 → ℝ), 0 ≤ r ∧
      volume.real (symmDiff (anchoredBox x) (anchoredBox y)) <
        r ^ (2 - 1) * ∑ i : Fin 2, |x i - y i| := by
  let x : Fin 2 → ℝ := ![0, 0]
  let y : Fin 2 → ℝ := ![0, 1]
  have hx_empty : anchoredBox x = ∅ := by
    rw [anchoredBox_def, axisBox_eq_empty_iff]
    exact ⟨0, by norm_num [x]⟩
  have hy_empty : anchoredBox y = ∅ := by
    rw [anchoredBox_def, axisBox_eq_empty_iff]
    exact ⟨0, by norm_num [y]⟩
  refine ⟨1, x, y, zero_le_one, ?_⟩
  rw [hx_empty, hy_empty, symmDiff_self, bot_eq_empty, measureReal_empty, Fin.sum_univ_two]
  norm_num [x, y]

end Witnesses

end ProbabilityTheory
