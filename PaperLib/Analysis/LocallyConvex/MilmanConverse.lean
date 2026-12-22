module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.KreinMilman

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Monoid

/-!
# Milman's Partial Converse to the Krein--Milman Theorem

This module proves Milman's partial converse to the Krein--Milman theorem in Hausdorff locally
convex real topological vector spaces: if $K$ is a compact subset of a Hausdorff locally convex
real topological vector space $E$ such that the closed convex hull $\overline{\mathrm{conv}}(K)$ is
compact, then every real extreme point of $\overline{\mathrm{conv}}(K)$ belongs to $K$.

## Main declarations

* `IsCompact.extremePoints_closure_convexHull_subset`

## References

* Arpita Mal, *Min-max relations for tuples of operators in terms of component spaces*,
  arXiv:2503.10128 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped Pointwise

section MilmanConverse

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma eq_of_mem_extremePoints_of_sum_smul {B : Set E} (hB : Convex ℝ B)
    {p : E} (hp : p ∈ B.extremePoints ℝ) {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (y : ι → E) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hyB : ∀ i ∈ s, y i ∈ B) (hsum : ∑ i ∈ s, w i • y i = p) :
    ∀ i ∈ s, 0 < w i → y i = p := by
  classical
  induction s using Finset.induction_on generalizing p w y with
  | empty => simp at hw1
  | @insert a s' ha ih =>
      rw [Finset.sum_insert ha] at hw1 hsum
      have hwa0 : 0 ≤ w a := hw0 a (Finset.mem_insert_self a s')
      have hwa1 : w a ≤ 1 := by
        have hrem : 0 ≤ ∑ i ∈ s', w i :=
          Finset.sum_nonneg fun i hi ↦ hw0 i (Finset.mem_insert_of_mem hi)
        linarith
      by_cases hwa_eq1 : w a = 1
      · have hrem0 : ∑ i ∈ s', w i = 0 := by linarith
        have hwi0 : ∀ i ∈ s', w i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg
            fun i hi ↦ hw0 i (Finset.mem_insert_of_mem hi)).mp hrem0
        have hsum_s' : ∑ i ∈ s', w i • y i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [hwi0 i hi, zero_smul]
        have hya : y a = p := by simpa [hwa_eq1, hsum_s'] using hsum
        intro i hi hwi_pos
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hya
        · linarith [hwi0 i hi']
      · have hwa_lt1 : w a < 1 := lt_of_le_of_ne hwa1 hwa_eq1
        let r : ℝ := 1 - w a
        have hr_pos : 0 < r := sub_pos.mpr hwa_lt1
        have hrem_eq : ∑ i ∈ s', w i = r := by dsimp [r]; linarith
        by_cases hwa_eq0 : w a = 0
        · have hsum' : ∑ i ∈ s', w i • y i = p := by simpa [hwa_eq0] using hsum
          intro i hi hwi_pos
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · linarith
          · exact ih hp w y (fun j hj ↦ hw0 j (Finset.mem_insert_of_mem hj))
              (by linarith) (fun j hj ↦ hyB j (Finset.mem_insert_of_mem hj)) hsum' i hi' hwi_pos
        · have hwa_pos : 0 < w a := lt_of_le_of_ne hwa0 (Ne.symm hwa_eq0)
          let z : E := ∑ i ∈ s', (w i / r) • y i
          have hdiv_sum : ∑ i ∈ s', w i / r = 1 := by
            rw [← Finset.sum_div, hrem_eq, div_self hr_pos.ne']
          have hzB : z ∈ B := hB.sum_mem
            (fun i hi ↦ div_nonneg (hw0 i (Finset.mem_insert_of_mem hi)) hr_pos.le)
            hdiv_sum
            (fun i hi ↦ hyB i (Finset.mem_insert_of_mem hi))
          have hcomb : w a • y a + r • z = p := by
            have hrz : r • z = ∑ i ∈ s', w i • y i := by
              dsimp [z]
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [smul_smul, mul_div_cancel₀ _ hr_pos.ne']
            rw [hrz]
            exact hsum
          have hyaB : y a ∈ B := hyB a (Finset.mem_insert_self a s')
          have ⟨hya_eq, hz_eq⟩ := (mem_extremePoints.mp hp).2 (y a) hyaB z hzB
            ⟨w a, r, hwa_pos, hr_pos, by dsimp [r]; ring, hcomb⟩
          intro i hi hwi_pos
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact hya_eq
          · have hz_ext : z ∈ B.extremePoints ℝ := hz_eq ▸ hp
            exact (ih hz_ext (fun j ↦ w j / r) y
              (fun j hj ↦ div_nonneg (hw0 j (Finset.mem_insert_of_mem hj)) hr_pos.le)
              hdiv_sum
              (fun j hj ↦ hyB j (Finset.mem_insert_of_mem hj)) rfl i hi'
              (div_pos hwi_pos hr_pos)).trans hz_eq

variable [TopologicalSpace E] [T2Space E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

private lemma exists_open_closed_convex_sep {x p : E} (hxp : x ≠ p) :
    ∃ (O V : Set E), IsOpen O ∧ x ∈ O ∧ IsClosed V ∧ Convex ℝ V ∧ O ⊆ V ∧ p ∉ V := by
  have h0 : (0 : E) ∈ {y : E | y ≠ p - x} := by
    change (0 : E) ≠ p - x
    exact fun h ↦ hxp (sub_eq_zero.mp h.symm).symm
  have hU₀_nhds : {y : E | y ≠ p - x} ∈ 𝓝 (0 : E) := isOpen_ne.mem_nhds h0
  have hsub_cont : Tendsto (fun q : E × E ↦ q.1 - q.2) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by
    have h1 := ((continuous_sub (G := E)).tendsto ((0 : E), (0 : E)))
    rw [nhds_prod_eq, sub_zero] at h1
    exact h1
  obtain ⟨V₁, hV₁, V₂, hV₂, hsub_V⟩ := Filter.mem_prod_iff.mp (hsub_cont hU₀_nhds)
  obtain ⟨W, ⟨hW_nhds, hW_conv⟩, hW_sub⟩ :=
    (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp (Filter.inter_mem hV₁ hV₂)
  obtain ⟨O₀, hO₀_sub, hO₀_open, hO₀_zero⟩ := _root_.mem_nhds_iff.mp hW_nhds
  refine ⟨(x + ·) '' O₀, closure ((x + ·) '' W), ?_, ?_, isClosed_closure, ?_, ?_, ?_⟩
  · exact (Homeomorph.addLeft x).isOpenMap O₀ hO₀_open
  · exact ⟨0, hO₀_zero, add_zero x⟩
  · exact (hW_conv.translate x).closure
  · exact (image_mono hO₀_sub).trans subset_closure
  · intro hpV
    have himg : closure ((x + ·) '' W) = (x + ·) '' closure W :=
      ((Homeomorph.addLeft x).image_closure W).symm
    rw [himg] at hpV
    rcases hpV with ⟨w, hw, hxw⟩
    have hpx_eq : p - x = w := by
      rw [← hxw]
      exact add_sub_cancel_left x w
    have hshift_nhds : (w + ·) '' W ∈ 𝓝 w := by
      obtain ⟨A, hAW, hAopen, hA0⟩ := _root_.mem_nhds_iff.mp hW_nhds
      exact _root_.mem_nhds_iff.mpr ⟨(w + ·) '' A, image_mono hAW,
        (Homeomorph.addLeft w).isOpenMap A hAopen, ⟨0, hA0, add_zero w⟩⟩
    obtain ⟨z, hz_shift, hzW⟩ := mem_closure_iff_nhds.mp hw _ hshift_nhds
    rcases hz_shift with ⟨u, huW, huz⟩
    have hw_eq : w = z - u := by
      rw [← huz]
      exact (add_sub_cancel_right w u).symm
    have hwU₀ : w ∈ {y : E | y ≠ p - x} := by
      rw [hw_eq]
      exact hsub_V (mk_mem_prod (hW_sub hzW).1 (hW_sub huW).2)
    exact hwU₀ hpx_eq.symm

private lemma continuous_finset_sum_local {ι α M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] (u : Finset ι) (f : ι → α → M)
    (hf : ∀ i ∈ u, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ u, f i a) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a u' ha ih =>
      have hstep : (fun x ↦ ∑ i ∈ insert a u', f i x) = fun x ↦ f a x + ∑ i ∈ u', f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hstep]
      exact (hf a (Finset.mem_insert_self a u')).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Milman's partial converse to the Krein--Milman theorem**: in a Hausdorff locally convex
real topological vector space, every real extreme point of the closed convex hull of a compact
set `K` lies in `K`. -/
theorem IsCompact.extremePoints_closure_convexHull_subset {K : Set E} (hK : IsCompact K)
    (hB : IsCompact (closure (convexHull ℝ K))) :
    (closure (convexHull ℝ K)).extremePoints ℝ ⊆ K := by
  classical
  intro p hp
  by_contra hpK
  have hBconv : Convex ℝ (closure (convexHull ℝ K)) := (convex_convexHull ℝ K).closure
  have hsep : ∀ x : K, ∃ OV : Set E × Set E,
      IsOpen OV.1 ∧ (x : E) ∈ OV.1 ∧ IsClosed OV.2 ∧ Convex ℝ OV.2 ∧ OV.1 ⊆ OV.2 ∧ p ∉ OV.2 := by
    intro x
    obtain ⟨O, V, hO, hxO, hV, hVconv, hOV, hpV⟩ :=
      exists_open_closed_convex_sep (fun hxp : (x : E) = p ↦ hpK (hxp ▸ x.property))
    exact ⟨(O, V), hO, hxO, hV, hVconv, hOV, hpV⟩
  choose OV hOV using hsep
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ (OV x).1) (fun x ↦ (hOV x).1)
    fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, (hOV ⟨y, hy⟩).2.1⟩
  let C : K → Set E := fun x ↦ closure (convexHull ℝ (K ∩ (OV x).2))
  have hC_compact : ∀ x : K, IsCompact (C x) := fun x ↦
    hB.of_isClosed_subset isClosed_closure
      (closure_mono (convexHull_mono inter_subset_left))
  have hC_conv : ∀ x : K, Convex ℝ (C x) := fun _ ↦ (convex_convexHull ℝ _).closure
  have hC_sub_B : ∀ x : K, C x ⊆ closure (convexHull ℝ K) := fun x ↦
    closure_mono (convexHull_mono inter_subset_left)
  have hp_not_C : ∀ x : K, p ∉ C x := fun x hpC ↦
    (hOV x).2.2.2.2.2 (((hOV x).2.2.1.closure_subset_iff.mpr
      (convexHull_min inter_subset_right (hOV x).2.2.2.1)) hpC)
  let s : Finset K := t.filter fun x ↦ (K ∩ (OV x).2).Nonempty
  have hC_ne : ∀ x ∈ s, (C x).Nonempty := by
    intro x hx
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨y, subset_closure (subset_convexHull ℝ _ hy)⟩
  have : ∀ x : s, Nonempty (C x.val) := fun x ↦ (hC_ne x.val x.property).to_subtype
  have : ∀ x : s, CompactSpace (C x.val) := fun x ↦ isCompact_iff_compactSpace.mp (hC_compact x.val)
  let Δ : Set (s → ℝ) := {w | ∀ i, 0 ≤ w i} ∩ {w | ∑ i, w i = 1}
  have hΔ_compact : IsCompact Δ := by
    refine (isCompact_pi_infinite fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      ?_ ?_
    · change IsClosed ({w : s → ℝ | ∀ i, 0 ≤ w i} ∩ {w : s → ℝ | ∑ i, w i = 1})
      have hnonneg : {w : s → ℝ | ∀ i, 0 ≤ w i} = ⋂ i : s, {w : s → ℝ | 0 ≤ w i} := by
        ext w; simp
      rw [hnonneg]
      refine (isClosed_iInter fun i ↦
        isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_apply i)).inter ?_
      have hsum_cont : Continuous (fun w : s → ℝ ↦ ∑ i : s, w i) :=
        continuous_finset_sum_local Finset.univ (fun (_ : s) (w : s → ℝ) ↦ w ‹_›)
          fun i _ ↦ continuous_apply i
      exact isClosed_eq hsum_cont continuous_const
    · intro w hw i
      refine ⟨hw.1 i, ?_⟩
      calc w i ≤ ∑ j : s, w j :=
            Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2
  let Φ : (s → ℝ) × (∀ i : s, C i.val) → E := fun q ↦ ∑ i : s, q.1 i • (q.2 i : E)
  have hΦ_cont : Continuous Φ := continuous_finset_sum_local Finset.univ
    (fun i (q : (s → ℝ) × (∀ i : s, C i.val)) ↦ q.1 i • (q.2 i : E))
    fun i _ ↦ (continuous_apply i |>.comp continuous_fst).smul
      (continuous_subtypeVal.comp (continuous_apply i |>.comp continuous_snd))
  let M : Set E := Φ '' (Δ ×ˢ Set.univ)
  have hM_compact : IsCompact M := (hΔ_compact.prod isCompact_univ).image hΦ_cont
  have hM_conv : Convex ℝ M := by
    rintro _ ⟨⟨w₁, y₁⟩, ⟨hw₁, _⟩, rfl⟩ _ ⟨⟨w₂, y₂⟩, ⟨hw₂, _⟩, rfl⟩ a b ha hb hab
    let w : s → ℝ := fun i ↦ a * w₁ i + b * w₂ i
    have hw_sum1 : ∑ i : s, w i = 1 := by
      have h1 : ∑ i : s, w₁ i = 1 := hw₁.2
      have h2 : ∑ i : s, w₂ i = 1 := hw₂.2
      simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h1, h2]
      linarith
    have hw_mem : w ∈ Δ :=
      ⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), hw_sum1⟩
    have hy_exists : ∀ i : s, ∃ z : C i.val, w i • (z : E) =
        (a * w₁ i) • (y₁ i : E) + (b * w₂ i) • (y₂ i : E) := by
      intro i
      by_cases hwi : w i = 0
      · have h0 : a * w₁ i + b * w₂ i = 0 := hwi
        have ha1 : 0 ≤ a * w₁ i := mul_nonneg ha (hw₁.1 i)
        have hb2 : 0 ≤ b * w₂ i := mul_nonneg hb (hw₂.1 i)
        have h1 : a * w₁ i = 0 := by linarith
        have h2 : b * w₂ i = 0 := by linarith
        exact ⟨y₁ i, by simp [hwi, h1, h2]⟩
      · have hwi_pos : 0 < w i := lt_of_le_of_ne (hw_mem.1 i) (Ne.symm hwi)
        let α : ℝ := (a * w₁ i) / w i
        let β : ℝ := (b * w₂ i) / w i
        have hαβ : α + β = 1 := by
          dsimp [α, β, w]
          rw [← add_div, div_self hwi_pos.ne']
        refine ⟨⟨α • (y₁ i : E) + β • (y₂ i : E),
          hC_conv i.val (y₁ i).property (y₂ i).property (div_nonneg (mul_nonneg ha
            (hw₁.1 i)) hwi_pos.le)
            (div_nonneg (mul_nonneg hb (hw₂.1 i)) hwi_pos.le) hαβ⟩, ?_⟩
        dsimp [α, β]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hwi_pos.ne',
          mul_div_cancel₀ _ hwi_pos.ne']
    choose y hy using hy_exists
    refine ⟨⟨w, y⟩, ⟨hw_mem, mem_univ y⟩, ?_⟩
    dsimp [Φ]
    simp only [hy, Finset.sum_add_distrib, ← Finset.smul_sum, mul_smul]
  have hKM : K ⊆ M := by
    intro k hk
    obtain ⟨x, hxt, hkO⟩ := mem_iUnion₂.mp (ht hk)
    have hkV : k ∈ K ∩ (OV x).2 := ⟨hk, (hOV x).2.2.2.2.1 hkO⟩
    have hxs : x ∈ s := Finset.mem_filter.mpr ⟨hxt, ⟨k, hkV⟩⟩
    let i₀ : s := ⟨x, hxs⟩
    let w : s → ℝ := Pi.single i₀ 1
    have hw_mem : w ∈ Δ := by
      refine ⟨fun i ↦ ?_, by simp [w]⟩
      by_cases hi : i = i₀ <;> simp [w, hi]
    let y : ∀ i : s, C i.val := fun i ↦
      if hi : i = i₀ then ⟨k, hi ▸ subset_closure (subset_convexHull ℝ _ hkV)⟩
      else Classical.arbitrary (C i.val)
    refine ⟨⟨w, y⟩, ⟨hw_mem, mem_univ y⟩, ?_⟩
    dsimp [Φ]
    rw [Finset.sum_eq_single i₀]
    · simp [w, y, i₀]
    · intro i _ hi
      simp [w, hi]
    · intro hi
      exact absurd (Finset.mem_univ i₀) hi
  have hpM : p ∈ M :=
    (hM_compact.isClosed.closure_subset_iff.mpr (convexHull_min hKM hM_conv))
      (extremePoints_subset hp)
  rcases hpM with ⟨⟨w, y⟩, ⟨hw_mem, _⟩, hsum⟩
  have hex_pos : ∃ i ∈ Finset.univ, 0 < w i := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i : s, w i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i (Finset.mem_univ i)) (hw_mem.1 i)
    have hw1 : ∑ i : s, w i = 1 := hw_mem.2
    linarith
  obtain ⟨i₀, hi₀, hwi₀_pos⟩ := hex_pos
  have hyi₀_eq : (y i₀ : E) = p :=
    eq_of_mem_extremePoints_of_sum_smul hBconv hp Finset.univ w (fun i ↦ (y i : E))
      (fun i _ ↦ hw_mem.1 i) hw_mem.2 (fun i _ ↦ hC_sub_B i.val (y i).property) hsum i₀ hi₀ hwi₀_pos
  exact hp_not_C i₀.val (hyi₀_eq ▸ (y i₀).property)

end MilmanConverse
