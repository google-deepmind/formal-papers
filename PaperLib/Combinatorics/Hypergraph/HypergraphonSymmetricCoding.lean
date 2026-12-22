module

public import PaperLib.Combinatorics.Hypergraph.HypergraphonChamberSymm

import PaperLib.Combinatorics.HypergraphRegularity.ProductRemoval
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Permutation-Symmetric Dyadic Coded Hierarchy and Rational Coordinate Cuts

This module constructs the permutation-symmetric coded hierarchy `exists_symm_coded_hierarchy`
and establishes almost-sure inner approximation of permutation chambers by rational coordinate
cuts on Loeb ultraproduct spaces `LoebSpace n N` (`n m → ∞`):

1. **Symmetric coded hierarchy (`coordCutSet`, `exists_symm_coded_hierarchy`)**:
   by downward induction from `k - 1` to `1`, builds a permutation-symmetric hierarchy `𝒞Of`
   (`1 ≤ s ≤ k - 1`, augmented at `s = 1` with rational coordinate cuts `coordCutSet`) whose
   `symmCodeRV` variables generate both `𝔼[1_{E(G)} | loebLower n k (FullIdx k)]` and all
   conditional distribution functions of the hierarchy.
2. **Rational coordinate-cut chambers (`monoCutChamber`, `loebMeasure_chamberSet_diff_monoCut`)**:
   approximates each permutation chamber `chamberSet (FullIdx s) (card_fullIdx s) σ` from within
   up to Loeb measure zero by rational coordinate cuts measurable in the `s = 1` coded
   coordinates.

## Main declarations

* `UniformHypergraphon.coordCutSet`
* `UniformHypergraphon.exists_symm_coded_hierarchy`
* `UniformHypergraphon.monoCutChamber`
* `UniformHypergraphon.monoCutChamber_subset_chamberSet`
* `UniformHypergraphon.loebMeasure_chamberSet_diff_monoCut`

## References

* Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem*, arXiv:2302.08123
  (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.UniformHypergraph
open scoped Topology ENNReal NNReal

namespace UniformHypergraphon

open PaperLib.UniformHypergraphon

private lemma condExp_le_bitSeries_partial {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    (hgrow : Tendsto n atTop atTop) {k s : ℕ} (hs1 : 1 ≤ s)
    (e : LowerIdx k k) (hes : #e.val = s)
    (𝒞s : ℕ → ∀ m, Finset (FullTuple (n m) s)) (h𝒞s : ∀ j, IsSymmTupleSet (𝒞s j))
    (q : ℚ) :
    ∃ (𝒞_q : ∀ s' : ℕ, 1 ≤ s' → s' ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s'))
      (h_q : (subIdx (r := k) e.val → ℝ) → ℝ),
      (∀ s' hs1' hs2' j, IsSymmTupleSet (𝒞_q s' hs1' hs2' j)) ∧
      Measurable h_q ∧
      (loebMeasure n hn k)[
        (symmCodeRV 𝒞s e.val hes ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n k → ℝ) |
        loebLower n k e.val] =ᵐ[loebMeasure n hn k]
        fun x ↦ h_q (fun d : subIdx (r := k) e.val ↦
          symmCodeRV (𝒞_q #d.val.val (Finset.card_pos.mpr d.val.property.1)
            (by have := d.val.property.2; omega)) d.val.val rfl x) := by
  classical
  let μk := loebMeasure n hn k
  let Y_e := symmCodeRV 𝒞s e.val hes
  let partK : ℕ → LoebSpace n k → ℝ := fun K x ↦
    ∑ j ∈ Finset.range K,
      @ite _ (x ∈ internalSet e.val (fun m ↦ pullFinset hes (𝒞s j m)))
        (Classical.propDecidable _) ((3 : ℝ)⁻¹ ^ (j + 1)) 0
  let B_Kq : ℕ → ∀ m, Finset (FullTuple (n m) s) := fun K m ↦
    Finset.univ.filter fun u : FullTuple (n m) s ↦
      (∑ j ∈ Finset.range K,
        @ite _ (u ∈ 𝒞s j m) (Classical.propDecidable _) ((3 : ℝ)⁻¹ ^ (j + 1)) 0) ≤ (q : ℝ)
  have hB_symm : ∀ K, IsSymmTupleSet (B_Kq K) := fun K m σ u ↦ by
    simp only [B_Kq, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum : (∑ j ∈ Finset.range K,
        @ite _ (permFullTuple σ u ∈ 𝒞s j m) (Classical.propDecidable _) ((3 : ℝ)⁻¹ ^ (j + 1)) 0) =
        ∑ j ∈ Finset.range K,
          @ite _ (u ∈ 𝒞s j m) (Classical.propDecidable _) ((3 : ℝ)⁻¹ ^ (j + 1)) 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hu : u ∈ 𝒞s j m
      · have h1 : permFullTuple σ u ∈ 𝒞s j m := (h𝒞s j m σ u).mpr hu
        simp [hu, h1]
      · have h1 : permFullTuple σ u ∉ 𝒞s j m := fun h ↦ hu ((h𝒞s j m σ u).mp h)
        simp [hu, h1]
    rw [hsum]
  have hpart_eq : ∀ K : ℕ,
      partK K ⁻¹' Set.Iic (q : ℝ) = internalSet e.val (fun m ↦ pullFinset hes (B_Kq K m)) := by
    intro K
    let E_j : Fin K → Set (LoebSpace n k) := fun j ↦
      internalSet e.val (fun m ↦ pullFinset hes (𝒞s j.val m))
    let F_b : (Fin K → Bool) → ∀ m, Finset (e.val → Fin (n m)) := fun b m ↦
      (Finset.univ : Finset (e.val → Fin (n m))).filter fun u ↦
        ∀ j : Fin K, (u ∈ pullFinset hes (𝒞s j.val m)) ↔ b j = true
    have hFb_eq : ∀ b : Fin K → Bool,
        internalSet e.val (F_b b) =
          ⋂ j : Fin K, if b j then E_j j else (E_j j)ᶜ := by
      intro b
      have hfin : (⋂ j : Fin K, if b j then E_j j else (E_j j)ᶜ) =
          ⋂ j ∈ (Finset.univ : Finset (Fin K)),
            internalSet e.val (fun m ↦ if b j then pullFinset hes (𝒞s j.val m)
              else (pullFinset hes (𝒞s j.val m))ᶜ) := by
        ext x; simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left]
        refine forall_congr' fun j ↦ ?_
        cases b j <;> simp [E_j, internalSet_compl]
      rw [hfin, internalSet_biInter]
      congr 1; funext m; ext u
      simp only [F_b, Finset.mem_filter, Finset.mem_univ, true_and, forall_true_left]
      refine forall_congr' fun j ↦ ?_
      cases b j <;> simp
    let goodB : Finset (Fin K → Bool) := Finset.univ.filter fun b : Fin K → Bool ↦
      (∑ j : Fin K, if b j then (3 : ℝ)⁻¹ ^ (j.val + 1) else 0) ≤ (q : ℝ)
    have hunion_B : (fun m ↦ pullFinset hes (B_Kq K m)) =
        fun m ↦ goodB.biUnion (fun b ↦ F_b b m) := by
      funext m; ext u
      let φ := (Fintype.equivFinOfCardEq ((Fintype.card_coe e.val).trans hes)).symm
      simp only [mem_pullFinset_iff, B_Kq, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, goodB, F_b]
      refine ⟨fun hle ↦ ⟨fun j ↦ decide (u ∈ pullFinset hes (𝒞s j.val m)), ?_,
        fun j ↦ by simp [mem_pullFinset_iff]⟩, ?_⟩
      · rw [Finset.sum_fin_eq_sum_range]
        refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_) hle
        have hjlt : j < K := Finset.mem_range.mp hj
        simp only [hjlt, ↓reduceDIte, mem_pullFinset_iff, decide_eq_true_eq]
        split_ifs <;> exact le_rfl
      · rintro ⟨b, hble, hb_eq⟩
        have hsum_eq : (∑ j ∈ Finset.range K,
            @ite _ ((fun i : FullIdx s ↦ u (φ i.val)) ∈ 𝒞s j m) (Classical.propDecidable _)
              ((3 : ℝ)⁻¹ ^ (j + 1)) 0) =
            ∑ j : Fin K, if b j then (3 : ℝ)⁻¹ ^ (j.val + 1) else 0 := by
          symm
          rw [Finset.sum_fin_eq_sum_range]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjlt : j < K := Finset.mem_range.mp hj
          simp only [hjlt, ↓reduceDIte]
          have hj_eq := hb_eq ⟨j, hjlt⟩
          by_cases h1 : (fun i : FullIdx s ↦ u (φ i.val)) ∈ 𝒞s j m
          · have h2 : b ⟨j, hjlt⟩ = true := hj_eq.mp h1; simp [h1, h2]
          · have h2 : b ⟨j, hjlt⟩ ≠ true := fun h ↦ h1 (hj_eq.mpr h)
            simp only [Bool.not_eq_true] at h2; simp [h1, h2]
        rw [hsum_eq]; exact hble
    rw [hunion_B, ← internalSet_biUnion]
    ext x
    let bx : Fin K → Bool := fun j ↦ decide (x ∈ E_j j)
    have hxbx : x ∈ internalSet e.val (F_b bx) := by
      rw [hFb_eq]
      refine Set.mem_iInter.mpr fun j ↦ ?_
      by_cases hj : x ∈ E_j j <;> simp [bx, hj]
    simp only [Set.mem_preimage, Set.mem_Iic, partK, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, goodB]
    have hpart_bx : (∑ j ∈ Finset.range K,
        @ite _ (x ∈ internalSet e.val (fun m ↦ pullFinset hes (𝒞s j m)))
          (Classical.propDecidable _) ((3 : ℝ)⁻¹ ^ (j + 1)) 0) =
        ∑ j : Fin K, if bx j then (3 : ℝ)⁻¹ ^ (j.val + 1) else 0 := by
      symm
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < K := Finset.mem_range.mp hj
      simp only [hjlt, ↓reduceDIte]
      by_cases hj' : x ∈ E_j ⟨j, hjlt⟩ <;> simp [bx, E_j, hj']
    rw [hpart_bx]
    refine ⟨fun hle ↦ ⟨bx, hle, hxbx⟩, fun ⟨b, hble, hxb⟩ ↦ ?_⟩
    have hb_eq_bx : b = bx := funext fun j ↦ by
      rw [hFb_eq] at hxb
      have hj := Set.mem_iInter.mp hxb j
      cases hbj : b j
      · simp only [hbj, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff] at hj
        simp only [bx, false_eq_decide_iff]
        exact hj
      · simp only [hbj, ↓reduceIte] at hj
        simp only [bx, true_eq_decide_iff]
        exact hj
    rwa [← hb_eq_bx]
  have hlim_iic : Y_e ⁻¹' Set.Iic (q : ℝ) = ⋂ K : ℕ, (partK K ⁻¹' Set.Iic (q : ℝ)) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter]
    refine ⟨fun hle K ↦ ?_, fun hall ↦ ?_⟩
    · have hsum_le : partK K x ≤ Y_e x :=
        (summable_bitSeries _).sum_le_tsum (Finset.range K) (fun j _ ↦ by
          by_cases h : x ∈ internalSet e.val (fun m ↦ pullFinset hes (𝒞s j m)) <;> simp [h])
      exact hsum_le.trans hle
    · exact le_of_tendsto' ((summable_bitSeries _).hasSum.tendsto_sum_nat) hall
  choose 𝒞K hK hK_symm hK_meas hK_ae using fun K : ℕ ↦
    exists_symm_lower_comp hn hgrow hs1 e.val hes (B_Kq K) (hB_symm K)
  let 𝒞_q : ∀ s' : ℕ, 1 ≤ s' → s' ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s') :=
    fun s' hs1' hs2' j ↦ 𝒞K (Nat.unpair j).1 s' hs1' hs2' (Nat.unpair j).2
  have h_le_K : ∀ (K : ℕ) (d : subIdx (r := k) e.val),
      MeasurableSpace.comap
        (symmCodeRV (𝒞K K #d.val.val (Finset.card_pos.mpr d.val.property.1)
          (by have := d.val.property.2; omega)) d.val.val rfl) inferInstance ≤
      MeasurableSpace.comap
        (symmCodeRV (𝒞_q #d.val.val (Finset.card_pos.mpr d.val.property.1)
          (by have := d.val.property.2; omega)) d.val.val rfl) inferInstance := by
    intro K d
    rw [comap_symmCodeRV_eq_generateFrom, comap_symmCodeRV_eq_generateFrom]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨j, rfl⟩
    refine ⟨Nat.pair K j, ?_⟩
    simp [𝒞_q, Nat.unpair_pair]
  have h_proj_meas : ∀ K : ℕ,
      Measurable[MeasurableSpace.comap
        (fun x (d : subIdx (r := k) e.val) ↦
          symmCodeRV (𝒞_q #d.val.val (Finset.card_pos.mpr d.val.property.1)
            (by have := d.val.property.2; omega)) d.val.val rfl x) inferInstance]
        (fun x ↦ hK K (fun d : subIdx (r := k) e.val ↦
          symmCodeRV (𝒞K K #d.val.val (Finset.card_pos.mpr d.val.property.1)
            (by have := d.val.property.2; omega)) d.val.val rfl x)) := by
    intro K
    let g_q : LoebSpace n k → (subIdx (r := k) e.val → ℝ) := fun x d ↦
      symmCodeRV (𝒞_q #d.val.val (Finset.card_pos.mpr d.val.property.1)
        (by have := d.val.property.2; omega)) d.val.val rfl x
    refine (hK_meas K).comp (@Measurable.of_eval _ _ _
      (MeasurableSpace.comap g_q inferInstance) _ _ fun d ↦ ?_)
    have hm1 : Measurable[MeasurableSpace.comap g_q inferInstance] (fun x ↦ g_q x d) :=
      @Measurable.comp (LoebSpace n k) (subIdx (r := k) e.val → ℝ) ℝ
        (MeasurableSpace.comap g_q inferInstance) MeasurableSpace.pi inferInstance
        (fun v ↦ v d) g_q (measurable_pi_apply d) (Measurable.of_comap_le le_rfl)
    exact (Measurable.of_comap_le (h_le_K K d)).mono hm1.comap_le le_rfl
  choose φK hφK_meas hφK_eq using fun K : ℕ ↦
    exists_measurable_comp_of_comap
      (fun x (d : subIdx (r := k) e.val) ↦
        symmCodeRV (𝒞_q #d.val.val (Finset.card_pos.mpr d.val.property.1)
          (by have := d.val.property.2; omega)) d.val.val rfl x)
      (h_proj_meas K)
  let h_q : (subIdx (r := k) e.val → ℝ) → ℝ := fun v ↦
    ⨅ K : ℕ, max 0 (min 1 (φK K v))
  have hh_q_meas : Measurable h_q :=
    Measurable.iInf fun K ↦ measurable_const.max (measurable_const.min (hφK_meas K))
  let g_K : ℕ → LoebSpace n k → ℝ := fun K ↦
    μk[(internalSet e.val (fun m ↦ pullFinset hes (B_Kq K m))).indicator
      (1 : LoebSpace n k → ℝ) | loebLower n k e.val]
  have hgK_clamp : ∀ K : ℕ, g_K K =ᵐ[μk] fun x ↦
      max 0 (min 1 (φK K (fun d : subIdx (r := k) e.val ↦
        symmCodeRV (𝒞_q #d.val.val (Finset.card_pos.mpr d.val.property.1)
          (by have := d.val.property.2; omega)) d.val.val rfl x))) := by
    intro K
    have h0 : (0 : LoebSpace n k → ℝ) ≤ᵐ[μk] g_K K :=
      condExp_nonneg (Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have h1 : g_K K ≤ᵐ[μk] fun _ ↦ (1 : ℝ) := by
      have hle : (internalSet e.val (fun m ↦ pullFinset hes (B_Kq K m))).indicator
          (1 : LoebSpace n k → ℝ) ≤ fun _ ↦ (1 : ℝ) := fun x ↦ by
        by_cases hx : x ∈ internalSet e.val (fun m ↦ pullFinset hes (B_Kq K m)) <;> simp [hx]
      have hm := condExp_mono (μ := μk) (m := loebLower n k e.val)
        ((integrable_const (1 : ℝ)).indicator
          (loebSub_le n k e.val _ (measurableSet_loebSub_internalSet _ _)))
        (integrable_const (1 : ℝ)) (Eventually.of_forall hle)
      rwa [condExp_const (loebLower_le n k e.val)] at hm
    filter_upwards [h0, h1, hK_ae K] with x hx0 hx1 hKx
    change (0 : ℝ) ≤ g_K K x at hx0
    change g_K K x ≤ (1 : ℝ) at hx1
    dsimp only [g_K] at hx0 hx1 ⊢
    rw [show φK K (fun d : subIdx (r := k) e.val ↦
        symmCodeRV (𝒞_q #d.val.val (Finset.card_pos.mpr d.val.property.1)
          (by have := d.val.property.2; omega)) d.val.val rfl x) =
      (φK K ∘ fun x (d : subIdx (r := k) e.val) ↦
        symmCodeRV (𝒞_q #d.val.val (Finset.card_pos.mpr d.val.property.1)
          (by have := d.val.property.2; omega)) d.val.val rfl x) x from rfl,
      ← congrFun (hφK_eq K) x, ← hKx, min_eq_right hx1, max_eq_right hx0]
  have hgK_anti : ∀ K : ℕ, g_K (K + 1) ≤ᵐ[μk] g_K K := by
    intro K
    refine condExp_mono
      ((integrable_const (1 : ℝ)).indicator
        (loebSub_le n k e.val _ (measurableSet_loebSub_internalSet _ _)))
      ((integrable_const (1 : ℝ)).indicator
        (loebSub_le n k e.val _ (measurableSet_loebSub_internalSet _ _)))
      (Eventually.of_forall fun x ↦ ?_)
    rw [← hpart_eq (K + 1), ← hpart_eq K]
    by_cases hx : x ∈ partK (K + 1) ⁻¹' Set.Iic (q : ℝ)
    · have hx' : x ∈ partK K ⁻¹' Set.Iic (q : ℝ) := by
        simp only [Set.mem_preimage, Set.mem_Iic, partK] at hx ⊢
        have hle : (∑ j ∈ Finset.range K,
            @ite _ (x ∈ internalSet e.val (fun m ↦ pullFinset hes (𝒞s j m)))
              (Classical.propDecidable _) ((3 : ℝ)⁻¹ ^ (j + 1)) 0) ≤
            ∑ j ∈ Finset.range (K + 1),
              @ite _ (x ∈ internalSet e.val (fun m ↦ pullFinset hes (𝒞s j m)))
                (Classical.propDecidable _) ((3 : ℝ)⁻¹ ^ (j + 1)) 0 := by
          rw [Finset.sum_range_succ]; linarith [show 0 ≤ @ite _
            (x ∈ internalSet e.val (fun m ↦ pullFinset hes (𝒞s K m)))
            (Classical.propDecidable _) ((3 : ℝ)⁻¹ ^ (K + 1)) 0 by
              by_cases h : x ∈ internalSet e.val (fun m ↦ pullFinset hes (𝒞s K m)) <;> simp [h]]
        exact hle.trans hx
      simp [hx, hx']
    · by_cases hx' : x ∈ partK K ⁻¹' Set.Iic (q : ℝ) <;> simp [hx, hx']
  let g_inf : LoebSpace n k → ℝ := fun x ↦
    h_q (fun d : subIdx (r := k) e.val ↦
      symmCodeRV (𝒞_q #d.val.val (Finset.card_pos.mpr d.val.property.1)
        (by have := d.val.property.2; omega)) d.val.val rfl x)
  have hg_inf_lower : Measurable[loebLower n k e.val] g_inf :=
    hh_q_meas.comp (@Measurable.of_eval _ _ _ (loebLower n k e.val) _ _ fun d ↦
      (measurable_symmCodeRV _ _ _).mono
        (loebSub_le_loebLower (Finset.mem_filter.mp d.property).2) le_rfl)
  have hg_inf_Icc : ∀ x, g_inf x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨Real.iInf_nonneg fun K ↦ le_max_left _ _,
     (ciInf_le ⟨0, Set.forall_mem_range.mpr fun K ↦ le_max_left _ _⟩ 0).trans
       (max_le zero_le_one (min_le_left _ _))⟩
  have hgK_tendsto : ∀ᵐ x ∂μk, Tendsto (fun K ↦ g_K K x) atTop (𝓝 (g_inf x)) := by
    filter_upwards [ae_all_iff.mpr hgK_clamp, ae_all_iff.mpr hgK_anti] with x hcl hanti
    have heq : (fun K ↦ g_K K x) = fun K ↦
        max 0 (min 1 (φK K (fun d : subIdx (r := k) e.val ↦
          symmCodeRV (𝒞_q #d.val.val (Finset.card_pos.mpr d.val.property.1)
            (by have := d.val.property.2; omega)) d.val.val rfl x))) :=
      funext hcl
    rw [heq]
    have hanti' : Antitone (fun K ↦ max 0 (min 1 (φK K (fun d : subIdx (r := k) e.val ↦
        symmCodeRV (𝒞_q #d.val.val (Finset.card_pos.mpr d.val.property.1)
          (by have := d.val.property.2; omega)) d.val.val rfl x)))) :=
      antitone_nat_of_succ_le fun K ↦ by rw [← hcl (K + 1), ← hcl K]; exact hanti K
    exact tendsto_atTop_ciInf hanti' ⟨0, Set.forall_mem_range.mpr fun K ↦ le_max_left _ _⟩
  have hY_meas : MeasurableSet (Y_e ⁻¹' Set.Iic (q : ℝ)) :=
    ((measurable_symmCodeRV 𝒞s e.val hes).mono (loebSub_le n k e.val) le_rfl) measurableSet_Iic
  have h_ce_final :
      μk[(Y_e ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n k → ℝ) | loebLower n k e.val] =ᵐ[μk]
        g_inf := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (loebLower_le n k e.val)
      ((integrable_const (1 : ℝ)).indicator hY_meas)
      (fun A _ _ ↦ (Integrable.of_bound
        ((hg_inf_lower.mono (loebLower_le n k e.val) le_rfl).aestronglyMeasurable) 1
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg_inf_Icc x).1]
          exact (hg_inf_Icc x).2)).integrableOn)
      ?_ (hg_inf_lower.aestronglyMeasurable)).symm
    intro A hA_low _
    have h_lhs : Tendsto (fun K ↦ ∫ x in A, g_K K x ∂μk) atTop (𝓝 (∫ x in A, g_inf x ∂μk)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun K ↦ (stronglyMeasurable_condExp.mono (loebLower_le n k e.val)).aestronglyMeasurable)
        (integrable_const (1 : ℝ)).integrableOn
        (fun K ↦ ?_)
        (ae_restrict_of_ae hgK_tendsto)
      filter_upwards [ae_restrict_of_ae (hgK_clamp K)] with x hcl
      rw [hcl, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
    have h_rhs : Tendsto (fun K ↦ ∫ x in A, g_K K x ∂μk) atTop
        (𝓝 (∫ x in A, (Y_e ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n k → ℝ) x ∂μk)) := by
      have heq_int : ∀ K, ∫ x in A, g_K K x ∂μk =
          ∫ x in A, (partK K ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n k → ℝ) x ∂μk :=
        fun K ↦ by
          rw [hpart_eq K]
          exact setIntegral_condExp (loebLower_le n k e.val)
            ((integrable_const (1 : ℝ)).indicator
              (loebSub_le n k e.val _ (measurableSet_loebSub_internalSet _ _))) hA_low
      simp_rw [heq_int]
      let F_rhs : ℕ → LoebSpace n k → ℝ :=
        fun K ↦ (partK K ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n k → ℝ)
      have h_dom : Tendsto (fun K ↦ ∫ x in A, F_rhs K x ∂μk) atTop
          (𝓝 (∫ x in A, (Y_e ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n k → ℝ) x ∂μk)) := by
        have hS_meas : ∀ K, MeasurableSet (partK K ⁻¹' Set.Iic (q : ℝ)) := fun K ↦ by
          rw [hpart_eq K]; exact loebSub_le n k e.val _ (measurableSet_loebSub_internalSet _ _)
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun K ↦ ((integrable_const (1 : ℝ)).indicator (hS_meas K)).aestronglyMeasurable)
          (integrable_const (1 : ℝ)).integrableOn
          (fun K ↦ Eventually.of_forall fun x ↦ by
            by_cases hx : x ∈ partK K ⁻¹' Set.Iic (q : ℝ) <;> simp [F_rhs, hx])
          (Eventually.of_forall fun x ↦ ?_)
        rw [hlim_iic]
        by_cases hx : x ∈ ⋂ K : ℕ, (partK K ⁻¹' Set.Iic (q : ℝ))
        · rw [Set.indicator_of_mem hx, Pi.one_apply]
          exact tendsto_const_nhds.congr fun K ↦
            (Set.indicator_of_mem (Set.mem_iInter.mp hx K) _).symm
        · rw [Set.indicator_of_notMem hx]
          simp only [Set.mem_iInter] at hx; push Not at hx
          rcases hx with ⟨K₀, hK₀⟩
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop K₀] with K hK
          have hnot : x ∉ partK K ⁻¹' Set.Iic (q : ℝ) := fun hmem ↦ hK₀ (by
            simp only [Set.mem_preimage, Set.mem_Iic, partK] at hmem ⊢
            have hsum_le : (∑ j ∈ Finset.range K₀,
                @ite _ (x ∈ internalSet e.val (fun m ↦ pullFinset hes (𝒞s j m)))
                  (Classical.propDecidable _) ((3 : ℝ)⁻¹ ^ (j + 1)) 0) ≤
                ∑ j ∈ Finset.range K,
                  @ite _ (x ∈ internalSet e.val (fun m ↦ pullFinset hes (𝒞s j m)))
                    (Classical.propDecidable _) ((3 : ℝ)⁻¹ ^ (j + 1)) 0 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) fun j _ _ ↦ by
                by_cases h : x ∈ internalSet e.val (fun m ↦ pullFinset hes (𝒞s j m)) <;> simp [h]
            exact hsum_le.trans hmem)
          dsimp only [F_rhs]
          exact (Set.indicator_of_notMem hnot _).symm
      exact h_dom
    exact tendsto_nhds_unique h_lhs h_rhs
  refine ⟨𝒞_q, h_q, fun s' hs1' hs2' j ↦ hK_symm (Nat.unpair j).1 s' hs1' hs2' (Nat.unpair j).2,
    hh_q_meas, h_ce_final⟩

/-- Finite-level unary coordinate cut `{u : Fin 1 → Fin (n m) | u 0 ≤ q * n m}`. -/
@[expose]
noncomputable def coordCutSet {n : ℕ → ℕ} (q : ℚ) (m : ℕ) : Finset (FullTuple (n m) 1) :=
  Finset.univ.filter fun u : FullTuple (n m) 1 ↦
    ((u ⟨0, Finset.mem_univ _⟩ : ℕ) : ℝ) ≤ (q : ℝ) * (n m : ℝ)

lemma mem_coordCutSet_iff {n : ℕ → ℕ} (q : ℚ) (m : ℕ) (u : FullTuple (n m) 1) :
    u ∈ coordCutSet q m ↔ ((u ⟨0, Finset.mem_univ _⟩ : ℕ) : ℝ) ≤ (q : ℝ) * (n m : ℝ) := by
  simp [coordCutSet]

private lemma isSymmTupleSet_coordCutSet {n : ℕ → ℕ} (q : ℚ) :
    IsSymmTupleSet (coordCutSet (n := n) q) := by
  intro m σ u
  have hσ : σ = Equiv.refl (Fin 1) := Subsingleton.elim _ _
  subst hσ; rfl

lemma exists_symm_coded_hierarchy {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    (hgrow : Tendsto n atTop atTop) {k : ℕ} (hk : 2 ≤ k)
    (G : ∀ m, UniformHypergraph k (Fin (n m))) :
    ∃ (𝒞Of : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s)),
      (∀ s hs1 hs2 j, IsSymmTupleSet (𝒞Of s hs1 hs2 j)) ∧
      (∀ (q : ℚ) (hs2 : 1 ≤ k - 1),
        MeasurableSet[MeasurableSpace.comap
          (symmCodeRV (𝒞Of 1 le_rfl hs2) (FullIdx 1) (card_fullIdx 1)) inferInstance]
          (internalSet (FullIdx 1) (fun m ↦ pullFinset (card_fullIdx 1) (coordCutSet q m)))) ∧
      let Y : LowerIdx k k → LoebSpace n k → ℝ := fun d ↦
        symmCodeRV (𝒞Of #d.val (Finset.card_pos.mpr d.property.1)
          (by have := d.property.2; omega)) d.val rfl
      (∃ h_edge : (subIdx (r := k) (FullIdx k) → ℝ) → ℝ,
        Measurable h_edge ∧
        (loebMeasure n hn k)[(internalSet (FullIdx k) (edgeTuples G)).indicator
          (1 : LoebSpace n k → ℝ) | loebLower n k (FullIdx k)] =ᵐ[loebMeasure n hn k]
          fun x ↦ h_edge (fun d : subIdx (r := k) (FullIdx k) ↦ Y d.val x)) ∧
      ∀ (d : LowerIdx k k) (q : ℚ),
        ∃ h_dq : (subIdx (r := k) d.val → ℝ) → ℝ,
          Measurable h_dq ∧
          (loebMeasure n hn k)[(Y d ⁻¹' Set.Iic (q : ℝ)).indicator
            (1 : LoebSpace n k → ℝ) | loebLower n k d.val] =ᵐ[loebMeasure n hn k]
            fun x ↦ h_dq (fun c : subIdx (r := k) d.val ↦ Y c.val x) := by
  classical
  let μk := loebMeasure n hn k
  have hEdge_symm : IsSymmTupleSet (edgeTuples G) := fun m σ u ↦ by
    simp only [edgeTuples_def, Finset.mem_filter, Finset.mem_univ, true_and]
    have himg : Finset.univ.image (permFullTuple σ u) = Finset.univ.image u := by
      ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, permFullTuple_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨σ i.val, Finset.mem_univ _⟩, hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨⟨σ⁻¹ i.val, Finset.mem_univ _⟩, by simpa using hi⟩⟩
    rw [himg]
  have hEdge_pull : (fun m ↦ pullFinset (card_fullIdx k) (edgeTuples G m)) = edgeTuples G := by
    funext m; ext u
    let φ : Fin k ≃ FullIdx k :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe (FullIdx k)).trans (card_fullIdx k))).symm
    simp only [mem_pullFinset_iff, edgeTuples_def, Finset.mem_filter, Finset.mem_univ, true_and]
    have himg : (Finset.univ.image fun i : FullIdx k ↦ u (φ i.val)) = Finset.univ.image u := by
      ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨φ i.val, hi⟩, fun ⟨v, hv⟩ ↦ ⟨⟨φ.symm v, Finset.mem_univ _⟩, by
        simpa using hv⟩⟩
    rw [himg]
  have hrecomb : ∀ {S : Finset (Fin k)}
      (𝒞₁ 𝒞₂ : ∀ s' : ℕ, 1 ≤ s' → s' ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s'))
      (h_le : ∀ d : subIdx (r := k) S,
        MeasurableSpace.comap
          (symmCodeRV (𝒞₁ #d.val.val (Finset.card_pos.mpr d.val.property.1)
            (by have := d.val.property.2; omega)) d.val.val rfl) inferInstance ≤
        MeasurableSpace.comap
          (symmCodeRV (𝒞₂ #d.val.val (Finset.card_pos.mpr d.val.property.1)
            (by have := d.val.property.2; omega)) d.val.val rfl) inferInstance)
      (h₁ : (subIdx (r := k) S → ℝ) → ℝ) (hh₁_meas : Measurable h₁),
      ∃ h₂ : (subIdx (r := k) S → ℝ) → ℝ,
        Measurable h₂ ∧
        ∀ x : LoebSpace n k,
          h₁ (fun d : subIdx (r := k) S ↦
            symmCodeRV (𝒞₁ #d.val.val (Finset.card_pos.mpr d.val.property.1)
              (by have := d.val.property.2; omega)) d.val.val rfl x) =
          h₂ (fun d : subIdx (r := k) S ↦
            symmCodeRV (𝒞₂ #d.val.val (Finset.card_pos.mpr d.val.property.1)
              (by have := d.val.property.2; omega)) d.val.val rfl x) := by
    intro S 𝒞₁ 𝒞₂ h_le h₁ hh₁_meas
    let g₂ : LoebSpace n k → (subIdx (r := k) S → ℝ) := fun x d ↦
      symmCodeRV (𝒞₂ #d.val.val (Finset.card_pos.mpr d.val.property.1)
        (by have := d.val.property.2; omega)) d.val.val rfl x
    have hm : Measurable[MeasurableSpace.comap g₂ inferInstance]
        (fun x ↦ h₁ (fun d : subIdx (r := k) S ↦
          symmCodeRV (𝒞₁ #d.val.val (Finset.card_pos.mpr d.val.property.1)
            (by have := d.val.property.2; omega)) d.val.val rfl x)) := by
      refine hh₁_meas.comp (@Measurable.of_eval _ _ _
        (MeasurableSpace.comap g₂ inferInstance) _ _ fun d ↦ ?_)
      have hcomp : MeasurableSpace.comap
          (symmCodeRV (𝒞₂ #d.val.val (Finset.card_pos.mpr d.val.property.1)
            (by have := d.val.property.2; omega)) d.val.val rfl) inferInstance ≤
          MeasurableSpace.comap g₂ inferInstance := by
        change MeasurableSpace.comap ((fun v : subIdx (r := k) S → ℝ ↦ v d) ∘ g₂) inferInstance ≤
          MeasurableSpace.comap g₂ inferInstance
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_pi_apply d).comap_le
      exact (Measurable.of_comap_le (h_le d)).mono hcomp le_rfl
    obtain ⟨h₂, hh₂_meas, hh₂_eq⟩ := exists_measurable_comp_of_comap g₂ hm
    exact ⟨h₂, hh₂_meas, fun x ↦ congrFun hh₂_eq x⟩
  have hstep : ∀ t : ℕ, t ≤ k →
      ∃ (𝒞Of : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s)),
        (∀ s hs1 hs2 j, IsSymmTupleSet (𝒞Of s hs1 hs2 j)) ∧
        (∃ h_edge : (subIdx (r := k) (FullIdx k) → ℝ) → ℝ,
          Measurable h_edge ∧
          μk[(internalSet (FullIdx k) (edgeTuples G)).indicator
            (1 : LoebSpace n k → ℝ) | loebLower n k (FullIdx k)] =ᵐ[μk]
            fun x ↦ h_edge (fun d : subIdx (r := k) (FullIdx k) ↦
              symmCodeRV (𝒞Of #d.val.val (Finset.card_pos.mpr d.val.property.1)
                (by have := d.val.property.2; omega)) d.val.val rfl x)) ∧
        ∀ (d : LowerIdx k k), k - t ≤ #d.val → ∀ q : ℚ,
          ∃ h_dq : (subIdx (r := k) d.val → ℝ) → ℝ,
            Measurable h_dq ∧
            μk[(symmCodeRV (𝒞Of #d.val (Finset.card_pos.mpr d.property.1)
              (by have := d.property.2; omega)) d.val rfl ⁻¹' Set.Iic (q : ℝ)).indicator
              (1 : LoebSpace n k → ℝ) | loebLower n k d.val] =ᵐ[μk]
              fun x ↦ h_dq (fun c : subIdx (r := k) d.val ↦
                symmCodeRV (𝒞Of #c.val.val (Finset.card_pos.mpr c.val.property.1)
                  (by have := c.val.property.2; omega)) c.val.val rfl x) := by
    intro t; induction t with
    | zero =>
      intro _
      obtain ⟨𝒞₀, h_edge, h𝒞₀_symm, hh_meas, hh_ae⟩ :=
        exists_symm_lower_comp hn hgrow (by omega : 1 ≤ k) (FullIdx k) (card_fullIdx k)
          (edgeTuples G) hEdge_symm
      rw [hEdge_pull] at hh_ae
      exact ⟨𝒞₀, h𝒞₀_symm, ⟨h_edge, hh_meas, hh_ae⟩,
        fun d hd _ ↦ by exfalso; have := d.property.2; omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨𝒞Of, h𝒞_symm, ⟨h_edge, hh_edge_meas, hh_edge_ae⟩, hCDF_prev⟩ :=
        ih (Nat.le_of_succ_le ht)
      let s : ℕ := k - (t + 1)
      by_cases hs_zero : s = 0
      · exact ⟨𝒞Of, h𝒞_symm, ⟨h_edge, hh_edge_meas, hh_edge_ae⟩,
          fun d hd q ↦ hCDF_prev d (by have := Finset.card_pos.mpr d.property.1; omega) q⟩
      · have hs1 : 1 ≤ s := by omega
        have hs2 : s ≤ k - 1 := by omega
        let D_s := {e : LowerIdx k k // #e.val = s}
        choose 𝒞_pair h_pair h_pair_symm h_pair_meas h_pair_ae using
          fun (p : D_s × ℚ) ↦
            condExp_le_bitSeries_partial hn hgrow hs1 p.1.val p.1.property
              (𝒞Of s hs1 hs2) (fun j ↦ h𝒞_symm s hs1 hs2 j) p.2
        obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (Unit ⊕ (D_s × ℚ))
        let dec : ℕ → Unit ⊕ (D_s × ℚ) := Function.invFun enc
        let 𝒞_raw : ∀ s' : ℕ, 1 ≤ s' → s' ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s') :=
          fun s' hs1' hs2' j ↦
            match dec (Nat.unpair j).1 with
            | Sum.inl () => 𝒞Of s' hs1' hs2' (Nat.unpair j).2
            | Sum.inr p => 𝒞_pair p s' hs1' hs2' (Nat.unpair j).2
        let 𝒞Of' : ∀ s' : ℕ, 1 ≤ s' → s' ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s') :=
          fun s' hs1' hs2' ↦ if s ≤ s' then 𝒞Of s' hs1' hs2' else 𝒞_raw s' hs1' hs2'
        have h𝒞'_symm : ∀ s' hs1' hs2' j, IsSymmTupleSet (𝒞Of' s' hs1' hs2' j) := by
          intro s' hs1' hs2' j; dsimp only [𝒞Of']; split_ifs
          · exact h𝒞_symm s' hs1' hs2' j
          · dsimp only [𝒞_raw]; cases dec (Nat.unpair j).1 with
            | inl _ => exact h𝒞_symm s' hs1' hs2' _
            | inr p => exact h_pair_symm p s' hs1' hs2' _
        have hcomap_prev : ∀ (d : LowerIdx k k) (hs1' : 1 ≤ #d.val) (hs2' : #d.val ≤ k - 1),
            MeasurableSpace.comap (symmCodeRV (𝒞Of #d.val hs1' hs2') d.val rfl) inferInstance ≤
              MeasurableSpace.comap
                (symmCodeRV (𝒞Of' #d.val hs1' hs2') d.val rfl) inferInstance := by
          intro d hs1' hs2'; dsimp only [𝒞Of']; split_ifs
          · exact le_rfl
          · rw [comap_symmCodeRV_eq_generateFrom, comap_symmCodeRV_eq_generateFrom]
            refine MeasurableSpace.generateFrom_mono ?_
            rintro _ ⟨j, rfl⟩
            refine ⟨Nat.pair (enc (Sum.inl ())) j, ?_⟩
            have hdec : dec (enc (Sum.inl ())) = Sum.inl () :=
              Function.leftInverse_invFun henc (Sum.inl ())
            simp [𝒞_raw, Nat.unpair_pair, hdec]
        have hcomap_pair : ∀ (p : D_s × ℚ) (c : subIdx (r := k) p.1.val.val),
            MeasurableSpace.comap
              (symmCodeRV (𝒞_pair p #c.val.val (Finset.card_pos.mpr c.val.property.1)
                (by have := c.val.property.2; omega)) c.val.val rfl) inferInstance ≤
              MeasurableSpace.comap
                (symmCodeRV (𝒞Of' #c.val.val (Finset.card_pos.mpr c.val.property.1)
                  (by have := c.val.property.2; omega)) c.val.val rfl) inferInstance := by
          intro p c; dsimp only [𝒞Of']; split_ifs with hge
          · exfalso
            have hlt : #c.val.val < #p.1.val.val :=
              Finset.card_lt_card (Finset.mem_filter.mp c.property).2
            rw [p.1.property] at hlt; omega
          · rw [comap_symmCodeRV_eq_generateFrom, comap_symmCodeRV_eq_generateFrom]
            refine MeasurableSpace.generateFrom_mono ?_
            rintro _ ⟨j, rfl⟩
            refine ⟨Nat.pair (enc (Sum.inr p)) j, ?_⟩
            have hdec : dec (enc (Sum.inr p)) = Sum.inr p :=
              Function.leftInverse_invFun henc (Sum.inr p)
            simp [𝒞_raw, Nat.unpair_pair, hdec]
        obtain ⟨h_edge', hh_edge'_meas, hh_edge'_eq⟩ :=
          hrecomb 𝒞Of 𝒞Of' (fun d ↦ hcomap_prev d.val _ _) h_edge hh_edge_meas
        refine ⟨𝒞Of', h𝒞'_symm, ⟨h_edge', hh_edge'_meas, ?_⟩, fun e he q ↦ ?_⟩
        · exact hh_edge_ae.trans (Eventually.of_forall hh_edge'_eq)
        · rw [show 𝒞Of' #e.val (Finset.card_pos.mpr e.property.1) (by have := e.property.2; omega) =
            𝒞Of #e.val (Finset.card_pos.mpr e.property.1) (by have := e.property.2; omega) by
            simp only [𝒞Of', s, he, ↓reduceIte]]
          by_cases heq : #e.val = s
          · let p₀ : D_s × ℚ := ⟨⟨e, heq⟩, q⟩
            obtain ⟨h_q', hh_q'_meas, hh_q'_eq⟩ :=
              hrecomb (𝒞_pair p₀) 𝒞Of' (fun c ↦ hcomap_pair p₀ c) (h_pair p₀) (h_pair_meas p₀)
            have hp_ae := (h_pair_ae p₀).trans (Eventually.of_forall hh_q'_eq)
            dsimp only [p₀] at hp_ae
            have hRV_eq : symmCodeRV (𝒞Of #e.val (Finset.card_pos.mpr e.property.1)
                (by have := e.property.2; omega)) e.val rfl =
                symmCodeRV (𝒞Of s hs1 hs2) e.val heq := by
              have hfun : ∀ (d : ℕ) (hd : #e.val = d) (hd_s : d = s) (h1 : 1 ≤ d) (h2 : d ≤ k - 1),
                  symmCodeRV (𝒞Of d h1 h2) e.val hd = symmCodeRV (𝒞Of s hs1 hs2) e.val heq := by
                rintro _ _ rfl h1 h2; rfl
              exact hfun #e.val rfl heq _ _
            rw [hRV_eq]
            exact ⟨h_q', hh_q'_meas, hp_ae⟩
          · obtain ⟨h_prev, hh_prev_meas, hh_prev_ae⟩ := hCDF_prev e (by omega) q
            obtain ⟨h_q', hh_q'_meas, hh_q'_eq⟩ :=
              hrecomb 𝒞Of 𝒞Of' (fun c ↦ hcomap_prev c.val _ _) h_prev hh_prev_meas
            exact ⟨h_q', hh_q'_meas, hh_prev_ae.trans (Eventually.of_forall hh_q'_eq)⟩
  obtain ⟨𝒞Of, h𝒞_symm, ⟨h_edge, hh_edge_meas, hh_edge_ae⟩, hCDF⟩ := hstep k le_rfl
  obtain ⟨encQ, hencQ⟩ := Countable.exists_injective_nat (Unit ⊕ ℚ)
  let decQ : ℕ → Unit ⊕ ℚ := Function.invFun encQ
  let 𝒞Of_aug : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s) :=
    fun s hs1 hs2 j ↦
      if h1 : s = 1 then
        match decQ (Nat.unpair j).1 with
        | Sum.inl () => 𝒞Of s hs1 hs2 (Nat.unpair j).2
        | Sum.inr q => h1 ▸ coordCutSet q
      else 𝒞Of s hs1 hs2 j
  have h𝒞_aug_symm : ∀ s hs1 hs2 j, IsSymmTupleSet (𝒞Of_aug s hs1 hs2 j) := by
    intro s hs1 hs2 j; dsimp only [𝒞Of_aug]; split_ifs with h1
    · subst h1; cases decQ (Nat.unpair j).1 with
      | inl _ => exact h𝒞_symm 1 hs1 hs2 _
      | inr q => exact isSymmTupleSet_coordCutSet q
    · exact h𝒞_symm s hs1 hs2 j
  have hcomap_aug : ∀ (d : LowerIdx k k) (hs1 : 1 ≤ #d.val) (hs2 : #d.val ≤ k - 1),
      MeasurableSpace.comap (symmCodeRV (𝒞Of #d.val hs1 hs2) d.val rfl) inferInstance ≤
        MeasurableSpace.comap (symmCodeRV (𝒞Of_aug #d.val hs1 hs2) d.val rfl) inferInstance := by
    intro d hs1 hs2; dsimp only [𝒞Of_aug]; split_ifs with h1
    · rw [comap_symmCodeRV_eq_generateFrom, comap_symmCodeRV_eq_generateFrom]
      refine MeasurableSpace.generateFrom_mono ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨Nat.pair (encQ (Sum.inl ())) j, ?_⟩
      have hdec : decQ (encQ (Sum.inl ())) = Sum.inl () :=
        Function.leftInverse_invFun hencQ (Sum.inl ())
      simp [Nat.unpair_pair, hdec]
    · exact le_rfl
  obtain ⟨h_edge', hh_edge'_meas, hh_edge'_eq⟩ :=
    hrecomb 𝒞Of 𝒞Of_aug (fun d ↦ hcomap_aug d.val _ _) h_edge hh_edge_meas
  refine ⟨𝒞Of_aug, h𝒞_aug_symm, fun q hs2 ↦ ?_, ⟨h_edge', hh_edge'_meas, ?_⟩, fun d q ↦ ?_⟩
  · rw [comap_symmCodeRV_eq_generateFrom]
    refine MeasurableSpace.measurableSet_generateFrom ⟨Nat.pair (encQ (Sum.inr q)) 0, ?_⟩
    have hdec_q : decQ (encQ (Sum.inr q)) = Sum.inr q :=
      Function.leftInverse_invFun hencQ (Sum.inr q)
    simp [𝒞Of_aug, Nat.unpair_pair, hdec_q]
  · exact hh_edge_ae.trans (Eventually.of_forall hh_edge'_eq)
  · by_cases hd1 : #d.val = 1
    · let f_dq := μk[(symmCodeRV (𝒞Of_aug #d.val (Finset.card_pos.mpr d.property.1)
          (by have := d.property.2; omega)) d.val rfl ⁻¹' Set.Iic (q : ℝ)).indicator
          (1 : LoebSpace n k → ℝ) | loebLower n k d.val]
      have hf_dq_meas : Measurable[loebLower n k d.val] f_dq :=
        stronglyMeasurable_condExp.measurable
      have hlow_bot : loebLower n k d.val = ⊥ := by
        rw [loebLower_eq]; refine le_antisymm (iSup₂_le fun T hT ↦ ?_) bot_le
        have hlt := Finset.card_lt_card (Finset.mem_ssubsets.mp hT)
        have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hT0; rw [loebSub_eq]; refine MeasurableSpace.generateFrom_le fun A hA ↦ ?_
        rcases mem_internalAlgebra_iff.mp hA with ⟨C, rfl⟩
        have hdich : ∀ m, C m = ∅ ∨ C m = Finset.univ := fun m ↦ by
          by_cases hne : (C m).Nonempty
          · right; rcases hne with ⟨u, hu⟩; ext v
            simp only [Finset.mem_univ, iff_true]
            rwa [show v = u from funext fun i ↦ (Finset.notMem_empty i.val i.property).elim]
          · left; exact Finset.not_nonempty_iff_eq_empty.mp hne
        have hunion : {m | C m = ∅} ∪ {m | C m = Finset.univ} ∈ (freeUltrafilter : Filter ℕ) := by
          rw [show {m | C m = ∅} ∪ {m | C m = Finset.univ} = Set.univ from by
            ext m; exact ⟨fun _ ↦ trivial, fun _ ↦ hdich m⟩]; exact Filter.univ_mem
        rcases Ultrafilter.union_mem_iff.mp hunion with hemp | huniv
        · rw [(internalSet_eq_empty_iff hn ∅ C).mpr hemp]; exact @MeasurableSet.empty _ ⊥
        · rw [show internalSet (∅ : Finset (Fin k)) C = Set.univ from by
            rw [← internalSet_univ (n := n) (∅ : Finset (Fin k))]
            exact (internalSet_eq_iff hn ∅ C (fun _ ↦ Finset.univ)).mpr huniv]
          exact @MeasurableSet.univ _ ⊥
      rw [hlow_bot] at hf_dq_meas
      have hconst : ∀ x y, f_dq x = f_dq y := fun x y ↦ by
        by_contra hne
        have hpre := hf_dq_meas (measurableSet_singleton (f_dq x))
        rcases MeasurableSpace.measurableSet_bot_iff.mp hpre with h0 | h1
        · exact Set.notMem_empty x (h0 ▸ Set.mem_singleton (f_dq x))
        · have hy : y ∈ f_dq ⁻¹' {f_dq x} := by rw [h1]; trivial
          exact hne (Set.mem_singleton_iff.mp hy).symm
      have huniv_ne : (Set.univ : Set (LoebSpace n k)).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have h1 : μk Set.univ = 1 := measure_univ
        rw [hemp, measure_empty] at h1
        exact zero_ne_one h1
      obtain ⟨x₀, _⟩ := huniv_ne
      exact ⟨fun _ ↦ f_dq x₀, measurable_const, Eventually.of_forall fun x ↦ hconst x x₀⟩
    · have heq_s : 𝒞Of_aug #d.val (Finset.card_pos.mpr d.property.1)
          (by have := d.property.2; omega) =
          𝒞Of #d.val (Finset.card_pos.mpr d.property.1) (by have := d.property.2; omega) := by
        simp [𝒞Of_aug, hd1]
      dsimp only
      rw [heq_s]
      obtain ⟨h_dq, hh_dq_meas, hh_dq_ae⟩ := hCDF d (by omega) q
      obtain ⟨h_dq', hh_dq'_meas, hh_dq'_eq⟩ :=
        hrecomb 𝒞Of 𝒞Of_aug (fun c ↦ hcomap_aug c.val _ _) h_dq hh_dq_meas
      exact ⟨h_dq', hh_dq'_meas, hh_dq_ae.trans (Eventually.of_forall hh_dq'_eq)⟩

/-! ### Rational coordinate-cut chambers -/

/-- Open-rational-cut ordering chamber on `LoebSpace n s` indexed by `σ : Equiv.Perm (Fin s)`. -/
@[expose]
noncomputable def monoCutChamber {n : ℕ → ℕ} (s : ℕ) (σ : Equiv.Perm (Fin s)) :
    Set (LoebSpace n s) :=
  ⋂ (i : Fin s) (j : Fin s) (_ : i < j),
    ⋃ (q : ℚ),
      internalSet ({σ i} : Finset (Fin s))
          (fun m ↦ pullFinset (Finset.card_singleton _) (coordCutSet q m)) ∩
        (internalSet ({σ j} : Finset (Fin s))
          (fun m ↦ pullFinset (Finset.card_singleton _) (coordCutSet q m)))ᶜ

lemma monoCutChamber_def {n : ℕ → ℕ} (s : ℕ) (σ : Equiv.Perm (Fin s)) :
    monoCutChamber (n := n) s σ =
      ⋂ (i : Fin s) (j : Fin s) (_ : i < j),
        ⋃ (q : ℚ),
          internalSet ({σ i} : Finset (Fin s))
              (fun m ↦ pullFinset (Finset.card_singleton _) (coordCutSet q m)) ∩
            (internalSet ({σ j} : Finset (Fin s))
              (fun m ↦ pullFinset (Finset.card_singleton _) (coordCutSet q m)))ᶜ := rfl

lemma monoCutChamber_subset_chamberSet {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    {s : ℕ} (σ : Equiv.Perm (Fin s)) :
    monoCutChamber (n := n) s σ ⊆ chamberSet (FullIdx s) (card_fullIdx s) σ := by
  by_cases hs0 : s = 0
  · subst hs0
    intro x _
    have huniv : chamberSet (n := n) (FullIdx 0) (card_fullIdx 0) σ = Set.univ := by
      have hfn : chamberC (n := n) (FullIdx 0) (card_fullIdx 0) σ = fun _ ↦ Finset.univ := by
        funext m; ext u
        simp only [chamberC_def, pullOrd_def, Finset.mem_map, Finset.mem_image, mem_monoFin_iff,
          Finset.mem_univ, iff_true]
        refine ⟨permFullTuple σ⁻¹ fun i ↦ Fin.elim0 i.val,
          ⟨fun i ↦ Fin.elim0 i.val, fun a ↦ Fin.elim0 a, rfl⟩, ?_⟩
        ext w; exact Fin.elim0 w.val
      rw [chamberSet_def, hfn, internalSet_univ]
    rw [huniv]; trivial
  · intro x hx
    let Pair := {p : Fin s × Fin s // p.1 < p.2}
    have hex : ∀ p : Pair, ∃ q : ℚ,
        x ∈ internalSet ({σ p.val.1} : Finset (Fin s))
            (fun m ↦ pullFinset (Finset.card_singleton _) (coordCutSet q m)) ∩
          (internalSet ({σ p.val.2} : Finset (Fin s))
            (fun m ↦ pullFinset (Finset.card_singleton _) (coordCutSet q m)))ᶜ := by
      intro p
      have h1 :=
        Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hx p.val.1) p.val.2) p.property
      exact Set.mem_iUnion.mp h1
    choose qp hqp using hex
    let Fp : Pair → ∀ m, Finset (FullIdx s → Fin (n m)) := fun p m ↦
      liftFinset (Finset.subset_univ ({σ p.val.1} : Finset (Fin s)))
          (pullFinset (Finset.card_singleton _) (coordCutSet (qp p) m)) ∩
        liftFinset (Finset.subset_univ ({σ p.val.2} : Finset (Fin s)))
          (pullFinset (Finset.card_singleton _) (coordCutSet (qp p) m))ᶜ
    have hxp : ∀ p : Pair, x ∈ internalSet (FullIdx s) (Fp p) := by
      intro p
      rcases hqp p with ⟨h1, h2⟩
      rw [internalSet_compl] at h2
      rw [← internalSet_lift (Finset.subset_univ ({σ p.val.1} : Finset (Fin s)))] at h1
      rw [← internalSet_lift (Finset.subset_univ ({σ p.val.2} : Finset (Fin s)))] at h2
      dsimp only [Fp]
      rw [← internalSet_inter]
      exact ⟨h1, h2⟩
    have hx_all : x ∈ ⋂ p ∈ (Finset.univ : Finset Pair), internalSet (FullIdx s) (Fp p) :=
      Set.mem_iInter₂.mpr fun p _ ↦ hxp p
    rw [internalSet_biInter] at hx_all
    refine ((internalSet_subset_iff hn _ _ _).mpr (Eventually.of_forall fun m u hu ↦ ?_)) hx_all
    simp only [Fp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      Finset.mem_compl, mem_liftFinset, mem_pullFinset_iff, coordCutSet, not_le] at hu
    simp only [chamberC_def, pullOrd_def, Finset.mem_map, Finset.mem_image, mem_monoFin_iff]
    let eIso : Fin s ≃o FullIdx s := (FullIdx s).orderIsoOfFin (card_fullIdx s)
    let eUnif : Fin s ≃o FullIdx s :=
      { toFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have heIso : eIso = eUnif := Subsingleton.elim eIso eUnif
    let v : FullTuple (n m) s := fun i ↦ u ⟨σ i.val, Finset.mem_univ _⟩
    refine ⟨permFullTuple σ⁻¹ v, ⟨v, fun a b hab ↦ ?_, rfl⟩, ?_⟩
    · obtain ⟨hm1, hm2⟩ := hu ⟨(a, b), hab⟩ trivial
      have hcard_a : Fintype.card ({σ a} : Finset (Fin s)) = 1 :=
        (Fintype.card_coe _).trans (Finset.card_singleton (σ a))
      have hcard_b : Fintype.card ({σ b} : Finset (Fin s)) = 1 :=
        (Fintype.card_coe _).trans (Finset.card_singleton (σ b))
      have hsub_a :
          (⟨((Fintype.equivFinOfCardEq hcard_a).symm (0 : Fin 1)).val,
            Finset.subset_univ _ ((Fintype.equivFinOfCardEq hcard_a).symm (0 : Fin 1)).property⟩ :
            FullIdx s) = ⟨σ a, Finset.mem_univ _⟩ :=
        Subtype.ext (Finset.mem_singleton.mp
          ((Fintype.equivFinOfCardEq hcard_a).symm (0 : Fin 1)).property)
      have hsub_b :
          (⟨((Fintype.equivFinOfCardEq hcard_b).symm (0 : Fin 1)).val,
            Finset.subset_univ _ ((Fintype.equivFinOfCardEq hcard_b).symm (0 : Fin 1)).property⟩ :
            FullIdx s) = ⟨σ b, Finset.mem_univ _⟩ :=
        Subtype.ext (Finset.mem_singleton.mp
          ((Fintype.equivFinOfCardEq hcard_b).symm (0 : Fin 1)).property)
      rw [hsub_a] at hm1
      rw [hsub_b] at hm2
      exact Nat.cast_lt.mp (lt_of_le_of_lt hm1 hm2)
    · funext w
      change permFullTuple σ⁻¹ v ⟨eIso.symm w, Finset.mem_univ _⟩ = u w
      rw [heIso]
      change u ⟨σ (σ⁻¹ w.val), Finset.mem_univ _⟩ = u w
      simp

lemma loebMeasure_chamberSet_diff_monoCut {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    (hgrow : Tendsto n atTop atTop) {s : ℕ} (σ : Equiv.Perm (Fin s)) :
    (loebMeasure n hn s)
      (chamberSet (FullIdx s) (card_fullIdx s) σ \ monoCutChamber s σ) = 0 := by
  classical
  let μs := loebMeasure n hn s
  have hsub : chamberSet (FullIdx s) (card_fullIdx s) σ \ monoCutChamber s σ ⊆
      ⋃ (i : Fin s) (j : Fin s) (_ : i < j),
        {x : LoebSpace n s | ∀ q : ℚ,
          x ∈ internalSet ({σ i} : Finset (Fin s))
            (fun m ↦ pullFinset (Finset.card_singleton _) (coordCutSet q m)) ↔
          x ∈ internalSet ({σ j} : Finset (Fin s))
            (fun m ↦ pullFinset (Finset.card_singleton _) (coordCutSet q m))} := by
    rintro x ⟨hxc, hnot⟩
    simp only [monoCutChamber, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨i, j, hij, hall⟩
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij, fun q ↦ ?_⟩⟩⟩
    refine ⟨fun h1 ↦ hall q h1, fun h2 ↦ ?_⟩
    have h2' := h2
    rw [← internalSet_lift (Finset.subset_univ ({σ j} : Finset (Fin s)))] at h2'
    have hinter : x ∈ internalSet (FullIdx s) (fun m ↦
        chamberC (FullIdx s) (card_fullIdx s) σ m ∩
        liftFinset (Finset.subset_univ ({σ j} : Finset (Fin s)))
          (pullFinset (Finset.card_singleton _) (coordCutSet q m))) := by
      rw [← internalSet_inter]; exact ⟨hxc, h2'⟩
    rw [← internalSet_lift (Finset.subset_univ ({σ i} : Finset (Fin s)))]
    refine ((internalSet_subset_iff hn _ _ _).mpr (Eventually.of_forall fun m u hu ↦ ?_)) hinter
    simp only [Finset.mem_inter, chamberC_def, pullOrd_def, Finset.mem_map, Finset.mem_image,
      mem_monoFin_iff, Finset.mem_filter, Finset.mem_univ, true_and, mem_liftFinset,
      mem_pullFinset_iff, coordCutSet] at hu ⊢
    rcases hu with ⟨⟨_, ⟨v, hv, rfl⟩, hEq⟩, hle⟩
    let eIso : Fin s ≃o FullIdx s := (FullIdx s).orderIsoOfFin (card_fullIdx s)
    let eUnif : Fin s ≃o FullIdx s :=
      { toFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have heIso : eIso = eUnif := Subsingleton.elim eIso eUnif
    have hi_eq := congrFun hEq ⟨σ i, Finset.mem_univ _⟩
    have hj_eq := congrFun hEq ⟨σ j, Finset.mem_univ _⟩
    change permFullTuple σ⁻¹ v ⟨eIso.symm ⟨σ i, Finset.mem_univ _⟩, Finset.mem_univ _⟩ =
      u ⟨σ i, Finset.mem_univ _⟩ at hi_eq
    change permFullTuple σ⁻¹ v ⟨eIso.symm ⟨σ j, Finset.mem_univ _⟩, Finset.mem_univ _⟩ =
      u ⟨σ j, Finset.mem_univ _⟩ at hj_eq
    rw [heIso] at hi_eq hj_eq
    change v ⟨σ.symm (σ i), Finset.mem_univ _⟩ = u ⟨σ i, Finset.mem_univ _⟩ at hi_eq
    change v ⟨σ.symm (σ j), Finset.mem_univ _⟩ = u ⟨σ j, Finset.mem_univ _⟩ at hj_eq
    simp only [Equiv.symm_apply_apply] at hi_eq hj_eq
    have hlt_v : v ⟨i, Finset.mem_univ i⟩ < v ⟨j, Finset.mem_univ j⟩ := hv hij
    rw [hi_eq, hj_eq] at hlt_v
    have hlt_r : ((u ⟨σ i, Finset.mem_univ _⟩ : ℕ) : ℝ) <
        ((u ⟨σ j, Finset.mem_univ _⟩ : ℕ) : ℝ) := Nat.cast_lt.mpr hlt_v
    have hcard_i : Fintype.card ({σ i} : Finset (Fin s)) = 1 :=
      (Fintype.card_coe _).trans (Finset.card_singleton (σ i))
    have hcard_j : Fintype.card ({σ j} : Finset (Fin s)) = 1 :=
      (Fintype.card_coe _).trans (Finset.card_singleton (σ j))
    have hsub_i :
        (⟨((Fintype.equivFinOfCardEq hcard_i).symm (0 : Fin 1)).val,
          Finset.subset_univ _ ((Fintype.equivFinOfCardEq hcard_i).symm (0 : Fin 1)).property⟩ :
          FullIdx s) = ⟨σ i, Finset.mem_univ _⟩ :=
      Subtype.ext (Finset.mem_singleton.mp
        ((Fintype.equivFinOfCardEq hcard_i).symm (0 : Fin 1)).property)
    have hsub_j :
        (⟨((Fintype.equivFinOfCardEq hcard_j).symm (0 : Fin 1)).val,
          Finset.subset_univ _ ((Fintype.equivFinOfCardEq hcard_j).symm (0 : Fin 1)).property⟩ :
          FullIdx s) = ⟨σ j, Finset.mem_univ _⟩ :=
      Subtype.ext (Finset.mem_singleton.mp
        ((Fintype.equivFinOfCardEq hcard_j).symm (0 : Fin 1)).property)
    rw [hsub_j] at hle
    rw [hsub_i]
    exact le_trans hlt_r.le hle
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
    measure_iUnion_null fun hij ↦ ?_)
  have hne_ij : σ i ≠ σ j := σ.injective.ne hij.ne
  suffices hreal0 : μs.real {x : LoebSpace n s | ∀ q : ℚ,
      x ∈ internalSet ({σ i} : Finset (Fin s))
        (fun m ↦ pullFinset (Finset.card_singleton _) (coordCutSet q m)) ↔
      x ∈ internalSet ({σ j} : Finset (Fin s))
        (fun m ↦ pullFinset (Finset.card_singleton _) (coordCutSet q m))} = 0 from
    (measureReal_eq_zero_iff (measure_ne_top μs _)).mp hreal0
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg; rw [zero_add]
  obtain ⟨K : ℕ, hK⟩ := exists_nat_gt (18 / ε)
  have hK_pos : 0 < K := by
    by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0; subst h0
    have : (0 : ℝ) < 18 / ε := by positivity
    linarith
  have hsubK : {x : LoebSpace n s | ∀ q : ℚ,
      x ∈ internalSet ({σ i} : Finset (Fin s))
        (fun m ↦ pullFinset (Finset.card_singleton _) (coordCutSet q m)) ↔
      x ∈ internalSet ({σ j} : Finset (Fin s))
        (fun m ↦ pullFinset (Finset.card_singleton _) (coordCutSet q m))} ⊆
      ⋃ a ∈ Finset.range (K + 1),
        (internalSet ({σ i} : Finset (Fin s))
          (fun m ↦ pullFinset (Finset.card_singleton _)
            (coordCutSet ((a : ℚ) / (K : ℚ)) m)) \
         internalSet ({σ i} : Finset (Fin s))
          (fun m ↦ pullFinset (Finset.card_singleton _)
            (coordCutSet (((a : ℚ) - 1) / (K : ℚ)) m))) ∩
        (internalSet ({σ j} : Finset (Fin s))
          (fun m ↦ pullFinset (Finset.card_singleton _)
            (coordCutSet ((a : ℚ) / (K : ℚ)) m)) \
         internalSet ({σ j} : Finset (Fin s))
          (fun m ↦ pullFinset (Finset.card_singleton _)
            (coordCutSet (((a : ℚ) - 1) / (K : ℚ)) m))) := by
    intro x hx
    let P : ℕ → Prop := fun a ↦
      x ∈ internalSet ({σ i} : Finset (Fin s))
        (fun m ↦ pullFinset (Finset.card_singleton _) (coordCutSet ((a : ℚ) / (K : ℚ)) m))
    have hPK : P K := by
      have huniv : internalSet (n := n) ({σ i} : Finset (Fin s))
          (fun m ↦ pullFinset (Finset.card_singleton _) (coordCutSet ((K : ℚ) / (K : ℚ)) m)) =
          Set.univ := by
        have hfn : ∀ m, pullFinset (Finset.card_singleton (σ i))
            (coordCutSet (n := n) ((K : ℚ) / (K : ℚ)) m) = Finset.univ := fun m ↦ by
          ext u; simp only [mem_pullFinset_iff, coordCutSet, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          rw [div_self (Nat.cast_ne_zero.mpr hK_pos.ne'), Rat.cast_one, one_mul]
          exact Nat.cast_le.mpr (u ((Fintype.equivFinOfCardEq
            ((Fintype.card_coe ({σ i} : Finset (Fin s))).trans
              (Finset.card_singleton (σ i)))).symm 0)).isLt.le
        rw [show (fun m ↦ pullFinset (Finset.card_singleton (σ i))
            (coordCutSet ((K : ℚ) / (K : ℚ)) m)) = fun _ ↦ Finset.univ from funext hfn,
          internalSet_univ]
      dsimp only [P]; rw [huniv]; trivial
    let a₀ := Nat.find (⟨K, hPK⟩ : ∃ a, P a)
    have ha₀_le : a₀ ≤ K := Nat.find_le hPK
    have ha₀_mem : P a₀ := Nat.find_spec (⟨K, hPK⟩ : ∃ a, P a)
    have ha₀_not_prev : x ∉ internalSet ({σ i} : Finset (Fin s))
        (fun m ↦ pullFinset (Finset.card_singleton _)
          (coordCutSet (((a₀ : ℚ) - 1) / (K : ℚ)) m)) := by
      rcases ha₀_eq : a₀ with _ | a'
      · have hemp : internalSet (n := n) ({σ i} : Finset (Fin s))
            (fun m ↦ pullFinset (Finset.card_singleton (σ i))
              (coordCutSet (n := n) ((((0 : ℕ) : ℚ) - 1) / (K : ℚ)) m)) = ∅ := by
          have hfn : (fun m ↦ pullFinset (Finset.card_singleton (σ i))
              (coordCutSet (n := n) ((((0 : ℕ) : ℚ) - 1) / (K : ℚ)) m)) = fun _ ↦ ∅ := by
            funext m; ext u; simp only [mem_pullFinset_iff, coordCutSet, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            have hpos : (0 : ℝ) < (n m : ℝ) := Nat.cast_pos.mpr (hn m)
            have hneg : (((((0 : ℕ) : ℚ) - 1) / (K : ℚ) : ℚ) : ℝ) < 0 := by
              push_cast; exact div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr hK_pos)
            have hneg_r : (((((0 : ℕ) : ℚ) - 1) / (K : ℚ) : ℚ) : ℝ) * (n m : ℝ) < 0 :=
              mul_neg_of_neg_of_pos hneg hpos
            intro hle; exact absurd (Nat.cast_nonneg _) (not_le.mpr (hle.trans_lt hneg_r))
          rw [hfn, internalSet_empty]
        rw [hemp]; exact Set.notMem_empty x
      · have hmin := Nat.find_min (⟨K, hPK⟩ : ∃ a, P a) (by omega : a' < a₀)
        have heq : (((a' + 1 : ℕ) : ℚ) - 1) / (K : ℚ) = (a' : ℚ) / (K : ℚ) := by push_cast; ring
        rwa [heq]
    refine Set.mem_iUnion.mpr ⟨a₀, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    exact ⟨⟨ha₀_mem, ha₀_not_prev⟩,
      ⟨(hx _).mp ha₀_mem, fun h ↦ ha₀_not_prev ((hx _).mpr h)⟩⟩
  have hband_real : ∀ a ∈ Finset.range (K + 1),
      μs.real ((internalSet ({σ i} : Finset (Fin s))
          (fun m ↦ pullFinset (Finset.card_singleton _)
            (coordCutSet ((a : ℚ) / (K : ℚ)) m)) \
         internalSet ({σ i} : Finset (Fin s))
          (fun m ↦ pullFinset (Finset.card_singleton _)
            (coordCutSet (((a : ℚ) - 1) / (K : ℚ)) m))) ∩
        (internalSet ({σ j} : Finset (Fin s))
          (fun m ↦ pullFinset (Finset.card_singleton _)
            (coordCutSet ((a : ℚ) / (K : ℚ)) m)) \
         internalSet ({σ j} : Finset (Fin s))
          (fun m ↦ pullFinset (Finset.card_singleton _)
            (coordCutSet (((a : ℚ) - 1) / (K : ℚ)) m)))) ≤ (3 / (K : ℝ)) ^ 2 := by
    intro a _
    let Band (v : Fin s) (m : ℕ) : Finset (({v} : Finset (Fin s)) → Fin (n m)) :=
      pullFinset (Finset.card_singleton v) (coordCutSet ((a : ℚ) / (K : ℚ)) m) \
        pullFinset (Finset.card_singleton v) (coordCutSet (((a : ℚ) - 1) / (K : ℚ)) m)
    have hdiff_eq : ∀ v : Fin s,
        internalSet ({v} : Finset (Fin s))
          (fun m ↦ pullFinset (Finset.card_singleton v) (coordCutSet ((a : ℚ) / (K : ℚ)) m)) \
        internalSet ({v} : Finset (Fin s))
          (fun m ↦ pullFinset (Finset.card_singleton v)
            (coordCutSet (((a : ℚ) - 1) / (K : ℚ)) m)) =
        internalSet ({v} : Finset (Fin s)) (Band v) := fun v ↦ internalSet_sdiff _ _ _
    rw [hdiff_eq (σ i), hdiff_eq (σ j),
      loebReal_inter_singleton hn (σ i) (σ j) hne_ij (Band (σ i)) (Band (σ j)), sq]
    have hband_one : ∀ v : Fin s,
        μs.real (internalSet ({v} : Finset (Fin s)) (Band v)) ≤ 3 / (K : ℝ) := fun v ↦ by
      rw [loebMeasure_real_internalSet]
      have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK_pos
      have h3K_bdd : (3 / (K : ℝ)) ∈ Set.Icc (0 : ℝ) 3 :=
        ⟨by positivity, by rw [div_le_iff₀ hK_pos_r]; linarith⟩
      refine (ultraLim_le_of_eventually_le (c := 0) (d := 3)
        (Eventually.of_forall fun m ↦
          ⟨(density_mem_Icc (hn m) {v} (Band v m)).1,
           (density_mem_Icc (hn m) {v} (Band v m)).2.trans (by norm_num)⟩)
        (Eventually.of_forall fun _ ↦ h3K_bdd)
        (Filter.mem_of_superset (freeUltrafilter_le_atTop (hgrow.eventually_ge_atTop K))
          fun m hmK ↦ ?_)).trans_eq (ultraLim_const (3 / (K : ℝ)))
      dsimp only [Set.mem_ofPred_eq] at hmK ⊢
      have hpos : (0 : ℝ) < (n m : ℝ) ^ #({v} : Finset (Fin s)) := by have := hn m; positivity
      rw [div_le_iff₀ hpos, Finset.card_singleton, pow_one]
      let lo : ℤ := ⌊(((a : ℝ) - 1) / (K : ℝ)) * (n m : ℝ)⌋
      let hi : ℤ := ⌊((a : ℝ) / (K : ℝ)) * (n m : ℝ)⌋
      have hsub_fin : (Band v m).image (fun w ↦ (w ⟨v, Finset.mem_singleton_self v⟩).val) ⊆
          (Finset.Icc lo hi).image Int.toNat := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
        simp only [Band, Finset.mem_sdiff, mem_pullFinset_iff, coordCutSet, Finset.mem_filter,
          Finset.mem_univ, true_and] at hw
        have hw_eq : (Fintype.equivFinOfCardEq ((Fintype.card_coe ({v} : Finset (Fin s))).trans
            (Finset.card_singleton v))).symm 0 = ⟨v, Finset.mem_singleton_self v⟩ :=
          Subtype.ext (Finset.mem_singleton.mp
            ((Fintype.equivFinOfCardEq
              ((Fintype.card_coe ({v} : Finset (Fin s))).trans
                (Finset.card_singleton v))).symm 0).property)
        rw [hw_eq] at hw
        push_cast at hw
        refine Finset.mem_image.mpr ⟨((w ⟨v, Finset.mem_singleton_self v⟩ : ℕ) : ℤ),
          Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · rw [Int.floor_le_iff]; push_cast; linarith [hw.2]
        · exact Int.le_floor.mpr hw.1
      have hinj : Set.InjOn (fun w : ({v} : Finset (Fin s)) → Fin (n m) ↦
          (w ⟨v, Finset.mem_singleton_self v⟩).val) (Band v m) := by
        intro w₁ _ w₂ _ hEq; funext ⟨y, hy⟩
        have hy' : y = v := Finset.mem_singleton.mp hy
        subst hy'; exact Fin.ext hEq
      have h1 : #(Band v m) ≤ #(Finset.Icc lo hi) := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsub_fin).trans Finset.card_image_le
      have h2 : (hi - lo : ℝ) ≤ (n m : ℝ) / (K : ℝ) + 1 := by
        have hhi : (hi : ℝ) ≤ ((a : ℝ) / (K : ℝ)) * (n m : ℝ) := Int.floor_le _
        have hlo : (((a : ℝ) - 1) / (K : ℝ)) * (n m : ℝ) - 1 < (lo : ℝ) :=
          Int.sub_one_lt_floor _
        have hdiff : ((a : ℝ) / (K : ℝ)) * (n m : ℝ) -
            (((a : ℝ) - 1) / (K : ℝ)) * (n m : ℝ) = (n m : ℝ) / (K : ℝ) := by ring
        linarith
      have h1_le_div : (1 : ℝ) ≤ (n m : ℝ) / (K : ℝ) := by
        rw [one_le_div hK_pos_r]; exact Nat.cast_le.mpr hmK
      have hlohi : lo ≤ hi := by
        have hlo_le : (lo : ℝ) ≤ (((a : ℝ) - 1) / (K : ℝ)) * (n m : ℝ) := Int.floor_le _
        have hhi_gt : ((a : ℝ) / (K : ℝ)) * (n m : ℝ) - 1 < (hi : ℝ) := Int.sub_one_lt_floor _
        have hdiff : ((a : ℝ) / (K : ℝ)) * (n m : ℝ) -
            (((a : ℝ) - 1) / (K : ℝ)) * (n m : ℝ) = (n m : ℝ) / (K : ℝ) := by ring
        have hlohi_r : (lo : ℝ) < (hi : ℝ) + 1 := by linarith
        exact Int.lt_add_one_iff.mp (Int.cast_lt (R := ℝ).mp (by push_cast; exact hlohi_r))
      have h3 : (#(Finset.Icc lo hi) : ℝ) ≤ (n m : ℝ) / (K : ℝ) + 2 := by
        rw [Int.card_Icc]
        have hzn : (((hi + 1 - lo).toNat : ℕ) : ℝ) = ((max (hi + 1 - lo) 0 : ℤ) : ℝ) := by
          exact_mod_cast Int.ofNat_toNat (hi + 1 - lo)
        rw [hzn]
        have hmax_le : ((max (hi + 1 - lo) 0 : ℤ) : ℝ) ≤ (hi : ℝ) - (lo : ℝ) + 1 := by
          exact_mod_cast (max_le (by omega : hi + 1 - lo ≤ hi - lo + 1)
            (by omega : (0 : ℤ) ≤ hi - lo + 1))
        linarith
      have hcast1 : (#(Band v m) : ℝ) ≤ (#(Finset.Icc lo hi) : ℝ) := Nat.cast_le.mpr h1
      have hrhs : (n m : ℝ) / (K : ℝ) + 2 ≤ (3 / (K : ℝ)) * (n m : ℝ) := by
        have : (3 / (K : ℝ)) * (n m : ℝ) = 3 * ((n m : ℝ) / (K : ℝ)) := by ring
        linarith
      linarith
    exact mul_le_mul (hband_one (σ i)) (hband_one (σ j)) measureReal_nonneg (by positivity)
  have hsum_le : μs.real {x : LoebSpace n s | ∀ q : ℚ,
      x ∈ internalSet ({σ i} : Finset (Fin s))
        (fun m ↦ pullFinset (Finset.card_singleton _) (coordCutSet q m)) ↔
      x ∈ internalSet ({σ j} : Finset (Fin s))
        (fun m ↦ pullFinset (Finset.card_singleton _) (coordCutSet q m))} ≤
      ((K + 1 : ℕ) : ℝ) * (3 / (K : ℝ)) ^ 2 :=
    (measureReal_mono hsubK (measure_ne_top μs _)).trans
      ((measureReal_biUnion_finset_le _ _).trans
        ((Finset.sum_le_sum hband_real).trans (by simp [nsmul_eq_mul])))
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (show K + 1 ≤ 2 * K by omega)
  have hbound_eps : ((K + 1 : ℕ) : ℝ) * (3 / (K : ℝ)) ^ 2 ≤ ε := by
    calc ((K + 1 : ℕ) : ℝ) * (3 / (K : ℝ)) ^ 2 ≤ (2 * (K : ℝ)) * (3 / (K : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hK1 (sq_nonneg _)
      _ = 18 / (K : ℝ) := by field_simp [hK_pos_r.ne']; ring
      _ ≤ ε := by rw [div_le_iff₀ hK_pos_r]; have := (div_lt_iff₀ hε).mp hK; linarith
  exact hsum_le.trans hbound_eps

end UniformHypergraphon
